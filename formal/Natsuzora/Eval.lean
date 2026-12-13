import Natsuzora.Parser
import Natsuzora.Value
import Natsuzora.Spec.Html

/-! 評価（spec.md §4.4〜§4.5、§5）と、全体の入口 `render`。

検査の順序（§6）：字句と構文解析、出力の文脈の解析（§4.7）、入力データの検査、評価。 -/

namespace Natsuzora

/-- §5.1：内側のスコープから外へ、最後にルートの順で探す。 -/
def Env.lookup (env : Env) (name : String) : Option Value :=
  match env.scopes.findSome? (assoc name) with
  | some v => some v
  | none => assoc name env.root

/-- §5.2：反復変数は、見えている名前（ルートのキーと外側のスコープ）と重ならない。 -/
def Env.binds (env : Env) (name : String) : Bool :=
  (assoc name env.root).isSome || env.scopes.any fun sc => (assoc name sc).isSome

def walk : Value → Path → Except Error Value
  | v, [] => pure v
  | .obj kvs, k :: ks =>
    match assoc k kvs with
    | some v => walk v ks
    | none => throw .undefinedVariable
  | _, _ :: _ => throw .type

/-- §5.1 名前解決。最初の名前が見つからなければ未定義参照。 -/
def Env.resolve (env : Env) : Path → Except Error Value
  | [] => throw .undefinedVariable
  | n :: rest =>
    match env.lookup n with
    | some v => walk v rest
    | none => throw .undefinedVariable

/-- §4.4 HTML エスケープの、1 文字の分。 -/
def escapeChar : Char → String
  | '&' => "&amp;"
  | '<' => "&lt;"
  | '>' => "&gt;"
  | '"' => "&quot;"
  | '\'' => "&#39;"
  | c => String.singleton c

/-- §4.4 HTML エスケープ。 -/
def escape (s : String) : String :=
  String.join (s.toList.map escapeChar)

/-- §4.4 の修飾子つき文字列化。 -/
def stringifyWith : Modifier → Value → Except Error String
  | .none, v => v.stringify
  | .nullable, .null => pure ""
  | .nullable, v => v.stringify
  | .required, .null => throw .type
  | .required, .str "" => throw .type
  | .required, v => v.stringify

/-- 評価の中で `include` を処理する関数。呼び出し側の環境、名前、引数を受け取り、出力を返す。 -/
abbrev IncludeFn := Env → String → List (String × Path) → Except Error String

/-- §4.5.2 `each` の反復。`f` は、反復変数を束縛した環境で、本体を評価する関数。
反復ごとに、反復変数が見えている名前と重ならないかを検査する（§5.2）。 -/
def eachLoop (f : Env → Except Error String) (env : Env) (name : String) :
    List Value → Except Error String
  | [] => pure ""
  | it :: its => do
    if env.binds name then throw .shadowing
    let a ← f { env with scopes := [(name, it)] :: env.scopes }
    let b ← eachLoop f env name its
    pure (a ++ b)

/-- §4.4、§4.7.5：文字列化した値を、出力の文脈で検査してから、エスケープする。 -/
def ctxCheck (P : Policy) (st : Html) (s : String) : Except Error String :=
  if varPos st && varOk P st s then pure (escape s) else throw .context

mutual
  def renderNodes (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) : List Node → Except Error String
    | [] => pure ""
    | n :: ns => do
      let a ← renderNode P inc env st n
      let b ← renderNodes P inc env (afterNode P st n) ns
      pure (a ++ b)

  def renderNode (P : Policy) (inc : IncludeFn) (env : Env) (st : Html) : Node → Except Error String
    | .text s => pure s
    | .var p m => do ctxCheck P st (← stringifyWith m (← env.resolve p))
    | .unsecure p => do (← env.resolve p).stringify
    | .ifN p t e => do
      if (← env.resolve p).truthy then renderNodes P inc env st t
      else match e with
        | some b => renderNodes P inc env st b
        | none => pure ""
    | .unlessN p body => do
      if (← env.resolve p).truthy then pure "" else renderNodes P inc env st body
    | .eachN p name body => do
      match ← env.resolve p with
      | .arr items => eachLoop (fun e => renderNodes P inc e (eachEntry P st body) body) env name items
      | _ => throw .type
    | .includeN name args => inc env name args
end

/-- §4.6：`include` を 1 つ評価する。`recur` は、パーシャルの本体を、呼び出し中の名前の
一覧と環境とともに評価する関数。

評価は、次の順に進む（Rust と Ruby の実装と同じ順序）。
1. 呼び出し中の `include` に同じ名前があれば `IncludeError`（§4.6.3）。
2. パーシャルがなければ `IncludeError`（§4.6.1）。
3. パーシャルの字句と構文を解析する。失敗すれば、構文エラー（§6）。出力の文脈を解析する。テキストの状態で
   始まりテキストの状態で終わらなければ、文脈エラー（§4.7.6）。
4. 引数を、呼び出し元の環境で評価する（§4.6.2）。
5. 引数だけを束縛した新しいスコープを、呼び出し元のスコープの上に積んで本体を評価する。
   この束縛では、シャドーイングを検査しない（§5.2）。 -/
def includeStep (P : Policy) (partials : List (String × String))
    (recur : List String → Env → List Node → Except Error String) (stack : List String) :
    IncludeFn := fun env name args => do
  if stack.contains name then throw .include
  let some src := partials.lookup name | throw .include
  let items ← match tokenize src with
    | .error e => throw e
    | .ok toks => pure (applyTrim toks)
  let some body := parse items | throw .parse
  if !partialOk P body then throw .context
  let bound ← args.mapM fun (k, p) => do pure (k, ← env.resolve p)
  recur (name :: stack) { env with scopes := bound :: env.scopes } body

/-- `fuel` は入れ子の深さの上限で、呼び出し中の名前が重ならないことから、パーシャルの数に
1 を足せば足りる（`renderLevel_fuel_stable`）。 -/
def renderLevel (P : Policy) (partials : List (String × String)) :
    Nat → List String → Env → Html → List Node → Except Error String
  | 0, _, _, _, _ => throw .include
  | n + 1, stack, env, st, nodes =>
    renderNodes P (includeStep P partials (fun sk e ns => renderLevel P partials n sk e .data ns) stack) env st nodes

/-- 方針の項目の 1 つから、名前を除き（`remove`）、足す（`add`）。名前は小文字にして比べる（§4.7.7）。 -/
def editNames (add remove : List String) (xs : List (List Char)) : List (List Char) :=
  let rm := remove.map fun s => lowerName s.toList
  let ad := add.map fun s => lowerName s.toList
  (xs.filter fun x => !rm.contains x) ++ ad.filter fun x => !xs.contains x

/-- 要素名と属性名の組の項目を、`editNames` と同じように変える。 -/
def editPairs (add remove : List (String × String)) (xs : List (List Char × List Char)) :
    List (List Char × List Char) :=
  let low := fun (p : String × String) => (lowerName p.1.toList, lowerName p.2.toList)
  let rm := remove.map low
  let ad := add.map low
  (xs.filter fun x => !rm.contains x) ++ ad.filter fun x => !xs.contains x

def render (source : String) (data : Value) (partials : List (String × String) := [])
    (P : Policy := defaultPolicy) : Outcome :=
  match tokenize source with
  | .error e => .error e
  | .ok toks =>
    match parse (applyTrim toks) with
    | none => .error .parse
    | some nodes =>
      if (analyzeNodes P .data nodes).isNone then .error .context else
      match data with
      | .obj kvs =>
        if !data.validRoot then .error .type
        else match renderLevel P partials (partials.length + 1) [] { root := kvs } .data nodes with
          | .ok out => .ok out
          | .error e => .error e
      | _ => .error .type

end Natsuzora
