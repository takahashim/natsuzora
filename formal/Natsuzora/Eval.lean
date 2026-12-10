import Natsuzora.Parser
import Natsuzora.Value

/-! 評価（spec.md §4.4〜§4.5、§5）と、全体の入口 `render`。

検査の順序（§6）：字句と構文解析、入力データの検査、評価。 -/

namespace Natsuzora

structure Env where
  root : List (String × Value)
  /-- ローカルスコープ。内側が先頭。 -/
  scopes : List (List (String × Value)) := []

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

/-- §4.4 HTML エスケープ。 -/
def escape (s : String) : String :=
  String.join (s.toList.map fun
    | '&' => "&amp;"
    | '<' => "&lt;"
    | '>' => "&gt;"
    | '"' => "&quot;"
    | '\'' => "&#39;"
    | c => String.singleton c)

/-- §4.4 の修飾子つき文字列化。 -/
def stringifyWith : Modifier → Value → Except Error String
  | .none, v => v.stringify
  | .nullable, .null => pure ""
  | .nullable, v => v.stringify
  | .required, .null => throw .type
  | .required, .str "" => throw .type
  | .required, v => v.stringify

mutual
  def renderNodes (env : Env) : List Node → Except Error String
    | [] => pure ""
    | n :: ns => do
      let a ← renderNode env n
      let b ← renderNodes env ns
      pure (a ++ b)

  def renderNode (env : Env) : Node → Except Error String
    | .text s => pure s
    | .var p m => do escape <$> (stringifyWith m (← env.resolve p))
    | .unsecure p => do (← env.resolve p).stringify
    | .ifN p t e => do
      if (← env.resolve p).truthy then renderNodes env t
      else match e with
        | some b => renderNodes env b
        | none => pure ""
    | .unlessN p body => do
      if (← env.resolve p).truthy then pure "" else renderNodes env body
    | .eachN p name body => do
      match ← env.resolve p with
      | .arr items =>
        let outs ← items.mapM fun it => do
          if env.binds name then throw .shadowing
          renderNodes { env with scopes := [(name, it)] :: env.scopes } body
        pure (String.join outs)
      | _ => throw .type
end

def render (source : String) (data : Value) : Outcome :=
  match tokenize source with
  | .error e => .error e
  | .ok toks =>
    match parse (applyTrim toks) with
    | none => .error .parse
    | some (nodes, sawInclude) =>
      if sawInclude then .unsupported
      else match data with
        | .obj kvs =>
          if !data.validRoot then .error .type
          else match renderNodes { root := kvs } nodes with
            | .ok out => .ok out
            | .error e => .error e
        | _ => .error .type

end Natsuzora
