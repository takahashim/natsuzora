import Natsuzora.SpecLemmas

/-! 自動生成：`gen_spec_examples.rb` が `spec/spec.md` の例（`- 正:`、`- 誤:` の行と、§4.1 の表）から
書き出す。手で直さない。

正例は字句規則と文法に合い（`Accepts`）、誤例は合わない。 -/

namespace Natsuzora

/-- spec.md:175 -/
example : Accepts "{[ user.name ]}" :=
  accepts_of_front (by decide)

/-- spec.md:176 -/
example : Accepts "{[ user.name? ]}" :=
  accepts_of_front (by decide)

/-- spec.md:181 -/
example : Accepts "{[!unsecure html_content]}" :=
  accepts_of_front (by decide)

/-- spec.md:182 -/
example : Accepts "{[!include /c/header]}" :=
  accepts_of_front (by decide)

/-- spec.md:183 -/
example : Accepts "{[% This is a comment ]}" :=
  accepts_of_front (by decide)

/-- spec.md:184 -/
example : Accepts "{[{]}" :=
  accepts_of_front (by decide)

/-- spec.md:331 -/
example : Accepts "{[ user.name ]}" :=
  accepts_of_front (by decide)

/-- spec.md:331 -/
example : Accepts "{[ value? ]}" :=
  accepts_of_front (by decide)

/-- spec.md:331 -/
example : Accepts "{[ value! ]}" :=
  accepts_of_front (by decide)

/-- spec.md:332 -/
example : ¬ Accepts "{[ .name ]}" :=
  not_accepts_of_front (by decide)

/-- spec.md:332 -/
example : ¬ Accepts "{[ value!? ]}" :=
  not_accepts_of_front (by decide)

/-- spec.md:354 -/
example : Accepts "{[#if x]}A{[#else]}B{[/if]}" :=
  accepts_of_front (by decide)

/-- spec.md:355 -/
example : ¬ Accepts "{[#else]}A{[/if]}" :=
  not_accepts_of_front (by decide)

/-- spec.md:373 -/
example : Accepts "{[#each items as item]}{[ item ]}{[/each]}" :=
  accepts_of_front (by decide)

/-- spec.md:374 -/
example : ¬ Accepts "{[#each items]}{[/each]}" :=
  not_accepts_of_front (by decide)

/-- spec.md:390 -/
example : Accepts "{[!unsecure html ]}" :=
  accepts_of_front (by decide)

/-- spec.md:391 -/
example : ¬ Accepts "{[ !unsecure html ]}" :=
  not_accepts_of_front (by decide)

/-- spec.md:410 -/
example : Accepts "{[% comment ]}" :=
  accepts_of_front (by decide)

/-- spec.md:410 -/
example : Accepts "{[-% c -]}" :=
  accepts_of_front (by decide)

/-- spec.md:410 -/
example : Accepts "{[% <div class=\"x\">, {y: [1]}. ]}" :=
  accepts_of_front (by decide)

/-- spec.md:411 -/
example : ¬ Accepts "{[ % comment ]}" :=
  not_accepts_of_front (by decide)

/-- spec.md:411 -/
example : ¬ Accepts "{[% comment" :=
  not_accepts_of_front (by decide)

/-- spec.md:429 -/
example : Accepts "{[!include /card title=item.title ]}" :=
  accepts_of_front (by decide)

/-- spec.md:430 -/
example : ¬ Accepts "{[!include / ]}" :=
  not_accepts_of_front (by decide)

/-- spec.md:430 -/
example : ¬ Accepts "{[ !include /card ]}" :=
  not_accepts_of_front (by decide)

end Natsuzora
