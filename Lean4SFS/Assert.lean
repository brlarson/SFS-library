/-
Lean 4 syntax categories for the `@Assert` formula language used throughout this repository
(`f="<<Name : params : body>>"`, `Assertion::Assert` shared by both `.kerml` and `.sysml`
files (`.sysml` files `import Assertion::Assert;` directly; there is no separate SysML-side
definition -- see the repo's `CLAUDE.md`)).

## Scope

This file declares `syntax` categories and productions -- a real, working *parser* for
the `<< ... >>` formula strings. It also *elaborates* them, via the `domain%` macro,
into genuine `SFS.lean` terms: `forall x~Occurrence are φ` becomes an actual
`∀ x : SFS.Occurrence, ...`, `I[[d::f,tau]]` becomes `SFS.Get d f tau`, `<Name : params
: wff>` becomes a real curried `Prop`-valued function of `params`, and so on. The
elaborator now covers every `dslTerm`/`dslWff`/`dslAssert` production this file's own
grammar declares (the last documented gap, untimed `I[[d::f]]` used as a `wff`, was
closed 2026-09-13 via `SFS.lean`'s new `GetPC`) -- what it does *not* do is validate
that a formula's own names actually resolve: a
formula referencing an SFS.lean name that doesn't exist (e.g. `Location`'s own body
uses infix `L`, but `SFS.lean` has no `L` -- unrelated to `Location`'s own argument
type, which used to also mismatch (`Part` vs. this formula's `Occurrence` subject)
until the 2026-08-21 `Part`-retirement fixed that half) is *expected* to fail with an
honest "unknown identifier"/type-mismatch error, not silently coerced into something
that type-checks but doesn't mean what the formula says.

A formula may also reference identifiers that are neither header params nor
`SFS.lean` names -- names visible in the surrounding KerML scope the `@Assert`
attaches to (an implicit `self`, or a sibling feature of the annotated element),
per the repo's `CLAUDE.md`. See the "Scope-visible identifiers" section below
(`freeIdentsInTerm`/`freeIdentsInWff`, used from `elabDslAssert`) for how these are
auto-bound as untyped `fun` parameters rather than causing an outright failure.

## Sources

- `~/git4/Supplemental-Semantics/Chapter/TemporalLogic.tex` (Appendix J, "Domain
  Logic"): `\S`J.3 defines the propositional grammar `WFF_0` (`df-bl0wff`, this file's
  `dslWff` core: `¬`/`∧`/`→`/`@`/`≺`/`=`/bounded `∀`/parens/`⊤`/`⊥`); `\S`J.4 extends to
  full first-order `Domain` with typed `VAR`/`TYPE`/`FUNC`/`PRED` and terms `PT`
  (constants, variables, n-ary function application -- this file's `dslTerm`); `WFF`
  itself (`df-blwff`) adds n-ary predicate application, `P(...)@τ`, and `r1=r2`.
- `~/git4/Supplemental-Semantics/Chapter/ExpressionSemantics.tex` `\S`3.13.1 ("Extending
  Expression for SFS"): the concrete `NonExecutableExpression`/`RangeOrBoolean`/
  `RangeSymbol` EBNF -- `timed...at`, `shifted...by`, `forall`/`exists`/`numberof`/
  `productof`/`sumof ... in Range ... are/that ...`. This is the closest thing to a
  normative ASCII-level grammar for the formula strings, and this file's keyword choices
  (`forall`/`exists`/`are`/`that`/`in`/range symbols `..`/`.,`/`,.`/`,,`) follow it
  directly.
- Real `f="<<...>>"` strings throughout `sysml.library/Kernel Libraries/Kernel Semantic
  Library/SFS library/*.kerml`/`*.sysml` (grepped, not just the EBNF above) pinned down
  details `\S`3.13.1 leaves ambiguous or doesn't cover: `~` (not `:`) for the
  identifier-typing separator in binder lists (`x,y,z~Class`, matching Appendix J's own
  `v~Type` convention, not `\S`3.13.1's `Identifier : Type`); `in Range` is genuinely
  *optional* on quantifiers in practice (`forall x~Class are ...` with no range at all,
  vs. `forall t~Instant in tau ., now are ...` with one); `I[[d::f,tau]]`/`I[[d::f,now]]`
  (the interpretation-bracket term form, `::` for feature access, an optional trailing
  time argument); `result~Type | body` (the named-result binding form for
  function/predicate-valued `@Assert`s, e.g. `Location : o~Occurrence := result~Region |
  o L result`); `<>` for `≠`. Bare `⊤`/`⊥` were not found in any real formula string, so
  are omitted here rather than guessed at.
-/
import SFS

open Lean
open SFS

namespace SFS.Assert

/-! ## Syntax categories

All eight declared together, up front: `dslRange` and `dslWff` refer to each other
(a `dslWff` can quantify with an `in dslRange` clause; `dslRange` can itself be a bare
`dslWff` boolean guard, `\S`3.13.1's `RangeOrBoolean`), and `dslWff`'s generalized
`forall`/`exists` productions reference `dslParam`, declared much later in the source
otherwise (in the "`@Assert` top level" section, alongside its main other use). Lean
only requires a category to be *declared* (`declare_syntax_cat`) before it's named in
another category's `syntax` production -- the individual productions themselves can
still live wherever's most readable below, grouped by category as before. -/

declare_syntax_cat dslType
declare_syntax_cat dslTerm
declare_syntax_cat dslRange
declare_syntax_cat dslWff
/-- The keyword-led `dslTerm`/`dslWff` productions (`timed`, `shifted`, `numberof`, `productof`,
`sumof`; `forall`, `exists`), each embedded back into its parent category (2026-09-24).
Declared `(behavior := both)` so those leading words are not reserved by this file -- none is
a KerML or SysML keyword, and this file's keywords are reserved in every file importing it
(`Kernel.lean`, `SysML.lean`).  `iff`, `numberof`, `productof`, `sumof`, `shifted`, `timed` are
now ordinary names there.  `forall` and `exists` are not, and cannot be: both are keywords of
Lean itself (`def exists := 1` fails in a bare Lean file), so `ControlFunctions.kerml`'s
`function exists` still cannot parse anywhere in this project.  They are
separate categories, not `dslTerm`/`dslWff` themselves, because `both` would also unreserve
`true`/`false`/`null` there, and a bare `true` would then match both its literal production
and the ident one. -/
declare_syntax_cat dslKwTerm (behavior := both)
declare_syntax_cat dslKwWff (behavior := both)
syntax dslKwTerm : dslTerm
syntax dslKwWff : dslWff
declare_syntax_cat dslParam
declare_syntax_cat dslSep
/-- `(behavior := both)` (2026-09-24): the result-binding body's leading `result` is then
not a reserved word -- `result` is not a KerML keyword, and reserving it here reserved it
in every file importing this one (`Kernel.lean`, `SysML.lean`), breaking `KerML.kerml`'s
`derived var feature result`. -/
declare_syntax_cat dslBody (behavior := both)
declare_syntax_cat dslAssert

/-! ## Types (Appendix J `\S`J.4: `TYPE` is the `Type`/`Classifier` elements of the
design) -/

/-- A type name: `Occurrence`, `Instant`, `Region`, `Class`, `Anything`, .... -/
syntax ident : dslType

/-! ## Terms (Appendix J `\S`J.4: `PT`, built from `CON`/`VAR`/`FUNC` application) -/

/-- A variable or constant (`x`, `tau`, `d`, `now`, ...). -/
syntax ident : dslTerm

-- KerML's automatically-bound result variable (`Expression::result`), inside a
-- `result~Type | body` binding's body (`Location`'s `o L result`), is the plain `ident`
-- above.  It had its own `"result"` production until 2026-09-24, while `result` was a
-- reserved word; it no longer is (see `dslBody`).

/-- Boolean literals (`Domain.kerml`'s own real `b = true`/`b = false`,
`GetChangeToTrue`/`GetChangeToFalse`). A separate rule from the `ident` one above:
`Assert.lean` itself
never reserves `"true"`/`"false"`, but `Kernel.lean` (which imports `Assert.lean` for
`@Assert` wiring) does, for its own `kermlExpr` grammar -- once a `@Assert{...}`
formula's `f="..."` string gets re-parsed via `Lean.Parser.runParserCategory` inside
*that* file's environment (not this one), a bare `true`/`false` is no longer
available as a plain `ident` token, the same file-wide keyword-reservation collision
hit repeatedly elsewhere in this project. Explicit literal productions here make
`dslTerm`'s own boolean literals robust regardless of what other keywords get
registered by whatever file re-parses this text. -/
syntax "true" : dslTerm
syntax "false" : dslTerm
/-- KerML's `null` -- `SFS.nullElement`.  An explicit production, not left to the
ident rule: as a bare `ident` it auto-bound as a fresh parameter, so `v <> null`
meant "`v` differs from some arbitrary element" (`RunTimeServices.kerml`'s buffer
formulas, 2026-09-23).  Also robust to `Kernel.lean`'s own `null` keyword. -/
syntax "null" : dslTerm

/-- An enumeration literal, as SysML names it (2026-12-01):  `LastAction::StartPriming`, literal
`StartPriming` of `enum def LastAction`, or with its package, `iPCA_Types::LastAction::StartPriming`
-- the value set `SFS.enumItem "LastAction" "StartPriming"`, the package left out.  `I[[d::f,t]]`
begins the same way, `d::f`:  the production first checks (`!`, Lean's `notFollowedBy`, before
consuming anything) that the names are not an `I[[...]]`'s, `d::f` then `,` or `]]`, or `d::f::g`
then `,` (`I[[d::f,t]]`, `I[[d::f]]`, `I[[d::f::g,t]]`), and not the first three of a longer path,
`d::f::g::` (`I[[d::f::g::h,t]]`, 2026-12-07), so that the plain `ident` above is `d` there.  So a literal right before a `,` or `]]` (a call's argument other than its last) is written
in parentheses, `f((LastAction::StartPriming), x)`. -/
syntax !(ident "::" ident ",") !(ident "::" ident "]]") !(ident "::" ident "::" ident ",")
  !(ident "::" ident "::" ident "::") ident "::" ident ("::" ident)? : dslTerm

/-- A numeral. -/
syntax num : dslTerm

/-- A decimal literal, `0.0`, `0.5` (2026-11-29):  a real (`OfScientific ℝ`), as VCgen writes a
model's `0.0 as Heart_Rate` where a real is wanted. -/
syntax scientific : dslTerm

/-- N-ary function application, `f(t1,...,tn)`, `PT`'s `f^n_j(r_1,...,r_n)` clause. -/
syntax ident "(" dslTerm,* ")" : dslTerm

/-- The interpretation-bracket term `I[[d::f,tau]]`/`I[[d::f,now]]` (untimed:
`I[[d::f]]`), Appendix J `\S`J.5's `I_t`/`I[[·]]`. `::` is feature access (`d::f` reads
"feature `f` of `d`"); the trailing argument, when present, is the instant to evaluate
at (`tau`/`now`, or in general any `dslTerm`). -/
syntax "I[[" dslTerm "::" ident ("," dslTerm)? "]]" : dslTerm

/-- `I[[d::f::g,tau]]`: feature `g` of `d::f` at `tau` (`SFS.GetIn`), e.g. a buffer's contents
`I[[receiver::incomingBuffer::elements,t]]` -- `I[[receiver::incomingBuffer,t]]` is the buffer
object, whose contents change while it stays the same object.  Timed only. -/
syntax "I[[" dslTerm "::" ident "::" ident "," dslTerm "]]" : dslTerm

/-- `I[[d::f::g::h,tau]]`, and longer (2026-12-07):  the value at `tau` of the feature at the end
of the path, each a feature of the one before it (KerML `d.f.g.h`) -- a record's field of a
port's value, `I[[prescription::itm::value::code,now]]` (the Open PCA Pump's Prescription_Checker,
`prescription.itm.value.code`), or of a package's ghost, `I[[P::DRUG_LIBRARY::records::code,now]]`.
`featureAccess` follows the path, as `GetIn` follows `d::f::g`.  Timed only. -/
syntax "I[[" dslTerm "::" ident "::" ident ("::" ident)+ "," dslTerm "]]" : dslTerm

/-- Indexing, KerML's `seq#(i)` (2026-11-29):  `SequenceFunctions::'#'` of an `ordered` feature's
values, `I[[d::f,t]]#(i)` or `I[[d::f::g,t]]#(i)`, the element at position `i` (1-based, a
natural number) as a value set (`SFS.seqIndex` of `SFS.GetSeq`/`GetSeqIn`, which keep the order
`Get` forgets).  An array's index tells an element's age:  HR's `heart_rate_store`, the latest
first, holds the reading `s` periods ago at `#(s + 1)`, BLESS's `heart_rate_store[s]`. -/
syntax:90 dslTerm:90 noWs "#" noWs "(" dslTerm ")" : dslTerm

/-- `timed E at τ` -- `\S`3.13.1's `NonExecutableExpression`, the ASCII-keyword spelling
of Appendix J's `E @ τ` for values (not found in a real `f="..."` string in this repo as
of writing; included for grammar completeness per `\S`3.13.1). -/
syntax "timed " dslTerm " at " dslTerm : dslKwTerm

/-- `shifted E by n` -- `\S`3.13.1's ASCII spelling of the discrete-time shift `E ^ n`
(Appendix J `\S`J.7). Same completeness caveat as `timed...at` above (no real `f="..."`
string in this repo uses it yet).

The syntax carries no step-size `D` at all (`\S`3.13.1's own EBNF only has `E`/`n`) --
`SFS.lean`'s `shiftEvalC A t0 D n h` needs one regardless. Per direct request
(2026-09-13), `D` is resolved the same way this file already resolves any other
"sibling feature of the annotated element" (see the file-header "Scope-visible
identifiers" note): a same-named **`Period`** attribute/feature (`ISQBase::DurationValue`,
which -- like every other domain quantity kind in this file's model -- collapses to a
bare `ℝ`) is expected to be in scope wherever the `@Assert` containing this formula is
attached, exactly like an implicit `self` or a sibling attribute would be. `elabDslTerm`
below references `Period` (and the `TIME`-membership side condition `shiftEvalC` also
needs) as bare identifiers rather than auto-elaborating them from written syntax --
`freeIdentsInTerm`'s own `shifted` case adds both to the auto-bind list unconditionally
(unless already `bound`), so `elabDslAssert` wraps them as untyped `fun` parameters the
same way it already does for `self`/`d`/`f`. A `shifted...by` used somewhere with no
real `Period` feature nearby is a modeling error this project's macro-level tooling
cannot catch by itself (no KerML name resolution is attempted anywhere in this repo,
see `Root.lean`'s own `import`-handling note) -- but the moment such a formula is
actually checked against its real embedding, Lean's own elaborator reports it exactly
like any other missing/mistyped identifier. `t0` defaults to `⟨nowI, dl_nowt⟩`, matching
this file's own existing convention for "the current instant" (`SetNow`/`GetChange`). -/
syntax "shifted " dslTerm " by " dslTerm : dslKwTerm

/-- A conditional value, `if φ then e1 else e2` (2026-11-28):  BLESS's `(if c then a else b)`, as
PO-SA's values are written -- `SPV(k)`, `0` for a bad sample, else the SpO2 `k` periods ago.  `φ`
is any proposition (`Classical.propDecidable`).  Keyword-led, so `if` is not reserved here
(`then`/`else` are Lean's own keywords). -/
syntax "if " dslWff " then " dslTerm " else " dslTerm : dslKwTerm

syntax:65 dslTerm:65 " + " dslTerm:66 : dslTerm
syntax:65 dslTerm:65 " - " dslTerm:66 : dslTerm
syntax:70 dslTerm:70 " * " dslTerm:71 : dslTerm
syntax:70 dslTerm:70 " / " dslTerm:71 : dslTerm
syntax:75 "-" dslTerm:75 : dslTerm

syntax "(" dslTerm ")" : dslTerm

/-- A finite set, `{a, b}` (2026-11-10):  the ports of a dispatch trigger `timeout (a b) d`,
`TimedOut({a, b}, d, now)` (FlatStates' `Timeout`, whose `ports` the SFS Proof Assistant's VCgen
writes so).  `Set`'s `insert`/`singleton`, so `q ∈ {a, b}` is `q = a ∨ q = b`. -/
syntax "{" dslTerm,+ "}" : dslTerm

/-! ## Ranges (`\S`3.13.1's `RangeOrBoolean`/`RangeSymbol`) -/

/-- `τ1 .. τ2` (closed), matching `df-bl.dd`. -/
syntax dslTerm " .. " dslTerm : dslRange
/-- `τ1 ,, τ2` (open), matching `df-bl.cc`. -/
syntax dslTerm " ,, " dslTerm : dslRange
/-- `τ1 ,. τ2` (open-left), matching `df-bl.cd`. -/
syntax dslTerm " ,. " dslTerm : dslRange
/-- `τ1 ., τ2` (open-right), matching `df-bl.dc`. -/
syntax dslTerm " ., " dslTerm : dslRange

/-- `RangeOrBoolean`'s other alternative (`ExpressionSemantics.tex` `\S`3.13.1): a
bare boolean guard instead of an interval, e.g. `exists t2~Instant in t2<t1 that ...`
(`RunTimeServices.kerml`) -- `t2<t1` isn't shaped like any of the four range symbols
above, it's an ordinary comparison. Unlike the interval forms, this guard is a
self-contained proposition over already-bound identifiers (not a per-variable
membership check), so its elaboration ignores the bound-variable argument entirely --
see `elabDslRangeGuard`'s corresponding case. -/
syntax dslWff : dslRange

/-! ## Well-formed formulas (Appendix J `df-bl0wff`/`df-blwff`) -/

/-- A bare proposition symbol (SFS.mm/`PROP`): an otherwise-unparsed atomic formula
name, auto-binding the same way a `dslTerm`-leaf identifier does (see
`freeIdentsInWff`'s own header note) -- e.g. `Transfers.kerml`'s own `isInstant`
(`<< isInstant implies ... >>`, a real scope-visible `Boolean` feature). Originally
motivated by `Mereology.kerml`'s `PartOf`'s own body, once literally `xPy` (informal
"x P y" shorthand, not a real name) -- since fixed to the real `PartOf(x,y)` call
this shorthand always meant, so that specific formula no longer exercises this
bare-`ident` production at all; kept here as the production genuinely needed for
`isInstant` and any future formula in the same shape. -/
syntax ident : dslWff

/-- N-ary predicate application, `P(t1,...,tn)`, e.g. `PartOf(x,y)`. Same concrete
syntax as `dslTerm`'s own `ident "(" ... ")"` production (both elaborate identically,
`$f $args*`), which is ambiguous whenever a `dslBody` is *only* a bare call with
nothing else disambiguating it (e.g. the anonymous form `<<during(self,
thisPerformance)>>`) -- `(priority := high)` makes the parser commit to this one
instead of leaving an unresolved `choice` node that `elabDslAssert`'s pattern match
can't see through. -/
syntax (priority := high) ident "(" dslTerm,* ")" : dslWff

/-- Infix binary relation, `x R y` -- e.g. `Location`'s own body `o L result` (`L` the
relation name). A separate production from the bare-`ident` and `P(args)` forms above:
those are a formula standing alone, or a name immediately applied to a parenthesized
argument list; this is a name used *between* two terms, KerML-relation-declaration
style (`o L result` reads "`o` is `Location`d at `result`").  The relation name is never
`that`, `iff`, `forall`, `exists`, or `are` (2026-09-24): once those stopped being reserved
words, `... in PartOf(y,x) that m` would read `that` as an infix relation between `PartOf(y,x)`
and `m`, and `P(x) iff Q(x)` would read `iff` as one. -/
syntax dslTerm:71 notFollowedBy(&"that" <|> &"iff" <|> &"forall" <|> &"exists" <|> &"are") ident dslTerm:71 : dslWff

syntax dslTerm " < " dslTerm : dslWff
syntax dslTerm " <= " dslTerm : dslWff
syntax dslTerm " > " dslTerm : dslWff
syntax dslTerm " >= " dslTerm : dslWff
syntax dslTerm " = " dslTerm : dslWff
/-- `X = A ,, B`, equality against an open-interval literal (`Occurrences.kerml`'s
`middleTimeSlice = startShot ,, endShot`) -- a dedicated `dslWff`-level production
for this exact three-`dslTerm` shape, not a general `,,`-producing `dslTerm`
alternative: giving `dslTerm` itself a `,,` production was tried first and rejected
-- `dslRange`'s own *existing* `,,` production (`elabDslRangeGuard`'s `$a:dslTerm ,,
$b:dslTerm` arm below) already embeds a literal `,,` inside a `dslTerm`-antiquotation
pattern, and once `dslTerm` can itself produce `,,`, that quotation becomes
genuinely unparseable (confirmed via a real build attempt, not assumed) -- the two
uses of `,,` recursively conflict when both are reachable from a bare `$x:dslTerm`
antiquotation. Scoping `,,` to this one three-operand `dslWff` shape sidesteps the
conflict entirely: `dslTerm` itself never gains a `,,` alternative. -/
syntax dslTerm " = " dslTerm " ,, " dslTerm : dslWff
/-- `≠`, e.g. `I[[d::f,tau]] <> I[[d::f,now]]`. -/
syntax dslTerm " <> " dslTerm : dslWff

/-- Set/region/surface membership, e.g. `p2 in Adj(p)`. Same token as the quantifier
binder's `in Range` clause below, disambiguated by context (a `dslWff` slot expects a
`dslTerm` on the right here, not a `dslRange`/`dslType`). -/
syntax dslTerm " in " dslTerm : dslWff

/-- `φ @ τ`, Appendix J's timed-evaluation primitive (`df-bl.at`/`SFS.lean`'s `atP`).
Not seen spelled this way in a real `f="..."` string (they go through `I[[·,τ]]`
instead), included for fidelity to `df-bl0wff`. -/
syntax dslWff " @ " dslTerm : dslWff

/-- `φ ^ n` (2026-11-28), BLESS's `φ^n`, backward only (2026-11-29):  `φ` holds at the dispatch of the
period `k` periods before now's, `n` being `-k` (`k` a natural number) or `0` -- `φ` with `now` read
as `SFS.ago Period now k`, microstep 0.  `Period` is the feature of that name in scope (the AADL
thread's), bound as `shifted...by` binds it.  `φ` is a proposition (`I[[MA::motionArtifact,now]] =
true`), a condition, or a port (`p ^ (-1)`:  an event at `p` a period ago); BLESS's history of a
periodic thread, `j` periods ago, is `(P)^(-j)`, under a quantifier too:  `forall j~Nat in 0 .. 10
are (P)^(-j)`.  `φ^0` is `φ` at this period's dispatch, the start of its transition's action:  in
the transition's Q, `x^0` is `x` before the action, `x` after it.  A positive shift (BLESS's
`φ^1`, how BLESS, without microsteps, read a transition's new values) is rejected:  it reads the
future, outside the worlds `[start, now]`.  `SFS.ago` is total (`start` before start-of-operation),
so unlike `shifted...by` there is no side condition. -/
syntax:80 dslWff:80 " ^ " dslTerm:75 : dslWff

/-- `E ^ n` (2026-11-28), the value-level `^`:  `E`'s value at the dispatch `k` thread periods before
now's, `n` being `-k` or `0`, `E` with `now` read as that instant (BLESS's `SPO2^(-k)`:
`I[[RD::spo2,now]] ^ (-k)`). -/
syntax:80 dslTerm:80 " ^ " dslTerm:75 : dslTerm

/-- `I[[d::e,tau]]`, the *predicate* reading of the interpretation-bracket notation --
same concrete syntax as `dslTerm`'s own `I[[...]]` production above, registered
separately under `dslWff` so the identical real text (`Domain.kerml`'s own
`GetBooleanChange`/`GetChangeToTrue`/`GetChangeToFalse`, e.g. bare `not
I[[d::e,t]]`/`I[[d::e,now]] and ...`) elaborates via `SFS.lean`'s `GetP` (a genuine
`Prop`) instead of `Get` (a `Set Item`) whenever it appears where a `dslWff` is
expected, disambiguated purely by grammatical position -- no new spelling, matching
KerML's own `\S`3.13.1 class-expression (`A`) vs. Boolean-expression (`φ`) split.
The untimed form (`I[[d::e]]`, no `tau`) now elaborates via `SFS.lean`'s new `GetPC`
(2026-09-13, at direct request) -- `interp (featureAccessProp d f)`, "holds at every
instant", `GetP`/`GetC`'s own timed/untimed pairing pattern applied to the predicate
side (see `GetPC`'s own doc comment in `SFS.lean` for why this reading, not `GetC`'s
"pin to instant 0" convention, is the right untimed default for a `Prop`). No real
formula uses this bare form yet, so the smoke test for it below is synthetic.
**This makes a bare `I[[d::f,tau]]` genuinely
ambiguous** against `dslTerm`'s own identical-looking `I[[...]]` production (`Get`/
`GetNow`'s real `:=`-bodies are exactly this bare shape, needing the `dslTerm`/`Get`
reading) -- resolved not here but at `dslAssert`'s own level, see the dedicated
`:=`-body production below `dslBody`'s declaration, which realizes the `:`/`:=` split
`dslSep`'s own doc comment already promised but (until this ambiguity actually
existed) never needed to enforce. -/
syntax "I[[" dslTerm "::" ident ("," dslTerm)? "]]" : dslWff

syntax:75 "not " dslWff:75 : dslWff
syntax:40 dslWff:41 " and " dslWff:40 : dslWff
syntax:35 dslWff:36 " or " dslWff:35 : dslWff
syntax:30 dslWff:31 " implies " dslWff:30 : dslWff
/-- `iff` as its own `(behavior := both)` category, so the word is not reserved (2026-09-24,
see `dslKwWff`); a bare `&"iff"` does not work in an operator position. -/
declare_syntax_cat dslIffOp (behavior := both)
syntax " iff " : dslIffOp
syntax:25 dslWff:26 dslIffOp dslWff:25 : dslWff

/-- Bounded/unbounded universal quantification, `\S`3.13.1's `forall`, `df-bl.al`'s
ASCII form. `in Range` is optional in practice (real formulas often quantify over an
entire type with no range at all, e.g. `forall x~Class are not PartOf(x,x)`), though
`\S`3.13.1's own EBNF does not mark it so. Takes `dslParam,+` (not `\S`3.13.1's own
single-type `Identifier (',' Identifier)* ':' Type`) so a single `forall` can bind
several differently-typed groups at once, comma-separated -- e.g.
`RunTimeServices.kerml`'s `forall v~Anything, t1~Instant are ...` -- reusing the same
grammar/elaboration already needed for `@Assert`'s own parameter header. -/
syntax "forall " dslParam,+ (" in " dslRange)? " are " dslWff : dslKwWff

/-- `Regions.kerml`'s own idiom for the same thing as the comma-joined form above, but
spelled with a second `forall` keyword instead of a comma -- e.g. `forall x~Occurrence
forall r1,r2~Region are ...` (`LFU`/`LIN`/`EXPNS`/`APAR`). Not part of `\S`3.13.1's
EBNF; included because it's the form this repo's own Regions.kerml consistently uses. -/
syntax "forall " dslParam,+ (" in " dslRange)? &" forall " dslParam,+ (" in " dslRange)? " are " dslWff : dslKwWff

/-- Bounded/unbounded existential quantification, `df-bl.ex`'s ASCII form. -/
syntax "exists " dslParam,+ (" in " dslRange)? &" that " dslWff : dslKwWff

/-- Counting quantifier, value-producing (a `dslTerm`, not a `dslWff`) despite reading
like `exists`. Elaborated (see `elabDslTerm` below) via Mathlib's `Nat.card` on the
guard-restricted subtype -- total for every type, including infinite ones (`Nat.card`
is `0` there by convention, the same "graceful classical junk value" treatment this
project already uses elsewhere, e.g. `Nat.card`'s own spirit matches `hasFirstTick`'s
`Classical.choose`-style totalization). Zero real `@Assert` formulas use this yet (a
spec-completeness fix, not a needs-driven one -- see file header).

The multi-bound-identifier form ("no `Param` grouping" per `\S`3.13.1's own text)
was added 2026-09-13, at direct request: `numberof x1,...,xn~T ... that φ` ranges
over the `n`-ary product type `T × T × ... × T` (`mkProdTypeAndProjs`, declared just
before this file's first `mutual` block) instead of `T` directly -- "count every
valid tuple" is exactly "count every element of the product type satisfying each
`x_i`'s own guard, plus `φ`", the same subtype-cardinality shape the single-identifier
case already used with `T` in place of the product. Each bound name keeps its own
independent guard (`singleRangeGuard` called once per `x_i`, mirroring
`wrapForall`/`wrapExists`'s own "each bound name gets its own conjunct" convention)
-- correct for an interval-style range (which genuinely depends on which `x_i` it's
guarding), but a bare-`dslWff` range like `PartOf(y,x)` doesn't parametrize per
identifier at all (`singleRangeGuard`'s own bare-`dslWff` branch ignores its `x`
argument entirely), so duplicating such a range across multiple bound names would
silently repeat the identical, non-parametric condition -- not wrong, just usually
not what a modeler means; no real formula combines a `dslWff` range with multiple
bound identifiers to worry about yet. -/
syntax "numberof " ident,+ "~" dslType (" in " dslRange)? &" that " dslWff : dslKwTerm

/-- Indexed product, Appendix J's `\S`3.13.1 `productof`. Elaborated via Mathlib's
`tprod`/`Set.mulIndicator` -- see `sumof` just below for the shared design rationale
(the multiplicative mirror throughout). Multi-bound-identifier form added
2026-09-13, same `mkProdTypeAndProjs` product-type construction `numberof`'s own
doc comment describes, with `Set.mulIndicator`'s guard and the body both built via
`applyMultiBinderFun` over the product's projections instead of the plain `x`
binder. -/
syntax "productof " ident,+ "~" dslType (" in " dslRange)? &" that " dslTerm : dslKwTerm

/-- Indexed sum, `\S`3.13.1 `sumof`. Elaborated via Mathlib's `tsum` (`∑'`), restricted
to the range/guard via `Set.indicator` rather than folding the guard into a subtype
binder (as `numberof` does) -- `tsum`'s own binder needs to stay a plain `x : T` so the
body term (`elabDslTerm`'d assuming exactly that) drops in unchanged, with no
`x.val`-style subtype-projection rewrite needed. `tsum` is total over every type and
codomain with the right Mathlib instances (`0` by convention when the family isn't
summable, e.g. an infinite domain with a nonzero constant body) -- same "graceful
classical junk value" choice as `numberof`'s `Nat.card`, and it needs no explicit
`Decidable`/`Classical` instance for the guard (`Set.indicator` is already
noncomputable/classical internally). The elaborated term below spells `tsum`/`Set.ofPred`
out as plain function applications rather than the pretty `∑'`/`{x | p}` notations --
both those notations parse their binder via `Batteries.ExtendedBinder`/`Lean.binderIdent`,
a *different* syntax category from the bound identifier's own `ident` (confirmed by a
real "TSyntax `ident` but is expected to have type TSyntax `Lean.binderIdent`" build
error when tried), so a macro-spliced `TSyntax `ident`` can't fill that antiquotation
slot; plain `fun (x : T) => ...` binders don't have this restriction (same reason
`wrapForall`/`wrapExists` above build `∀`/`Exists` via `fun`, never `∀ x ∈ s, ...`-style
extended-binder notation). `Subtype`'s own `{x : T // p}` notation (used by `numberof`)
is the one exception that *does* accept a spliced `ident` directly, confirmed the same
way. Multi-bound-identifier form added 2026-09-13, same scope note as `numberof`/
`productof` above. -/
syntax "sumof " ident,+ "~" dslType (" in " dslRange)? &" that " dslTerm : dslKwTerm

syntax "(" dslWff ")" : dslWff

/-! ## `@Assert` top level: `<<Name : params (: | :=) body>>` -/

/-- One parameter-group in the header: `x,y,z~Class` (identifiers sharing one type). -/
syntax ident,+ "~" dslType : dslParam

/-- The `: | :=` separator between the parameter list and the body: `:` for a
predicate/relation body (a `dslWff`), `:=` for a value-defining body (a `dslTerm`, or
the named-result form below). -/
syntax ":" : dslSep
syntax ":=" : dslSep

/-- A body is a formula, a term, or a named-result binding: `result~Type | wff`, e.g.
`Location`'s `result~Region | o L result`, or `RegionSurface`'s
`result~Surface | forall p~Point are ...`. `(priority := high)` on the `dslWff`
alternative: a bare `ident(args)` (or any other shape valid under both `dslWff`'s and
`dslTerm`'s own `ident(args)` productions) is ambiguous at *this* level too, not just
within `dslWff` itself (see that production's own note) -- `dslBody`'s two
alternatives being equal-priority by default left an unresolved `choice` node neither
of `elabDslAssert`'s pattern-match arms could destructure, breaking the anonymous
form whenever its entire body is a bare call (e.g. `<<during(self,
thisPerformance)>>`, `Performances.kerml`'s real usage). Preferring `dslWff` is the
sensible default -- `@Assert`/`inv{}` anonymous-form attachments are always
constraints (propositions), and no real `:=`-separated (term-valued) named-form body
is a bare call, so this doesn't affect that separator-disambiguated path. -/
syntax (priority := high) dslWff : dslBody
syntax dslTerm : dslBody
syntax "result" "~" dslType " | " dslWff : dslBody

/-- `<<Name : params sep body>>`, e.g. `<<next : tau1~Instant, tau2~Instant : isTick(tau1)
and isTick(tau2) and tau1 < tau2 and not exists tau~Instant that (isTick(tau) and tau1 < tau
and tau < tau2)>>`, or
`<<Get : d~Occurrence, f~AFeature, tau~Instant := I[[d::f,tau]]>>`. -/
syntax "<<" ident ":" dslParam,* dslSep dslBody ">>" : dslAssert

/-- `:=`-separated bodies are always value-definitions (`dslTerm`), per `dslSep`'s own
doc comment (`:` for a `dslWff`, `:=` for a `dslTerm`) -- but the generic production
above doesn't actually *enforce* that split; it just tries `dslBody`'s `(priority :=
high) dslWff` alternative first, same as it would for a `:`-separated body. This was
harmless as long as no real `dslWff` production could also match a `:=`-body's own
text -- no longer true once `I[[...]]` became valid `dslWff` too (`Get`/`GetNow`'s
own real `:=`-bodies, `I[[d::f,tau]]`/`I[[d::f,now]]`, are exactly this bare shape,
needing `dslTerm`'s `Get` reading, not the new `dslWff` `GetP` one). `(priority :=
high)`, tried before the generic production above, so a genuine `:=` separator always
forces the `dslTerm` reading regardless of what else the body text could also parse
as. Only covers a bare `dslTerm` body (not `result~Type | wff`) -- no real `:=`-body
in this repo uses that shape; anything else still falls through to the generic
production's own `dslTerm : dslBody` alternative, unaffected by this addition. -/
syntax (priority := high) "<<" ident ":" dslParam,* ":=" dslTerm ">>" : dslAssert

/-- A value with its type, `<<Name : params returns T := e>>` (2026-11-28), BLESS's
`<<SPO2_AVERAGE: returns quantity percent := ...>>` and `<<SPV: k~quantity whole returns quantity
percent := ...>>`, as PO-SA writes them (`@Assert{k=AssertKind::value}`):  `e` is elaborated at `T`,
a `dslType` as a parameter's (`Real` is `ℝ`), `(e : T)`.  `returns` is reserved by this file. -/
syntax (priority := high) "<<" ident ":" dslParam,* " returns " dslType ":=" dslTerm ">>" : dslAssert

/-- The anonymous form, `<<body>>` with no `Name :` header at all -- common in `inv{}`
attachments outside the SFS library folder proper (`Performances.kerml`,
`Objects.kerml`, `Occurrences.kerml`, `Links.kerml`), where the formula is just a bare
constraint on the surrounding element, not a reusable named definition, e.g.
`<< during(self, thisPerformance) >>`. Not covered by `\S`3.13.1's own EBNF (which only
describes the quantifier/timed/shifted forms, not the `<<...>>` wrapper itself) --
grounded directly in these real, unnamed `f="<<...>>"` strings. -/
syntax "<<" dslBody ">>" : dslAssert

/-! ## Elaboration

`<`/`<=` are overloaded across whatever the DSL's terms turn out to elaborate to
(`SFS.Time`, plain `ℝ`, ...) via this typeclass, resolved by Lean's *real* elaborator
once the surrounding term is fully built -- not guessed at macro-expansion time, when
the actual Lean type of an arbitrary sub-term isn't generally knowable. This is what
lets `tau1 < tau2` (both elaborating to `SFS.Time`) produce `SFS.tprec`-based
comparison while a real-valued `<` elsewhere in the same file produces plain `ℝ`
comparison, from the exact same generated `DSLLt.lt` call.

2026-08-27, at direct request ("Can the Kleene operators be removed?"): the whole
`Option Prop`-valued layer this section held (`DSLLt`/`DSLLe`/`DSLEq`/`DSLAnd`/
`DSLOr`'s `Option`-involving instances, `DSLNext` entirely) is retired.
`SFS.death`'s own partiality was the *only* thing ever routing a real formula
through them; now that `death(x)` calls in a formula are special-cased to
`SFS.effectiveEnd` instead (a total `Time`, see `elabDslTerm`'s matching case
below), nothing produces an `Option Prop`/`Option Time` operand here anymore. Two
type parameters would suffice now, but `α β : Type _`/`γ : outParam Type _` is kept
(mirroring Lean's own `HAdd`/`HMul` idiom) since it costs nothing and keeps the
door open if a genuinely partial value shows up here again. -/
class DSLLt (α β : Type _) (γ : outParam (Type _)) where lt : α → β → γ
class DSLLe (α β : Type _) (γ : outParam (Type _)) where le : α → β → γ

instance : DSLLt Time Time Prop := ⟨fun t1 t2 => t1.val ≺ t2.val⟩
instance : DSLLe Time Time Prop := ⟨fun t1 t2 => t1.val ≼ t2.val⟩
instance : DSLLt ℝ ℝ Prop := ⟨(· < ·)⟩
instance : DSLLe ℝ ℝ Prop := ⟨(· ≤ ·)⟩
-- a numeral compared with seconds (`0 <= s`, Domain.kerml's `SecondsInstant`, 2026-11-04):  the
-- numeral, not otherwise typed, is a natural number, cast.
instance : DSLLt ℕ ℝ Prop := ⟨fun n r => (n : ℝ) < r⟩
instance : DSLLe ℕ ℝ Prop := ⟨fun n r => (n : ℝ) ≤ r⟩
instance : DSLLt ℝ ℕ Prop := ⟨fun r n => r < (n : ℝ)⟩
instance : DSLLe ℝ ℕ Prop := ⟨fun r n => r ≤ (n : ℝ)⟩
-- loop bounds (`SFS.Measure`, natural-number valued) compare as `ℕ` (added 2026-10-18,
-- for `Hoare.kerml`'s `Variant`)
instance : DSLLt ℕ ℕ Prop := ⟨(· < ·)⟩
instance : DSLLe ℕ ℕ Prop := ⟨(· ≤ ·)⟩
-- values (`Set Item`, what `I[[d::f,t]]` denotes) compare as integers (`SFS.IntLt`/`IntLe`,
-- `IntegerFunctions.kerml`'s `<`/`<=`; added 2026-11-02).  The DEFAULT when one side is a numeral
-- not yet typed, `I[[d::n,now]] > 0`:  the numeral is then a value set too, `SFS.numItem 0`.
@[default_instance]
instance : DSLLt (Set Item) (Set Item) Prop := ⟨IntLt⟩
@[default_instance]
instance : DSLLe (Set Item) (Set Item) Prop := ⟨IntLe⟩

/-- `in`'s dslWff sense (`x in y`, e.g. `PointInRegion`'s own body `point in region`) is
overloaded the same way `<`/`<=` are: `SFS.lean` doesn't model spatial containment via
Mathlib's `Membership` (`Point`/`Region`/`Surface` are opaque axiom types with no such
instance), it uses separate primitive relations (`InRegion`, `OnSurface`) instead, so a
generic `∈`-based elaboration would fail outright rather than just mismatch. Only the
two pairs actually used this way in real formulas get instances -- no generic
`[Membership α β]`-derived fallback, matching `DSLLt`/`DSLLe`'s own precedent of not
over-generalizing beyond what's observed. -/
class DSLMem (α : Type _) (β : Type _) where mem : α → β → Prop

instance : DSLMem Point Region := ⟨InRegion⟩
instance : DSLMem Point Surface := ⟨OnSurface⟩
/-- Plain set membership, for a value in a set-valued term -- `v in matching(sample)@t1`
(`RunTimeServices.kerml`), where `matching sample t1 : Set Element`. -/
instance {α : Type _} : DSLMem α (Set α) := ⟨fun a s => a ∈ s⟩

/-- `=` is used generically across an open-ended set of types today (`Occurrence`,
`Bool`, `Set Item`, `Time`, ...) via bare Lean `Eq` -- a single generic fallback,
no fixed list of concrete instances needed (the `Option Time`-involving concrete
instances this used to need, to keep `none = none` from silently elaborating to
`True`, are gone along with `death`'s own partiality -- see this section's header
note). -/
class DSLEq (α β : Type _) (γ : outParam (Type _)) where eq : α → β → γ

/-- Homogeneous equality -- and the DEFAULT when the operand types are not yet
known.  `@[default_instance]` added 2026-09-23.

An `a = b` where one side is an auto-bound, not-yet-typed name (`<< Location(self)
= location >>`, `location` a scope-visible feature nobody declares) used to leave
Lean unable to choose between this instance and `DSLEq (Option α) α Prop` below; the
output parameter stayed a metavariable, and the formula was never a proposition at
all -- result type `?m.N …`, or `Sort (imax …)` under an `implies`.  Five library
formulas elaborated that way without a single error.  Defaulting here makes Lean
unify the unknown side with the known one instead, so the missing type is
INFERRED: `location : Region`, `innerSpaceDimension : ℕ` (from `= 3`), `v : Set
Item`.  That is what lets the scope-visible-names convention hold for equations:
the name stays undeclared and still gets its type.  The default only fires when
resolution is otherwise stuck, so a formula that already resolved is unaffected. -/
@[default_instance]
instance {α : Type _} : DSLEq α α Prop := ⟨Eq⟩

/-- `o = v` for `o : Option α`, `v : α` -- an *optional* feature's value equated
with a plain witness (`Tangibility.kerml`'s own real `allocatedTo=p`, `allocatedTo`
a `[0..1]`-typed feature, `p` an `exists`-bound plain occurrence). Not a
reintroduction of the retired Kleene/compare-only-when-defined machinery this
section's header note describes removing: this is ordinary, total equality
(`o = some v`), never partial/three-valued -- it only ever appears guarded by a
`notEmpty` check in practice, same as `death`'s own partiality no longer needs
guarding here now that it's gone. -/
-- `@[default_instance low]` (2026-09-24): in `o = v` with `o` a scope-visible `[0..1]`
-- feature, `notEmpty(o)`/`isEmpty(o)` type `o` as `Option ?α` but leave `?α` open, and
-- instance search will not fill it from `v`'s type -- `DSLEq (Option ?α) T ?γ` is
-- stuck, the default `DSLEq α α Prop` above cannot unify `Option ?α` with `T`, and the
-- formula stops being a proposition (`Tangibility.kerml`'s `Virtual location`).  As a
-- fallback default, tried after that one, this instance sets `?α := T`.
@[default_instance low]
instance {α : Type _} : DSLEq (Option α) α Prop := ⟨fun o v => o = some v⟩

/-- `and`/`or` are used generically on plain `Prop` (every `@Assert` formula, now
that nothing here is `Option`-valued). Field names are `conj`/`disj`, not `and`/
`or` -- the latter are this file's own `dslWff` syntax keywords (`syntax ... "
and " ...` above), so `where and : ...` would parse `and` as that keyword, not a
field name. -/
class DSLAnd (α β : Type _) (γ : outParam (Type _)) where conj : α → β → γ
class DSLOr (α β : Type _) (γ : outParam (Type _)) where disj : α → β → γ

instance : DSLAnd Prop Prop Prop := ⟨And⟩
instance : DSLOr Prop Prop Prop := ⟨Or⟩

/-- What may stand where a condition is expected (2026-11-03):  left of `@`, and as an operand
of `and`/`or`/`not` that are not on propositions.  A `Condition` (`TProp`) is itself; an
occurrence, a port, is the condition that an event is at it then (`SFS.PortEvent`:  a transfer
to it done or one from it starting), BLESS's `p@t`.  So `s@now`, `(n or p)@t`, and
`not (n or p)@u` read as BLESS reads them. -/
class DSLCond (α : Type _) where toCond : α → TProp

instance : DSLCond TProp := ⟨fun φ => φ⟩
instance [PortEventFn] : DSLCond Occurrence := ⟨fun s t => PortEvent s t⟩

/-- What may stand left of `^` (2026-11-28):  a proposition, which already reads `now` as the
shifted instant, or a condition or port, evaluated there as `@` evaluates it. -/
class DSLShift (α : Sort _) where holdsAt : α → Time → Prop

instance : DSLShift Prop := ⟨fun p _ => p⟩
instance {α : Type _} [DSLCond α] : DSLShift α := ⟨fun a t => DSLCond.toCond a t⟩

/-- The instant a formula reads as `now` where `sfsNow%` stands (2026-11-28):  `condNow`, when the
formula is read as a `Condition` (`cond%`, `elabDslCond`) or inside a `^` (which rebinds it to the
shifted instant), else `now` itself.  So `^` shifts from the `now` of its context. -/
elab "sfsNow%" : term => do
  match (← getLCtx).findFromUserName? `condNow with
  | some d => return d.toExpr
  | none => Elab.Term.elabTerm (← `((⟨SFS.nowI, SFS.dl_nowt⟩ : SFS.Time))) none

/-- `and`/`or` on conditions (2026-11-03), pointwise (`SFS.tand`/`tor`):  `(P or Q)@t` is
`P@t or Q@t`.  On propositions they stay `And`/`Or`, above. -/
instance {α β : Type _} [DSLCond α] [DSLCond β] : DSLAnd α β TProp :=
  ⟨fun a b => tand (DSLCond.toCond a) (DSLCond.toCond b)⟩
instance {α β : Type _} [DSLCond α] [DSLCond β] : DSLOr α β TProp :=
  ⟨fun a b => tor (DSLCond.toCond a) (DSLCond.toCond b)⟩

/-- `not`:  `Not` on a proposition, the DEFAULT; on a condition pointwise (`SFS.tnot`,
2026-11-03). -/
class DSLNot (α : Type _) (γ : outParam (Type _)) where neg : α → γ

@[default_instance]
instance : DSLNot Prop Prop := ⟨Not⟩
instance {α : Type _} [DSLCond α] : DSLNot α TProp := ⟨fun a => tnot (DSLCond.toCond a)⟩

/-- A value set where an instant is expected (2026-11-03), right of `@` or as the instant of
`I[[d::f,tau]]`, is the instant it holds (`SFS.instantOf`), so a feature's value selects the
instant of evaluation:  `(n or p)@I[[VVI::last_beat,now]]`.  A coercion, not a class with a
default instance, so an auto-bound name there is typed `Time` at once, as before. -/
noncomputable instance : Coe (Set Item) Time := ⟨instantOf⟩

/-- A value set equated with an instant (2026-11-03):  the feature holds that instant,
`I[[d::last_beat,now]] = now` (`SFS.ofTime`). -/
instance : DSLEq (Set Item) Time Prop := ⟨fun a t => a = ofTime t⟩
instance : DSLEq Time (Set Item) Prop := ⟨fun t a => ofTime t = a⟩

/-- `dslType` → the `SFS.lean` type it names. Recognized DSL type names are mapped to
their `SFS.lean` counterpart; anything else is passed through as a bare identifier
(so it resolves if some matching Lean declaration happens to exist, and fails with an
honest "unknown identifier" otherwise, rather than being silently mismapped).
`"Class"` was removed 2026-08-21 -- `Mereology.kerml`'s own `x~Class` params (the
only real use of that name anywhere in the repo) were changed to `x~Occurrence` in
the KerML source itself, and `SFS.lean`'s own `Part` type they used to map to was
retired the same day (`PartOf` etc. are `Occurrence`-typed now); leaving `"Class"`
mapped to a nonexistent (or, worse, Mathlib's *own* unrelated `Part`) target would be
a live footgun, not dead code worth keeping around. `"Performance"`/`"Object"` added
2026-08-27 (`Objects.kerml`'s own real `op~Performance in ownedPerformances`) --
neither has its own `SFS.lean` type (real KerML has `Performance specializes
Occurrence`/`Object specializes Occurrence`, both structural-only, no independent
Domain-logic content), so both map to `Occurrence` directly, same reasoning as
`"Anything"`/`"BooleanEvaluation"` collapsing to the one representation that exists. -/
def elabDslType : TSyntax `dslType → MacroM (TSyntax `term)
  | `(dslType| $t:ident) => do
    match t.getId.toString with
    | "Instant" => `(Time)
    -- A number of seconds, Domain.kerml's `seconds(t)` (2026-11-04).
    | "Real" => `(ℝ)
    | "Occurrence" => `(Occurrence)
    | "Region" => `(Region)
    | "Point" => `(Point)
    | "Surface" => `(Surface)
    | "Anything" => `(KerML.Root.Element)
    | "BooleanEvaluation" => `(KerML.Root.Element)
    -- `Set Item`, matching `dslTerm`'s own `true`/`false` (`SFS.trueItem`/
    -- `SFS.falseItem`): a `Boolean` feature's value is a value set like any other.
    -- (Added 2026-09-23 as `Bool`, when the literals were `Bool.true`/`Bool.false`;
    -- changed with them 2026-09-24.  No library formula declares `~Boolean`; this
    -- keeps a declared one comparable with the literals.)
    | "Boolean" => `(Set Item)
    -- `Occurrences.kerml`'s `class Life specializes Occurrence`; see `SFS.Lives`.
    | "Life" => `(Occurrence)
    | "Performance" => `(Occurrence)
    | "Object" => `(Occurrence)
    | _ => `($t)
  | _ => Macro.throwUnsupported

/-- Programmatically-built identifier for KerML's automatically-bound `result`
variable, the binder of a `result~T | ...` body.  (Written this way while `result` was a
reserved word, which it has not been since 2026-09-24 -- see `dslBody`; a plain `result`
identifier would now do as well.) -/
def resultIdent : Ident := mkIdent `result

/-- `dslParam` (`x,y,z~Class`) → one `(name, elaborated-type)` pair per identifier in
the group, sharing the group's single type. Defined ahead of the `mutual` block below
(rather than alongside `elabDslAssert`, its main other caller) because the generalized
`forall`/`exists` elaboration inside that block now calls it too. -/
def elabDslParam : TSyntax `dslParam → MacroM (Array (TSyntax `ident × TSyntax `term))
  | `(dslParam| $xs:ident,* ~ $ty:dslType) => do
    let ty' ← elabDslType ty
    pure (xs.getElems.map (·, ty'))
  | _ => Macro.throwUnsupported

/-- Whether a dotted chain's segment `s` names a declaration, so that `x.s` is the call
`s x` (`o.Location` → `Location o`). -/
def dotSegmentResolves (s : String) : MacroM Bool :=
  return !(← Macro.resolveGlobalName (Name.mkSimple s)).isEmpty

/-- `x.f` whose `f` names no declaration is one scope-supplied constant, like a bare
scope-visible name (`innerSpaceDimension = 3`): its value comes from KerML scope, and
Lean infers its type from use (added 2026-09-24).  `Occurrences.kerml`'s
`o.innerSpaceDimension = 0` is the case in point -- `innerSpaceDimension` is a `const`
feature, not a function, so there is nothing to apply to `o`.  The constant is named by
the whole chain as one atomic name, `«o.innerSpaceDimension»`, so it cannot collide
with `o` itself or with another receiver's `innerSpaceDimension`.  Nothing inside Lean
ties it to `o`; KerML scope supplies it. -/
def dotChainConst (n : Name) : Name := Name.mkSimple n.toString

/-- Recursively splits a compound dotted identifier `a.b.c...` into nested function
application `c (b a)`, reusing whatever real Lean identifiers already exist for each
segment -- no new `SFS.lean` objects needed for an arbitrary-length chain, just
repeated application of the single-level trick already established for `x.openLeft`
(2026-08-27, at direct request: "there will be many references... sometimes names
which will be a sequence of identifiers separated by periods. Can you interpret such
references without adding new objects?"). Lean's *lexer* fuses an unspaced `a.b.c`
into one compound `ident` token before any grammar-level choice runs (same reasoning
as the original single-level fix's own doc note), so this is still the only way to
reach it -- a `dslTerm "." ident` grammar production could never fire for real,
unspaced formula text. `now` is special-cased at the base case exactly as before,
only reachable when the *whole* chain is just `now` (a dotted `now.x` would be
strange and isn't attempted). A chain segment that isn't a real Lean identifier still
fails honestly (unresolved identifier), not guessed at. -/
partial def elabDotChain (x : Ident) : MacroM (TSyntax `term) := do
  match x.getId with
  | .str pre s =>
    if pre == .anonymous then
      if x.getId == `now then `((⟨nowI, dl_nowt⟩ : Time)) else pure x
    else if ← dotSegmentResolves s then
      let f := mkIdentFrom x (Name.mkSimple s)
      let recv ← elabDotChain (mkIdentFrom x pre)
      `($f $recv)
    else
      -- `x.f` with `f` no declaration: a scope-supplied constant (see `dotChainConst`).
      pure (mkIdentFrom x (dotChainConst x.getId))
  | _ => pure x

/-- The root/base identifier of a dotted chain `a.b.c...` -- `a` itself, recursed
all the way down rather than peeling one level (`freeIdentsInTerm`'s counterpart to
`elabDotChain` above: only the base is a genuine free identifier needing binding,
every other segment is a call head). -/
partial def dotChainBase (n : Name) : Name :=
  match n with
  | .str pre _ => if pre == .anonymous then n else dotChainBase pre
  | _ => n

/-- `numberof`/`sumof`/`productof`'s multi-bound-identifier form (`x1,...,xn~T`),
added 2026-09-13 at direct request. Builds the `n`-ary right-associated product type
`T × T × ... × T` (`n ≥ 2`) representing one tuple of all `n` bound values together,
plus the `n` projection expressions extracting each `x_i` back out of a single bound
variable `p : ProdTy` -- `.1` for each of the first `n-1` components (chased through
`.2` to reach the right depth), and the final component reached by `.2` alone (it's
already `T` itself there, the last non-product factor, so no trailing `.1` is taken).
`Nat.card`/`tsum`/`tprod` then range over this ONE product type instead of `T`
directly -- "count/sum/multiply over all valid tuples `(x1,...,xn)`" is exactly
"range over `ProdTy`'s own subtype/indicator", the same construction the existing
`n = 1` case already uses with `T` in place of `ProdTy`. `n = 1` keeps its own
original, simpler code path entirely (no product, no projections) rather than
routing through this general machinery merely relabeled -- both produce
propositionally-identical results, but the direct substitution stays exactly as
clean as it already was, with no risk to the previously-verified single-identifier
`#check`s below. -/
partial def mkProdTypeAndProjs (ty : TSyntax `term) (p : TSyntax `ident) (n : Nat) :
    MacroM (TSyntax `term × Array (TSyntax `term)) := do
  let prodTy ← (List.range (n - 1)).foldrM (fun _ acc => `($ty × $acc)) ty
  let projs ← (List.range n).toArray.mapM (fun i => do
    let mut e : TSyntax `term ← `($p)
    for _ in List.range i do
      e ← `($e.2)
    if i < n - 1 then `($e.1) else pure e)
  return (prodTy, projs)

/-- Applies the curried function `fun x1 => fun x2 => ... => fun xn => inner` (built
from `xs`/`inner`, both already in scope by the time this is called) to the `n`
projection terms `mkProdTypeAndProjs` produced, substituting each `x_i` by its real
projection out of the single product-typed bound variable -- the multi-identifier
counterpart of how the outer `<<Name : params : body>>` header itself already turns
`params` into real bindings (`elabDslAssert`'s own `binders.foldrM mkFun`), reused
here at the `numberof`/`sumof`/`productof` level instead of the whole formula's. -/
partial def applyMultiBinderFun (xs : Array (TSyntax `ident)) (inner : TSyntax `term)
    (projs : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  let funTerm ← xs.foldrM (fun x acc => `(fun ($x : _) => $acc)) inner
  projs.foldlM (fun acc proj => `($acc $proj)) funTerm

/-- The number of periods back of a shift `φ ^ n` (2026-11-29):  `n` is `0` or `-k`, `k` a natural
number, possibly parenthesized (`^(-k)`, `^(-(a + d))`, `^ (-1)`);  `none` for `0`.  A shift is
backward only:  BLESS's `φ^1`, read in the next period, reads the future, outside the worlds
`[start, now]` of the modal logic;  in SFS a transition's new values are its values at the
microstep it is done, `x`, and its old ones `x^0`, at the dispatch. -/
partial def shiftPeriods (n : TSyntax `dslTerm) : MacroM (Option (TSyntax `dslTerm)) :=
  match n with
  | `(dslTerm| ($a:dslTerm)) => shiftPeriods a
  | `(dslTerm| -$a:dslTerm) => pure (some a)
  | `(dslTerm| $x:num) =>
    if x.getNat == 0 then pure none
    else Macro.throwErrorAt n "a shift is backward only:  φ^(-k) is φ k periods ago, φ^0 at this period's dispatch;  BLESS's φ^1 reads the future (state it a period later, or as the value when the transition is done)"
  | _ => Macro.throwErrorAt n "a shift is backward only:  write φ^(-k), k a natural number, or φ^0"

/-- Whether a term is made of numerals alone, `1`, `(1 / 3)`, `2 * (1 / 3)`, so that nothing in it
says what kind of number it is. -/
partial def isNumeric : TSyntax `dslTerm → Bool
  | `(dslTerm| $_:num) => .true
  | `(dslTerm| ($a:dslTerm)) => isNumeric a
  | `(dslTerm| -$a:dslTerm) => isNumeric a
  | `(dslTerm| $a:dslTerm + $b:dslTerm) => isNumeric a && isNumeric b
  | `(dslTerm| $a:dslTerm - $b:dslTerm) => isNumeric a && isNumeric b
  | `(dslTerm| $a:dslTerm * $b:dslTerm) => isNumeric a && isNumeric b
  | `(dslTerm| $a:dslTerm / $b:dslTerm) => isNumeric a && isNumeric b
  | _ => .false

mutual

/-- `dslTerm` → the `SFS.lean`/Lean term it denotes. -/
partial def elabDslTerm : TSyntax `dslTerm → MacroM (TSyntax `term)
  -- A Boolean literal denotes its value set, as `I[[...]]` does -- `SFS.trueItem`/
  -- `SFS.falseItem : Set Item`, not Lean's `Bool` (changed 2026-09-24).  With
  -- `Bool.true`, `Domain.kerml`'s `b = true` typed `b` as `Bool`, while `b`
  -- redefines `GetChange`'s `v`, a `Set Item`; `SFS.lean`'s `GetChangeToTrue` and
  -- SFS.mm's `df-GetChangeToTrue` (`flag = TrueItem`) both compare a value set.
  | `(dslTerm| true) => `(SFS.trueItem)
  | `(dslTerm| null) => `(SFS.nullElement)
  | `(dslTerm| false) => `(SFS.falseItem)
  | `(dslTerm| $x:ident) => elabDotChain x
  -- an enumeration literal (2026-12-01), the package of a qualified one left out
  | `(dslTerm| $a:ident :: $b:ident $[:: $c:ident]?) =>
    let (e, l) := match c with
      | some c => (b, c)
      | none => (a, b)
    `(SFS.enumItem $(Lean.quote e.getId.toString) $(Lean.quote l.getId.toString))
  | `(dslTerm| $n:num) => `($n)
  | `(dslTerm| $x:scientific) => `(($x : ℝ))
  | `(dslTerm| $f:ident($args,*)) => do
    -- `size(I[[d::f,t]])`, SequenceFunctions' `size` (`List.length`) of an ordered feature's
    -- values, in order (`SFS.GetSeq`, 2026-11-29):  how many, duplicates counted.
    if f.getId == `size && args.getElems.size == 1 then
      match args.getElems[0]! with
      | `(dslTerm| I[[ $d:dslTerm :: $g:ident :: $h:ident , $tau:dslTerm ]]) =>
        return ← `(List.length (GetSeqIn $(← elabDslTerm d) $g $h $(← elabDslTerm tau)))
      | `(dslTerm| I[[ $d:dslTerm :: $g:ident , $tau:dslTerm ]]) =>
        return ← `(List.length (GetSeq $(← elabDslTerm d) $g $(← elabDslTerm tau)))
      | _ => pure ()
    let args ← args.getElems.mapM elabDslTerm
    -- `death(...)` is special-cased to `SFS.effectiveEnd` (2026-08-27, "Can the
    -- Kleene operators be removed?"): every real `@Assert` formula's `death(x)`
    -- now means "A's real end if known, else now" -- `SFS.death` itself (still
    -- Option-valued, the faithful structural fact) is untouched, only what a
    -- *formula* means by "death" changes. Every other `ident(args)` term keeps
    -- plain application.
    if f.getId == `death then
      match args with
      | #[a] => `(SFS.effectiveEnd $a)
      | _ => `($f $args*)
    else
      `($f $args*)
  | `(dslTerm| I[[ $d:dslTerm :: $f:ident :: $g:ident , $tau:dslTerm ]]) => do
    let d' ← elabDslTerm d; let tau' ← elabDslTerm tau
    `(GetIn $d' $f $g $tau')
  | `(dslTerm| I[[ $d:dslTerm :: $f:ident :: $g:ident $[:: $hs:ident]* , $tau:dslTerm ]]) => do
    let d' ← elabDslTerm d; let tau' ← elabDslTerm tau
    let mut o ← `(featureAccess (featureAccess $d' $f) $g)
    for h in hs do o ← `(featureAccess $o $h)
    `(interpValAt $o $tau')
  | `(dslTerm| I[[ $d:dslTerm :: $f:ident $[, $tau:dslTerm]? ]]) => do
    let d' ← elabDslTerm d
    match tau with
    | some tau => do let tau' ← elabDslTerm tau; `(Get $d' $f $tau')
    | none => `(GetC $d' $f)
  | `(dslTerm| timed $e:dslTerm at $tau:dslTerm) => do
    let e' ← elabDslTerm e; let tau' ← elabDslTerm tau
    `(interpValAt $e' $tau')
  | `(dslTerm| if $c:dslWff then $a:dslTerm else $b:dslTerm) => do
    `(@ite _ $(← elabDslWff c) (Classical.propDecidable _) $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslTerm| shifted $e:dslTerm by $n:dslTerm) => do
    let e' ← elabDslTerm e
    let n' ← elabDslTerm n
    `(shiftEvalC $e' (⟨nowI, dl_nowt⟩ : Time) $(mkIdent `Period) $n' $(mkIdent `hPeriodInTIME))
  | `(dslTerm| $s:dslTerm#($i:dslTerm)) => do
    let i' ← elabDslTerm i
    match s with
    | `(dslTerm| I[[ $d:dslTerm :: $f:ident :: $g:ident , $tau:dslTerm ]]) =>
      `(seqIndex (GetSeqIn $(← elabDslTerm d) $f $g $(← elabDslTerm tau)) ($i' : ℕ))
    | `(dslTerm| I[[ $d:dslTerm :: $f:ident , $tau:dslTerm ]]) =>
      `(seqIndex (GetSeq $(← elabDslTerm d) $f $(← elabDslTerm tau)) ($i' : ℕ))
    | `(dslTerm| I[[ $d:dslTerm :: $f:ident :: $g:ident $[:: $hs:ident]* , $tau:dslTerm ]]) => do
      -- a longer path's values in order (2026-12-07), as GetSeqIn's:  the Open PCA Pump's NDF,
      -- I[[iPCA_Assertions::DRUG_LIBRARY::records::code,now]]#(j + 1), the (j+1)th record's code
      let mut o ← `(featureAccess (featureAccess $(← elabDslTerm d) $f) $g)
      for h in hs do o ← `(featureAccess $o $h)
      `(seqIndex (seqAt $o $(← elabDslTerm tau)) ($i' : ℕ))
    | _ => Macro.throwErrorAt s "only an ordered feature's values, I[[d::f,t]], I[[d::f::g,t]] or a longer path, can be indexed"
  | `(dslTerm| $e:dslTerm ^ $n:dslTerm) => do
    let nowId := mkIdent `condNow
    let e' : TSyntax `dslTerm := ⟨e.raw.rewriteBottomUp fun s =>
      if s.isIdent && s.getId == `now then nowId else s⟩
    let k ← match ← shiftPeriods n with
      | none => `((0 : ℕ))
      | some a => do `(($(← elabDslTerm a) : ℕ))
    `((fun ($nowId : SFS.Time) => $(← elabDslTerm e'))
        (SFS.ago $(mkIdent `Period) sfsNow% $k))
  | `(dslTerm| $a:dslTerm + $b:dslTerm) => do `($(← elabDslTerm a) + $(← elabDslTerm b))
  | `(dslTerm| $a:dslTerm - $b:dslTerm) => do `($(← elabDslTerm a) - $(← elabDslTerm b))
  | `(dslTerm| $a:dslTerm * $b:dslTerm) => do `($(← elabDslTerm a) * $(← elabDslTerm b))
  -- A division of numerals is of reals (2026-12-29).  Beside a real in `<`, `<=`, `>` or `>=`, which
  -- also compare a real with a natural number, `(1 / 6000000)` was otherwise a natural number, the
  -- quotient 0:  `x <= (1 / 6000000)` said, silently, `x <= 0`.  Beside a real in `=`, `+` or
  -- `*` it was real already, and is the same term as before.
  | `(dslTerm| $a:dslTerm / $b:dslTerm) => do
    let q ← `($(← elabDslTerm a) / $(← elabDslTerm b))
    if isNumeric a && isNumeric b then `(($q : ℝ)) else pure q
  | `(dslTerm| -$a:dslTerm) => do `(-$(← elabDslTerm a))
  | `(dslTerm| ($a:dslTerm)) => elabDslTerm a
  | `(dslTerm| { $xs,* }) => do
    let xs ← xs.getElems.mapM elabDslTerm
    let last := xs[xs.size - 1]!
    xs.pop.foldrM (fun x acc => `(Insert.insert $x $acc)) (← `((Singleton.singleton $last : Set _)))
  | `(dslTerm| numberof $xs,* ~ $ty:dslType $[in $r:dslRange]? that $body:dslWff) => do
    let ty' ← elabDslType ty
    let φ ← elabDslWff body
    if xs.getElems.size == 1 then
      let x := xs.getElems[0]!
      match ← singleRangeGuard x r with
      | some g => `(Nat.card {$x : $ty' // $g ∧ $φ})
      | none => `(Nat.card {$x : $ty' // $φ})
    else do
      let n := xs.getElems.size
      let guards ← xs.getElems.toList.mapM (fun x => singleRangeGuard x r)
      let inner ← match guards.filterMap id with
        | [] => pure φ
        | g0 :: gs => do `($(← gs.foldlM (fun acc g => `($acc ∧ $g)) g0) ∧ $φ)
      let p := mkIdent `p
      let (prodTy, projs) ← mkProdTypeAndProjs ty' p n
      let applied ← applyMultiBinderFun xs.getElems inner projs
      `(Nat.card {$p : $prodTy // $applied})
  | `(dslTerm| productof $xs,* ~ $ty:dslType $[in $r:dslRange]? that $body:dslTerm) => do
    let ty' ← elabDslType ty
    let e ← elabDslTerm body
    if xs.getElems.size == 1 then
      let x := xs.getElems[0]!
      match ← singleRangeGuard x r with
      | some g => `(tprod (fun ($x : $ty') => Set.mulIndicator (Set.ofPred (fun $x => $g)) (fun $x => $e) $x))
      | none => `(tprod (fun ($x : $ty') => $e))
    else do
      let n := xs.getElems.size
      let guards ← xs.getElems.toList.mapM (fun x => singleRangeGuard x r)
      let p := mkIdent `p
      let (prodTy, projs) ← mkProdTypeAndProjs ty' p n
      let eApplied ← applyMultiBinderFun xs.getElems e projs
      match guards.filterMap id with
      | [] => `(tprod (fun ($p : $prodTy) => $eApplied))
      | g0 :: gs => do
        let combined ← gs.foldlM (fun acc g => `($acc ∧ $g)) g0
        let guardApplied ← applyMultiBinderFun xs.getElems combined projs
        `(tprod (fun ($p : $prodTy) => Set.mulIndicator (Set.ofPred (fun ($p : $prodTy) => $guardApplied)) (fun ($p : $prodTy) => $eApplied) $p))
  | `(dslTerm| sumof $xs,* ~ $ty:dslType $[in $r:dslRange]? that $body:dslTerm) => do
    let ty' ← elabDslType ty
    let e ← elabDslTerm body
    if xs.getElems.size == 1 then
      let x := xs.getElems[0]!
      match ← singleRangeGuard x r with
      | some g => `(tsum (fun ($x : $ty') => Set.indicator (Set.ofPred (fun $x => $g)) (fun $x => $e) $x))
      | none => `(tsum (fun ($x : $ty') => $e))
    else do
      let n := xs.getElems.size
      let guards ← xs.getElems.toList.mapM (fun x => singleRangeGuard x r)
      let p := mkIdent `p
      let (prodTy, projs) ← mkProdTypeAndProjs ty' p n
      let eApplied ← applyMultiBinderFun xs.getElems e projs
      match guards.filterMap id with
      | [] => `(tsum (fun ($p : $prodTy) => $eApplied))
      | g0 :: gs => do
        let combined ← gs.foldlM (fun acc g => `($acc ∧ $g)) g0
        let guardApplied ← applyMultiBinderFun xs.getElems combined projs
        `(tsum (fun ($p : $prodTy) => Set.indicator (Set.ofPred (fun ($p : $prodTy) => $guardApplied)) (fun ($p : $prodTy) => $eApplied) $p))
  | _ => Macro.throwUnsupported

/-- `dslRange` → a `Prop`-valued membership guard for a given (already-elaborated)
bound-variable term, matching `SFS.lean`'s own `Set.Icc`/`Set.Ioo`/`Set.Ioc`/`Set.Ico`
convention for the four interval shapes (`dl_alldd`/`dl_allcc`/`dl_allcd`/`dl_alldc`). -/
partial def elabDslRangeGuard (x : TSyntax `term) : TSyntax `dslRange → MacroM (TSyntax `term)
  | `(dslRange| $a:dslTerm .. $b:dslTerm) => do
    `($x ∈ Set.Icc $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslRange| $a:dslTerm ,, $b:dslTerm) => do
    `($x ∈ Set.Ioo $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslRange| $a:dslTerm ,. $b:dslTerm) => do
    `($x ∈ Set.Ioc $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslRange| $a:dslTerm ., $b:dslTerm) => do
    `($x ∈ Set.Ico $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslRange| $φ:dslWff) => do
    match collectionRangeName φ with
    | some name => mkCollectionGuard name x
    | none => elabDslWff φ
  | _ => Macro.throwUnsupported

/-- Recognizes a bare-`ident` `dslWff` naming one of the association-derived
collections found so far across the Kernel Semantic Library (`Occurrences.kerml`'s
`suboccurrences`/`immediatePredecessors`/`immediateSuccessors`; `Performances.
kerml`'s `subperformances`; `Objects.kerml`'s `subobjects`/`ownedPerformances`/
`enactedPerformances`) by checking its *name*, rather than adding new
dedicated `dslRange` grammar for them: a dedicated
`syntax "suboccurrences" : dslRange` was tried first and rejected -- it reserves
the word as a literal token file-wide, which collides with `kermlFeature`'s own
declared-name position (`feature suboccurrences: ...`, needed as a plain
identifier there), confirmed via a real build error. Same "check the name, don't
reserve the token" fix `elabDslWff`'s own `next` special-case already uses. Used
by both `elabDslRangeGuard`'s own bare-guard case above and `wrapForall`/
`wrapExists`'s own dedicated bare-`dslWff`-range short-circuit below -- the latter
is the *actually*-exercised path for `forall x~T in RANGE are ...` (confirmed the
hard way: an earlier version of this fix lived only in `elabDslRangeGuard`, which
`wrapForall`/`wrapExists` never call for this shape at all, and it silently never
fired). Not a general "range over any named collection" mechanism -- only these
specific, observed names get a production, same "no over-generalization"
discipline as `DSLMem`'s own hard-coded pairs; grows one name at a time as
`composite` features get their own `@Assert` added across the library. -/
partial def collectionRangeName (φ : TSyntax `dslWff) : Option Name :=
  match φ with
  | `(dslWff| $rangeName:ident) =>
    if rangeName.getId == `suboccurrences ∨ rangeName.getId == `immediatePredecessors ∨
        rangeName.getId == `immediateSuccessors ∨ rangeName.getId == `subperformances ∨
        rangeName.getId == `subobjects ∨ rangeName.getId == `ownedPerformances ∨
        rangeName.getId == `enactedPerformances ∨
        rangeName.getId == `enclosedPerformances ∨ rangeName.getId == `changes then
      some rangeName.getId
    else none
  | _ => none

/-- The guard itself for one of `collectionRangeName`'s recognized names,
given the bound-variable term `x`. Unlike a genuine guard (which ignores the bound
variable entirely, see `wrapForall`/`wrapExists`'s other branch), these genuinely
depend on it: `IsSuboccurrenceOf $x self`, not a free-standing condition. Every
recognized name routes to this one relation -- not because each literally `subsets
suboccurrences` in the real KerML (`ownedPerformances`'s own such clause is
commented out there), but because `composite` itself means the same containment
concept regardless (per the request that started this whole thread: "composite
means temporal and mereological containment"), and the relation is opaque anyway
(no characterizing law to violate by sharing it). `enactedPerformances` isn't
`composite` at all, and its own real formula only asserts `during`, never
`PartOf` -- reused here purely as a convenient opaque "some KerML-derived
Performance collection" placeholder, not a containment claim; nothing about
this relation's own (nonexistent) characterizing law distinguishes the two uses.
`self`/`this` aren't declared here -- they're spliced directly into the elaborated
term, relying on every real formula using one of these ranges to *also*
mention `self`/`this` elsewhere in the same body (true of every real case so
far), so the ordinary free-identifier auto-binder discovers and types them from
that other occurrence. -/
partial def mkCollectionGuard (name : Name) (x : TSyntax `term) : MacroM (TSyntax `term) := do
  -- `mkIdent`, not a bare literal `self`/`this` in the quotation -- a plain
  -- unquoted identifier here gets hygienically renamed (confirmed via a real
  -- build error, "Unknown identifier self✝") since it looks like a fresh local
  -- reference to Lean's macro hygiene, not the free outer-scope name that needs
  -- to line up with `self`/`this`'s *other* occurrence elsewhere in the same
  -- formula (see this function's own doc comment above). Same fix `resultIdent`
  -- already established for exactly this shape of problem.
  let selfIdent := mkIdent `self
  let thisIdent := mkIdent `this
  let thisPerfIdent := mkIdent `thisPerformance
  if name == `suboccurrences ∨ name == `subperformances ∨ name == `subobjects ∨
      name == `ownedPerformances ∨ name == `enactedPerformances then
    `(SFS.IsSuboccurrenceOf $x $selfIdent)
  else if name == `enclosedPerformances then
    -- `Performances.kerml`'s own `enclosedPerformances` formula names
    -- `thisPerformance`, not `self` (`<< forall ep~Performance in
    -- enclosedPerformances are during(ep,thisPerformance) >>`), so the guard has to
    -- anchor there -- splicing `self` would auto-bind a second, unrelated parameter.
    -- Added 2026-09-23: without any entry here the range name fell through to the
    -- ordinary free-identifier auto-binder and became a *Sort*, making the formula
    -- `∀ (ep : Occurrence) (a : enclosedPerformances), during ep thisPerformance` --
    -- vacuous, since nothing says `a` is inhabited or that `ep` is in the collection.
    `(SFS.IsSuboccurrenceOf $x $thisPerfIdent)
  else if name == `changes then `(SFS.IsChangeOf $x $selfIdent)
  else if name == `immediatePredecessors then `(SFS.IsImmediatePredecessorOf $x $thisIdent)
  else `(SFS.IsImmediateSuccessorOf $x $thisIdent)

/-- `numberof`/`sumof`/`productof`'s own single-bound-variable range guard, factored
out of `wrapForall`/`wrapExists` (whose own per-binder guard logic is identical) since
none of the three fold over `Prop`-level `∀`/`Exists` the way those two do -- each
needs the bare guard `Prop` itself (to conjoin into a subtype predicate, or hand to
`Set.indicator`), not a binder already wrapped around a base term. `none` when there's
no range at all. -/
partial def singleRangeGuard (x : TSyntax `ident) (r : Option (TSyntax `dslRange)) :
    MacroM (Option (TSyntax `term)) := do
  match r with
  | none => pure none
  | some rr => do
    let xt ← `($x)
    match rr with
    | `(dslRange| $φ:dslWff) =>
      match collectionRangeName φ with
      | some name => return some (← mkCollectionGuard name xt)
      | none => return some (← elabDslWff φ)
    | _ => return some (← elabDslRangeGuard xt rr)

/-- Shared by the plain and chained `forall` productions: nests `∀` over every
`(name, type)` binder, with an optional trailing range/guard. An *interval*-shaped
range (`..`/`,,`/`,.`/`.,`) is checked per-variable, exactly as before generalizing to
multi-group binders (each bound name gets its own `x ∈ range` conjunct/hypothesis) --
the only real formula using this shape (`Domain.kerml`'s `in tau ., now`) has a single
binder anyway, so this never had to handle the multi-binder case. A *boolean*-shaped
range (the new `dslWff`-as-`dslRange` alternative, e.g. `in t1<t2`) is a single
self-contained proposition over the already-bound names, so it's applied exactly once,
at the innermost position, not duplicated per binder. -/
partial def wrapForall (binders : Array (TSyntax `ident × TSyntax `term))
    (r : Option (TSyntax `dslRange)) (base : TSyntax `term) : MacroM (TSyntax `term) := do
  match r with
  | some rr =>
    match rr with
    | `(dslRange| $φ:dslWff) =>
      match collectionRangeName φ with
      | some name => binders.foldrM (fun b acc => do
          let g ← mkCollectionGuard name (← `($(b.1)))
          `(∀ ($(b.1) : $(b.2)), $g → $acc)) base
      | none => do
        let inner ← `($(← elabDslWff φ) → $base)
        binders.foldrM (fun b acc => `(∀ ($(b.1) : $(b.2)), $acc)) inner
    | _ => binders.foldrM (fun b acc => do
        let g ← elabDslRangeGuard (← `($(b.1))) rr
        `(∀ ($(b.1) : $(b.2)), $g → $acc)) base
  | none => binders.foldrM (fun b acc => `(∀ ($(b.1) : $(b.2)), $acc)) base

/-- `exists` counterpart of `wrapForall`, same interval-vs-boolean range handling. Built
via plain `fun`/`Exists`, not `∃`-notation, for the same hygiene reason documented at
the original single-group `exists` case this replaced. -/
partial def wrapExists (binders : Array (TSyntax `ident × TSyntax `term))
    (r : Option (TSyntax `dslRange)) (base : TSyntax `term) : MacroM (TSyntax `term) := do
  match r with
  | some rr =>
    match rr with
    | `(dslRange| $φ:dslWff) =>
      match collectionRangeName φ with
      | some name => binders.foldrM (fun b acc => do
          let g ← mkCollectionGuard name (← `($(b.1)))
          `(Exists (fun ($(b.1) : $(b.2)) => $g ∧ $acc))) base
      | none => do
        let inner ← `($(← elabDslWff φ) ∧ $base)
        binders.foldrM (fun b acc => `(Exists (fun ($(b.1) : $(b.2)) => $acc))) inner
    | _ => binders.foldrM (fun b acc => do
        let g ← elabDslRangeGuard (← `($(b.1))) rr
        `(Exists (fun ($(b.1) : $(b.2)) => $g ∧ $acc))) base
  | none => binders.foldrM (fun b acc => `(Exists (fun ($(b.1) : $(b.2)) => $acc))) base

/-- `dslWff` → the `Prop` it denotes. -/
partial def elabDslWff : TSyntax `dslWff → MacroM (TSyntax `term)
  | `(dslWff| $x:ident) => elabDotChain x
  | `(dslWff| $f:ident($args,*)) => do
    let args ← args.getElems.mapM elabDslTerm
    `($f $args*)
  | `(dslWff| $a:dslTerm $r:ident $b:dslTerm) => do
    `($r $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslWff| $a:dslTerm < $b:dslTerm) => do `(DSLLt.lt $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslWff| $a:dslTerm <= $b:dslTerm) => do `(DSLLe.le $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslWff| $a:dslTerm > $b:dslTerm) => do `(DSLLt.lt $(← elabDslTerm b) $(← elabDslTerm a))
  | `(dslWff| $a:dslTerm >= $b:dslTerm) => do `(DSLLe.le $(← elabDslTerm b) $(← elabDslTerm a))
  | `(dslWff| $a:dslTerm = $b:dslTerm ,, $c:dslTerm) => do
    `(DSLEq.eq $(← elabDslTerm a) (SFS.mkOpenInterval $(← elabDslTerm b) $(← elabDslTerm c)))
  | `(dslWff| $a:dslTerm = $b:dslTerm) => do `(DSLEq.eq $(← elabDslTerm a) $(← elabDslTerm b))
  | `(dslWff| $a:dslTerm <> $b:dslTerm) => do `($(← elabDslTerm a) ≠ $(← elabDslTerm b))
  | `(dslWff| $a:dslTerm in $b:dslTerm) => do
    `(DSLMem.mem $(← elabDslTerm a) $(← elabDslTerm b))
  -- `a in b @ τ` parses as `(a in b) @ τ`, but `in` yields a `Prop`, not the `TProp`
  -- that `interpAt` wants.  Read it as membership in `b` *evaluated at* `τ`: `a ∈ b τ`.
  -- `v in matching(sample)@t1` (`RunTimeServices.kerml`'s `MatchingWhatsPut`), 2026-09-23.
  | `(dslWff| $a:dslTerm in $b:dslTerm @ $tau:dslTerm) => do
    `(DSLMem.mem $(← elabDslTerm a) ($(← elabDslTerm b) $(← elabDslTerm tau)))
  | `(dslWff| $φ:dslWff @ $tau:dslTerm) => do
    `(interpAt (DSLCond.toCond $(← elabDslWff φ)) $(← elabDslTerm tau))
  | `(dslWff| $φ:dslWff ^ $n:dslTerm) => do
    -- `now` in `φ` is the shifted instant, bound as `condNow`; `sfsNow%`, outside the binder,
    -- is the `now` of the context (`condNow` when there is one).
    let nowId := mkIdent `condNow
    let φ' : TSyntax `dslWff := ⟨φ.raw.rewriteBottomUp fun s =>
      if s.isIdent && s.getId == `now then nowId else s⟩
    let k ← match ← shiftPeriods n with
      | none => `((0 : ℕ))
      | some a => do `(($(← elabDslTerm a) : ℕ))
    `((fun ($nowId : SFS.Time) => DSLShift.holdsAt $(← elabDslWff φ') $nowId)
        (SFS.ago $(mkIdent `Period) sfsNow% $k))
  | `(dslWff| I[[ $d:dslTerm :: $f:ident $[, $tau:dslTerm]? ]]) => do
    let d' ← elabDslTerm d
    match tau with
    | some tau => do let tau' ← elabDslTerm tau; `(GetP $d' $f $tau')
    | none => `(GetPC $d' $f)
  | `(dslWff| not $φ:dslWff) => do `(DSLNot.neg $(← elabDslWff φ))
  | `(dslWff| $φ:dslWff and $ψ:dslWff) => do `(DSLAnd.conj $(← elabDslWff φ) $(← elabDslWff ψ))
  | `(dslWff| $φ:dslWff or $ψ:dslWff) => do `(DSLOr.disj $(← elabDslWff φ) $(← elabDslWff ψ))
  | `(dslWff| $φ:dslWff implies $ψ:dslWff) => do `($(← elabDslWff φ) → $(← elabDslWff ψ))
  | `(dslWff| $φ:dslWff iff $ψ:dslWff) => do `($(← elabDslWff φ) ↔ $(← elabDslWff ψ))
  | `(dslWff| forall $ps,* $[in $r:dslRange]? are $body:dslWff) => do
    let groups ← ps.getElems.mapM elabDslParam
    let binders := groups.foldl (· ++ ·) #[]
    wrapForall binders r (← elabDslWff body)
  | `(dslWff| forall $ps1,* $[in $r1:dslRange]? forall $ps2,* $[in $r2:dslRange]? are $body:dslWff) => do
    let groups1 ← ps1.getElems.mapM elabDslParam
    let binders1 := groups1.foldl (· ++ ·) #[]
    let groups2 ← ps2.getElems.mapM elabDslParam
    let binders2 := groups2.foldl (· ++ ·) #[]
    let inner ← wrapForall binders2 r2 (← elabDslWff body)
    wrapForall binders1 r1 inner
  | `(dslWff| exists $ps,* $[in $r:dslRange]? that $body:dslWff) => do
    let groups ← ps.getElems.mapM elabDslParam
    let binders := groups.foldl (· ++ ·) #[]
    wrapExists binders r (← elabDslWff body)
  | `(dslWff| ($φ:dslWff)) => elabDslWff φ
  | _ => Macro.throwUnsupported

end

/-! ## Scope-visible identifiers (repo `CLAUDE.md`: "The `<<Name : var~Type, ... :
body>>` header only needs to declare identifiers that aren't otherwise resolvable. An
identifier already visible in the lexical scope where the `@Assert` appears... does
not need to be re-listed as a formula parameter"). Real formulas rely on this
throughout the standard library, *outside* the SFS library's own formula-defining
files -- e.g. `Performances.kerml`'s `<< during(self, thisPerformance) >>`,
`Occurrences.kerml`'s `<< middleTimeSlice = startShot ,, endShot >>`,
`Links.kerml`'s `<< thisThing = sameThing >>` -- where `self`/`thisPerformance`/
`middleTimeSlice`/`startShot`/`endShot`/`thisThing`/`sameThing` are features of
whatever KerML element the `@Assert`/`@Invariant` is attached to (or KerML's own
implicit `self`), never declared in any header (these are all the *anonymous*
`<<body>>` form, with no header at all) and not existing `SFS.lean` names either.

Since this file has no access to the actual KerML element's feature list (no symbol
table -- same "structural only" scope `Root.lean`/`Core.lean`/`Kernel.lean` already
established), such names are handled by **auto-binding**: any identifier used in a
`dslTerm`-leaf position (a call argument, an infix-relation operand, an arithmetic
operand, ...) that isn't a header parameter, a quantifier-bound name, or `result`,
becomes an additional, *untyped* `fun` binder wrapping the elaborated body -- Lean's
own elaborator then infers its type from how it's used (e.g. `during self
thisPerformance` against `SFS.lean`'s real `during : Occurrence → Occurrence →
Option Prop` pins both to `Occurrence`). This is exactly `Elab.Term.elabTerm`'s existing
job for `now`'s special case already did for one name; generalized here to any name.

**`dslWff`'s own bare-identifier case is NOT auto-bound** (`syntax ident : dslWff` --
a WFF that is *only* one atomic name, not an argument to anything).  REVERTED
2026-09-23, back to the exclusion described below, after a sweep of all 108 library
formulas showed the extension protected nothing:

- with it switched off, NO formula broke;
- EIGHT formulas improved -- the collection-guarded `forall x~T in COLLECTION are
  ...` ones, whose range name reaches this position through `dslWff : dslRange` and
  was being captured as a dead, untyped parameter (`fun subobjects self => ∀ so,
  IsSuboccurrenceOf so self → ...`, `subobjects` never used);
- its one motivating case, `isInstant`, had been reverted to `isInstant = true` the
  same day, because the bare form elaborated polymorphically -- a `Boolean` read as
  an arbitrary `Sort`;
- and the two consequences on record were both silent: `Regions::Adjacent`'s
  placeholder body passing as the identity function for nine days, and `isInstant`.

Nothing the "names in scope" request needed is lost: `this`, `o`, `dispatchScope`,
`getLife` all sit in TERM position, auto-bound by `freeIdentsInTerm` below, which
this does not touch.  A Boolean feature used as a condition must now be written
`x = true`; bare, it fails loudly with "unknown identifier", which is the point.

The history, for the record -- this was an earlier deliberate exclusion, extended
and then reverted: Originally left out because the one real instance of
this position, `Mereology.kerml`'s `PartOf`'s own body (`xPy`, informal "x P y"
shorthand, not a real scope-visible name), was *supposed* to keep failing honestly
rather than silently succeed as `fun xPy => xPy` -- a vacuous, misleadingly
type-correct term that no longer means "PartOf x y" at all. Reversed 2026-09-14 at
direct request (`Transfers.kerml`'s own `isInstant` needed exactly this position --
`<< isInstant implies ... >>`, a real `Boolean`-typed feature used bare as a WFF
operand -- and the request was general: "referencing identifiers/names in scope
within @Assert formulas will be needed often"). The `xPy` tradeoff was real: for a
moment, `PartOf`'s own body would have silently auto-bound to `fun x y xPy => xPy`
instead of failing -- caught immediately (confirmed via a real build) and fixed at
the source the same day, not left as a flagged gap: `Mereology.kerml`'s `PartOf`
formula now reads the real `PartOf(x,y)` call `xPy` always informally meant (see
that formula's own note near the file's end). Every other genuinely free identifier
reaching this position (a real Boolean/Prop-valued feature bare in a formula,
matching `dslTerm`-leaf auto-binding exactly) gets the same treatment `during`/
`birth`/`death`'s own call arguments already did. -/

/-- The free identifiers of a bare or dotted name, mirroring `elabDotChain`: a segment
naming a declaration is a call head, not free, so the walk continues into its receiver
(down to the base, as since 2026-08-27); a segment naming nothing makes the whole chain
one scope-supplied constant (`dotChainConst`, 2026-09-24). -/
partial def freeIdentsInDotChain (bound : List Name) (n : Name) : MacroM (List Name) := do
  match n with
  | .str pre s =>
    if pre == .anonymous then
      -- `result` is never auto-bound: outside a `result~T |` body it is an error, as
      -- when it was a reserved word (see `dslBody`).
      -- `start` is `SFS.start`, the instant operation begins (2026-11-04), as `now` is `now`.
      return (if n == `now || n == `start || n == `result || bound.contains n then [] else [n])
    else if ← dotSegmentResolves s then
      freeIdentsInDotChain bound pre
    else
      let c := dotChainConst n
      return (if bound.contains c then [] else [c])
  | _ => return []

/-- A feature name of `I[[d::f,t]]` (`f`, or `f` and `g` of `I[[d::f::g,t]]`), free unless
bound (2026-11-04):  like any name the formula's scope supplies it need not be declared;
`Get`/`GetIn`/`GetP` type it `AFeature`.  Not a call head, so it never resolves to a Lean
declaration:  `I[[self::start,now]]` is the feature `start`, not `SFS.start`. -/
def featureFree (bound : List Name) (f : TSyntax `ident) : List Name :=
  if bound.contains f.getId then [] else [f.getId]

mutual

/-- Free (unbound) identifiers in a `dslTerm`, given the names already bound by an
enclosing header/quantifier/`result`. Call heads (`f` in `f(args)`) and infix
relation names (`R` in `a R b`, in `freeIdentsInWff` below) are *never* free --
they're meant to resolve as existing `SFS.lean` names, same as today. -/
partial def freeIdentsInTerm (bound : List Name) : TSyntax `dslTerm → MacroM (List Name)
  | `(dslTerm| true) => pure []
  | `(dslTerm| null) => pure []
  | `(dslTerm| false) => pure []
  | `(dslTerm| $x:ident) => freeIdentsInDotChain bound x.getId
  | `(dslTerm| $_a:ident :: $_b:ident $[:: $_c:ident]?) => pure []
  | `(dslTerm| $_n:num) => pure []
  | `(dslTerm| $_x:scientific) => pure []
  | `(dslTerm| $_f:ident($args,*)) => do
    args.getElems.foldlM (fun acc a => return acc ++ (← freeIdentsInTerm bound a)) []
  | `(dslTerm| I[[ $d:dslTerm :: $f:ident :: $g:ident , $tau:dslTerm ]]) => do
    return featureFree bound f ++ featureFree bound g ++ (← freeIdentsInTerm bound d) ++
      (← freeIdentsInTerm bound tau)
  | `(dslTerm| I[[ $d:dslTerm :: $f:ident :: $g:ident $[:: $hs:ident]* , $tau:dslTerm ]]) => do
    return featureFree bound f ++ featureFree bound g ++
      (hs.toList.foldl (fun acc h => acc ++ featureFree bound h) []) ++
      (← freeIdentsInTerm bound d) ++ (← freeIdentsInTerm bound tau)
  | `(dslTerm| I[[ $d:dslTerm :: $f:ident $[, $tau:dslTerm]? ]]) => do
    let s1 := featureFree bound f ++ (← freeIdentsInTerm bound d)
    match tau with
    | some t => return s1 ++ (← freeIdentsInTerm bound t)
    | none => return s1
  | `(dslTerm| timed $e:dslTerm at $tau:dslTerm) => do
    return (← freeIdentsInTerm bound e) ++ (← freeIdentsInTerm bound tau)
  | `(dslTerm| if $c:dslWff then $a:dslTerm else $b:dslTerm) => do
    return (← freeIdentsInWff bound c) ++ (← freeIdentsInTerm bound a) ++
      (← freeIdentsInTerm bound b)
  | `(dslTerm| shifted $e:dslTerm by $n:dslTerm) => do
    -- `Period`/`hPeriodInTIME` never appear in the written formula text -- `elabDslTerm`
    -- injects them itself (see `shifted...by`'s own doc comment above) -- so they're
    -- reported here unconditionally, the same way a real scope-visible sibling feature
    -- would be, rather than being discovered by walking syntax that was never written.
    let periodIds := (if bound.contains `Period then [] else [`Period])
      ++ (if bound.contains `hPeriodInTIME then [] else [`hPeriodInTIME])
    return periodIds ++ (← freeIdentsInTerm bound e) ++ (← freeIdentsInTerm bound n)
  | `(dslTerm| $s:dslTerm#($i:dslTerm)) => return (← freeIdentsInTerm bound s) ++ (← freeIdentsInTerm bound i)
  | `(dslTerm| $e:dslTerm ^ $n:dslTerm) => do
    let periodIds := if bound.contains `Period then [] else [`Period]
    return periodIds ++ (← freeIdentsInTerm (bound ++ [`condNow]) e) ++ (← freeIdentsInTerm bound n)
  | `(dslTerm| $a:dslTerm + $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslTerm| $a:dslTerm - $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslTerm| $a:dslTerm * $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslTerm| $a:dslTerm / $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslTerm| -$a:dslTerm) => freeIdentsInTerm bound a
  | `(dslTerm| ($a:dslTerm)) => freeIdentsInTerm bound a
  | `(dslTerm| numberof $xs,* ~ $_ty $[in $r:dslRange]? that $body:dslWff) => do
    let bound' := bound ++ xs.getElems.toList.map (·.getId)
    let s1 ← match r with | some rr => freeIdentsInRange bound' rr | none => pure []
    return s1 ++ (← freeIdentsInWff bound' body)
  | `(dslTerm| productof $xs,* ~ $_ty $[in $r:dslRange]? that $body:dslTerm) => do
    let bound' := bound ++ xs.getElems.toList.map (·.getId)
    let s1 ← match r with | some rr => freeIdentsInRange bound' rr | none => pure []
    return s1 ++ (← freeIdentsInTerm bound' body)
  | `(dslTerm| sumof $xs,* ~ $_ty $[in $r:dslRange]? that $body:dslTerm) => do
    let bound' := bound ++ xs.getElems.toList.map (·.getId)
    let s1 ← match r with | some rr => freeIdentsInRange bound' rr | none => pure []
    return s1 ++ (← freeIdentsInTerm bound' body)
  | _ => pure []

/-- Free identifiers in a `dslRange` (interval bounds, or a bare `dslWff` guard). -/
partial def freeIdentsInRange (bound : List Name) : TSyntax `dslRange → MacroM (List Name)
  | `(dslRange| $a:dslTerm .. $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslRange| $a:dslTerm ,, $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslRange| $a:dslTerm ,. $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslRange| $a:dslTerm ., $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslRange| $φ:dslWff) => freeIdentsInWff bound φ
  | _ => pure []

/-- Free identifiers in a `dslWff`. The standalone bare-identifier case (`syntax
ident : dslWff` -- one name standing as a WHOLE proposition) is deliberately NOT
auto-bound: it contributes no free identifiers, so such a name must resolve to a real
`SFS.lean` proposition or fail "unknown identifier".  Everything else here recurses
into sub-terms, where `freeIdentsInTerm` does auto-bind -- that is the path the
"names in scope" convention actually uses (`this`, `o`, `dispatchScope`, `getLife`).

History: auto-binding this case was added 2026-09-14 and reverted 2026-09-23; see
this section's header note for why.  An earlier version of this docstring described
the extension as current for some hours after the code beneath it had been reverted. -/
partial def freeIdentsInWff (bound : List Name) : TSyntax `dslWff → MacroM (List Name)
  | `(dslWff| I[[ $d:dslTerm :: $f:ident $[, $tau:dslTerm]? ]]) => do
    let s1 := featureFree bound f ++ (← freeIdentsInTerm bound d)
    match tau with
    | some t => return s1 ++ (← freeIdentsInTerm bound t)
    | none => return s1
  -- A bare name standing as a WHOLE proposition is never auto-bound.  Restored
  -- 2026-09-23 to exactly the pre-2026-09-14 code; see the header note above.
  | `(dslWff| $_x:ident) => pure []
  | `(dslWff| $_f:ident($args,*)) => do
    args.getElems.foldlM (fun acc a => return acc ++ (← freeIdentsInTerm bound a)) []
  | `(dslWff| $a:dslTerm $_r:ident $b:dslTerm) =>
    return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm < $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm <= $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm > $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm >= $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm = $b:dslTerm ,, $c:dslTerm) =>
    return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b) ++ (← freeIdentsInTerm bound c)
  | `(dslWff| $a:dslTerm = $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm <> $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm in $b:dslTerm) => return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b)
  | `(dslWff| $a:dslTerm in $b:dslTerm @ $tau:dslTerm) =>
    return (← freeIdentsInTerm bound a) ++ (← freeIdentsInTerm bound b) ++ (← freeIdentsInTerm bound tau)
  | `(dslWff| $φ:dslWff @ $tau:dslTerm) => return (← freeIdentsInWff bound φ) ++ (← freeIdentsInTerm bound tau)
  | `(dslWff| $φ:dslWff ^ $n:dslTerm) => do
    -- `Period` is never written, as for `shifted...by`; `condNow` is bound inside the shift.
    let periodIds := if bound.contains `Period then [] else [`Period]
    return periodIds ++ (← freeIdentsInWff (bound ++ [`condNow]) φ) ++ (← freeIdentsInTerm bound n)
  | `(dslWff| not $φ:dslWff) => freeIdentsInWff bound φ
  | `(dslWff| $φ:dslWff and $ψ:dslWff) => return (← freeIdentsInWff bound φ) ++ (← freeIdentsInWff bound ψ)
  | `(dslWff| $φ:dslWff or $ψ:dslWff) => return (← freeIdentsInWff bound φ) ++ (← freeIdentsInWff bound ψ)
  | `(dslWff| $φ:dslWff implies $ψ:dslWff) => return (← freeIdentsInWff bound φ) ++ (← freeIdentsInWff bound ψ)
  | `(dslWff| $φ:dslWff iff $ψ:dslWff) => return (← freeIdentsInWff bound φ) ++ (← freeIdentsInWff bound ψ)
  | `(dslWff| forall $ps,* $[in $r:dslRange]? are $body:dslWff) => do
    let bound' ← ps.getElems.foldlM (fun s p => return s ++ (← paramNames p)) bound
    let s1 ← match r with | some rr => freeIdentsInRange bound' rr | none => pure []
    return s1 ++ (← freeIdentsInWff bound' body)
  | `(dslWff| forall $ps1,* $[in $r1:dslRange]? forall $ps2,* $[in $r2:dslRange]? are $body:dslWff) => do
    let bound1 ← ps1.getElems.foldlM (fun s p => return s ++ (← paramNames p)) bound
    let bound2 ← ps2.getElems.foldlM (fun s p => return s ++ (← paramNames p)) bound1
    let s1 ← match r1 with | some rr => freeIdentsInRange bound1 rr | none => pure []
    let s2 ← match r2 with | some rr => freeIdentsInRange bound2 rr | none => pure []
    let s3 ← freeIdentsInWff bound2 body
    return s1 ++ s2 ++ s3
  | `(dslWff| exists $ps,* $[in $r:dslRange]? that $body:dslWff) => do
    let bound' ← ps.getElems.foldlM (fun s p => return s ++ (← paramNames p)) bound
    let s1 ← match r with | some rr => freeIdentsInRange bound' rr | none => pure []
    return s1 ++ (← freeIdentsInWff bound' body)
  | `(dslWff| ($φ:dslWff)) => freeIdentsInWff bound φ
  | _ => pure []

/-- The bound names a single `dslParam` group (`x,y,z~Class`) introduces. -/
partial def paramNames : TSyntax `dslParam → MacroM (List Name)
  | `(dslParam| $xs:ident,* ~ $_ty:dslType) => pure (xs.getElems.toList.map (·.getId))
  | _ => pure []

end

/-- Wraps `acc` in an *untyped* `fun` binder for a scope-visible identifier found by
`freeIdentsInTerm`/`freeIdentsInWff` above -- no type ascription, since this file has
no way to know the identifier's real KerML feature type; Lean's own elaborator infers
it from how the identifier is used inside `acc` (unification against whatever
`SFS.lean` function/relation it's passed to). -/
def mkAutoFun (id : Name) (acc : TSyntax `term) : MacroM (TSyntax `term) := do
  `(fun $(mkIdent id) => $acc)

/-- `<<Name : params sep body>>` → a curried Lean term over `params`: a `Prop`-valued
function for a `:`-separated `dslWff` body, an ordinary value-valued function for a
`:=`-separated `dslTerm` body, or (for the named-result form) a `Prop`-valued relation
between `params` and an explicit trailing `result` parameter. -/
def elabDslAssert (stx : TSyntax `dslAssert)
    (scope : List (TSyntax `ident × TSyntax `term) := []) : MacroM (TSyntax `term) := do
  -- Names of the formula's lexical scope (2026-11-04, `checkAssertFormula`'s `scope`):  typed
  -- binders inside the header's, unless the header declares the name; never auto-bound.
  let scopeFor (headerNames : List Name) := scope.filter (!headerNames.contains ·.1.getId)
  let mkFun (b : TSyntax `ident × TSyntax `term) (acc : TSyntax `term) : MacroM (TSyntax `term) :=
    `(fun ($(b.1) : $(b.2)) => $acc)
  let wrap (headerNames : List Name) (binders : Array (TSyntax `ident × TSyntax `term))
      (free : List Name) (inner : TSyntax `term) : MacroM (TSyntax `term) := do
    let sc := scopeFor headerNames
    let withAuto ← free.eraseDups.foldrM mkAutoFun inner
    let withScope ← sc.foldrM mkFun withAuto
    binders.foldrM mkFun withScope
  let boundFor (headerNames : List Name) := headerNames ++ (scopeFor headerNames).map (·.1.getId)
  match stx with
  | `(dslAssert| << $_name:ident : $params,* returns $ty:dslType := $t:dslTerm >>) => do
    let binders := (← params.getElems.mapM elabDslParam).foldl (· ++ ·) #[]
    let hn := binders.toList.map (·.1.getId)
    let typed ← `(($(← elabDslTerm t) : $(← elabDslType ty)))
    wrap hn binders (← freeIdentsInTerm (boundFor hn) t) typed
  | `(dslAssert| << $_name:ident : $params,* := $t:dslTerm >>) => do
    let binders := (← params.getElems.mapM elabDslParam).foldl (· ++ ·) #[]
    let hn := binders.toList.map (·.1.getId)
    wrap hn binders (← freeIdentsInTerm (boundFor hn) t) (← elabDslTerm t)
  | `(dslAssert| << $_name:ident : $params,* $_sep:dslSep $body:dslBody >>) => do
    let binders := (← params.getElems.mapM elabDslParam).foldl (· ++ ·) #[]
    let hn := binders.toList.map (·.1.getId)
    match body with
    | `(dslBody| $φ:dslWff) => wrap hn binders (← freeIdentsInWff (boundFor hn) φ) (← elabDslWff φ)
    | `(dslBody| $t:dslTerm) => wrap hn binders (← freeIdentsInTerm (boundFor hn) t) (← elabDslTerm t)
    | `(dslBody| result ~ $rty:dslType | $φ:dslWff) => do
      let rty' ← elabDslType rty
      let inner ← `(fun ($resultIdent : $rty') => $(← elabDslWff φ))
      wrap hn binders (← freeIdentsInWff (boundFor hn ++ [`result]) φ) inner
    | _ => Macro.throwUnsupported
  | `(dslAssert| << $body:dslBody >>) => do
    match body with
    | `(dslBody| $φ:dslWff) => wrap [] #[] (← freeIdentsInWff (boundFor []) φ) (← elabDslWff φ)
    | `(dslBody| $t:dslTerm) => wrap [] #[] (← freeIdentsInTerm (boundFor []) t) (← elabDslTerm t)
    | `(dslBody| result ~ $rty:dslType | $φ:dslWff) => do
      let rty' ← elabDslType rty
      let inner ← `(fun ($resultIdent : $rty') => $(← elabDslWff φ))
      wrap [] #[] (← freeIdentsInWff (boundFor [] ++ [`result]) φ) inner
    | _ => Macro.throwUnsupported
  | _ => Macro.throwUnsupported

/-! ## `domain%` and smoke tests

`domain% <<...>>` elaborates the enclosed `@Assert` formula string into a real term,
via `elabDslAssert`. The `#check`s below are real: each is an actual `SFS.lean` term,
type-checked by Lean, not just a parse-only stub. -/

elab "domain% " a:dslAssert : term => do
  let stx ← Elab.liftMacroM (elabDslAssert a)
  Elab.Term.elabTerm stx none

/-- `Hoare.kerml`'s Condition reading of a proof-outline assertion (2026-10-22):  an anonymous
`<< φ >>` in an `@Assert{k=AssertKind::pre}`/`post` on an action usage, or with no kind on a
succession, is the `Condition` true at instant `t` when `φ` holds with `now` read as `t` --
`fun t => φ[t/now]`.  So a feature's value there is `I[[d::f,now]]`, and a numeral compared with it
is its value set (`SFS.numItem`, the integer's, `SFS.IntItems`).  Header parameters and other free names are bound as any
`@Assert`'s are (a feature named only inside `I[[d::f,now]]` is declared `f~AFeature`), outside
the instant:  the result is a `Condition` once they are supplied.  There is no formula `true`:  an
outline leaves out an assertion that is just true. -/
def elabDslCond : TSyntax `dslAssert → MacroM (TSyntax `term) := fun a => do
  -- One unhygienic identifier for both the binder and the substituted `now`.
  let nowId := mkIdent `condNow
  let condOf (bound : List Name) (φ : TSyntax `dslWff) : MacroM (TSyntax `term) := do
    let φ' : TSyntax `dslWff := ⟨φ.raw.rewriteBottomUp fun s =>
      if s.isIdent && s.getId == `now then nowId else s⟩
    let inner ← `(fun ($nowId : SFS.Time) => $(← elabDslWff φ'))
    (← freeIdentsInWff (bound ++ [`condNow]) φ').eraseDups.foldrM mkAutoFun inner
  match a with
  | `(dslAssert| << $_name:ident : $params,* $_sep:dslSep $body:dslBody >>) => do
    let paramGroups ← params.getElems.mapM elabDslParam
    let binders := paramGroups.foldl (· ++ ·) #[]
    let mkFun (b : TSyntax `ident × TSyntax `term) (acc : TSyntax `term) : MacroM (TSyntax `term) :=
      `(fun ($(b.1) : $(b.2)) => $acc)
    match body with
    | `(dslBody| $φ:dslWff) => binders.foldrM mkFun (← condOf (binders.toList.map (·.1.getId)) φ)
    | _ => Macro.throwUnsupported
  | `(dslAssert| << $body:dslBody >>) => do
    match body with
    | `(dslBody| $φ:dslWff) => condOf [] φ
    | _ => Macro.throwUnsupported
  | _ => Macro.throwUnsupported

/-- `cond% << φ >>`:  the Condition reading of a proof-outline assertion (`elabDslCond`). -/
elab "cond% " a:dslAssert : term => do
  let stx ← Elab.liftMacroM (elabDslCond a)
  Elab.Term.elabTerm stx none

/-- `Hoare.kerml`'s Measure reading of a loop's bound (2026-11-02):  `<<V : params := e >>` in an
`@Assert{k=AssertKind::bound}` is the `Measure` whose value at instant `t` is `e` with `now` read as
`t`, a value set read as a natural number (`SFS.valNat`).  Written with `:=`, as a value, not a
proposition. -/
def elabDslMeasure : TSyntax `dslAssert → MacroM (TSyntax `term) := fun a => do
  let nowId := mkIdent `condNow
  match a with
  | `(dslAssert| << $_name:ident : $params,* := $e:dslTerm >>) => do
    let paramGroups ← params.getElems.mapM elabDslParam
    let binders := paramGroups.foldl (· ++ ·) #[]
    let mkFun (b : TSyntax `ident × TSyntax `term) (acc : TSyntax `term) : MacroM (TSyntax `term) :=
      `(fun ($(b.1) : $(b.2)) => $acc)
    let e' : TSyntax `dslTerm := ⟨e.raw.rewriteBottomUp fun s =>
      if s.isIdent && s.getId == `now then nowId else s⟩
    let inner ← `(fun ($nowId : SFS.Time) => SFS.valNat $(← elabDslTerm e'))
    let bound := binders.toList.map (·.1.getId)
    let withAuto ← (← freeIdentsInTerm (bound ++ [`condNow]) e').eraseDups.foldrM mkAutoFun inner
    binders.foldrM mkFun withAuto
  | _ => Macro.throwUnsupported

/-- `measure% << V : params := e >>`:  the Measure reading of a loop's bound (`elabDslMeasure`). -/
elab "measure% " a:dslAssert : term => do
  let stx ← Elab.liftMacroM (elabDslMeasure a)
  Elab.Term.elabTerm stx none

-- Arithmetic and comparisons on values (2026-11-02), as `IntegerFunctions.kerml` defines them:
-- the while loop of the "Proving Actions" example, summing 1 + ... + N, read as Conditions and,
-- for its bound, a Measure.
#check (cond% << I : s,n,N~AFeature : 2*I[[Sum::s,now]] + I[[Sum::n,now]]*(I[[Sum::n,now]]+1) =
  I[[Sum::N,now]]*(I[[Sum::N,now]]+1) and I[[Sum::n,now]] >= 0 >> :
  KerML.Root.Element → KerML.Root.Element → KerML.Root.Element → SFS.Occurrence → SFS.Condition)
#check (cond% << Pb : n~AFeature : I[[Sum::n,now]] > 0 >> :
  KerML.Root.Element → SFS.Occurrence → SFS.Condition)
#check (measure% << V : n~AFeature := I[[Sum::n,now]] >> :
  KerML.Root.Element → SFS.Occurrence → SFS.Measure)
-- Values compute:  numerals are integers' value sets, and `+`, `*`, `<` act on the integers.
example : (2 : Set SFS.Item) * 3 + 1 = 7 := by
  show SFS.ofInt 2 * SFS.ofInt 3 + SFS.ofInt 1 = SFS.ofInt 7
  rw [SFS.ofInt_mul, SFS.ofInt_add]; rfl
example : SFS.IntLt (0 : Set SFS.Item) 5 := SFS.intLt_ofInt.mpr (by decide)
example : SFS.valNat (4 : Set SFS.Item) = 4 := SFS.valNat_ofInt 4

-- A fraction of numerals is a real in every comparison (2026-12-29), on either side.  Each would fail
-- if it were the natural number 0, its quotient, as in `<`, `<=`, `>` and `>=` it was.
example : (cond% << realOf(v) < (1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => SFS.realOf v < 1 / 3 := rfl
example : (cond% << realOf(v) <= (1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => SFS.realOf v ≤ 1 / 3 := rfl
example : (cond% << realOf(v) > (1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => 1 / 3 < SFS.realOf v := rfl
example : (cond% << realOf(v) >= (1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => 1 / 3 ≤ SFS.realOf v := rfl
example : (cond% << realOf(v) = (1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => SFS.realOf v = 1 / 3 := rfl
example : (cond% << realOf(v) <> (1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => SFS.realOf v ≠ 1 / 3 := rfl
example : (cond% << (1 / 3) < realOf(v) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => 1 / 3 < SFS.realOf v := rfl
example : (cond% << realOf(v) <= 2 * (1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => SFS.realOf v ≤ 2 * (1 / 3) := rfl
example : (cond% << realOf(v) <= -(1 / 3) >>) = fun (v : Set SFS.Item) (_ : SFS.Time) => SFS.realOf v ≤ -(1 / 3) := rfl
example : (cond% << (1 / 3) < (1 / 2) >>) = fun (_ : SFS.Time) => ((1 / 3 : ℝ) < 1 / 2) := rfl

-- A postcondition `a = 5` on an action (`self`), and one reaching a subaction's feature, read as
-- Conditions:  `fun a self t => Get self a t = 5`, the numeral a value set (`SFS.numItem`).
example : (cond% << PostA : a~AFeature : I[[self::a,now]] = 5 >>) =
    fun (a : KerML.Root.Element) (self : SFS.Occurrence) (t : SFS.Time) => SFS.Get self a t = 5 :=
  rfl
#check (cond% << PostV : B,v~AFeature : I[[mya::B::v,now]] = 5 >> :
  KerML.Root.Element → KerML.Root.Element → SFS.Occurrence → SFS.Condition)

/-! ## A formula's lexical scope (2026-11-04)

A formula is checked with the names of its lexical scope:  `sysml%` gathers, for each `@Assert`,
the usages declared in the bodies enclosing it, innermost first, each with the keyword declaring
it (`checkAssertFormula`'s `scope`).  A name the formula uses that one of them declares is bound
with its model type instead of being auto-bound or rejected:  a usage of an occurrence (`port`,
`part`, `item`, `action`, `state`, ...) is an `Occurrence`, so VVI's port `n` may stand as a
condition, `(n or p)@t`, undeclared.  Other usages (`attribute`, `calc`, ...) are left as before:
inference, from how the formula uses them, gives their types.  The header and quantifiers still
shadow a scope name, an inner declaration an outer one, and a feature name of `I[[d::f,t]]` (a
name after `::`) is not a use:  it names the feature, auto-bound. -/

/-- The keywords declaring an occurrence usage, whose name in a formula is an `Occurrence`. -/
def occurrenceKeywords : List String :=
  ["port", "part", "item", "occurrence", "action", "state", "flow", "connection", "interface",
    "allocation", "message", "event"]

/-- The names a formula uses, but those naming a feature, after `::`. -/
partial def usedNames (s : Syntax) : List Name :=
  match s with
  | .ident _ _ n _ => [n]
  | .node _ _ args => Id.run do
    let mut acc : List Name := []
    let mut afterColons := Bool.false
    for a in args do
      unless afterColons && a.isIdent do acc := acc ++ usedNames a
      afterColons := a.isAtom && a.getAtomVal.trim == "::"
    return acc
  | _ => []

/-- The typed binders for the names of `scope` (innermost first) that `used` contains:  the
innermost declaration of each, if it declares an occurrence. -/
def scopeBinders (scope : List (String × String)) (used : List Name) :
    Elab.Term.TermElabM (List (TSyntax `ident × TSyntax `term)) := do
  let mut seen : List Name := []
  let mut out : List (TSyntax `ident × TSyntax `term) := []
  for (n, kw) in scope do
    let nm := Name.mkSimple n
    if used.contains nm && !seen.contains nm then
      seen := nm :: seen
      if occurrenceKeywords.contains kw then out := out ++ [(mkIdent nm, ← `(SFS.Occurrence))]
  return out

/-- Check an `@Assert{f="..."}` formula string: parse it as a `dslAssert` and elaborate it,
failing on either error.  Shared by `Kernel.lean`'s `kernel%` and `SysML.lean`'s `sysml%`
(2026-09-24): an `@Assert` formula means the same in a `.kerml` file as in a `.sysml`
one.  The string is parsed against the *calling* file's token table, which is why a
formula must not use as a name a word that file reserves. -/
def checkAssertFormula (fStr : String) (scope : List (String × String) := []) :
    Elab.Term.TermElabM Unit := do
  let env ← getEnv
  match Lean.Parser.runParserCategory env `dslAssert fStr with
  | .error e => throwError s!"malformed @Assert f=\"...\" formula: {e}"
  | .ok stx =>
    let dslStx : TSyntax `dslAssert := ⟨stx⟩
    let binders ← scopeBinders scope (usedNames stx)
    -- Expanded with `SFS` open, as the elaboration below is: expansion itself consults
    -- declarations (`dotSegmentResolves` decides whether `x.openRight` is a call or a
    -- scope-supplied constant), so it must see the same names the final `open SFS in`
    -- elaboration does.
    let assertStx ← withTheReader Core.Context
        (fun ctx => { ctx with openDecls := OpenDecl.simple `SFS [] :: ctx.openDecls })
      (Elab.liftMacroM (elabDslAssert dslStx binders))
    -- `open SFS in ...` scopes the opening to this one elaboration (bare `death`/`birth`/
    -- ... need it), not the caller's whole file.
    let wrappedStx ← `(open SFS in $assertStx)
    let _ ← Elab.Term.elabTerm wrappedStx none

/-! ## Calling an assertion by name (2026-11-04)

A formula may call another, named assertion, `VS()` or `PACE(now)`, as BLESS does.  A call means
textual substitution:  in place of the call, the callee's body, parenthesized, with each formal
parameter (a name the callee's header declares) replaced by the text of the actual parameter,
parenthesized unless it is a single name or number.  The body's other names land in the caller
as they are, and are resolved there, as is any capture.  Expansion repeats, so a body may call
another assertion, to a depth of 32.  An assertion whose body calls its own name is not a
definition but a statement about the primitive of that name (`PartOf`), and is not expanded. -/

/-- A named assertion:  its name, its formal parameters, and the text of its body. -/
structure AssertDef where
  name : String
  formals : List String
  body : String
  deriving Inhabited, Repr, BEq

/-- The assertion formula `fStr` defines, if it is named:  `<< Name : x~T, ... : body >>` (or
`:= term`) by its header, a headerless `<< body >>` by its `@Assert`'s `n=` (`n?`). -/
def assertDefOf? (env : Environment) (fStr : String) (n? : Option String := none) :
    Option AssertDef :=
  match Lean.Parser.runParserCategory env `dslAssert fStr with
  | .error _ => none
  | .ok stx =>
    let text (b : Syntax) : Option String := do
      let p ← b.getPos?
      let q ← b.getTailPos?
      pure (String.fromUTF8! (fStr.toUTF8.extract p.byteIdx q.byteIdx))
    let formals (ps : Array (TSyntax `dslParam)) : List String :=
      ps.toList.flatMap fun
        | `(dslParam| $xs:ident,* ~ $_ty:dslType) =>
          xs.getElems.toList.map (·.getId.toString (escape := Bool.false))
        | _ => []
    match (⟨stx⟩ : TSyntax `dslAssert) with
    | `(dslAssert| << $nm:ident : $ps,* returns $_ty:dslType := $t:dslTerm >>) =>
      (text t.raw).map ({ name := nm.getId.toString (escape := Bool.false), formals := formals ps.getElems, body := · })
    | `(dslAssert| << $nm:ident : $ps,* := $t:dslTerm >>) =>
      (text t.raw).map ({ name := nm.getId.toString (escape := Bool.false), formals := formals ps.getElems, body := · })
    | `(dslAssert| << $nm:ident : $ps,* $_sep:dslSep $b:dslBody >>) =>
      (text b.raw).map ({ name := nm.getId.toString (escape := Bool.false), formals := formals ps.getElems, body := · })
    | `(dslAssert| << $b:dslBody >>) => do
      let n ← n?
      pure { name := n, formals := [], body := ← text b.raw }
    | _ => none

private def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'
private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- The end of the word starting at `i`. -/
private partial def wordEnd (cs : Array Char) (i : Nat) : Nat :=
  if h : i < cs.size then (if isIdChar cs[i] then wordEnd cs (i + 1) else i) else i

private def substr (cs : Array Char) (i j : Nat) : String := String.ofList (cs.extract i j).toList

/-- Whether a word starts at `i`:  a name's first character, not continuing a name, a qualified
name (`d::f`) or a dotted one (`x.f`; but `..x`, `,.x` are ranges). -/
private def wordStart (cs : Array Char) (i : Nat) : Bool :=
  let prev (k : Nat) : Char := if k ≤ i then cs[i - k]! else ' '
  isIdStart cs[i]! && (i == 0 || (!isIdChar (prev 1) &&
    !(prev 1 == '.' && isIdChar (prev 2)) && !(prev 1 == ':' && prev 2 == ':')))

/-- Replace each whole word of `s` that `m` maps. -/
private partial def substWords (m : List (String × String)) (s : String) : String :=
  let cs := s.toList.toArray
  let rec go (i : Nat) (acc : String) : String :=
    if i < cs.size then
      if wordStart cs i then
        let j := wordEnd cs i
        let w := substr cs i j
        go j (acc ++ (m.lookup w).getD w)
      else go (i + 1) (acc.push cs[i]!)
    else acc
  go 0 ""

/-- The index of the `)` closing the `(` at `i`. -/
private partial def closeParen (cs : Array Char) (i : Nat) (depth : Nat := 0) : Option Nat :=
  if i < cs.size then
    match cs[i]! with
    | '(' => closeParen cs (i + 1) (depth + 1)
    | ')' => if depth == 1 then some i else closeParen cs (i + 1) (depth - 1)
    | _ => closeParen cs (i + 1) depth
  else none

/-- A call's arguments:  `cs` split at its top-level commas, not those of the range operators
`,,` `,.` `.,`. -/
private partial def splitArgs (cs : Array Char) : List String :=
  let rec go (i depth : Nat) (cur : String) (acc : List String) : List String :=
    if i < cs.size then
      let c := cs[i]!
      let rangeComma := c == ',' && ((i + 1 < cs.size && (cs[i+1]! == ',' || cs[i+1]! == '.')) ||
        (i > 0 && (cs[i-1]! == ',' || cs[i-1]! == '.')))
      if c == ',' && depth == 0 && !rangeComma then go (i + 1) depth "" (cur :: acc)
      else
        let depth := if c == '(' || c == '[' then depth + 1
          else if c == ')' || c == ']' then depth - 1 else depth
        go (i + 1) depth (cur.push c) acc
    else (cur :: acc).reverse
  if cs.all Char.isWhitespace then [] else (go 0 0 "" []).map String.trim

/-- An actual parameter's text as substituted:  parenthesized unless a single name or number,
or parenthesized already. -/
private def actualText (a : String) : String :=
  let cs := a.toList.toArray
  if a.all (fun c => isIdChar c || c == '.') || closeParen cs 0 == some (cs.size - 1) then a
  else "(" ++ a ++ ")"

/-- Expand, once, every call in `s` of an assertion in `defs`; and whether there was one. -/
private partial def expandOnce (defs : List AssertDef) (s : String) : Except String (String × Bool) :=
  let cs := s.toList.toArray
  let rec go (i : Nat) (acc : String) (changed : Bool) : Except String (String × Bool) := do
    if i < cs.size then
      if wordStart cs i then
        let j := wordEnd cs i
        let w := substr cs i j
        let k := (List.range (cs.size - j)).find? (fun d => !cs[j + d]!.isWhitespace) |>.map (j + ·)
        match k, (defs.filter (·.name == w)).eraseDups with
        | some k, d :: rest =>
          if cs[k]! != '(' then go j (acc ++ w) changed else
          unless rest.isEmpty do throw s!"{w} is defined more than once"
          let some e := closeParen cs k | throw s!"{w}( is not closed"
          let args := splitArgs (cs.extract (k + 1) e)
          unless args.length == d.formals.length do
            throw s!"{w} takes {d.formals.length} parameter(s), called with {args.length}"
          let body := substWords (d.formals.zip (args.map actualText)) d.body
          go (e + 1) (acc ++ "(" ++ body ++ ")") Bool.true
        | _, _ => go j (acc ++ w) changed
      else go (i + 1) (acc.push cs[i]!) changed
    else pure (acc, changed)
  go 0 "" Bool.false

/-- `s` with every call of an assertion in `defs` expanded by textual substitution. -/
def expandAssertCalls (defs : List AssertDef) (s : String) : Except String String :=
  let rec go : Nat → String → Except String String
    | 0, _ => throw "assertion calls nest more than 32 deep (an assertion calling itself?)"
    | n + 1, s => do
      let (s', changed) ← expandOnce defs s
      if changed then go n s' else pure s
  go 32 s

/-- Whether `d`'s body calls `d` itself:  then it is not a definition but a statement about the
primitive of that name, `Mereology.kerml`'s `<< PartOf : x,y~Occurrence : PartOf(x,y) >>`.
Public (2026-12-01):  `PO.lean` binds such an assertion, a recursive one with no `SFS.lean`
declaration, as an opaque name with its defining equation (`PO.Recursive`). -/
def callsItself (d : AssertDef) : Bool :=
  match expandOnce [{ d with body := "" }] d.body with
  | .ok (_, changed) => changed
  | .error _ => Bool.true

/-- Every named assertion among `fs`, the `(n=, f=)` of the `@Assert`s of a declaration, but those
calling themselves (`callsItself`). -/
def assertDefsOf (env : Environment) (fs : Array (Option String × String)) : List AssertDef :=
  (fs.toList.filterMap fun (n?, f) => assertDefOf? env f n?).filter (!callsItself ·)

/-- `checkAssertFormula`, with the calls of the assertions `defs` expanded first. -/
def checkAssertFormulaWith (defs : List AssertDef) (fStr : String)
    (scope : List (String × String) := []) : Elab.Term.TermElabM Unit := do
  match expandAssertCalls defs fStr with
  | .error e => throwError s!"@Assert f=\"{fStr}\": {e}"
  | .ok g =>
    if g == fStr then checkAssertFormula fStr scope
    else
      try checkAssertFormula g scope
      catch e => throwError m!"{e.toMessageData}\n  with its calls expanded:  {g}"

-- Smoke tests:  calls expanded by textual substitution, formals replaced by actuals.
run_meta do
  let defs := assertDefsOf (← getEnv) #[(none, "<< PACE : x~Instant : p@x >>"),
    (some "VS", "<< s@now >>"), (none, "<< W : y~Instant : PACE(y) or VS() >>"),
    (none, "<< Twice : v~Anything := 2*v >>")]
  let ex (s : String) : MetaM String := match expandAssertCalls defs s with
    | .ok g => pure g | .error e => throwError e
  let t1 ← ex "<< A : : PACE(now) and VS() >>"
  unless t1 == "<< A : : (p@now) and (s@now) >>" do throwError t1
  let t2 ← ex "<< B : : W(now - 1) >>"
  unless t2 == "<< B : : ((p@(now - 1)) or (s@now)) >>" do throwError t2
  let t4 ← ex "<< E : : exists t~Instant in (now-1)..now that PACE(t) >>"
  unless t4 == "<< E : : exists t~Instant in (now-1)..now that (p@t) >>" do throwError t4
  let t3 ← ex "<< C : : Twice(a + b) = 6 and I[[d::PACE,now]] = 1 >>"
  unless t3 == "<< C : : (2*(a + b)) = 6 and I[[d::PACE,now]] = 1 >>" do throwError t3
  match expandAssertCalls defs "<< D : : PACE(now, now) >>" with
  | .error _ => pure ()
  | .ok g => throwError s!"arity not checked: {g}"
  match expandAssertCalls [{ name := "R", formals := [], body := "R()" }] "<< R() >>" with
  | .error _ => pure ()
  | .ok g => throwError s!"recursion not caught: {g}"

-- SFS.mm/Mereology.kerml `PAR`. `x~Occurrence` (not `x~Class`) since 2026-08-21 --
-- Mereology.kerml's own real params were changed from `Class` to `Occurrence` in
-- the KerML source, and `SFS.lean`'s `PartOf` etc. followed the same day.
#check domain% << PAR : : forall x~Occurrence are not PartOf(x,x) >>

-- Mereology.kerml `PTR`.
#check domain% << PTR : : forall x,y,z~Occurrence are
  ( (PartOf(x,y) and PartOf(y,z)) implies PartOf(x,z) ) >>

-- Mereology.kerml `Containment` (2026-08-27, user-added directly in the KerML
-- source, nested inside `ContainedBy`'s own predicate declaration -- see
-- `SFS.lean`'s `Mereology` class, which `ContainedBy` was folded into 2026-09-09).
#check domain% <<Containment : : ContainedBy(x,y) implies PartOf(x,y)>>

-- Mereology.kerml `UniqueContainer`, same top-level-law shape as `PAR`/`PTR`.
#check domain% <<UniqueContainer : : forall x,y,z~Occurrence are
  ContainedBy(x,y) and ContainedBy (x,z) implies y=z>>

-- Mereology.kerml `PartOverlap`.
#check domain% << PartOverlap : x~Occurrence, y~Occurrence :
  exists z~Occurrence that ( PartOf(z,x) and PartOf(z,y) ) >>

-- Mereology.kerml `PartUnderlap`.
#check domain% << PartUnderlap : x~Occurrence, y~Occurrence :
  exists z~Occurrence that ( PartOf(x,z) and PartOf(y,z) ) >>

-- Mereology.kerml `ImproperPart`.
#check domain% << ImproperPart : x~Occurrence, y~Occurrence : PartOf(x,y) or x=y >>

-- Mereology.kerml `PartDisjoint`.
#check domain% << PartDisjoint : x~Occurrence, y~Occurrence : not PartOverlap(x,y) >>

-- Mereology.kerml `PCH`.
#check domain% << PCH : : forall x,y~Occurrence are
  ( (x=y or PartOf(x,y) or PartOf(y,x) or PartDisjoint(x,y))
    and not (PartOf(x,y) and PartOf(y,x)) ) >>

-- Domain.kerml `next`, FIXED 2026-09-23.  Its `@Assert` text had stated the reading
-- `SFS.lean` abandoned on 2026-08-26: "no `Time` value strictly between", which is
-- false for every `tau1 < tau2` because `Time` is dense (see the retired
-- `next_dense`) -- so `next` could never hold.  `SFS.lean`, SFS.mm's `df-next`, and
-- the book all moved to adjacency between shared TICKS; only the KerML text lagged.
--
-- This note used to say the tick reading "would need real new DSL grammar (an
-- `isTick`/`ticks` primitive)".  It never did: `isTick` is an ordinary `SFS.lean`
-- function, and a plain `isTick(tau)` call elaborates through the ident-call rule
-- like any other.  The note also listed `PartOf`'s `xPy` placeholder as a live
-- documented gap, which had been fixed at source on 2026-09-14.
--
-- This one the vacuity sweep could NOT have found: the old text is a perfectly
-- well-typed `Prop`, just an unsatisfiable one.  The sweep catches formulas that
-- are vacuous in FORM (a `Sort` where a `Prop` belongs), not ones that type-check
-- but can never be true.  Only an agreement check against the Lean definition
-- does that -- hence `rfl` below rather than a `#check`.
example : domain% <<next : tau1~Instant, tau2~Instant : isTick(tau1) and isTick(tau2)
  and tau1 < tau2 and not exists tau~Instant that (isTick(tau) and tau1 < tau and tau < tau2) >>
  = next := rfl

-- Domain.kerml `Get`, exercising `I[[d::f,tau]]` → `Get d f tau`.
#check domain% <<Get : d~Occurrence, f~AFeature, tau~Instant := I[[d::f,tau]] >>

example : domain% <<Get : d~Occurrence, f~AFeature, tau~Instant := I[[d::f,tau]] >> = Get := rfl

-- Domain.kerml `GetChangeToTrue`, exercising `I[[...]]`'s *predicate* reading (new):
-- a bare `I[[d::e,now]]` as the left operand of `and`, and `not I[[d::e,t]]` --
-- both `GetP`, a genuine `Prop`, not `Get`'s `Set Item`.
#check domain% <<GetChangeToTrue : d~Occurrence, e~BooleanEvaluation, tau~Instant :
  (I[[d::e,now]] and forall t~Instant in tau ., now are not I[[d::e,t]] )
    implies b = true >>

-- Regions.kerml `NOINTP`.
#check domain% << NOINTP : : forall r1,r2~Region are
  RegionOverlap(r1,r2) implies (RegionContainment(r1,r2) or RegionContainment(r2,r1)) >>

-- Domain.kerml `SetNow`: `v` is a scope-visible identifier, not declared in this
-- formula's own header (`d~Occurrence, f~AFeature` only) -- per `CLAUDE.md`'s
-- convention, presumably the `in`/`out` feature of the surrounding `.kerml`
-- operation whose value is being set. Auto-bound by `freeIdentsInWff`/`mkAutoFun`
-- above; its type (`Set Item`) is inferred from unifying against `Get`'s own result
-- type, not declared anywhere in this formula string. `v~Anything` was tried in the
-- header directly (2026-08-21) and rejected: `Anything` maps to `KerML.Root.Element`
-- (correct for `f`, a genuine feature reference), but `v` needs `Set Item` (matching
-- `Get`'s own return type) -- a real type conflict, not fixable by picking a
-- different name for the same clash. Elaborates to *exactly* `SFS.lean`'s own new
-- `SetNow` (2026-08-21) -- not a coincidence, `SetNow`'s own definition is this
-- formula's elaborated content, verbatim.
#check domain% <<SetNow : d~Occurrence, f~AFeature : I[[d::f,now]] = v >>

example : domain% <<SetNow : d~Occurrence, f~AFeature : I[[d::f,now]] = v >> = SetNow := rfl

-- Domain.kerml `GetChange`: `v` is scope-visible (the surrounding behavior's own
-- `out feature v`), same auto-binding as `SetNow`'s `v` above. Elaborates to exactly
-- `SFS.lean`'s own new `GetChange` (2026-08-21).
#check domain% <<GetChange : d~Occurrence, f~AFeature, tau~Instant : (I[[d::f,tau]] <> I[[d::f,now]]
  and forall t~Instant in tau ., now are I[[d::f,t]] = I[[d::f,tau]]) implies v = I[[d::f,now]] >>

example : domain% <<GetChange : d~Occurrence, f~AFeature, tau~Instant : (I[[d::f,tau]] <> I[[d::f,now]]
  and forall t~Instant in tau ., now are I[[d::f,t]] = I[[d::f,tau]]) implies v = I[[d::f,now]] >> = GetChange := rfl

-- Domain.kerml `GetBooleanChange`: `b` is scope-visible (the surrounding behavior's
-- own `out feature b`), same auto-binding pattern. Elaborates to exactly `SFS.lean`'s
-- own new `GetBooleanChange` (2026-08-21) -- itself defined as `GetChange d e tau b`,
-- mirroring `GetBooleanChange :> GetChange`'s real KerML specialization.
#check domain% <<GetBooleanChange : d~Occurrence, e~BooleanEvaluation, tau~Instant : (I[[d::e,tau]] <> I[[d::e,now]]
  and forall t~Instant in tau ., now are I[[d::e,t]] = I[[d::e,tau]]) implies b = I[[d::e,now]] >>

example : domain% <<GetBooleanChange : d~Occurrence, e~BooleanEvaluation, tau~Instant : (I[[d::e,tau]] <> I[[d::e,now]]
  and forall t~Instant in tau ., now are I[[d::e,t]] = I[[d::e,tau]]) implies b = I[[d::e,now]] >> = GetBooleanChange := rfl

-- Untimed `I[[d::e]]` used directly as a `wff` (`GetPC`, 2026-09-13 at direct
-- request) -- SYNTHETIC, no real `f="..."` string in this repo uses this bare
-- form yet (every real predicate-reading position gives an explicit time, per
-- this production's own doc comment). `d`/`e` auto-bind the same way every other
-- scope-visible identifier in this file already does.
#check domain% << IsActiveNow : d~Occurrence, e~BooleanEvaluation : I[[d::e]] >>

example : domain% << IsActiveNow : d~Occurrence, e~BooleanEvaluation : I[[d::e]] >> = GetPC := rfl

-- Performances.kerml's own `<< during(self, thisPerformance) >>` (anonymous form, no
-- header at all): both `self` and `thisPerformance` are scope-visible (KerML's
-- implicit self-reference and a redefinable feature of `Performance`), auto-bound
-- here with their types inferred from `SFS.lean`'s real `during : Occurrence →
-- Occurrence → Prop`.
#check domain% << during(self, thisPerformance) >>

-- Occurrences.kerml's own `dispatchScope`, added 2026-09-14 ("compose @Assert for
-- the rest" of Performance's features -- `dispatchScope` previously only carried a
-- structural `connector :HappensDuring from [1] self to [1] dispatchScope;`, no
-- @Assert at all, unlike its sibling `thisPerformance` just above). Same bare
-- anonymous-form shape as `thisPerformance`'s own formula, `self`/`dispatchScope`
-- both auto-binding the identical way -- this test exists to directly confirm the
-- new formula text elaborates, not merely to infer it from `thisPerformance`'s own
-- test by analogy. `Performances::Performance`'s own `feature redefines
-- dispatchScope default thisPerformance;` inherits this constraint unchanged (only
-- the default value narrows), so it gets no separate @Assert of its own -- see that
-- redefinition's own `//SFS:` comment in `Performances.kerml`.
#check domain% << during(self, dispatchScope) >>

-- `runToCompletionScope`, `dispatchScope`'s structural twin in the same class,
-- converted 2026-09-23.  It had been left with the bare `connector :HappensDuring
-- from [1] self to [1] runToCompletionScope;` when `dispatchScope` was converted --
-- the two are declared six lines apart and say the same thing about different
-- scopes, so the split was an oversight, not a distinction.  With this one the
-- library has no bare `Happens*` connector left: every temporal fact it used to
-- assert structurally is now a formula.
#check domain% << during(self, runToCompletionScope) >>

-- Transfers.kerml's own `isInstant`, added 2026-09-14 ("Transfer specializes
-- Performance; add @Assert metadata to its features as needed"). `isInstant`'s own
-- doc says "if isInstant is true, then the transfer is instantaneous" -- a
-- one-directional implication, deliberately not a biconditional: `transferDuration`'s
-- own doc offers setting it to 0 as an independent "alternatively", so a transfer
-- with transferDuration = 0 but isInstant left false is not itself a contradiction.
-- `isInstant` is a plain `Boolean` feature.  Written bare as the whole antecedent
-- (`<< isInstant implies ... >>`, 2026-09-14) it relied on the `freeIdentsInWff`
-- bare-`ident` auto-bind extension, itself reverted 2026-09-23 (see the note just
-- above `mutual`); written bare today it fails "unknown identifier", loudly.
--
-- CORRECTED 2026-09-23.  This note used to claim `isInstant`'s type "resolves to
-- `Prop` here (not `Bool`), since `implies` elaborates via Lean's literal `→`,
-- which forces a genuine `Prop` operand".  `implies` does not force anything: the
-- bare form elaborates POLYMORPHICALLY, `fun isInstant self => ∀ (a : isInstant),
-- ...` at type `Sort u_1 → Occurrence → Prop`.  The `example` below pinned it to
-- `Prop` by ascription and so appeared to confirm the claim, but nothing in the
-- library does that, and at an uninhabited `Sort` the implication is vacuously
-- true.  Worse, reading a `Boolean` feature as a `Prop` is a type error against
-- the KerML anyway.
--
-- `Transfers.kerml` now writes `isInstant = true implies ...`, restoring the form
-- it had before 2026-09-14.  That makes the antecedent `DSLEq.eq isInstant
-- trueItem` -- a genuine proposition, with `isInstant` typed `Set Item`, the value
-- set of a `Boolean` feature (the literal was `Bool.true` until 2026-09-24), and no
-- ascription needed to get there.
-- `transferDuration` itself is deliberately left unformalized -- doing so honestly
-- would need a `duration`-style `Time → Time → DurationValue` primitive this file has
-- no counterpart for yet (`birth`/`death` give instants, not an interval's length),
-- plus real unit handling (`DurationValue`'s own `SI::s`); no real need for it
-- surfaced elsewhere in this file, so it's left as a documented gap, not guessed at.
#check domain% << isInstant = true implies birth(self) = death(self) >>

-- Ascription-free: the antecedent is a proposition on its own terms now, so this
-- pins `isInstant` to `Set Item` rather than accepting any `Sort` the ascription asks
-- for.  That difference is the whole point of the correction above.
example : Set Item → Occurrence → Prop := domain% << isInstant = true implies birth(self) = death(self) >>

-- Allen.kerml's own real `@Assert` formulas, verbatim. `death(x)`/`death(y)`
-- special-case to `SFS.effectiveEnd x`/`SFS.effectiveEnd y` (`elabDslTerm`'s
-- matching case above), a plain `Time` -- so `<`/`=`/`and`/`or` here go through
-- the ordinary total instances, same as everywhere else in this file. Each
-- `example ... := rfl` below confirms the elaborated form is *exactly* `SFS.lean`'s
-- own `precedes`/`meets`/`overlaps`/`during`/`nonoverlaps`, not merely something
-- that happens to type-check. `nearlyMeets`'s own `next(death(x), birth(y))` call
-- needs no special handling at all now (`next : Time → Time → Prop` applies
-- directly) -- its `#check`/`example` live further down, after `coincident`.
#check domain% <<precedes : x~Occurrence, y~Occurrence : death(x) < birth(y) >>

example : domain% <<precedes : x~Occurrence, y~Occurrence : death(x) < birth(y) >> = precedes := rfl

#check domain% <<meets : x~Occurrence, y~Occurrence : death(x) = birth(y)
  and not x.openRight and not y.openLeft >>

example : domain% <<meets : x~Occurrence, y~Occurrence : death(x) = birth(y)
  and not x.openRight and not y.openLeft >> = meets := rfl

#check domain% <<overlaps : x~Occurrence, y~Occurrence : birth(y) <  death(x)>>

example : domain% <<overlaps : x~Occurrence, y~Occurrence : birth(y) <  death(x)>> = overlaps := rfl

#check domain% <<during : x~Occurrence, y~Occurrence : birth(y) <= birth(x) and death(x) <= death(y)>>

example : domain% <<during : x~Occurrence, y~Occurrence : birth(y) <= birth(x) and death(x) <= death(y)>> = during := rfl

#check domain% <<nonoverlaps : x~Occurrence, y~Occurrence : birth(y) > death(x) or birth(x) > death(y)>>

example : domain% <<nonoverlaps : x~Occurrence, y~Occurrence : birth(y) > death(x) or birth(x) > death(y)>> = nonoverlaps := rfl

-- `starts`/`finishes`/`coincident`, now that dot-access (`x.openLeft`/`y.openRight`)
-- has real grammar support, and `SFS.lean`'s own definitions (2026-08-26) gained
-- the `openLeft`/`openRight` conjunct they had been missing: `example ... := rfl`
-- below confirms exact agreement, same as `precedes`/`meets`/`overlaps`/`during`/
-- `nonoverlaps` above.
#check domain% <<starts : x~Occurrence, y~Occurrence :
  birth(x) = birth(y) and death(x) < death(y)
  and x.openLeft = y.openLeft >>

example : domain% <<starts : x~Occurrence, y~Occurrence :
  birth(x) = birth(y) and death(x) < death(y)
  and x.openLeft = y.openLeft >> = starts := rfl

#check domain% <<finishes : x~Occurrence, y~Occurrence :
  birth(y) < birth(x) and death(x) = death(y)
  and x.openRight = y.openRight >>

example : domain% <<finishes : x~Occurrence, y~Occurrence :
  birth(y) < birth(x) and death(x) = death(y)
  and x.openRight = y.openRight >> = finishes := rfl

#check domain% <<coincident : x~Occurrence, y~Occurrence :
  birth(y) = birth(x) and death(x) = death(y) and x.openLeft = y.openLeft
  and x.openRight = y.openRight >>

example : domain% <<coincident : x~Occurrence, y~Occurrence :
  birth(y) = birth(x) and death(x) = death(y) and x.openLeft = y.openLeft
  and x.openRight = y.openRight >> = coincident := rfl

-- `nearlyMeets`, the last Allen predicate: `next(death(x), birth(y))` is now a
-- plain `next` call on two `Time`s (`death(x)` → `effectiveEnd x`), no lifting
-- needed.
#check domain% <<nearlyMeets : x~Occurrence, y~Occurrence :
  (birth(y) = death(x) and (x.openRight or y.openLeft)) or next(death(x), birth(y))>>

example : domain% <<nearlyMeets : x~Occurrence, y~Occurrence :
  (birth(y) = death(x) and (x.openRight or y.openLeft)) or next(death(x), birth(y))>>
    = nearlyMeets := rfl

-- `numberof`/`sumof`/`productof`: no real `@Assert` formula in this repo uses any of
-- the three yet (a spec-completeness fix, per this production's own doc comment
-- above, not a needs-driven one), so these smoke tests are synthetic, built directly
-- from \S3.13.1's own grammar and this file's own real `PartOf`/`Occurrence`
-- vocabulary rather than quoted from a real source file. `m~Real` gives `sumof`/
-- `productof`'s body a genuine `Real` (rather than an undefined domain function) so
-- the `tsum`/`tprod` codomain instances resolve without guessing at a function this
-- repo doesn't actually have.
#check domain% << partCount : x~Occurrence : numberof y~Occurrence that PartOf(y,x) >>
#check domain% << totalMass : x~Occurrence, m~Real : sumof y~Occurrence in PartOf(y,x) that m >>
#check domain% << totalFactor : x~Occurrence, m~Real : productof y~Occurrence in PartOf(y,x) that m >>

-- The multi-bound-identifier form (`x,y~T`), added 2026-09-13 at direct request --
-- still no real formula needing more than one bound identifier, so these three
-- (one per construct) are synthetic too, built the same way as the single-identifier
-- ones just above (no range clause, matching `partCount`'s own no-range shape --
-- see `mkProdTypeAndProjs`'s own doc comment for why a bare-`dslWff` range like
-- `in PartOf(y,x)` wouldn't parametrize correctly per bound identifier anyway).
#check domain% << pairCount : : numberof x,y~Occurrence that PartOf(x,y) >>
#check domain% << pairSum : m~Real : sumof x,y~Occurrence that m >>

-- A value with its type, `<< Name : params returns T := e >>`, and a conditional value,
-- `if φ then e1 else e2` (2026-11-28), as BLESS writes `<<SSQ: x~quantity whole returns quantity
-- percent := (if ... then SPO2^(x) else 0.0 percent)>>` and PO-SA's `SPO2_AVERAGE()`, the average of
-- the good samples (PO-SA's own formulas also shift, `SPO2^(-i)`).
#check domain% << GoodValue : returns Real :=
  if I[[P::good,now]] = true then realOf(I[[P::x,now]]) else 0 >>
#check domain% << GoodAverage : returns Real :=
  (sumof i~Nat in 1 .. valNat(I[[self::n,now]]) that
    (if I[[self::good,now]] = true then realOf(I[[self::x,now]]) else 0))
  / (numberof i~Nat in 1 .. valNat(I[[self::n,now]]) that I[[self::good,now]] = true) >>

-- Indexing an ordered feature, KerML's `seq#(i)` (`SequenceFunctions::'#'`, 2026-11-29):  the
-- element at position `s + 1` of `store`, the latest first, is the reading `s` periods ago, as
-- PO-SA's `HOLD_HR`/`SpO2_INV` say (BLESS's `heart_rate_store[s]`), and `I[[d::f::g,t]]#(i)`
-- (`HEART_RATE_HISTORY`'s `samples`).
#check domain% << StoreHolds : n~Nat : forall s~Nat are s < n implies
  realOf(I[[self::store,now]]#(s + 1)) = realOf(I[[self::x,now]]) >>
#check domain% << StoreIn : : I[[self::hist::samples,now]]#(1) = I[[self::store,now]]#(1) >>
#check domain% << Appended : : I[[self::hist,now]]#(size(I[[self::hist,now]])) = I[[self::x,now]] >>

#check domain% << pairProduct : m~Real : productof x,y~Occurrence that m >>

-- `shifted...by`, 2026-09-13 at direct request. SYNTHETIC -- no real `f="..."` string
-- in this repo uses `shifted...by` yet (same completeness caveat as `timed...at`
-- itself, see that production's own doc comment). `Period`/the `TIME`-membership
-- side condition are both auto-bound, unwritten in the formula text itself -- this
-- `#check`'s own inferred type (`ℝ → (t0.val + Period * n ∈ SFS.TIME) → ...`) is the
-- concrete evidence that both really do get picked up by the same "sibling feature"
-- auto-bind mechanism `self`/`d`/`f` already rely on elsewhere in this file, exactly
-- as the new doc comment above describes -- not asserted, demonstrated by the build.
#check domain% << ShiftedProbe : d~Occurrence, f~AFeature := shifted featureAccess(d,f) by 1 >>

-- `^` (2026-11-28), BLESS's `φ^n`:  the history of a periodic thread under a quantifier (MA's
-- motion-artifact alarm), a port a period ago, a value `k` periods ago, and in a Condition.
#check domain% << ShiftHistory : : forall j~Nat in 0 .. 10 are
  (I[[MA::motionArtifact,now]] = true or I[[MA::sensorConnected,now]] = false)^(-j) >>
#check domain% << ShiftPort : p~Occurrence : p ^ (-1) >>
#check domain% << ShiftValue : k~Nat : I[[RD::spo2,now]] ^ (-k) = I[[RD::spo2,now]] >>
#check (cond% << ShiftCond : n~AFeature : (I[[MA::n,now]] = 0)^(-1) >>)
-- `^ 0` is this period's dispatch:  `now` read as `SFS.ago Period now 0`.
example (MA : SFS.Occurrence) (motionArtifact : KerML.Root.Element) (Period : ℝ) :
    (domain% << Shift0 : : (I[[MA::motionArtifact,now]] = true)^0 >>) Period motionArtifact MA ↔
      DSLEq.eq (SFS.Get MA motionArtifact (SFS.ago Period ⟨SFS.nowI, SFS.dl_nowt⟩ 0))
        SFS.trueItem := Iff.rfl
-- A nested shift, and a shift of a sum of periods.
#check domain% << ShiftNested : j,k~Nat : ((I[[MA::motionArtifact,now]] = true)^(-j))^(-(k + 1)) >>
-- A transition's old value and its new:  `x^0` at the dispatch, `x` when it is done.
#check (cond% << ShiftOld : x~AFeature : I[[MA::x,now]] = I[[MA::x,now]]^0 + 1 >>)
-- Rejected, as they should be:  a shift forward, or by an integer of either sign.
--   domain% << Ahead : : (I[[MA::motionArtifact,now]] = true)^1 >>
--   domain% << AnyWay : x~Int : (I[[MA::motionArtifact,now]] = true)^(x) >>

/- Formulas deliberately *not* included as live `#check`s here, because they are
expected to fail to elaborate, honestly, rather than being forced:
- `<< Location : o~Occurrence := result~Region | o L result >>` -- `SFS.lean` now has
  a real, function-valued `Location : Occurrence → Region` (2026-08-21, at direct
  request, matching this formula's own functional declaration exactly), but the
  infix `L` notation this formula's own *body* uses (`o L result`) was deliberately
  not wired up alongside it -- no `L` alias added, disregarded on purpose per that
  same request, not a leftover gap. `SFS.lean` genuinely has no `L`; this one still
  fails, honestly, for that specific and only that reason (confirmed via a real
  build). `LFU`/`LIN`/`EXPNS`/`APAR` (`Regions.kerml`), by contrast, call
  `Location(x)` as a one-argument function -- now that `Location` really is one,
  all four elaborate live (see `Kernel.lean`'s own `#check`s), no longer excluded
  here. -/

-- FIXED FOR REAL (2026-09-14, immediately after the `freeIdentsInWff` bare-`ident`
-- reversal above exposed it): `Mereology.kerml`'s `PartOf`'s own body used to read
-- literally `xPy`, informal "x P y" shorthand that was never a real name -- before
-- the reversal this failed "unknown identifier", honestly signaling the shorthand
-- was never spelled out; after the reversal it would have silently auto-bound as a
-- vacuous third parameter (`fun x y xPy => xPy`, meaning nothing) instead of
-- failing. Fixed at the source rather than left as a flagged gap: `xPy` always meant
-- "x is a proper part of y" (the doc comment right above it says so verbatim), i.e.
-- exactly `PartOf(x,y)` itself -- `PartOf` is a real, already-axiom-free `SFS.lean`
-- primitive (`class Mereology`'s own field, `PAR`/`PTR`/`PCH` already call it the
-- same way elsewhere in this same file). This formula is `PartOf`'s own *defining*
-- `@Assert`, so a body that calls `PartOf(x,y)` isn't circular at the term level --
-- it names the KerML predicate and the `SFS.lean` primitive as the same thing,
-- exactly the identity every other predicate here (`PartOverlap`/`ImproperPart`/...)
-- already asserts about *itself* via a body built from other primitives, except
-- `PartOf` has no further primitive to build from.
#check domain% << PartOf : x~Occurrence, y~Occurrence : PartOf(x,y) >>

example : domain% << PartOf : x~Occurrence, y~Occurrence : PartOf(x,y) >> = PartOf := rfl

-- `Regions.kerml`'s `Adjacent`, the second and last instance of the same hazard,
-- fixed at source 2026-09-23. It was missed when `PartOf` was fixed on the day of
-- the `freeIdentsInWff` reversal, and stayed silent for nine days *because* it had
-- stopped failing: `p1Ap2` auto-bound as a vacuous third parameter, so
-- `<< Adjacent : p1~Point, p2~Point : p1Ap2 >>` elaborated to `fun p1 p2 p1Ap2 =>
-- p1Ap2` -- the identity function, asserting nothing, with `p1`/`p2` unused and no
-- error raised. That is the whole argument for pinning these down with an `= ... :=
-- rfl` check rather than a bare `#check`: a `#check` accepts the vacuous reading
-- just as happily as the real one.
#check domain% << Adjacent : p1~Point, p2~Point : Adjacent(p1,p2) >>

example : domain% << Adjacent : p1~Point, p2~Point : Adjacent(p1,p2) >> = Adjacent := rfl

-- `Occurrences.kerml`'s `Life`/`getLife`/`sameLife`, and the sixteen formulas that
-- stopped naming themselves (2026-09-23).
--
-- Every `bool` predicate in `Occurrences.kerml` used to state itself:
-- `<<predecessor(o) iff precedes(o,this)>>`.  That shape works for `PartOf` and
-- `Adjacent` above only because both are real `SFS.lean` primitives; these sixteen
-- are not, so the subject was an unknown identifier and all sixteen failed.  They
-- now use the empty-parameter header, `<<predecessor: : precedes(o,this)>>`, which
-- drops the self-reference and leaves `o`/`this` to the ordinary free-identifier
-- auto-binder -- typed from the body's own call, as the checks below show.
--
-- Four of the sixteen were defined as conjunctions of *sibling* predicates
-- (`spaceTimeEnclosedOccurrence: : spaceEnclosedOccurrence(o) and
-- timeEnclosedOccurrence(o)`), which just moved the unknown identifier one level
-- down.  Those have the siblings' own bodies unfolded in place: the same claim with
-- the intermediate name removed, not a different one.
#check domain% <<predecessor: : precedes(o,this)>>
#check domain% <<timeEnclosedOccurrence: : during(o,this)>>
#check domain% <<spaceTimeEnclosedOccurrence: : RegionContainment(Location(this),Location(o)) and during(o,this)>>

-- `sameLife` needs `SFS.Lives.getLife`; the dotted `this.getLife` becomes
-- `getLife this` by the `x.openLeft` splitting rule, so it is a function position
-- and could never have auto-bound its way out.  Both operands typing as `Occurrence`
-- here is what `getLife`'s signature buys.
#check domain% <<sameLife: : this.getLife = o.getLife>>

-- `getLife`'s own formula, via the `result~T | ...` form.
#check domain% << result~Life | during(this,result) and not exists p~Occurrence that ContainedBy(result,p) >>

-- `RunTimeServices.kerml`'s buffer formulas (six on 2026-09-23; `TakeBlocks`, for the
-- blocking `take` an accept uses, 2026-10-30).  They needed:
-- `SFS.BufferOps` (`put`/`get`/`evict : Element → TProp`, `matching : Element →
-- TVal (Set Element)`), because `put(v)@t2` goes through `@` and `@` is `interpAt`;
-- a real `null` (`SFS.nullElement`) -- as a bare identifier it had been
-- auto-binding as a fresh parameter; `DSLMem α (Set α)` plus a timed-membership
-- rule so `v in matching(sample)@t1` reads `v ∈ matching sample t1`; and three
-- source fixes -- `get(v)@t1 <> null` (a proposition compared with a value) becomes
-- `(v <> null and get(v)@t1)`, the shape FIFO and EvictWhatsPut already used, and
-- `put(v3~Anything)@t3` (an inline binder the DSL has no production for) becomes
-- `exists v3~Anything that put(v3)@t3`.
--
-- Each is pinned with `example : Prop` rather than a bare `#check`: every variable
-- is bound by the formula's own `forall`, so the elaborated term is a CLOSED
-- proposition, and an auto-bound stray name would show up as a function type
-- here and fail the ascription.  That is the vacuity guard, built in.
example : Prop := domain% << GetWhatsPut : : forall v~Anything, t1~Instant are (v <> null and get(v)@t1) implies exists t2~Instant in t2<t1 that put(v)@t2 >>
example : Prop := domain% << FIFO : : forall v1,v2~Anything, t1,t2~Instant in t1<t2 are (v1 <> null and v2 <> null and get(v1)@t1 and get(v2)@t2) implies exists t3~Instant in t3<t1 that exists t4~Instant in t4<t2 that (t3<t4 and put(v1)@t3 and put(v2)@t4) >>
example : Prop := domain% << EvictWhatsPut : : forall v~Anything, t1~Instant are (v <> null and evict(v)@t1) implies exists t2~Instant in t2<t1 that put(v)@t2 >>
example : Prop := domain% << MatchingWhatsPut : : forall v~Anything, sample~Anything, t1~Instant are (v in matching(sample)@t1) implies exists t2~Instant in t2<t1 that put(v)@t2 >>
example : Prop := domain% << TakeBlocks : : forall v~Anything, t1~Instant are take(v)@t1 implies (v <> null and v in matching(v)@t1) >>
example : Prop := domain% << OutGetWhatsPut : : forall v~Anything, t1~Instant are (v <> null and get(v)@t1) implies exists t2~Instant in t2<=t1 that put(v)@t2 >>
example : Prop := domain% << OutGetIdempotent : : forall v1,v2~Anything, t1,t2~Instant in t1<t2 are (get(v1)@t1 and get(v2)@t2 and not exists t3~Instant in (t1<t3 and t3<=t2) that exists v3~Anything that put(v3)@t3) implies v1=v2 >>

-- `DSLEq α α Prop`'s `@[default_instance]` (2026-09-23), pinned.  Each of these is an
-- equation with an undeclared, scope-visible name on one side.  Without the
-- default, Lean cannot choose between `DSLEq α α Prop` and `DSLEq (Option α) α
-- Prop`, and the formula is not a proposition at all -- `?m.11 self location`, or
-- `Sort (imax u_2 u_4)` under an `implies` -- yet raises no error.  With it, the
-- missing type is inferred from the other side.  The ascriptions state those
-- inferred types, so deleting the default instance fails the BUILD here, not just
-- `tools/vacuity-sweep.py`.
example : Occurrence → Region → Prop := domain% << Location(self) = location >>
example : ℕ → Region → Surface → Prop :=
  domain% << innerSpaceDimension = 3 implies RegionSurface(this) = spaceBoundary >>
example : Interval → Time → Time → Prop := domain% << middleTimeSlice = startShot ,, endShot >>
example : Occurrence → KerML.Root.Element → Set Item → Prop :=
  domain% <<SetNow : d~Occurrence, f~AFeature : I[[d::f,now]] = v >>
-- `GetChange`'s result variable `v` is an `out feature`, undeclared by the
-- scope-visible-names convention; it infers as `Set Item` from `I[[d::f,now]]`.
-- (It was briefly declared `v~Anything` instead, which forced the wrong type and
-- produced a "failed to synthesize DSLEq Element (Set Item)" error.)
example : Occurrence → KerML.Root.Element → Time → Set Item → Prop :=
  domain% <<GetChange : d~Occurrence, f~AFeature, tau~Instant : (I[[d::f,tau]] <> I[[d::f,now]] and forall t~Instant in tau ., now are I[[d::f,t]] = I[[d::f,tau]]) implies v = I[[d::f,now]] >>
example : Occurrence → KerML.Root.Element → Time → Set Item → Prop :=
  domain% <<GetChangeToTrue : d~Occurrence, e~BooleanEvaluation, tau~Instant : (I[[d::e,now]] and forall t~Instant in tau ., now are not I[[d::e,t]] ) implies b = true >>

-- The whole-proposition auto-bind is reverted: a bare Boolean name as a condition
-- is no longer silently accepted as an arbitrary `Sort`.  Its replacement spelling
-- elaborates, with the name typed `Set Item`, a `Boolean` feature's value set.
example : Set Item → Occurrence → Prop := domain% << isInstant = true implies birth(self) = death(self) >>

-- An optional feature equated with a plain witness, guarded by `notEmpty`/`isEmpty`: the
-- feature types as `Option Occurrence` via `DSLEq (Option α) α Prop`'s low-priority
-- default (2026-09-24).  Without it both formulas were left with an unsolved `?α`.
example : Option Occurrence → Occurrence → Prop :=
  domain% << (notEmpty(allocatedTo) implies exists p~Occurrence that (allocatedTo=p and Location(self) = Location(p))) >>
example : Option Occurrence → Occurrence → Prop :=
  domain% << not isEmpty(structuredSpaceBoundary) implies exists b~Occurrence that ( structuredSpaceBoundary = b and forall p~Point are ( PointInRegion(p,Location(b)) iff PointOnSurface(p,RegionSurface(Location(self))) ) ) >>

-- `x.f` with `f` naming no declaration is one scope-supplied constant (2026-09-24):
-- `o.innerSpaceDimension` binds as `«o.innerSpaceDimension» : ℕ`, typed from `= 0`,
-- while a declared tail is still a call (`o.Location` is `Location o`).
example : Occurrence → Occurrence → ℕ → Prop :=
  domain% <<spaceTimeEnclosedPoint: : RegionContainment(Location(this),Location(o)) and during(o,this) and o.innerSpaceDimension = 0>>
example : Occurrence → Region → Prop := domain% << o.Location = r >>

-- `rfl` agreement pins, 2026-09-23: seven library formulas that restate an
-- `SFS.lean` definition, each checked against it definitionally.  Found by listing
-- every @Assert naming something `SFS.lean` defines WITH A BODY -- `Domain::next` had
-- stated a reading `SFS.lean` abandoned a month earlier, and nothing caught it,
-- because a formula that type-checks but disagrees with its definition passes
-- `lake build`, every `#check`, and `tools/vacuity-sweep.py` alike.  Only `rfl`
-- catches it.  These seven agree today, as do `AtomicRegion`, `ExternallyConnected`,
-- and `GetChangeToTrue`/`False` (pinned last, below, once each disagreement was
-- settled); the pins keep it that way.
--
-- `PartOverlap`/`PartUnderlap` are `Overlap`/`Underlap` in `SFS.lean`.
--
-- `RegionFilm`, `RegionSurface`, and `RegionInterior` are pinned last, and not by
-- `rfl`: each @Assert is a `result~T |` characterization, which elaborates to a
-- relation `Region → T → Prop`, and each is an opaque `SurfaceModel` field in
-- `SFS.lean`.  The pin proves that `RegionFilm r` (etc.) satisfies the relation.
-- Mereology.kerml
example : domain% << ImproperPart : x~Occurrence, y~Occurrence : PartOf(x,y) or x=y >> = ImproperPart := rfl
-- Mereology.kerml
example : domain% << PartDisjoint : x~Occurrence, y~Occurrence : not PartOverlap(x,y) >> = PartDisjoint := rfl
-- Mereology.kerml
example : domain% << PartOverlap : x~Occurrence, y~Occurrence : exists z~Occurrence that ( PartOf(z,x) and PartOf(z,y) ) >> = Overlap := rfl
-- Mereology.kerml
example : domain% << PartUnderlap : x~Occurrence, y~Occurrence : exists z~Occurrence that ( PartOf(x,z) and PartOf(y,z) ) >> = Underlap := rfl
-- Regions.kerml
example : domain% << RegionContainment : r1~Region, r2~Region :forall p~Point are (PointInRegion(p,r2) implies PointInRegion(p,r1)) >> = RegionContainment := rfl
-- Regions.kerml
example : domain% << RegionOverlap : r1~Region, r2~Region :exists p~Point that (PointInRegion(p,r1) and PointInRegion(p,r2)) >> = RegionOverlap := rfl
-- Regions.kerml
example : domain% << FilmConnected : r1~Region, r2~Region : exists p~Point that ( PointOnSurface(p,RegionFilm(r1)) and PointOnSurface(p,RegionFilm(r2)) ) >> = FilmConnected := rfl
-- Pinned 2026-09-24: three more that restate an `SFS.lean` definition and already
-- agreed, found by the same listing.  `AtomicPart` is `AtomPart`, and `PointInRegion`/
-- `PointOnSurface` are `InRegion`/`OnSurface`, all by `abbrev`.
-- Mereology.kerml
example : domain% << AtomicPart : x~Occurrence : not exists z~Occurrence that PartOf(z,x) >> = AtomicPart := rfl
-- Regions.kerml
example : domain% << PointInRegion : point~Point, region~Region : point in region >> = PointInRegion := rfl
-- Regions.kerml
example : domain% << PointOnSurface : point~Point, surface~Surface : point in surface >> = PointOnSurface := rfl
-- Regions.kerml.  Pinned 2026-09-24, when the KerML text gained the `Location(x) = r1`
-- conjunct it had been missing: without it, `r` is atomic only if it is contained in
-- NO other region, rather than in no other region that some occurrence occupies
-- (SFS.mm `df-rat`, which `SFS.lean` already followed).
example : domain% << AtomicRegion : r~Region : forall x~Occurrence forall r1~Region are ( (Location(x) = r1 and RegionContainment(r,r1)) implies r = r1 ) >> = AtomicRegion := rfl
-- Regions.kerml.  Pinned 2026-09-24.  Here it was `SFS.lean` that was corrected: it
-- followed SFS.mm's former `df-exc` (a shared surface point, no non-overlap conjunct),
-- while this text and the book's `df-rec` state RCC's EC -- touching, but not
-- overlapping.  SFS.mm now states `df-rec` too.
example : domain% << ExternallyConnected : r1~Region, r2~Region :  not RegionOverlap(r1,r2) and exists p~Point that ( PointOnSurface(p,RegionFilm(r1)) and PointInRegion(p,r2) ) >> = ExternallyConnected := rfl
-- Domain.kerml.  Pinned 2026-09-24, when the DSL's `true`/`false` became
-- `trueItem`/`falseItem`: as `Bool.true` the literal typed `b` as `Bool`, where
-- `SFS.lean` and SFS.mm compare `b`'s value set, a `Set Item`.
example : domain% <<GetChangeToTrue : d~Occurrence, e~BooleanEvaluation, tau~Instant : (I[[d::e,now]] and forall t~Instant in tau ., now are not I[[d::e,t]] ) implies b = true >> = GetChangeToTrue := rfl
example : domain% <<GetChangeToFalse : d~Occurrence, e~BooleanEvaluation, tau~Instant : (not I[[d::e,now]] and forall t~Instant in tau ., now are I[[d::e,t]] ) implies b = false >> = GetChangeToFalse := rfl
-- Regions.kerml.  Pinned 2026-09-24, when `SFS.lean`'s `RegionFilm` stopped being
-- `RegionSurface (RegionInterior r)` (after SFS.mm's former `df-rf`) and took the book's
-- `df-rfilm`, which this text already stated, as its law.  SFS.mm now states
-- `df-rfilm` too.  Its proof is that law itself:
-- `regionFilmProp` typechecks here only because the two agree definitionally.
example : ∀ r, (domain% << RegionFilm : r~Region := result~Surface |  forall p~Point are ( PointOnSurface(p,result) iff  (not PointInRegion(p,r) and exists p2~Point that     (PointOnSurface(p2,RegionSurface(r)) and Adjacent(p,p2)))) >>) r (RegionFilm r) := regionFilmProp
-- Regions.kerml.  Pinned 2026-09-24, when `SurfaceModel`'s laws became the book's
-- `df-rsurf`/`df-rint`, which these texts already stated, in place of SFS.mm's
-- former `df-rs`/`df-ri` (`r0` had been contained in its own "interior").
example : ∀ r, (domain% << RegionSurface : r~Region := result~Surface | forall p~Point are (PointOnSurface(p,result) iff (PointInRegion(p,r) and   exists p2~Point that ( Adjacent(p,p2) and not PointInRegion(p2,r) ))) >>) r (RegionSurface r) := regionSurfaceProp
example : ∀ r, (domain% << RegionInterior : r~Region := result~Region | forall p~Point are (PointInRegion(p,result) iff   (PointInRegion(p,r) and not PointOnSurface(p,RegionSurface(r))) ) >>) r (RegionInterior r) := regionInteriorProp

-- Ports as conditions and instants held as values (2026-11-03), for BLESS state assertions
-- such as VVI's `(n or p)@last_beat`:  a port is the condition that an event is at it, and a
-- feature holding an instant selects the instant of evaluation.  Port events are a hypothesis
-- (`SFS.PortEventFn`, 2026-12-09), so these examples take it.
section PortEventExamples
variable [PortEventFn]
example : (cond% << S1 : n,p~Occurrence : (n or p)@now >>) =
  fun n p t => PortEvent n t ∨ PortEvent p t := rfl
example : (cond% << S2 : n,p~Occurrence : not (n or p)@now >>) =
  fun n p t => ¬ (PortEvent n t ∨ PortEvent p t) := rfl
example : (cond% << S3 : n,p~Occurrence, last_beat~AFeature : (n or p)@I[[VVI::last_beat,now]] >>) =
  fun n p last_beat VVI t =>
    PortEvent n (instantOf (Get VVI last_beat t)) ∨ PortEvent p (instantOf (Get VVI last_beat t)) :=
  rfl
end PortEventExamples
example : (cond% << S4 : last_beat~AFeature : I[[VVI::last_beat,now]] = now >>) =
  fun last_beat VVI t => Get VVI last_beat t = ofTime t := rfl

-- Domain.kerml's laws of `seconds`, `microstep` and `instant` (2026-11-04; superdense
-- 2026-11-09) are `SFS.lean`'s theorems:  an `Instant` is a world, its time `seconds(t)` a real
-- number of seconds since `start`, and its `microstep(t)` which of the instants at those seconds
-- it is.
example : domain% << SecondsStart : : seconds(start) = 0 >> := SFS.seconds_start
example (t : SFS.Time) :
    (domain% << InstantSeconds : t~Instant : microstep(t) = 0 implies instant(seconds(t)) = t >>) t :=
  SFS.instant_seconds t
example (s : ℝ) : (domain% << MicrostepInstant : s~Real : microstep(instant(s)) = 0 >>) s :=
  SFS.microstep_instant s
example (t1 t2 : SFS.Time) :
    (domain% << SecondsOrder : t1,t2~Instant : seconds(t1) < seconds(t2) implies t1 < t2 >>) t1 t2 :=
  SFS.seconds_lt t1 t2
example (t1 t2 : SFS.Time) :
    (domain% << SecondsMono : t1,t2~Instant : t1 <= t2 implies seconds(t1) <= seconds(t2) >>) t1 t2 :=
  SFS.seconds_le_of_le
example (t1 t2 : SFS.Time) :
    (domain% << MicrostepOrder : t1,t2~Instant :
      seconds(t1) = seconds(t2) implies (t1 < t2 iff microstep(t1) < microstep(t2)) >>) t1 t2 :=
  SFS.lt_iff_microstep

-- Hoare.kerml's `Negligible` (superdense time, 2026-11-09):  a transition takes only microsteps,
-- and so do its effect's subactions and the steps between them.
example (a : SFS.Occurrence) :
    (domain% << Negligible : a~Occurrence : seconds(birth(a)) = seconds(effectiveEnd(a)) >>) a ↔
      SFS.Negligible a := Iff.rfl
example (a b : SFS.Occurrence) :
    (domain% << NegligibleWithin : a,b~Occurrence : Negligible(a) and
      birth(a) <= birth(b) and birth(b) <= effectiveEnd(a) and
      birth(a) <= effectiveEnd(b) and effectiveEnd(b) <= effectiveEnd(a)
      implies Negligible(b) and seconds(birth(b)) = seconds(birth(a)) >>) a b :=
  fun ⟨h, h1, h2, h3, h4⟩ => SFS.negligible_within h h1 h2 h3 h4
example (s a b : SFS.Occurrence) :
    (domain% << NegligibleStep : s,a,b~Occurrence : Negligible(s) and
      birth(s) <= effectiveEnd(a) and effectiveEnd(a) <= effectiveEnd(s) and
      birth(s) <= birth(b) and birth(b) <= effectiveEnd(s)
      implies seconds(effectiveEnd(a)) = seconds(birth(b)) >>) s a b :=
  fun ⟨h, h1, h2, h3, h4⟩ => SFS.negligible_step h h1 h2 h3 h4
example (a b : SFS.Occurrence) :
    (domain% << Microstep : a~Occurrence, b~Occurrence :
      seconds(effectiveEnd(a)) = seconds(birth(b)) >>) a b ↔ SFS.Microstep a b := Iff.rfl
-- Hoare.kerml's `HasSuccession`, and FlatStates' `EffectImmediateSemantics`:  every succession a
-- transition's effect owns is immediate.
example (s a b : SFS.Occurrence) :
    (domain% << HasSuccessionPrecedes : s,a,b~Occurrence :
      HasSuccession(s,a,b) implies precedes(a,b) >>) s a b :=
  SFS.hasSuccession_precedes
example (effect : SFS.Occurrence) :
    (domain% << EffectImmediateSemantics : effect~Occurrence :
      forall a,b~Occurrence are HasSuccession(effect,a,b) implies Immediate(a,b) >>) effect ↔
      SFS.EffectImmediate effect := Iff.rfl
-- FlatStates.sysml's `InitialSemantics` (2026-12-31):  an initial state is entered at start.
example (self : SFS.Occurrence) :
    (domain% << InitialSemantics : self~Occurrence : birth(self) = start >>) self ↔
      SFS.InitialSemantics self := Iff.rfl
-- Hoare.kerml's `EventPortAssertion`, the premise of `SendAction`'s rule `SendEventPort`.
example (p : SFS.Occurrence) (M : SFS.Condition) :
    (domain% << EventPortPremise : p~Occurrence, M~Condition :
      EventPortAssertion(p,M) >>) p M ↔ SFS.EventPortAssertion p M := Iff.rfl
-- Domain.kerml's `existsAt` and its law `ExistsAtBirth`:  an occurrence that exists at all
-- exists at its birth; `exists t~Instant that existsAt(x,t)` says `x` is performed (2026-11-11).
example (A : SFS.Occurrence) :
    (domain% << ExistsAtBirth : A~Occurrence : (exists t~Instant that existsAt(A,t)) implies
      existsAt(A,birth(A)) >>) A :=
  SFS.existsAt_birth
-- Actions.sysml's `IfThenSemantics` and `IfThenElseSemantics`:  `G` is the `ifTest`, and
-- `SFS.IfThenSemantics`/`IfThenElseSemantics` -- the branch selected is performed, starting the
-- tick after the `if`, which ends with it; the other never exists (2026-11-11).
example (G : SFS.Condition) (ifTest : KerML.Root.Element) (self thenClause : SFS.Occurrence) :
    (domain% << IfThenSemantics : G~Condition, ifTest~BooleanEvaluation : (forall t~Instant are
      G@t iff I[[self::ifTest,t]] = true) and (G@birth(self) implies
      ((exists t~Instant that existsAt(thenClause,t)) and next(birth(self),birth(thenClause)) and
      effectiveEnd(thenClause) = effectiveEnd(self))) and (not (G@birth(self)) implies
      (birth(self) = effectiveEnd(self) and (forall t~Instant are not existsAt(thenClause,t)))) >>)
      G ifTest self thenClause ↔
    ((∀ t, G t ↔ SFS.Get self ifTest t = SFS.trueItem) ∧ SFS.IfThenSemantics G self thenClause) :=
  Iff.rfl
example (G : SFS.Condition) (ifTest : KerML.Root.Element) (self thenClause elseClause : SFS.Occurrence) :
    (domain% << IfThenElseSemantics : G~Condition, ifTest~BooleanEvaluation : (forall t~Instant
      are G@t iff I[[self::ifTest,t]] = true) and (G@birth(self) implies
      ((exists t~Instant that existsAt(thenClause,t)) and next(birth(self),birth(thenClause)) and
      effectiveEnd(thenClause) = effectiveEnd(self) and (forall t~Instant are not
      existsAt(elseClause,t)))) and (not (G@birth(self)) implies
      ((exists t~Instant that existsAt(elseClause,t)) and next(birth(self),birth(elseClause)) and
      effectiveEnd(elseClause) = effectiveEnd(self) and (forall t~Instant are not
      existsAt(thenClause,t)))) >>) G ifTest self thenClause elseClause ↔
    ((∀ t, G t ↔ SFS.Get self ifTest t = SFS.trueItem) ∧
      SFS.IfThenElseSemantics G self thenClause elseClause) :=
  Iff.rfl
-- The other semantics of Actions.sysml's action definitions, each the Lean definition its `t=`
-- names (2026-11-11).  Where the formula also reads a test as a condition (`G@t iff
-- I[[self::guard,t]] = true`), that conjunct stands beside the definition.
example (self : SFS.Occurrence) :
    (domain% << ControlSemantics : : birth(self) = effectiveEnd(self) and Unchanged(self) >>) self ↔
      SFS.ControlSemantics self := Iff.rfl
example (P G : SFS.Condition) :
    (domain% << DecisionEnabled : P,G~Condition : forall t~Instant are P@t implies G@t >>) P G ↔
      SFS.DecisionEnabled P G := Iff.rfl
example (G : SFS.Condition) (guard : KerML.Root.Element) (self effect : SFS.Occurrence) :
    (domain% << TransitionSemantics : G~Condition, guard~BooleanEvaluation : (forall t~Instant
      are G@t iff I[[self::guard,t]] = true) and G@birth(self) and effectiveEnd(effect) =
      effectiveEnd(self) >>) G guard self effect ↔
    ((∀ t, G t ↔ SFS.Get self guard t = SFS.trueItem) ∧ SFS.TransitionSemantics G self effect) :=
  Iff.rfl
example (acceptedMessage accepter : SFS.Occurrence) :
    (domain% << TransitionTriggered : : effectiveEnd(acceptedMessage) <= birth(accepter) >>)
      acceptedMessage accepter ↔ SFS.TransitionTriggered acceptedMessage accepter := Iff.rfl
example (G : SFS.Condition) (guard : KerML.Root.Element) (self : SFS.Occurrence) :
    (domain% << GuardedTransitionSemantics : G~Condition, guard~BooleanEvaluation : (forall
      t~Instant are G@t iff I[[self::guard,t]] = true) and G@birth(self) and birth(self) =
      effectiveEnd(self) and Unchanged(self) >>) G guard self ↔
    ((∀ t, G t ↔ SFS.Get self guard t = SFS.trueItem) ∧ SFS.GuardedTransitionSemantics G self) :=
  Iff.rfl
example (W U : SFS.Condition) (whileTest untilTest : KerML.Root.Element) (self : SFS.Occurrence) :
    (domain% << WhileLoopTests : W,U~Condition, whileTest,untilTest~BooleanEvaluation : forall
      t~Instant are (W@t iff I[[self::whileTest,t]] = true) and (U@t iff
      I[[self::untilTest,t]] = true) >>) W U whileTest untilTest self ↔
    SFS.WhileLoopTests W U self whileTest untilTest := Iff.rfl
section PortEventExamples
-- Port events and arrivals are hypotheses (`SFS.PortEventFn`, `SFS.ArrivalFn`, 2026-12-09).
variable [PortEventFn] [ArrivalFn]
-- A set of ports, FlatStates' `Timeout((a, b), d)` unfolded by VCgen:  `TimedOut({a, b}, d, now)`.
example (a b : SFS.Occurrence) (d : ℝ) :
    (domain% << TimedOutPorts : a,b~Occurrence, d~Real : TimedOut({a, b}, d, now) >>) a b d ↔
      SFS.TimedOut {a, b} d ⟨SFS.nowI, SFS.dl_nowt⟩ := Iff.rfl
-- Domain.kerml's `Arrives`:  an arrival is a port event.
example (p : SFS.Occurrence) (t : SFS.Time) :
    (domain% << ArrivesPortEvent : p~Occurrence, t~Instant : Arrives(p,t) implies p@t >>) p t :=
  SFS.arrives_portEvent
-- ItemPortInterface.sysml's event connections (2026-11-30):  an `EventConnection`'s event arrives
-- at its target no earlier than it occurs at its source; a delegation out carries an event, a
-- delegation in an arrival, no earlier, at the same seconds.
example (source target : SFS.Occurrence) :
    (domain% << EventConnectionSemantics : source,target~Occurrence : forall t~Instant are
      Occurs(source,t) implies (exists u~Instant that t <= u and Arrives(target,u)) >>)
      source target ↔ SFS.EventConnectionSemantics source target := Iff.rfl
example (source target : SFS.Occurrence) :
    (domain% << EventConnectionOutSemantics : source,target~Occurrence : forall t~Instant are
      Occurs(source,t) implies (exists u~Instant that t <= u and seconds(u) = seconds(t) and Occurs(target,u)) >>)
      source target ↔ SFS.EventConnectionOutSemantics source target := Iff.rfl
example (source target : SFS.Occurrence) :
    (domain% << EventConnectionInSemantics : source,target~Occurrence : forall t~Instant are
      Arrives(source,t) implies (exists u~Instant that t <= u and seconds(u) = seconds(t) and Arrives(target,u)) >>)
      source target ↔ SFS.EventConnectionInSemantics source target := Iff.rfl
-- Actions.sysml's `SendSemantics` and `SendEventSemantics` (2026-12-31):  when a send's payload is
-- loaded, the sender's buffer holds it, and if the sender is an event port, it is an event there.
example (self loadOutgoingBuffer sender : SFS.Occurrence) (outgoingBuffer element : SFS.AFeature)
    (payload : SFS.Item) :
    (domain% << SendSemantics : self,loadOutgoingBuffer,sender~Occurrence,
      outgoingBuffer,element~AFeature, sent~Item :
      sent in I[[sender::outgoingBuffer::element,effectiveEnd(loadOutgoingBuffer)]] and
      UnchangedBut(self,sent) >>) self loadOutgoingBuffer sender outgoingBuffer element payload ↔
      SFS.SendSemantics self loadOutgoingBuffer sender outgoingBuffer element payload := Iff.rfl
example (loadOutgoingBuffer sender : SFS.Occurrence) (M : SFS.Condition) :
    (domain% << SendEventSemantics : loadOutgoingBuffer,sender~Occurrence, M~Condition :
      EventPortAssertion(sender,M) implies Occurs(sender,effectiveEnd(loadOutgoingBuffer)) >>)
      loadOutgoingBuffer sender M ↔
      SFS.SendEventSemantics loadOutgoingBuffer sender M := Iff.rfl
-- Physical and virtual payloads (2027-01-02):  Tangibility.kerml's, Hoare.kerml's and Actions.sysml's.
example (self sent : SFS.Occurrence) :
    (domain% << SendVirtualSemantics : self,sent~Occurrence : Virtual(sent) implies Unchanged(self) >>) self sent ↔
      SFS.SendVirtualSemantics self sent := Iff.rfl
example (self sent : SFS.Occurrence) :
    (domain% << SendHolds : self,sent~Occurrence : Physical(sent) implies Holds(Context(self),sent,birth(self)) >>)
      self sent ↔ SFS.SendHolds self sent := Iff.rfl
example (self : SFS.Occurrence) :
    (domain% << ChangesWhatItHas : self~Occurrence : Physical(ThingChanged(self)) implies
      ThingChanged(self) = Context(self) or Has(Context(self),ThingChanged(self),birth(self)) >>) self ↔
      SFS.ChangesWhatItHas self := Iff.rfl
example (a : SFS.Occurrence) (x : SFS.Item) :
    (domain% << UnchangedBut : a~Occurrence, x~Item : forall o~Occurrence, g~AFeature, v~Item are
      Context(o) = Context(a) and PartOf(a,o) and not (v = x) implies
      (v in I[[o::g,effectiveEnd(a)]] iff v in I[[o::g,birth(a)]]) >>) a x ↔ SFS.UnchangedBut a x := Iff.rfl
example (x y self : SFS.Occurrence) (t : SFS.Time) :
    (domain% << OneHolder : x,y,self~Occurrence, t~Instant :
      Holds(x,self,t) and Holds(y,self,t) implies x = y >>) x y self t :=
  fun h => SFS.one_holder h.1 h.2
example (x p : SFS.Occurrence) (t : SFS.Time) :
    SFS.Has x p t ↔ (domain% << Has : x,p~Occurrence, t~Instant : Holds(x,p,t) or
      (exists y~Occurrence that Physical(y) and Holds(y,p,t) and Has(x,y,t)) >>) x p t := SFS.has_iff
example (c v : SFS.Occurrence) (t : SFS.Time) :
    (domain% << CopySemantics : c,v~Occurrence, t~Instant : not (c = v) and
      (forall f~AFeature are OwnFeature(v,f) implies I[[c::f,t]] = I[[v::f,t]]) >>) c v t ↔
      SFS.CopyOf c v t := Iff.rfl
-- Actions.sysml's `SendReceiverSemantics` and `SendViaPortSemantics`, and Hoare.kerml's `OwnPort`
-- (2027-01-01):  a send via one of the part's own ports names no receiver, and is done when its
-- payload is loaded.
example (self sender : SFS.Occurrence) (receiver : SFS.AFeature) :
    (domain% << SendReceiverSemantics : self,sender~Occurrence, receiver~AFeature :
      (exists r~Item that r in I[[self::receiver,birth(self)]]) iff not OwnPort(sender,self) >>)
      self sender receiver ↔ SFS.SendReceiverSemantics self sender receiver := Iff.rfl
example (self loadOutgoingBuffer sender : SFS.Occurrence) :
    (domain% << SendViaPortSemantics : self,loadOutgoingBuffer,sender~Occurrence :
      OwnPort(sender,self) implies effectiveEnd(self) = effectiveEnd(loadOutgoingBuffer) >>)
      self loadOutgoingBuffer sender ↔
      SFS.SendViaPortSemantics self loadOutgoingBuffer sender := Iff.rfl
example (p a : SFS.Occurrence) :
    (domain% << OwnPortPartOf : p,a~Occurrence : OwnPort(p,a) implies PartOf(p,Context(a)) >>) p a :=
  SFS.ownPort_partOf
-- Domain.kerml's `Occurs` (2026-11-17):  an event occurs at an instant, to the microstep; a port
-- event is its observation in real time; an arrival occurs when it arrives.
example (p : SFS.Occurrence) (t : SFS.Time) :
    (domain% << OccursPortEvent : p~Occurrence, t~Instant : Occurs(p,t) implies p@t >>) p t :=
  SFS.occurs_portEvent
example (p : SFS.Occurrence) (t : SFS.Time) :
    (domain% << PortEventOccurs : p~Occurrence, t~Instant :
      p@t implies (exists u~Instant that seconds(u) = seconds(t) and Occurs(p,u)) >>) p t :=
  SFS.portEvent_occurs
example (p : SFS.Occurrence) (t : SFS.Time) :
    (domain% << ArrivesOccurs : p~Occurrence, t~Instant : Arrives(p,t) implies Occurs(p,t) >>) p t :=
  SFS.arrives_occurs
-- An occurrence no later than now, in a postcondition (DDD's `VOCC`).
example (vp vs : SFS.Occurrence) :
    (domain% << VOcc : vp,vs~Occurrence : exists w~Instant that w <= now and
      seconds(w) = seconds(now) and (Occurs(vp,w) or Occurs(vs,w)) >>) vp vs ↔
    ∃ w : SFS.Time, w.val ≤ SFS.nowI ∧ SFS.seconds w = SFS.seconds ⟨SFS.nowI, SFS.dl_nowt⟩ ∧
      (SFS.Occurs vp w ∨ SFS.Occurs vs w) := Iff.rfl
end PortEventExamples
example (s : ℝ) : (domain% << SecondsInstant : s~Real :
    0 <= s and s <= seconds(now) implies seconds(instant(s)) = s >>) s :=
  fun h => SFS.seconds_instant (by have h0 : ((0 : ℕ) : ℝ) ≤ s := h.1; simpa using h0) h.2

-- Hoare.kerml's frames and substitution, each the Lean definition its `t=` names.
example (a : SFS.Occurrence) :
    (domain% <<Unchanged : a~Occurrence : forall o~Occurrence, g~AFeature are
      Context(o) = Context(a) and PartOf(a,o) implies
      I[[o::g,effectiveEnd(a)]] = I[[o::g,birth(a)]] >>) a ↔ SFS.Unchanged a := Iff.rfl
example (a x : SFS.Occurrence) :
    (domain% <<UnchangedExcept : a~Occurrence, x~Occurrence :
      forall o~Occurrence, g~AFeature are Context(o) = Context(a) and not (o = x or
      PartOf(o,x)) and PartOf(a,o) implies I[[o::g,effectiveEnd(a)]] = I[[o::g,birth(a)]] >>) a x ↔
      SFS.UnchangedExcept a x := Iff.rfl
example (a d : SFS.Occurrence) (f : SFS.AFeature) :
    (domain% <<Frame : a~Occurrence, d~Occurrence, f~AFeature :
      forall o~Occurrence, g~AFeature are Context(o) = Context(a) and not (o = d and g = f)
      and PartOf(a,o) implies I[[o::g,effectiveEnd(a)]] = I[[o::g,birth(a)]] >>) a d f ↔
      SFS.Frame a d f := Iff.rfl
example (Q : SFS.Condition) (a d : SFS.Occurrence) (f : SFS.AFeature) (v : SFS.Values) (t : SFS.Time) :
    (domain% <<Subst : Q~Condition, a~Occurrence, d~Occurrence, f~AFeature,
      v~Values, t~Instant : forall t2~Instant are (forall o~Occurrence, g~AFeature are
      Context(o) = Context(a) implies ((o = d and g = f) implies I[[o::g,t2]] = v) and
      (not (o = d and g = f) and PartOf(a,o) implies I[[o::g,t2]] = I[[o::g,t]])) implies Q@t2 >>)
      Q a d f v t ↔ SFS.Subst Q a d f v t := Iff.rfl
-- RunTimeServices.kerml's `OneAtATime`:  the changes of one buffer do not overlap.
example (self : SFS.Occurrence) :
    (domain% << OneAtATime : : forall a,b~Performance in changes are
      a = b or precedes(a,b) or precedes(b,a) >>) ↔ SFS.OneAtATime self := Iff.rfl
