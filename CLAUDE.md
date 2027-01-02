# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this repository is

SFS-sysml.library is a modified fork of the OMG `sysml.library` — the standard library of KerML and SysML v2
files. It adds **Supplemental Formal Semantics (SFS)**: formal, machine-checkable annotations layered onto the
standard library's informal definitions. This is a modeling library, not a software project — there is no
build, test, or lint tooling in the traditional sense.

## Repository structure

- `sysml.library/SFS library/` — the SFS-specific content (net-new
  `.kerml`/`.sysml` files: `Allen.kerml`, `Assert.sysml`, `AssertKinds.sysml`,
  `Assertion.kerml`, `Assurance.sysml`, `DispatchTriggers.kerml`, `Domain.kerml`,
  `FlatStates.sysml`, `Hoare.kerml`,
  `ItemPortInterface.sysml`, `LTL.kerml`, `Mereology.kerml`, `Regions.kerml`,
  `RunTimeServices.kerml`, `Specifications.sysml`, `Tangibility.kerml`, `UseCaseConformance.sysml`,
  `VCP.sysml`, `Verdicts.kerml`).
  `Specifications.sysml` (2026-12-20) defines `Specification`, a requirement def for a low-level
  requirement stated by its own `@Assert`: its subject is the design element that implements it
  (mostly a part or port, by its metaobject), `nlRequirement` the natural-language requirement it
  expresses, `proof` the names of the theorems that prove it, and `usedBy` those that depend on it.
  `Assurance.sysml` (2026-12-16) defines `AssuranceCase :> Cases::Case` and the TRUST-IT argument
  elements of Argevide's PREMIS (Claim, Fact, Assumption, Rationale, ArgumentationStrategy,
  Reference, Information), for assurance cases kept in step with ones authored in PREMIS.
- `AADLpp/AADLpp.sysml` (2026-11-28) is AADL++, package `'AADL++'` (short name `AADLpp`): it specializes
  `AADL.sysml` of the AADL-Library (github.com/Systems-Modeling/AADL-Library, main branch) to have
  the effect of its `multitude` branch, combined with `ItemPortInterface.sysml` (IPI) and
  `FlatStates.sysml`; a model imports `AADLpp::*` alone. Each definition specializes AADL's of the
  same name and IPI's, if any, so an AADL++ event port is an `IPI::EventPort` (VCgen,
  `SendEventPort`). Multitude's component constraints are added as `<name>PP` beside AADL's, not in
  their place: a constraint body cannot be redefined (an expression owns or inherits at most one
  result expression), so where AADL's is stricter it prevails. Port definitions are named
  `Aadlpp<name>` (`AadlppEventPort`, `'~AadlppEventPort'`) with aliases for the AADL names
  (`EventPort`, `'~EventPort'`), which models use: a port definition named as the one it
  specializes owns an implicit conjugate `'~<name>'` that Syside reports as shadowing the
  inherited one. The AADL-Library must be loaded: both `syside.toml` files `include` the local
  clone `~/git3/AADL-Library/aadl.library` (on `main`), and a model project using AADL++ needs the
  same `include` and also `include`s `AADLpp/` (`/Users/brianlarson/SFS-sysml.library/AADLpp`).
  AADL++ is not in `sysml.library/` (moved 2026-11-29): Syside's visualizer (syside-drawer) loads
  the standard library by itself, before anything `include`d, so a standard-library file
  importing the AADL-Library fails there ("No Namespace named 'AADL_Project'"), though `syside
  check` and the editor accept it.
- `PREMIS/AssurancePremis.sysml` (2026-12-28) is a looser form of `Assurance.sysml`, able to hold any
  assurance case exported from PREMIS as Simple JSON, even an unfinished one: the Guide's rules are
  completeness checks for a converter, not multiplicities. Its header lists the deliberate
  differences; in all else it is `Assurance`, so a change to one is made to the other.
  `premis-json-to-sysml2-mapping.md` has the conversion rules. It is not in `sysml.library/`: a model
  using it `include`s `PREMIS/`, and imports it or `Assurance`, not both.
- Everywhere else under `sysml.library/` (`Kernel Libraries/`, `Domain Libraries/`, `Systems Library/`) mirrors
  the upstream `Systems-Modeling/SysML-v2-Release` standard library, **with in-place SFS modifications**.
  Modified lines/blocks are marked with a `//SFS` comment (e.g. `//SFS: fundamental change of Occurrence to be
  Interval`, `//SFS new`) — grep for `//SFS` to find every place the standard library was altered and read the
  adjacent comment for the rationale.
- `.workspace.json` defines the Syside project layout: each subfolder under `Domain Libraries/` and
  `Kernel Libraries/`, plus `Systems Library/`, is its own project with a `urn:kpar:...` IRI. Use this file to
  understand which files logically group together.
- `sysml.library/.index.json` is auto-generated (280k+ lines) — never hand-edit it.
- `AGENTS.md` at the repo root duplicates most of this guidance for other coding agents; keep the two in sync
  if conventions change.

## Core convention: `@Assert` metadata

Formal annotations attach a `Domain`-logic formula string to an element via `@Assert`. The metaclasses are
defined once, in KerML, in `Assertion.kerml` — `Assertion::Assert`, `Assertion::Invariant` (which specializes
`Assert`), and `Assertion::Lean`.

**How you reach them depends on the file type:**

- **`.kerml` files** import `Assertion` directly: `private import Assertion::Assert;`
- **`.sysml` files** must go through the shim in `Assert.sysml`: `private import Assert::*;`

A `.sysml` file cannot apply `Assertion::Assert` directly. An `@X{...}` in SysML is a MetadataUsage, which
implicitly specializes `Metadata::MetadataItem`; because `Assertion::Assert` is a KerML `metaclass specializes
Metaobject` and never passes under `MetadataItem`, the usage ends up typed by *two* metaclasses and is
rejected with "Metadata feature must be typed by exactly one metaclass". `Assert.sysml` **specializes** them
— `metadata def Assert :> Assertion::Assert;` — so that `@Assert` and `@Invariant` are *the same* in a
`.sysml` file as in a `.kerml` one, not merely parallel. Being a `metadata def` is what puts them under
`MetadataItem`; specializing is what keeps them one metaclass family. Both shim bodies are empty, so `n`/`f`/`t`
are not re-declared: `@Assert{f="..."}` in `.sysml` binds `Assertion::Assert::f`, the very same Feature
`.kerml` binds, and nothing can drift. (An alias would make them literally one element, but an alias is not a
`metadata def`, so the exactly-one-metaclass failure would return — specialization is the only mechanism that
gets sameness here.) (`Assert.sysml` was deleted 2026-09-12 back when it *duplicated* `Assertion::Assert`'s
shape; it returned 2026-09-22 as this thin shim, which specializes instead of duplicating.)

Import the shim as `Assert::*`, **never** `Assert::Assert` by name — that binds the simple name `Assert` to
the metadata def and shadows the enclosing package, so a following `Assert::Invariant` fails with
"No Membership named 'Invariant' found".

`Assertion::Assert`'s shape:

```
feature n[0..1] : String;  // name
feature f[1..*] : String;  // formula(s)
feature t[0..*] : String;  // theorem name(s) attesting to this @Assert
feature k[0..1] : AssertKind;  // kind: pre, post, invariant, bound, rule, stateAssertion, 'assume', guaranty, value (AssertKinds.sysml); none = definition
```

`k` (added 2026-10-18) marks an assertion's role in a Hoare-triple proof outline (`Hoare.kerml`):
`k=AssertKind::pre`/`post` on an action usage (true when it starts / is done), `invariant`/`bound` on a
loop, `rule` for an action definition's reduction rule (`premises implies Triple(P,self,Q)`, applied
backwards, as the BLESS Proof Assistant does). An `@Assert` with no `k` is a definition, as before; on a
succession it states what is true at the time of the transition. Successions are taken to be immediate
(`Hoare::Immediate`: the later action starts at the tick `next` after the earlier one is done), so rules
crossing one (Sequence, Transition, the ifs, the while loops) have a `Carry` premise: the succession's
assertion, true when the earlier action is done, still holds when the later starts. An `if`'s `ifTest` and a
transition's `guard` are evaluated instantaneously when it starts, so the branch or accepter that follows
immediately (`HJB`) has a `CarryTest` premise instead: true when the `if`/transition starts, true when it does.
An `if` performs the branch its test selects (2026-11-11):  `IfThenSemantics`/`IfThenElseSemantics`
(Lean `SFS.IfThenSemantics`, ...) say that branch is performed, `exists t~Instant that
existsAt(thenClause,t)` (`Domain::existsAt`, SFS.mm `exists(A,t)`; then it exists at its birth,
law `ExistsAtBirth`, Lean `existsAt_birth`:  `birth` is pinned down only for an occurrence that
exists at all), starts the tick after the `if`
(`next(birth(self),birth(thenClause))`) and ends with it; the other branch never exists
(`forall t~Instant are not existsAt(elseClause,t)`), an empty `[0..1]` occurrence feature.
An action's body `first start then a1 ... then a2 then done` is proved by `Sequence`: `CarryStart`
(start to `a1`), a `Hoare::Span` from `a1` to `a2` (`SpanOne`, `SpanStep`), and `CarryDone` (`a2` to done).
A succession flow (`FlowTransferBefore`, e.g. `FlowTransferJustBefore`) has the rule `SuccessionFlow`: an
assignment of the source's output to the target's input. An outline assertion is read as a Condition
with `now` the asserted instant (Lean `cond%`): write `<<PostA : a~AFeature : I[[self::a,now]] = 5 >>`,
a numeral compared with a value set being its value set, the integer's (`SFS.numItem`, `SFS.IntItems`);
`+ - *` and `< <= > >=` on values are `IntegerFunctions.kerml`'s (`Int.add`, ..., `Int.decLt`; `/` is
not given:  on integers it is rational division), so write `2*s = N*(N+1)`, not `s = N*(N+1)/2`.  A
loop's bound is a value, written with `:=` (`<<V : n~AFeature := I[[Sum::n,now]] >>`, Lean
`measure%`).  Leave out an assertion that is just true (there is no formula `true`).
`.sysml` files that set `k` also `private import AssertKinds::*;`. Every action definition in
`Systems Library/Actions.sysml` carries its semantics and its rule, except `ForkAction`/`JoinAction`,
which have no rule of their own:  a fork and its join reduce by `Action`'s rule `ForkJoin` (2026-12-07,
Lean `triple_fork_join`, BLESS's concurrent composition `&`) when the branches are disjoint -- no
branch writes a feature, or sends via a port, that another reads, writes or sends via -- a simpler
interference-freedom than Owicki-Gries.  Disjointness discharges the carries `CarryBranch`,
`CarryFrame` and `CarryThrough` (`ReadsOnly`, `carry_of_readsOnly`).  Branches that share features
are not supported for formal verification.
A send via an event port (`sender :> IPI::EventPort`) is reduced by `SendAction`'s rule
`SendEventPort` instead of `Send` (2026-11-10):  its precondition must also imply the port's
guaranty (its `@Assert{k=AssertKind::guaranty}`s, BLESS's `M(p)`, what a receiver relies on),
named by the primitive `Hoare::EventPortAssertion(p,M)` (Lean `SFS.EventPortAssertion`).
A part's assumptions (2026-11-10), `@Assert{k=AssertKind::'assume'; ...}` on the part definition
or its ports -- quoted, `assume` being a SysML keyword -- are what it may take to be true of its
environment at every instant (VVI:  `realOf(I[[lrl::itm::value_s,now]]) >= 0`, the value at
  its port `lrl`, which `RateControl`'s guaranty discharges); VCgen lists them as
`Assume Part [n] << A >>` lines and PO.lean makes each theorem `(A) implies ((P) implies (Q))`.
FlatStates' `Timeout((n, p), d)` unfolds to `TimedOut({n, p}, d, now)`, `{a, b}` being the DSL's
set literal (2026-11-10).  `SFS.TimedOut`'s "none since" counts the events that *occurred*
(`Domain::Occurs(p,u)`, Lean `SFS.Occurs`, 2026-11-17:  an event at `p` at instant `u`, to the
microstep; `p@t` is its observation at every microstep of its seconds) after `now-d` up to and
including the dispatch instant:  an event earlier in the dispatch's own seconds restarts the timer,
but the events its effect sends, later, do not count (`timedOut_restart`, `timedOut_last`;
`timedOut_none_seconds` gives the old seconds-only reading).  A "none since" written in a formula
is still in seconds, before now's, since an event is observed at every microstep of its seconds:
VVI's `VP` says `seconds(now)-lrl < seconds(t) and seconds(t) < seconds(now)`, not the instant
interval `,,`.  To say an event occurred no later than now, use `Occurs`:  DDD's `VOCC`,
`exists w~Instant that w <= now and seconds(w) = seconds(now) and (Occurs(vp,w) or Occurs(vs,w))`,
and `SINCE_V`, which replaces BLESS's `AXIOM_A_B4_V`.
State machines for verification use `SFS library/FlatStates.sysml` (AADL/BLESS: flat states, no
entry/do/exit). An `InitialState` is entered at start (`InitialSemantics`, 2026-12-31), so a
`StateMachine` needs no `entry; then powerOn;`, which its `entryAction[0]` rules out. It has
exactly one (`initialState [1]`), which VCgen's `check_initials` checks, as Syside does not. A state usage's `@Assert{k=AssertKind::stateAssertion; ...}` is what is true of the
system at every instant that state is active (BLESS's state assertion).
A `DispatchTransition` leaving a `CompleteState` has a dispatch condition as its guard,
built from the triggers `Arrived(p)`, `Timeout((p,q), d)` and `Elapsed(transitionLinkSource, d)`
with `and`/`or` (BLESS `on dispatch p and q or timeout (p q) d`). It waits for its guard
(`TransitionPerformance::waitsForGuard`, `WaitForGuard`):  it is taken at the first instant from the
state's start (BLESS `tops`) at which a dispatch condition leaving the state holds (`Hoare::NoneSince`).
Its rule `Dispatch` (`triple_dispatch`) takes `D`, the disjunction of all those conditions. The
triggers are KerML predicates (2026-12-28), in `DispatchTriggers.kerml`, which `FlatStates` imports
publicly:  immediate, as a guard is, and evaluated at `now`. A `calc def` is a `Computation`, a
`Performance`; SysML has no notation for a function, hence the `.kerml` file. Likewise
`VerificationCases::PassIf` is a KerML function, in `Verdicts.kerml`, imported publicly. A trigger
does not take its event:  the effect does, with `accept via p`. `Arrived(p)` is BLESS's `p` (2026-11-13):
an event at `p` now, queued (`ArrivedSemantics`:  `aport@now and exists v~Item that v in
I[[aport::incomingBuffer::elements,now]]`), so a dispatch on it gives `p@now`; VVI's T4/T8
dispatch on `Arrived(s)` and take the event, `accept AadlEvent via s`, which the PA's ReduceAtomic
reduces by `Accept` (`P -> Q`; PO.lean `reduce_accept`, `AcceptEffect`, `triple_accept_effect`). An
action's frame (`Hoare::Frame`, `Unchanged`, `UnchangedExcept`) covers only what it is part of (`PartOf(a,o)`,
2026-12-31) in its context, `Hoare::Context(a)` = `a.this` -- the part owning it, else the top-level action or
state machine -- with the features they own; its own parameters and steps do change, and state machines and
actions in other parts (subparts included) may operate freely. An assignment with no target written has
`Hoare::TargetOf` it, the nearest thing around it that has the assigned feature. A buffer object is a separate occurrence: read its contents with `I[[d::f::g,t]]` (e.g.
`I[[receiver::incomingBuffer::elements,t]]`, Lean `SFS.GetIn`), since `I[[d::f,t]]` is the buffer itself. An accept
blocks:  it takes its payload with `Buffer::take`, which waits until the payload is in the buffer
(`TakeBlocks`), where `get` and `matching` return null, the empty sequence, instead of waiting. `get`, `take` and
`evict` each take out one element (`RunTimeServices::removeFirst`, `removeAt`, 2026-12-31), as a queue may hold
the same thing twice; `SequenceFunctions::excluding`, and so `remove`, leaves out every equal one. The changes
of one buffer do not overlap (`OneAtATime`): of two at once, one waits for the other. A send's
`receiver` is `[0..1]` (2027-01-01). A send via one of the part's own ports (`Hoare::OwnPort`, primitive:  a
port of the part, or of an action around the send, a feature group's member included, not a subpart's) names no receiver, since the part does
not know who receives, if anyone does: it only loads the port's `outgoingBuffer`, and is done then
(`SendViaPortSemantics`). What is sent must be `Tangibility::Physical` or `Virtual`: of a virtual thing a send sends a copy
(`SendPerformance::sent`), and a physical thing has one `holder` at each instant, handed over (`HandOver`) from
the part to the buffer to the transfer to the buffer to the part that accepts it. Each interface leaving the port, none or many, moves every payload loaded with a
message of its own (`IPI::MessageInterface`: `move : MessageTransfer[0..*]`, between the ports, not their
items), starting at the next tick, and `IPI::Forward`, given a port, sends on what arrives there. A data port is
read, not accepted via, so a `DataConnection` instead sets the value of the target's item to the source's after
each send, and a data port's delegations are bindings: the two ports have one item, and nothing is forwarded. Any other
send names a receiver (`SendReceiverSemantics`); VCgen's `check_sends` fails on one that does neither, or both.
A flow with ends of its own is a `Flow` even if typed `Message`, so a connection's message is not written as
one. Only transfers that are not `FlowTransfer`s (sends,
message connections, change signals) go through the buffers; a flow goes from the source's output
feature to the target's input feature (`FlowPickUp`, `FlowDropOff`). Each rule's `t=` names the soundness
theorem in `Lean4SFS/SFS.lean` ("Hoare triples over timelines"), and each semantics `@Assert`'s
`t=` the Lean definition of the same name, which the rule takes as a hypothesis (every action
definition's, since 2026-11-11; Assert.lean checks each formula elaborates to it). A loop's `k=bound` is a `Hoare::Measure`
(natural number per instant) that every iteration decreases (`Variant`); `WhileLoopTotal` then gives
total correctness (`TotalTriple`: the loop ends and Q holds). In those formulas every assertion
(`P`, `Q`, guards, invariants) is a header parameter `~Condition` -- a bare name used as a proposition is
not auto-bound. A feature name inside `I[[d::f,t]]` (or `I[[d::f::g,t]]`) need not be declared: it
auto-binds as an `AFeature` (2026-11-04; before, it had to be declared `f~AFeature`, which in a
callable assertion would make it a formal parameter), and never resolves to a Lean name
(`I[[self::start,now]]` is the feature `start`).
`AFeature` (`Domain.kerml`, an alias for the reflective `KerML::Core::Feature`; Lean `SFS.AFeature`)
types a header name that is a feature, a model element; `~Anything` is for a value (the buffer laws'
`v`, `sample`).  Both are `Element` in Lean, so the choice says which a name is without changing what
the formula elaborates to.  Neither says what type the feature's values have.

Applied identically in either file type:

```
@Assert{n="Get"; f="<<Get : d~Occurrence, f~AFeature, tau~Instant := I[[d::f,tau]] >>"; t="df-model";}
```

- **Always use `@Assert`** for new formal annotations. `@Invariant` (`Assertion::Invariant`, which specializes
  `Assert` and so carries the same `n`/`f`/`t`) exists and is mirrored in the shim, but has no usage inside
  this repo — its real consumers are downstream models such as `Open_PCA_from_AADL`.
- **Indexing** (2026-11-29), BLESS's arrays:  KerML's `seq#(i)`, `SequenceFunctions::'#'`
  (1-based), of an `ordered nonunique` feature's values, `I[[d::f,t]]#(i)` or
  `I[[d::f::g,t]]#(i)`, the element at position `i` (a natural number, `valNat(...)` of a value
  set) as a value set.  `Get`'s `Set Item` forgets order, so it reads `SFS.GetSeq`/`GetSeqIn`,
  primitive (`SFS.SeqFn`'s `seqAt`, law `seqAt_mem`:  each element is one of the values), and
  `SFS.seqIndex` (`seqIndex_cons`:  prepending ages each element by one).  The index tells an
  element's age:  PO-SA's HR keeps the latest first, the reading `s` periods ago at
  `heart_rate_store#(s + 1)` (BLESS's 0-based `heart_rate_store[s]`, `HRV(s)` being `(...)^(-s)`);
  SPA keeps the oldest first, the sample of age `a` at `#(OLDEST() + 1 - a)`.  VCgen translates the
  model's own `seq#(i)` so.  `size(I[[d::f,t]])` is `SequenceFunctions::size`, `List.length` of
  `GetSeq`; a decimal literal (`0.0`) is a real.  In `.sysml` the token is `#` then `(`, as KerMLExpr's.
- **Enumeration literals** (2026-12-01), BLESS's `e'l`:  a formula names literal `l` of `enum def e`
  as SysML does, `LastAction::StartPriming`, or with its package, `iPCA_Types::LastAction::StartPriming`:
  `I[[Rate_Controller::la,now]] = LastAction::StartPriming`.  It is a value set,
  `SFS.enumItem "LastAction" "StartPriming"`, the package left out (class `EnumItems`, law
  `enumItem_injective`:  distinct literals, or one name in distinct enumerations, differ), never
  auto-bound.  `I[[d::f,t]]` begins the same way:  the `dslTerm` production first checks (Lean's
  `notFollowedBy`, `!`, before consuming anything) that the names are not an `I[[...]]`'s, `d::f`
  then `,` or `]]`, or `d::f::g` then `,`.  So a literal right before a `,` or `]]` (a call's
  argument but the last) is written in parentheses, `f((LastAction::StartPriming), x)`.  The Open
  PCA Pump's Rate_Controller and Alarm_Thread compare their variables with them.
- **Port values** (2026-11-28), BLESS's `BLESS::Value` (`<< returns T := e >>`):  on a data port
  or an event data port, the value it carries is `@Assert{k=AssertKind::value; f="<< SpO2AvgValue
  : := SPO2_AVERAGE() >>";}`, a named value (as a loop's bound is), `T` the port's item's type.
  An event data port may have both a `guaranty` (out) or `'assume'` (in), a predicate about when
  an event is at it, and a `value`, what the event carries.  A value may state its type,
  `<< SPV : k~Nat returns Real := e >>` (BLESS's `returns quantity percent`; `e` is elaborated at
  the type, `(e : ℝ)`; `returns` is reserved), and a value may be conditional,
  `if φ then e1 else e2` (BLESS's `(if c then a else b)`;  `φ` any proposition, classically).
  PO-SA's package `PO` states BLESS's annex assertions as package-level `@Assert`s over
  package-level `#Ghost` attributes, global as BLESS's are, `I[[PO::SPO2,now]]`
  (`SPO2_AVERAGE()`, a `value`).
- **Compositional VCs** (2026-11-28), the SFS Proof Assistant's VCgen, for each component with
  subcomponents (BLESS's):  for each connection, the source end's guaranty or assumption implies
  the target end's (a guaranty the connected `'assume'`, and across a delegation assumption to
  assumption, guaranty to guaranty); if the target has a `value`, the source's implies it, each
  `<< V : := e >>` read as `c = e`, `c` the connection's name (a `Values: c` line, so PO.lean
  does not declare `c` an occurrence there); the subcomponents' invariants imply the
  container's.  VCgen expands each formula's calls where it is written, then in the container's
  package (BLESS's annex assertions are global:  SO's `SpO2Avg` value calls PO's
  `SPO2_AVERAGE()`); a subcomponent's
  definition becomes its usage (`I[[so::SPO2_AVERAGE,now]]`), a connected port's name the
  connection's.  BLESS's ghosts are global, but a thread's are its own, bound to its ports, and
  a container's ports read the package's (PO's, bound to nothing):  VCgen assumes (2026-11-30,
  `ghost_links`) a subcomponent's ghost named as a package ghost is it at every instant,
  `forall t~Instant are I[[ma::MOTION_ARTIFACT,t]] = I[[PO::MOTION_ARTIFACT,t]]`, and one named
  as a package value holds it, `realOf(I[[so::SPO2_AVERAGE,now]]) = SPO2_AVERAGE()`.
- **Ghost variables** (2026-11-28), BLESS's `ghost variables`:  a feature only `@Assert` formulas
  may use, marked by the keyword `#Ghost` (`Assertion::Ghost`, a metaclass restricted to features;
  `Assert.sysml`'s `metadata def Ghost`, reached by `private import Assert::*;`):
  `#Ghost attribute SPO2 : Percent = SpO2.itm.value;`, an ordinary feature of the part, read as
  any feature is, `I[[Part::SPO2,now]]`.  SysML name resolution never reads a formula (a string),
  so no visibility rule can hide a ghost from the model's own expressions, and a metadata body
  cannot declare a new feature:  the SFS Proof Assistant's VCgen rejects any guard, `if` test,
  assignment or other expression that refers to a ghost (`ghost_uses`), but one within a ghost's
  own value, which defines it.  The model's own expressions read the ports instead,
  `SpO2Avg.itm.value` (VCgen:  `I[[SpO2Avg::itm::value,now]]`), and VCgen states each ghost's
  binding (`=`, not `:=`), and any attribute's bound to a port's value (VVI's `lrl_s =
  lrl.itm.value_s`), as an `Assume`, `I[[Part::SPO2_AVERAGE,now]] =
  I[[SpO2Avg::itm::value,now]]`, which ties the formulas to the guards (PO-SA's threads).
  VCgen also assumes (2026-11-30) each Boolean attribute `true` or `false`
  (`I[[P::b,now]] = true or I[[P::b,now]] = false`:  `trueItem`/`falseItem` are two value sets,
  nothing more, so `not (b = true)` does not otherwise give `b = false`) and, of a periodic
  thread (`Dispatch_Protocol` Periodic), its inputs frozen at the dispatch (AADL's Input_Time):
  each attribute bound to in ports' values is `I[[P::f,now]] = (I[[P::f,now]])^0`, which ties a
  transition's guards and ifs to a history assertion's `x^0` (PO-SA's MA, `BAD(0)`).  Of a
  sporadic thread's inputs it assumes nothing (2027-01-01; before, that they were what they were at
  microstep 0 of now's seconds, which a data connection setting them at a later microstep makes
  false):  a part that needs its input unchanged at some time says so, as Patient_Bolus_Checker does.
  `sysml%` scopes a `#Ghost`-prefixed member as any other, but does not reject its uses.
- `@Lean` (`Assertion::Lean`, whose `l=` names a Mathlib definition) is used in Kernel Function Library
  `.kerml` files only. It is deliberately **not** mirrored in `Assert.sysml`, having no `.sysml` usage.
- **Do not** use the older `language "Domain" ...;` string-annotation style (legacy, being phased out — see
  recent commit history converting `language "Domain"` usages to `@Assert`).
- Formulas (`f=`) are plain strings using `<< >>` delimiters for the formal notation; multiple formulas or
  theorem names are given as a tuple, e.g. `t=("df-model","df-bl.nowrr")`.
- The formula language itself (`<<Name : var~Type, ... : body>>`, `I[[...]]`, `forall`/`exists`, etc.) is
  defined in `~/git4/Supplemental-Semantics/Main/Supplemental-Semantics.pdf`, Appendix J ("Domain Logic")
  and §3.13.1 ("Extending Expression for SFS").
- The `<<Name : var~Type, ... : body>>` header only needs to declare identifiers that aren't otherwise
  resolvable. An identifier already visible in the lexical scope where the `@Assert` appears — e.g. an
  `in`/`out feature` of the same (or an inherited) behavior/function the annotation is attached to — does
  **not** need to be re-listed as a formula parameter; only genuinely free variables (nothing in scope
  matches the name) need `forall`/`exists` quantification or a header declaration. Its type is inferred
  from how it is used: `location` in `Location(self) = location` becomes a `Region`, `v` in
  `v = I[[d::f,now]]` a `Set Item`. Declaring such a name anyway can *force the wrong type* — a
  `v~Anything` declaration once turned a working formula into a type error.
  In `.sysml` files, `sysml%` now gives the checker that lexical scope (2026-11-04): for each
  `@Assert`, the usages declared in the bodies enclosing it, innermost first (`SysML.lean`'s
  `metadataUsagesScoped`). A name the formula uses that one of them declares with an occurrence
  keyword (`port`, `part`, `item`, `action`, `state`, ...) is bound as an `Occurrence`
  (`Assert.lean`'s `scopeBinders`), so VVI's ports stand as conditions undeclared,
  `(n or p)@t`, in `VP`, which `VP()` brings into its callers by textual substitution. A name
  nothing declares still fails "unknown identifier". Not yet for `.kerml` (`kernel%`), the
  vacuity sweep or `domain%`, which see one formula alone; inherited members are not seen.
- **A Boolean feature used as a condition must be written `x = true`, never bare `x`.** A bare name as a
  whole proposition (`<< isInstant implies ... >>`) is not auto-bound and fails "unknown identifier" — on
  purpose. Auto-binding it was tried (2026-09-14) and reverted (2026-09-23): it read a Boolean as an
  arbitrary `Sort`, and it let a placeholder like `p1Ap2` pass silently as the identity function.
  The literals `true`/`false` denote value sets, `SFS.trueItem`/`SFS.falseItem : Set Item` — the same
  kind of thing `I[[d::f,t]]` denotes — so `x = true` types `x` as a `Set Item`, not a Lean `Bool`
  (since 2026-09-24; this is what makes `GetChangeToTrue`'s `b = true` agree with `SFS.lean`).
- **Ports and instants in formulas** (2026-11-03). Where a condition is expected -- left of `@`, or an
  operand of `and`/`or`/`not` that is not a proposition -- a port (`p~Occurrence`) is the condition that
  an event is at it (Lean `SFS.PortEvent`: a transfer to it done, or the payload of a send via it loaded,
  `SendAction`'s `SendEventSemantics`, 2026-12-31), and
  `and`/`or`/`not` on `Condition`s are pointwise, so BLESS's `(n or p)@t` is written as is. A value set
  where an instant is expected (right of `@`, or the instant of `I[[d::f,tau]]`) is the instant it holds
  (`SFS.instantOf`): a feature holding an instant selects the instant of evaluation,
  `(n or p)@I[[VVI::last_beat,now]]`, and `I[[VVI::last_beat,now]] = now` says it holds `now`
  (`SFS.ofTime`). A bare `(n or p)@last_beat` would instead bind `last_beat` as a fixed instant, which
  cannot follow the feature as it is reassigned. A value set where a real is wanted is read with
  `realOf(...)` (`SFS.realOf`, the inverse of `ofReal`, 2026-11-04): a `Real` feature in seconds takes
  part in arithmetic on seconds, `instant(seconds(now) - realOf(I[[VVI::lrl_s,now]]))`. A quantity
  (a `DurationValue`) is read the same way, `realOf(...)` its magnitude in the coherent SI unit of its
  kind (seconds, V, m³/s); VCgen converts a literal, `6 [SI::min]`, to that (`360`, 2026-12-28). In
  SysML the attribute has no unit, only a literal does. The earlier way, still VVI's, converts it in
  the model: `attribute lrl_s : Real = ConvertQuantity(lrl.itm.value, SI::s).num as Real;` (`num` is a
  `Number[1..*]`, hence the cast), and reads that attribute.
- **Calling an assertion by name** (2026-11-04). A formula may call another named assertion of the
  same declaration, `VS()` or `PACE(now)` (BLESS's assertion invocation). A call is textual
  substitution: the callee's body, parenthesized, with each formal parameter (a name declared in
  its header) replaced by the actual parameter's text, parenthesized unless it is one name or
  number. The body's other names land in the caller unchanged and are resolved there, so a
  header-less `<< VS : : s@now >>` called from a formula needs `s` declared in the caller.
  An assertion is named by its header, or by `n=` when it has none. `sysml%`/`kernel%` gather
  every named `@Assert` of the declaration being checked before checking any of them
  (`Assert.lean`'s `expandAssertCalls`, `checkAssertFormulaWith`). A formula whose body calls
  its own name (`<< PartOf : x,y~Occurrence : PartOf(x,y) >>`) states a primitive and is not
  expanded. `domain%`/`cond%` and the vacuity sweep see one formula at a time and do not expand.
  Through imports (2026-12-01):  the SFS Proof Assistant's VCgen also lets a formula call a
  labelled assertion at the level of its part's package or of a package that package imports
  (`private import iPCA_Assertions::*;`, then their public imports), as SysML resolves names;
  the part's own first, a sibling definition's not visible, library packages left out
  (`visible_defs`); the `.po` lists those called, `-- NAME:  on iPCA_Assertions, for
  Rate_Controller`.  The Open PCA Pump's iPCA_Assertions, BLESS's Assertion annex library, is
  imported where its assertions are called.  `sysml%`, which reads one file, does not yet.
  A recursive one with no `SFS.lean` declaration (2026-12-01, the Open PCA Pump's
  `PATIENT_REQUEST_NOT_TOO_SOON`) is, in `PO.lean`, an opaque name the theorem binds (`theorem
  rxo (PATIENT_REQUEST_NOT_TOO_SOON : Time → Prop) : ...`) with its defining equation a
  hypothesis (`PO.Recursive`, `Assert.lean`'s now public `callsItself`), as BLESS unfolds it;
  sound when the equation has a solution, owed once per recursive assertion, not checked by PO.lean.
  A recursion through instants strictly earlier in seconds has exactly one
  (`SFS.existsUnique_window_rec`, 2026-12-22:  a recursion on a window of earlier seconds, over
  dense time;  what starts it must start at an instant, `SFS.FromRight`); the Open PCA Pump's
  `NotTooSoon.lean` discharges it for `PATIENT_REQUEST_NOT_TOO_SOON`, for each part that assumes its equation.
- `Lean4SFS/PO.lean` (2026-11-09) turns the SFS Proof Assistant's proof obligations (`.po`, written by
  its `VCgen.py`) into Lean theorems to prove: `lake env lean --run PO.lean <dir>/VVI_0.po` writes
  `VVI_0.lean` beside it, one `theorem Name : holds (cond% << Name : decls : (P) implies (Q) >>)` per
  obligation (`PO.holds` closes the `cond%` reading over all its arguments). A `.po`'s lines are
  at most 100 columns (2026-11-29, the PA's `pofile.wrap_lines`), but an S line's action, as the
  model has it; PO.lean reads a declaration's, a comment's and a formula's continuation lines
  back joined.  The `.lean` theorems' lines are at most 120 columns (2026-11-30, PO.lean's
  `wrapFormula`:  each formula broken at its shallowest nesting, a word too long moved left);
  regenerating compares statements with whitespace collapsed, so wrapping keeps every proof.
  A transition with an effect into a state with no assertion is an obligation, `<<P>> S <<true>>`
  (2026-11-30:  its sends owe their ports' guaranties, PO-SA's `so2`), not a trivially true VC;
  its reduction's implications with Q `true` are trivially true, and PO.lean writes the triple
  as a note (module doc comment), not a theorem.
  Labelled assertions'
  calls are expanded (`expandAssertCalls`); a triple is `SFS.Triple` unfolded, `now` read as
  `birth(effect)` in P and `effectiveEnd(effect)` in Q; the part's ports and states (the `.po`'s
  `Occurrences` line) are declared `~Occurrence`. The generated files `import PO`, a `lean_lib`,
  and state `variable [PortEventFn] [ArrivalFn]` after `open SFS PO` (2026-12-09):  port events and
  arrivals are hypotheses every theorem takes, not models `SFS.lean` chooses (`portEventFn_nonempty`,
  `arrivalFn_nonempty` show their laws consistent), as do the SFS Proof Assistant's `Correct.py`/
  `Composite.py` files (its `HYPS`);
  the Proof Assistant repo is a Lake package requiring Lean4SFS by path (and sharing its
  `packagesDir`, so Mathlib is not fetched again), which is how `import PO` resolves there.
  The PA's `ReduceComposite.py` (BLESS's Reduce Composite; successions, by sequential
  composition, and ifs, by `IfThen`/`IfThenElse`, the condition read from the model through
  VCgen, 2026-11-29) writes generation n+1; a derived obligation `Name.1` has `From:`/`By:` lines,
  which PO.lean keeps in the doc comment, and is `theorem «Name.1»`. Regenerating a `.lean` keeps
  each proof whose statement is unchanged; a changed statement gets `sorry`, the old proof in a comment;
  a new generation (`VVI_2.lean`) is seeded with the previous one's proofs of unchanged statements,
  and (2026-11-30) an earlier one with the next one's.  A triple the next generation reduces (an
  obligation there `From:` it or a descendant, or a trivially true reduction reported in a
  comment `... in Name`) is a note, not a theorem:  `holds` closes over `effect`, any occurrence,
  so as a theorem it would be false; it holds of the transition's effect by the `reduce_*`
  lemmas from the next generation's obligations, as a part-level proof puts together.  So
  regenerate the last generation first, then the earlier ones; no generation has a `sorry` left
  in PO-SA, VVI or DDD.
  The PA's `ReduceAtomic.py` (2026-11-10) then reduces atomic actions' triples to implications by
  their rules -- for now `SendEventPort` (`P -> M(p)`, `P and p@now and Occurs(p,now) -> Q`:  a send's
  event occurs when it is done, 2026-11-17; VCgen lists each
  `EventPort Part::p [n] << M >>` in the `.po`) and `Assignment` (`P -> Q[f := e]`):  VVI_1.po gives VVI_2.po.
  An assignment's e beyond a name or numeral is read from the model (2026-11-29):  a real's
  `realOf(I[[P::f,now]])` is e's real; a sequence's positions are rewritten as SequenceFunctions
  has it (`(x, f)#(E)` is `if E = 1 then x else f#(E - 1)`, `SFS.seqIndex_cons`/`seqIndex_append`).
  PO-SA's effects carry proof outlines (pre/post `@Assert`s on their actions); a complete state's
  history assertion holds at its entry, so at a dispatch, a period later, VCgen reads it AGED
  (2026-11-29, each shift a period longer, below), which the outlines' first assertions restate
  (`AGED_HR`, `AV(OLDEST(), 1)`, MA's `MOINV`):  HR's and SPT's `P -> P1` are proved by
  projection (PO_1.lean), SPA's and MA's need arithmetic on the periods.
  PO.lean also proves the reductions sound (`reduce_succession`, `reduce_if_then`,
  `reduce_if_then_else` (2026-11-30, SFS's `triple_ifThen`/`triple_ifThenElse` taking ReduceComposite's
  `<<P and B>> -> <<PT>>` and `<<P and not B>> -> <<Q>>`), `reduce_send_event_port`,
  `reduce_assignment`, `triple_send_assign`, the actions' semantics as hypotheses) and that a part is
  correct when its state machine's VCs are (`machine_correct`:  `Machine`, `Run`, `VCs`, `Correct`);
  `po_apply` applies a generated theorem by unification.  The PA's `Examples/VVI/VVI.lean` proves
  `VVI.VVI_correct` from them and VVI_2.lean (2026-11-10), with no `sorry`.  A state's `dispatch`
  assertion (2026-11-30, `Machine.dispatch`, by default its assertion) is what holds when a
  transition leaving it is taken:  a complete state's history AGED, from which its VCs start; a
  run carries the assertion at entry to it, and the invariant VC is checked at entry.  PO-SA's
  `MA.lean` proves `MA.MA_correct` (MotionArtifactThread) so, from PO_2.lean:  its first `if` has
  no assertion before it, so its obligations are applied at the dispatch, where `NoneSince` holds,
  and the precondition of the branch its test selects is carried to it.  `SO.lean` proves
  `SO.SO_correct` (SupplemetalOxygenThread, whose states assert `true`) and `SO.SO_alarm`, its
  alarm's guaranty:  whenever `so2` is taken, `SUPPL_O2_ALARM()` holds when its send starts;
  `RD.lean`, `RD.RD_correct` and `RD.RD_alarm` (its send within an `if`:  `rdt1.1.1` applied at
  the dispatch, the implication test-to-alarm carried to the `if`); `HR.lean`, `HR.HR_correct`
  (HeartRateTrendThread:  `fill` and `run` histories AGED at dispatch, effects chains of
  assignments); `SPT.lean`, `SPT.SPT_correct` (SpO2TrendThread, as HR); `SPA.lean`,
  `SPA.SPA_correct` (SpO2AverageThread:  SpAt4's `if` with no assertion before it, whose branches
  both give the next assertion at the dispatch); `ICEpo.lean`, PO-SA's components with
  subcomponents (`ICEpoSystem_correct`, ..., `ICEpoApp_correct`), as PO.lean's `Composite`
  (2026-11-30):  connections, each with the type of the value it carries, its source and target
  ends' assertions; `Composite.VCs`, each source's implies its target's; `composite_correct`,
  whatever a source end asserts, its target end may rely on; `Alarms.lean` (2026-11-30), the
  alarms end to end (`SO_reaches_UI`, `RD_reaches_UI`, `MA_reaches_UI`):  each thread's alarm
  theorem (`SO_alarm`, `RD_alarm`, `MA_alarm`) then each component's correctness, thread group
  to UI process, given `Wiring` (each component's `Env` reads the same package ghosts, and a
  thread's features are the thread group's through its usage, `ea.so = eso.part`):  when the
  send starts, what the UI thread assumes of its alarm port holds; and `SO_delivered`,
  `RD_delivered`, `MA_delivered`:  the alarm arrives at the UI thread's port no earlier than
  it was sent, given `Path`, the model's four connections along it as IPI's event connections
  (below); `WholeSystem.lean` (2026-11-30), `ICEpo_correct`:  the system is correct
  (`Correct`:  the six threads, the four components with subcomponents, the three alarms
  delivered) for any `Model` (each part's `Env`, `Wiring`, the alarms' `Path`s).  The device
  and the UI thread have no behavior:  their guaranties and assumptions are relied on.
  `po_apply`/`po_conclude` try up to
  40 binders (the dispatch obligations bind the state's occurrence too).  A part-level proof's
  conditions are the forms `cond%` elaborates its formulas to:  HR's and SPT's are read from
  PO_2.lean's theorems (`#check` with `pp.numericTypes`, `open Classical` for their `if`s'
  decidability).
  `po_conclude h hA` applies an obligation whose `P` is `true`, `(A) implies (Q)`.
- Run the vacuity sweep after changing formulas or the DSL:  `python3 -B tools/vacuity-sweep.py` in the SFS
  Proof Assistant (a clone beside this one), which reads this library. It classifies every `@Assert`
  by what it elaborates to and exits non-zero if any formula type-checks without being a proposition — a
  failure `lake build` and `#check` both accept silently.

## Other domain conventions

- `Domain::Instant` is a world of the modal logic, where `I[[d::f,t]]` is evaluated -- **not** a
  `Real` (2026-11-04; it specialized `Real` from 2026-10-19). Its time is `seconds(t)`, a real number of
  seconds since start-of-operation, and `instant(s)` is the instant `s` seconds after `start`
  (`Domain::start = instant(0.0)`, `seconds(start) = 0`); `instant(s)` is meant only for
  `0.0 <= s <= seconds(now)`, so a formula using it says so. Time is **superdense** (2026-11-09):
  several instants share the same seconds, told apart by `microstep(t)` (a `Natural`), and
  `instant(s)` is the first of them, microstep 0. Real time advances only while waiting -- a
  `DispatchTransition` waiting in a `CompleteState` for its guard, an accept waiting for its
  payload; a transition's actions and the execution states it passes through take microsteps at
  the same seconds (negligible time: BLESS's `now` does not change during a transition):
  `FlatStates`' `Transition`, `DispatchTransition` and `ExecutionState` assert `Negligible(self)`
  (`Hoare::Negligible`: `seconds(birth(a)) = seconds(effectiveEnd(a))`), and `NegligibleWithin`/
  `NegligibleStep` (Lean `negligible_within`/`negligible_step`) put an effect's subactions and the
  immediate successions between them at the same seconds. Entering the target state is a
  microstep too: both transition kinds assert `EntrySemantics: Microstep(self, transitionLinkTarget)`
  (`Hoare::Microstep(a,b)`: `seconds(effectiveEnd(a)) = seconds(birth(b))`), `transitionLinkTarget`
  being `ref transitionLinkTarget : Domain::Successive[0..1] = transitionLink.laterOccurrence`
  (typed as `laterOccurrence` is; `Occurrence` or `StateAction` fail to conform). The successions
  in a transition's `do action` are immediate, as if typed `HJB`: both transition kinds assert
  `EffectImmediateSemantics: forall a,b~Occurrence are HasSuccession(effect,a,b) implies
  Immediate(a,b)` (Lean `EffectImmediate`), `Hoare::HasSuccession(s,a,b)` being primitive (Lean
  `SFS.HasSuccession`, like `PortEvent`): `s` owns a succession `first a then b`, law
  `HasSuccessionPrecedes`. So a `do action` is written short form, `first start; then send ...;
  then assign ...; then done;` -- a short-form `then` cannot be typed `HJB`, and
  `succession : HJB first start;` is a syntax error (a typed succession needs both ends, and its
  type is not passed on to later `then`s). `Domain::Arrives(p,t)` (Lean `SFS.Arrives`, primitive like
  `PortEvent`) is an input from outside the part reaching port `p` at `t`, with law `ArrivesPortEvent`
  (`p@t`), at any microstep (2027-01-01; before, only at microstep 0, which an event forwarded at a
  container's port is not):  one that arrives during a transition waits in the port's buffer until the thread
  dispatches. What enters the system from outside does so at microstep 0. Transfers within a part (a flow inside an effect) are not arrivals. IPI's event
  connections (2026-11-30, `ItemPortInterface.sysml`'s `@Assert`s, Lean
  `SFS.EventConnectionSemantics`, `EventConnectionOutSemantics`, `EventConnectionInSemantics`,
  Assert.lean checking each formula elaborates to it) say what their `move`s do with an event:  an
  `EventConnection` (an out port to another part's in port), each event occurring at its source
  arrives at its target no earlier, `exists u~Instant that t <= u and Arrives(target,u)`; a
  delegation out (`EventConnectionOut`) carries `Occurs`, a delegation in (`EventConnectionIn`)
  `Arrives`, no earlier, at the same seconds, as a `Forward` takes microsteps (`eventConnection_delivers`
  and the two's `trans` chain them).  Not derived from the
  model:  a proof takes each connection it relies on as a hypothesis. A value set holds only an instant's seconds
  (`I[[VVI::last_beat,now]] = now` compares seconds; `instantOf` reads it back at microstep 0),
  and a port event is observed at its seconds, whatever the microstep (`portEvent_seconds`), so
  `n@I[[VVI::last_beat,now]]` holds after `send ... via n; then assign last_beat := ...`.
  `<`/`<=` compare instants: fewer seconds is earlier (`SecondsOrder`), at the same seconds the
  smaller microstep (`MicrostepOrder`), and `t1 <= t2` gives only `seconds(t1) <= seconds(t2)`
  (`SecondsMono`). Arithmetic is on seconds: `seconds(now) - seconds(I[[VVI::last_beat,now]]) >= lrl`,
  `(n or p)@instant(seconds(now) - lrl)`, `Triggers::TriggerAfter`'s
  `seconds(clock.currentTime) + ConvertQuantity(delay, SI::s).num`, `Clocks::DurationOf`'s
  `seconds(o.endShot) - seconds(o.startShot)`. Lean4SFS: `SFS.Time` (a point of `TIME = [0, now]`
  in `SFS.Instant := ℝ ×ₗ ℕ`, seconds and microstep, lexicographic; it was `ℝ` until 2026-11-09),
  `SFS.start`, `SFS.seconds`, `SFS.microstep`, `SFS.instant`, laws `seconds_start`,
  `instant_seconds` (only at microstep 0), `microstep_instant`, `seconds_instant`, `seconds_lt`
  (one way now), `seconds_le_of_le`, `lt_iff_microstep`. `^.` shifts seconds, keeping the
  microstep (`SFS.shiftI`). BLESS's `φ^n` is the DSL's `^` (2026-11-28), backward only
  (2026-11-29):  `φ^(-k)` (`k` a natural number) is `φ` at the dispatch of the period `k`
  periods before now's, `φ^0` at this period's -- `now` read as `SFS.ago Period now k`, the
  instant `(⌊seconds(now)/Period⌋ - k) * Period`, microstep 0 (`start` before
  start-of-operation), `Period` the feature of that name in scope (an AADL thread's, bound as
  `shifted...by` binds it), a periodic thread being dispatched at the multiples of its period.
  `φ` is a proposition, a condition or a port; `E ^ n` is a value there.  A shift never reaches
  past now (`ago_le`):  BLESS's `φ^1` -- how BLESS, without microsteps, saw a transition's new
  values, a period later, outside the worlds `[start, now]` -- is rejected (Assert.lean's
  `shiftPeriods`), as is an integer exponent (`SSQ : x~Int ... ^(x)` became `SSQ : a~Nat
  ... ^(-a)`, of the sample's age).  Microsteps tell a transition's start from its end instead:
  its action runs at microsteps after the dispatch (`ago_dispatch`:  at a dispatch `^0` is
  now), so in its Q `I[[P::x,now]]` is x when the action is done and `I[[P::x,now]]^0` x when
  it started; no temporaries and simultaneous assignment (BLESS's `hr_nxt`, `|x' := x|`).  The
  PA's ReduceAtomic leaves a shift's operand alone (`_protect_shifts`):  it reads a dispatch,
  before any of the transition's actions.  A complete state's history assertion (one with a
  `^`) holds at its entry; at the dispatch leaving it, a period later, VCgen reads it AGED, each
  shift a period longer (`^(-k)` as `^(-(k + 1))`, `^0` as `^(-1)`, its calls expanded;
  `.po`'s `AGED(M(s))`), sound by `ago_rebase`/`aging` and the wait's frame (nothing in the
  thread runs while it waits), so it may read inputs, which arrive while the thread waits, only
  under a shift (VCgen rejects a plain read of a port's value, a ghost or `now`).  Before, a
  dispatch's precondition was M(s) as written and `P -> P1` a shift no law stated.  It also
  may stand under a quantifier (`forall j~Nat in 0 .. 10 are (P)^(-j)`), which `shifted...by`
  cannot do (its in-`TIME` hypothesis depends on `j`).  PO-SA (`~/git3/SFS/SFS
  examples/PO-SA`, the ICE pulse oximeter from BLESS-models, on AADL++) uses it.  Loops of execution states are prohibited for now (the SFS Proof
  Assistant rejects them). In formulas `start` is `SFS.start`, never
  auto-bound, and `~Real` is `ℝ`. Not `ISQSpaceTime::TimeValue` either -- an alias of `DurationValue`,
  a quantity with a unit. It is a `datatype` (2026-11-03), so an attribute may hold one
  (`attribute last_beat : Instant;`, `Clock::currentTime`, `SpatialFrames::PositionOf`'s `time`).
  A clock reads now:  `Clocks::Clock` asserts `CurrentTime: I[[self::currentTime,now]] = now`
  (2026-11-10; in seconds, as any value set holding an instant), which is why the SFS Proof
  Assistant's VCgen reads `localClock.currentTime` as `now`.
- Transfers between features/ports must remain conforming per SysML v2 §8.4.13.6 semantics (see the
  `AcceptPerformance`/`Transfers.kerml` commit history for an example of a correction here).

## Tooling (Syside)

- The library is developed and edited with **Syside** (Sensmetry). Config lives in `syside.toml` at the repo
  root.
- To use this fork's library from another Syside project, set in that project's `syside.toml`:
  `std = "/path/to/SFS-sysml.library/sysml.library"`.
- Formatting: `line-width = 100`, `tab-width = 2`, `tabs = false` (see `[format]` in `syside.toml`).
- Linting: `standard-library-package = "warning"` — expect (and ignore) this warning on every SFS-modified
  standard library file, since editing standard-library packages is exactly what this repo does.
- `.gitignore` excludes `/bin/` and `/output/` (Syside build artifacts).
- There is also an Eclipse Xtext project setup (`.project`, `sysml.library/.settings/`) for IDE use, but Syside
  is the primary tool.
