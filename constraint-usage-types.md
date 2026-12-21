# `constraint-usage-types`: a constraint usage nested in a behavior is rejected when `Evaluation` is not a `Performance`

## Summary

Syside 1.0.1 reports `constraint-usage-types` ("A constraint usage must be defined by a single
constraint definition or a KerML predicate") on every constraint usage nested in a behavior or
function — a calc, constraint, requirement, action, case or state definition — when the standard
library's `Performances::Evaluation` does not specialize `Performances::Performance`. The same
happens for `requirement-usage-types` and `viewpoint-usage-types`. Syside 0.10.3 accepts the same
models.

The usage's only predicate is `Constraints::ConstraintCheck`. The second type the check objects to,
`Performances::Performance`, comes from the implicit subsetting of `Performance::subperformances`
that Syside adds to a composite step owned by a behavior. We ask for that type not to count against
the constraint usage, or for a way to set the diagnostic's severity.

## Environment

- Syside 1.0.1 (VS Code extension `sensmetry.syside-1.0.1`, and its bundled CLI, `syside check`).
- Syside 0.10.3 (CLI) for comparison:  no diagnostics.
- Standard library:  the SFS fork of `sysml.library` (Supplemental Formal Semantics),
  `std = ".../SFS-sysml.library/sysml.library"` in `syside.toml`.  In it,

  ```
  //SFS:  because Evaluation is a Function, it is immediate
  abstract function Evaluation specializes Anything { //Performance {
  ```

  An evaluation — a function's, a constraint check's — is immediate:  it takes no time, so it is
  not an occurrence over time.  Everything else about `ConstraintCheck` is as in the standard
  library (`ConstraintCheck :> BooleanEvaluation :> Evaluation`).

## Reproduction

`syside.toml`:

```toml
std = "/path/to/SFS-sysml.library/sysml.library"
```

`n.sysml`:

```sysml
package N {
  private import ScalarValues::*;
  calc def C { in x : Real; return : Real = x; assert constraint inCalc { x > 0 } }
  constraint def K { in x : Real; constraint inConstraint { x > 0 } }
  requirement def R { subject s : Real; assume constraint inReq { s > 0 } }
  action def A { in x : Real; assert constraint inAction { x > 0 } }
  state def St { attribute x : Real; assert constraint inState { x > 0 } }
  part def P { attribute x : Real; assert constraint inPart { x > 0 } }
}
```

`syside check n.sysml` (1.0.1):

```
n.sysml:3:66: error (constraint-usage-types): A constraint usage must be defined by a single constraint definition or a KerML predicate
n.sysml:4:46: error (constraint-usage-types): A constraint usage must be defined by a single constraint definition or a KerML predicate
n.sysml:5:59: error (constraint-usage-types): A constraint usage must be defined by a single constraint definition or a KerML predicate
n.sysml:6:49: error (constraint-usage-types): A constraint usage must be defined by a single constraint definition or a KerML predicate
n.sysml:7:56: error (constraint-usage-types): A constraint usage must be defined by a single constraint definition or a KerML predicate
Found 5 errors.
```

Each error's notes name the two types:

```
note: Implicit inherited typing to `ConstraintCheck` here
note: Implicit inherited unexpected typing to `Performance` here
```

`inPart` passes (the library's `Items::Item::checkedConstraints` does not subset
`ownedPerformances`).  With Syside's own standard library, where `Evaluation` specializes
`Performance`, all six pass.

Through the Python API (0.11.0), `inConstraint`'s owned subsettings are
`Constraints::constraintChecks` and `Performances::Performance::subperformances`, and its types
`ConstraintCheck`, `BooleanEvaluation`, `Evaluation`, `Anything`, `Performance`, `Occurrence`.

In the library itself the check reports 22 such errors, for example `Requirements::RequirementCheck`'s
`assumptions` and `constraints`, case objectives (`Cases.sysml`, `VerificationCases.sysml`), and the
`assert constraint` of `States::StateAction` and of `QuantityCalculations::sum`.

## Analysis

The implicit subsetting is the metamodel's (2026-07 release, from the metamodel's constraints):

> **checkStepSubperformanceSpecialization** — A Step whose owningType is a Behavior or another Step,
> and which is composite, must directly or indirectly specialize the Step
> Performances::Performance::subperformance.

`subperformances` is typed `Performance`, so the nested constraint usage is typed by both
`ConstraintCheck` and `Performance`.  With `Evaluation :> Performance`, `Performance` is a supertype
of `ConstraintCheck` and the check sees one type;  without it, two.

We acknowledge that the fork departs from KerML here:  **checkBehaviorSpecialization** — "A Behavior
must directly or indirectly specialize the base Behavior Performances::Performance from the Kernel
Semantic Library."  That is deliberate:  in SFS an evaluation is immediate, and a Performance is an
occurrence over time.

But what the metamodel asks of a constraint usage's typing is about its predicate:

> **ConstraintUsage::constraintDefinition** `[0..1]`, derived — The (single) Predicate that is the
> type of this ConstraintUsage. Nominally, this will be a ConstraintDefinition, but other kinds of
> Predicates are also allowed, to permit use of Predicates from the Kernel Model Libraries.

`Performance` is a Behavior, not a Predicate.  Among the nested usage's types there is exactly one
Predicate, `ConstraintCheck`, and its own predicate typing is unambiguous;  the extra type comes
only from a Step rule that applies to every step owned by a behavior.

## Requests

Either of these would let the SFS library and its models check cleanly:

1. **Count Predicates only.**  Determine a constraint usage's single type among its types that are
   Predicates (and, for `requirement-usage-types` and `viewpoint-usage-types`, RequirementDefinitions
   and ViewpointDefinitions), as `constraintDefinition` is described, so that a Behavior type that
   comes in through implicit step subsetting is not "unexpected".
2. **Configurable severity.**  Allow `constraint-usage-types`, `requirement-usage-types` and
   `viewpoint-usage-types` to be lowered to warnings (or off) in `syside.toml`, as `[lint]` allows
   for `standard-library-package`.  (`constraint-usage-types = "warning"` under `[lint]` has no
   effect in 1.0.1.)

Contact:  the SFS-sysml.library maintainer.
