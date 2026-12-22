/- CoreAS: KerML §8.3.3 Core **abstract syntax**, plus the stub and term-builder
helpers the concrete syntax uses (split out of `Core.lean` 2026-09-24; no `syntax`
here -- see `RootAS.lean`). -/

/-
Lean 4 formalization of the KerML (Kernel Modeling Language, OMG SysML v2 Release,
"Kernel Modeling Language v1.0 Beta 3") **Core** package's metamodel: KerML §8.2.4
"Core Concrete Syntax" and §8.3.3 "Core Abstract Syntax". Builds on `Root.lean`
(KerML §8.2.3/§8.3.2) the same way KerML's own Core package imports Root (Figure 1,
"KerML Syntax Layers").

Same scope discipline as `Root.lean` -- see that file's header for the full rationale:
`extends` mirrors the generalization hierarchy; only non-derived (stored) attributes
become fields; the containment/graph-structural attributes (`feature`,
`ownedFeatureMembership`, `inheritedMembership`, ...) are omitted; OCL constraints are
noted in prose, not encoded or proved.

**Naming note**: KerML's `Type` metaclass is renamed `KType` here -- `Type` is Lean's
own universe/keyword, and even inside a namespace a `structure Type` would shadow it
for every subsequent use of bare `Type` in this file (e.g. `axiom foo : Type`), which
is exactly the kind of silent, hard-to-diagnose collision worth avoiding outright
rather than working around locally. `FeatureDirectionKind`'s literals are similarly
renamed (`in`/`out` are Lean keywords) to `inDir`/`outDir`/`inoutDir`.

Below the abstract-syntax structures, this file also declares real `syntax`/`elab`
productions for KerML §8.2.4 "Core Concrete Syntax" -- a working parser and elaborator
for a keyword-only subset of the textual notation itself (`type A specializes B ;`,
`feature f typed by T ;`, ...), in the same house style `Assert.lean` established for the
`@Assert` formula language (`declare_syntax_cat`/`syntax ... : category` productions,
pure `MacroM (TSyntax `term)` elaborator functions, one top-level triggering `elab`).
See that section's own header comment for its scope (relationship-bearing productions
only; boolean prefix flags and name resolution are out of scope).
-/

import RootAS
import Lean
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Card

namespace KerML.Core

open KerML.Root
open Lean

/-- KerML §8.3.3.1.8 `KType` (KerML's `Type`; see file header for the rename).
"The basic structural framework for the KerML model, in terms of Namespaces of
Features whose values may be classified by Types." `isAbstract`: instances must also
instantiate a specialized `KType`. `isSufficient`: whether meeting this `KType`'s
classification conditions is *sufficient* for classification (not just necessary).
Constraint (not encoded): every `KType` must (directly or indirectly) specialize
`Base::Anything`. Derived attributes omitted per the file header: `feature`,
`featureMembership`, `inheritedMembership`, `multiplicity`, `isConjugated`,
`ownedSpecialization`, `ownedConjugator`, `unioningType`/`intersectingType`/
`differencingType`, `endFeature`, `input`/`output`, ... -/
structure KType extends Namespace where
  isAbstract : Bool := false
  isSufficient : Bool := false
  deriving Repr

/-- KerML §8.3.3.2.2 `Classifier`. "A `KType` whose instances are classified by how
they relate to instances of other `Classifiers`, via their `Features`, along with
whichever additional instances the `Classifier` may directly specify." A `Classifier`
that specializes a `Feature` cannot classify anything (constraint, not encoded).
`ownedSubclassification` is derived, so no extra fields beyond `KType`'s. -/
structure Classifier extends KType where
  deriving Repr

/-- KerML §8.3.3.1.5 `FeatureDirectionKind`: whether a `Feature` used as a parameter
is an input (`inDir`), output (`outDir`), or both (`inoutDir`). See file header for
the `in`/`out`/`inout` → `inDir`/`outDir`/`inoutDir` keyword-avoiding rename. -/
inductive FeatureDirectionKind
  | inDir | outDir | inoutDir
  deriving DecidableEq, Repr

/-- KerML §8.3.3.3.3 `Feature`. "A kind of `KType` whose instances are values that
are assigned to it in the context of instances of its `featuringType`(s)." Non-derived
attributes only (see file header) -- `type`, `chainingFeature`, `featuringType`,
`owningType`, `ownedTyping`/`ownedSubsetting`/`ownedRedefinition`/
`ownedReferenceSubsetting`/`ownedCrossSubsetting`/`ownedFeatureChaining`/
`ownedFeatureInverting`/`ownedTypeFeaturing`, `crossFeature`, `featureTarget`,
`endOwningType`, `owningFeatureMembership` are all derived/graph-structural, omitted.
Many further constraints (e.g. every `Feature` must specialize `Base::things`; an
`isEnd` `Feature` must have multiplicity exactly 1..1 and no `direction`/`isDerived`/
`isAbstract`/`isComposite`/`isPortion`; `isVariable` requires `owningType` to
specialize `Occurrences::Occurrence`) tie into the Kernel Semantic Library and are not
encoded here. -/
structure Feature extends KType where
  direction : Option FeatureDirectionKind := none
  isComposite : Bool := false
  isConstant : Bool := false
  isDerived : Bool := false
  isEnd : Bool := false
  isOrdered : Bool := false
  isPortion : Bool := false
  isUnique : Bool := false
  /-- Whether this Feature's value can vary across snapshots of an `Occurrence`
  `owningType` (only meaningful together with `owningType` specializing
  `Occurrences::Occurrence`; see KerML §8.3.3.3.3 constraints, not encoded). -/
  isVariable : Bool := false
  deriving Repr

/-- KerML §8.3.3.1.11 `Multiplicity`: a `Feature` "whose values are the natural
number cardinalities that bound the number of values of a `Feature` typed by a
`Type` with this `Multiplicity`." Constraint (not encoded): must specialize
`Base::naturals`. No extra stored attributes beyond `Feature`'s. -/
structure Multiplicity extends Feature where
  deriving Repr

/-- KerML §8.3.3.1.7 `Specialization`. A `Relationship` asserting `specific`
(redefines `source`) is a specialization of `general` (redefines `target`) -- every
instance of `specific` is also an instance of `general`. `owningType` (derived =
`specific`, when owned) omitted. Constraint (not encoded): the `specific` `KType` of a
`Specialization` cannot be conjugated. -/
structure Specialization extends Relationship where
  specific : KType
  general : KType
  deriving Repr

/-- KerML §8.3.3.2.3 `Subclassification`, a `Specialization` between two
`Classifier`s: `subclassifier` (redefines `specific`) is a subclassifier of
`superclassifier` (redefines `general`). -/
structure Subclassification extends Specialization where
  subclassifier : Classifier
  superclassifier : Classifier
  deriving Repr

/-- KerML §8.3.3.3.7 `FeatureTyping`, a `Specialization` asserting `typedFeature`
(redefines `specific`) is typed by `type` (redefines `general`) -- i.e. `type` is one
of `typedFeature`'s types. -/
structure FeatureTyping extends Specialization where
  typedFeature : Feature
  type : KType
  deriving Repr

/-- KerML §8.3.3.3.9 `Subsetting`, a `Specialization` between two `Feature`s: every
value of `subsettingFeature` (redefines `specific`), on its domain, is a value of
`subsettedFeature` (redefines `general`). -/
structure Subsetting extends Specialization where
  subsettingFeature : Feature
  subsettedFeature : Feature
  deriving Repr

/-- KerML §8.3.3.3.6 `Redefinition`, a `Subsetting` where corresponding values must
additionally be *equal* (not just related by subsetting), enabling the redefining
`Feature` to reuse the redefined `Feature`'s name. -/
structure Redefinition extends Subsetting where
  redefiningFeature : Feature
  redefinedFeature : Feature
  deriving Repr

/-- KerML §8.3.3.3.8 `ReferenceSubsetting`: a syntactically-distinguished
`Subsetting` (same semantics as `Subsetting` generally), always owned by
`referencingFeature` (derived = `subsettingFeature`); a `Feature` has at most one
(constraint, not encoded). Used e.g. for a Connector's `relatedFeature`s. -/
structure ReferenceSubsetting extends Subsetting where
  referencedFeature : Feature
  deriving Repr

/-- KerML §8.3.3.3.2 `CrossSubsetting`: subsets an `isEnd` `Feature` to a chained
`Feature` "crossing" to another end `Feature`'s type on the same `owningType`
(requires the owning `KType` to have at least two end `Feature`s). -/
structure CrossSubsetting extends Subsetting where
  crossedFeature : Feature
  deriving Repr

/-- KerML §8.3.3.1.4 `FeatureMembership`, an `OwningMembership` whose member is a
`Feature`. If the owned `Feature` is not `isVariable`, `owningType` becomes one of its
`featuringType`s directly; if `isVariable`, it's featured by `owningType`'s
*snapshots* instead (`owningType` must specialize `Occurrences::Occurrence`,
constraint not encoded). `ownedMemberFeature`/`owningType` are derived, omitted. -/
structure FeatureMembership extends OwningMembership where
  deriving Repr

/-- KerML §8.3.3.3.4 `EndFeatureMembership`, a `FeatureMembership` whose member
`Feature` must be owned and have `isEnd = true` (constraint, not encoded; no extra
stored attributes beyond `FeatureMembership`'s). -/
structure EndFeatureMembership extends FeatureMembership where
  deriving Repr

/-- KerML §8.3.3.1.3 `Conjugation`. `conjugatedType` (redefines `source`) inherits
`originalType` (redefines `target`)'s `Feature`s with `in`/`out` directions reversed.
Constraints (not encoded): a `KType` is `conjugatedType` in at most one `Conjugation`;
a conjugated `KType` can't also be a `specific` `KType` in a `Specialization`. -/
structure Conjugation extends Relationship where
  conjugatedType : KType
  originalType : KType
  deriving Repr

/-- KerML §8.3.3.1.6 `Disjoining`: asserts `typeDisjoined` (redefines `source`) and
`disjoiningType` (redefines `target`) have disjoint (non-overlapping) instance sets. -/
structure Disjoining extends Relationship where
  typeDisjoined : KType
  disjoiningType : KType
  deriving Repr

/-- KerML §8.3.3.1.10 `Unioning`: makes `unioningType` (redefines `target`) one of
`typeUnioned` (derived = `source`, owned union member)'s `unioningType`s (a `KType`'s
instances are the union of its `unioningType`s', if any). -/
structure Unioning extends Relationship where
  unioningType : KType
  deriving Repr

/-- KerML §8.3.3.1 `Intersecting`: analogous to `Unioning`, but for set intersection
(`intersectingType` redefines `target`). -/
structure Intersecting extends Relationship where
  intersectingType : KType
  deriving Repr

/-- KerML §8.3.3.1 `Differencing`: analogous to `Unioning`, but for set difference
(`differencingType` redefines `target`; the owning `KType`'s instances are its first
`differencingType`'s instances minus the rest). -/
structure Differencing extends Relationship where
  differencingType : KType
  deriving Repr

/-- KerML §8.3.3.3.5 `FeatureChaining`: relates a `Feature` (`featureChained`, derived
= `source`, owned) to one link (`chainingFeature`, redefines `target`) of the chain of
`Feature`s that determine its value. -/
structure FeatureChaining extends Relationship where
  chainingFeature : Feature
  deriving Repr

/-- KerML §8.3.3.3.10 `FeatureInverting`: asserts `invertingFeature` (redefines
`target`) is the inverse of `featureInverted` (redefines `source`). -/
structure FeatureInverting extends Relationship where
  featureInverted : Feature
  invertingFeature : Feature
  deriving Repr

/-- KerML §8.3.3.3.11 `TypeFeaturing`: asserts `featureOfType` (redefines `source`)
is featured (usable) by instances of `featuringType` (redefines `target`). Distinct
from `FeatureTyping` above (a kind of `Specialization`) despite the similar name --
they're unrelated in the generalization hierarchy. -/
structure TypeFeaturing extends Relationship where
  featureOfType : Feature
  featuringType : KType
  deriving Repr

/-! ## SFS bridge: `Design`, `VT`, `Specializes` (`Chapter/CoreSemanticsChapter.tex`
§2.1/§2.2.1) -- moved here from `SFS.lean` 2026-08-21: unlike the Domain-logic content
that stays in `SFS.lean` (Mereology, temporal `TVal`/`TProp`, ...), these describe the
KerML *model representation* itself (which real metaclasses exist in a design, tagged
and typed against `Element`), so they belong alongside `Element`/`KType`/
`Specialization` here rather than across the import boundary. `SFS.lean`'s own
`isTypeDeclOf`/`df_types` still reference `Design`/`DesignKind`/`VT` from here (via
`open KerML.Core (...)`), since `SFS.lean` already imports `Core`; the reverse
direction is impossible (`Core.lean` cannot import `SFS.lean`: `Kernel.lean` imports
`Assert.lean` which imports `SFS.lean`, so `SFS → Core` and `Core → SFS` together would
close a cycle). -/

/-- SFS.mm `df-kind`: a set of 14 pairwise-distinct constants, one per real KerML
metaclass. The natural Lean counterpart of "these are new, pairwise-distinct atomic
constants" is an `inductive` enum (constructor-distinctness is free), not an `axiom`. -/
inductive ElementKind
  | Element | Relationship | Dependency | Feature | Classifier | DataType | Class
  | Structure | Association | Connector | Behavior | Function | Expression | Interaction
  deriving DecidableEq, Repr

/-- SFS.mm `cType`/`cDesign`, `df-type`. `df-type` went through three designs in one
session (see `[[reference_supplemental_semantics_book]]`'s and
`[[project_kerml_metamodel_lean]]`'s memory for the full history): an opaque `Denote`
function (rejected, still just a stand-in); a `Design : Set (DesignKind × ID × Set
KElement)` triple tying KerML text to `df-rep`'s own shape (an improvement, but `ID`
was still a bare, structurally-arbitrary string, not connected to anything KerML's own
grammar actually populates); and now, with `Element` available, this **full
replacement**: `Design` holds real `Element` values, whose `declaredName` field is
populated directly by KerML's own `Identification` concrete-syntax rule
(`TypeDeclaration → declaredName = NAME`) -- so "type A" can now be read as
`SFS.isTypeDeclOf A e` for a real `e : Element`, not an arbitrary tag. `DesignKind` is
a fresh sum type (not `ElementKind`) because a `Design` triple's kind slot must hold
*either* one of `ElementKind`'s 14 tags *or* `Type`, and `Type` is deliberately excluded
from `ElementKind` itself (matching the book's own KerML §8.4.3.2 distinction).

Unlike SFS.mm's own `df-type`, which has to separately assert `C e. _V` (a genuine set,
not an undefined/proper-class value -- not automatic in ZFC) given the triple-membership
premise, **no such assertion is needed or possible here**: `Set Element` already
guarantees `C` is a real value for every triple in `Design` -- there is no "proper
class" for `Design`'s membership type to accidentally admit. -/
inductive DesignKind
  | ofElementKind (k : ElementKind)
  | type

/-- `Chapter/CoreSemanticsChapter.tex` §2.2.3 `df-cardinality`: `#` is literal notation
for `Set.ncard` (Mathlib's own finite-set cardinality) -- a genuine `def`, no axiom
needed. Moved ahead of `CoreDesignModel` below (from its original position, which was
after some of the axioms that now cite it as part of a class field's type) -- a
straightforward forward-reference fix, no content change. -/
noncomputable def cardElem (A : Set Element) : ℕ := A.ncard

/-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-co`: composition of two relations. A
genuine `def`, no axiom needed. Moved ahead of `CoreDesignModel` for the same
forward-reference reason as `cardElem` above (`df_featurechaining`'s field type cites
it). -/
def relCompose (A B : Set (Element × Element)) : Set (Element × Element) :=
  {p : Element × Element | ∃ z, (p.1, z) ∈ B ∧ (z, p.2) ∈ A}

/-! ## Kuratowski pairing (2026-08-26: proved, not axiomatized -- see the doc comment
on `encodePair` below for the construction, and `CoreDesignModel`'s own doc comment
further down for why this one needed separate treatment from that class's `Design :=
∅` trick) -/

/-- Gödel-style injective encoding of `List ℕ` into `ℕ`, via `Nat.pair` (Mathlib's own
`ℕ × ℕ ≃ ℕ`; `Nat.pair_eq_pair` gives the injectivity this is built on). `0` is
reserved for `[]`; `x :: xs` maps to `Nat.pair (x + 1) (encode xs)`, which is always
`≥ 1` (checked directly against `Nat.pair`'s own `if`-definition), keeping that case
disjoint from `[]`'s `0`. -/
private def encodeNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair (x + 1) (encodeNatList xs)

private theorem encodeNatList_pos (x : ℕ) (xs : List ℕ) : 0 < encodeNatList (x :: xs) := by
  show 0 < Nat.pair (x + 1) (encodeNatList xs)
  unfold Nat.pair
  split <;> omega

private theorem encodeNatList_inj :
    ∀ {l1 l2 : List ℕ}, encodeNatList l1 = encodeNatList l2 → l1 = l2
  | [], [], _ => rfl
  | [], y :: ys, h => absurd h.symm (encodeNatList_pos y ys).ne'
  | x :: xs, [], h => absurd h (encodeNatList_pos x xs).ne'
  | x :: xs, y :: ys, h => by
      obtain ⟨hx1, hxs⟩ := Nat.pair_eq_pair.mp h
      have hx : x = y := by omega
      rw [hx, encodeNatList_inj hxs]

/-- `List.map` of an injective function is injective on lists -- a self-contained
induction rather than a search for the exact Mathlib combinator name, reused below for
both `List Char` (via `charToNat`) and `List String` (via `stringToNat`). -/
private theorem list_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l1 l2 : List α}, l1.map f = l2.map f → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf a b h.1, list_map_inj hf h.2]

/-- A `Char`'s underlying `UInt32` codepoint, as a `ℕ` -- injective via `Char.ext`
(`Char.val` injective) and `UInt32.toNat_inj` (both core-Lean facts, no Mathlib
dependency). -/
private def charToNat (c : Char) : ℕ := c.val.toNat

private theorem charToNat_inj {c d : Char} (h : charToNat c = charToNat d) : c = d :=
  Char.ext (UInt32.toNat_inj.mp h)

/-- `List Char`, Gödel-encoded via `encodeNatList` over `charToNat`-mapped codepoints. -/
private def listCharToNat (l : List Char) : ℕ := encodeNatList (l.map charToNat)

private theorem listCharToNat_inj {l1 l2 : List Char} (h : listCharToNat l1 = listCharToNat l2) :
    l1 = l2 :=
  list_map_inj (fun _ _ => charToNat_inj) (encodeNatList_inj h)

/-- `String`, via `String.toList` (core Lean's own `String.toList_inj` gives that this
is injective) composed with `listCharToNat`. -/
private def stringToNat (s : String) : ℕ := listCharToNat s.toList

private theorem stringToNat_inj {s t : String} (h : stringToNat s = stringToNat t) : s = t :=
  String.toList_inj.mp (listCharToNat_inj h)

/-- `Option String`: `none ↦ 0`, `some s ↦ stringToNat s + 1` -- the `+1` keeps `some`
disjoint from `none`'s `0` regardless of what `stringToNat s` is. -/
private def optionStringToNat : Option String → ℕ
  | none => 0
  | some s => stringToNat s + 1

private theorem optionStringToNat_inj {o1 o2 : Option String}
    (h : optionStringToNat o1 = optionStringToNat o2) : o1 = o2 := by
  match o1, o2, h with
  | none, none, _ => rfl
  | none, some s, h => simp [optionStringToNat] at h
  | some s, none, h => simp [optionStringToNat] at h
  | some s, some t, h =>
      have heq : stringToNat s = stringToNat t := by simp only [optionStringToNat] at h; omega
      rw [stringToNat_inj heq]

/-- `List String`, Gödel-encoded via `encodeNatList` over `stringToNat`-mapped
elements -- same construction as `listCharToNat` above, one level up. -/
private def listStringToNat (l : List String) : ℕ := encodeNatList (l.map stringToNat)

private theorem listStringToNat_inj {l1 l2 : List String}
    (h : listStringToNat l1 = listStringToNat l2) : l1 = l2 :=
  list_map_inj (fun _ _ => stringToNat_inj) (encodeNatList_inj h)

/-- `Element`'s own 4 fields (`elementId : String`, `aliasIds : List String`,
`declaredName`/`declaredShortName : Option String`), folded into one `ℕ` via nested
`Nat.pair`. -/
private def elementToNat (e : Element) : ℕ :=
  Nat.pair (stringToNat e.elementId)
    (Nat.pair (listStringToNat e.aliasIds)
      (Nat.pair (optionStringToNat e.declaredName) (optionStringToNat e.declaredShortName)))

private theorem elementToNat_inj {a b : Element} (h : elementToNat a = elementToNat b) :
    a = b := by
  unfold elementToNat at h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.mp h2
  obtain ⟨h5, h6⟩ := Nat.pair_eq_pair.mp h4
  have e1 := stringToNat_inj h1
  have e2 := listStringToNat_inj h3
  have e3 := optionStringToNat_inj h5
  have e4 := optionStringToNat_inj h6
  obtain ⟨ida, ala, dna, dsa⟩ := a
  obtain ⟨idb, alb, dnb, dsb⟩ := b
  simp_all

/-- Kuratowski-style pairing, encoding an ordered pair of `Element`s as a single
`Element`. Needed because features can have features (`df-featureoffeature`), whose
own domain is itself a relation of pairs, and so on to unbounded nesting depth --
without a uniform way to fold a pair back into a plain `Element`, each nesting level
would need its own primitive.

**Proved, not axiomatized (2026-08-26)**: `Element`'s own fields are all built from
`String`/`List`/`Option`, every one of which admits an injection into `ℕ` (`String`
via `Char`'s `UInt32` codepoint and a Gödel `List ℕ → ℕ` encoding; `List`/`Option`
generically over an already-injective element type) -- so `Element` itself injects
into `ℕ` (`elementToNat` above), and `Nat.pair`/`Nat.pair_eq_pair` (Mathlib's own
`ℕ × ℕ ≃ ℕ`) gives an injective pairing *of naturals*. The only remaining step is
folding that single resulting `ℕ` back into an `Element` -- done via `aliasIds :=
List.replicate n ""`, injective in `n` via `List.length` alone, avoiding any need to
encode the result as a `String` in turn. This is the one axiom in the survey's
category-4 list (`no_interpenetration`, `hasFirstInstant`, `finitePartition` in
`SFS.lean`, a theorem since 2026-12-22, and `df_types`'s whole `Design`/`VT` cluster here) that turned out to
need neither a vacuity trick nor a new modeling commitment, just a real but
self-contained cardinality argument. -/
def encodePair (a b : Element) : Element :=
  { elementId := "", aliasIds := List.replicate (Nat.pair (elementToNat a) (elementToNat b)) "",
    declaredName := none, declaredShortName := none }

theorem encodePair_inj {a b c d : Element} (h : encodePair a b = encodePair c d) :
    a = c ∧ b = d := by
  have haliases := congrArg Element.aliasIds h
  simp only [encodePair] at haliases
  have hlen := congrArg List.length haliases
  simp only [List.length_replicate] at hlen
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hlen
  exact ⟨elementToNat_inj h1, elementToNat_inj h2⟩

/-- `Chapter/KerMLTypeInferencing.tex` §4.4 `REPL`'s own `T(f ↓ g)` (`T` with feature
label `f` replaced by `g`): a fresh `Element` naming the relabeled type, built by
nesting `encodePair` twice (`(T, f), g`) rather than a new primitive -- `encodePair`
already proved injective, so this needs no axiom of its own either. Its semantic
content (that relabeling doesn't change which elements are instances) is `df_relabel`
below, not this `def`, which is pure naming. -/
def relabel (T f g : Element) : Element := encodePair (encodePair T f) g

/-- `Chapter/KerMLTypeInferencing.tex` §4.8 `CONTRA`'s own `I → R` (an expression or
function type with input `I` and result `R`): a fresh `Element` naming the arrow
type, built from `encodePair` rather than a new primitive, same treatment as
`relabel` above. Its semantic content (contravariant specialization) is `CONTRA`
itself, a field of `CoreDesignModel` below, not this `def`, which is pure naming. -/
def arrow (I R : Element) : Element := encodePair I R

/-- **Class-based (2026-08-26, at direct request, following a full audit of this
section's ~45-axiom cluster): `Design`/`VT`/`Specializes`/`Unions`/`Intersects`/
`Differences`/`Disjoint`/`TypeMultiplicityExact`/`TypeMultiplicityRange`/`VF`/
`FeatureContent`/`FeaturedByDecl`/`DomainlessDecl`/`FeatureMemberOf`/
`OwnedFeatureTypedBy`(+`Exact`/`Star`/`Range`/`RangeStar`)/`MemberOf`/
`OwnedFeatures`/`OrderedOn`/`OrderedDecl`/`ChainsDecl`/`VC` bundled together with
every `df_*` constraint that ties them to `Design` (`df_specializes` through
`df_typebody`, `df_classifier`, `df_classifier2`) -- one class, not one axiom
per primitive/constraint, because almost every constraint here shares the same
hypothesis shape: `(DesignKind._, _, _) ∈ Design` (or `FeatureContent _ _`, for
`df_featurechaining`). That means a single global witness discharges essentially
the whole cluster at once: `Design := ∅` and `FeatureContent := fun _ _ => False`
make every one of those hypotheses unconstructible, so every constraint holds
*vacuously* -- checked individually for each of the ~19 constraints below, not
assumed from the shape alone. `df_types` itself (`SFS.mm`'s `df-types`, previously
a separate `SFS.lean` axiom referencing `Design`/`VT` from here) is folded in as
this class's own field, since it needs exactly the same treatment as `df_feature`/
`df_classifier` and there is no way to eliminate it in isolation -- `Design`/`VT`
are shared, load-bearing primitives for the whole cluster, not private to
`df_types`.

**Not eliminated by this same trick, left as separate axioms above (`encodePair`/
`encodePair_inj`)**: whether `Element` admits an injective self-pairing is an
independent question about `Element`'s own cardinality, unrelated to `Design`.

**`Nonempty`/`Classical.choice` instead of `∃`/`Classical.choose`**: at this scale
(~45 fields) a raw `∃`-tuple would need an unreadable `.2.2.2...`-chain to destructure;
`Nonempty CoreDesignModel` (constructed directly via one concrete `{ field := value,
... }` term) plus `Classical.choice` gives the identical opacity guarantee -- neither
adds a new axiom (`Classical.choice` is already one of Lean's standard axioms, already
present in every `#print axioms` list in this project) -- with ordinary named-field
syntax instead. -/
class CoreDesignModel where
  Design : Set (DesignKind × Element × Set Element)
  /-- SFS.mm `cVT`: `V_T`, the set of all Types in the design (KerML Core Semantics
  §2.1.1's vocabulary triple `⟨V_T,V_C,V_F⟩`). -/
  VT : Set Element
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `specializes`. -/
  Specializes : Element → Element → Prop
  /-- `Chapter/KerMLTypeInferencing.tex` §4.9 `Matches`: the structural reuse relation
  (Abadi/Cardelli's `⩽#`), distinct from `Specializes` (their `⩽`). `Matches Z W` means
  "`Z`'s declaration reuses `W`'s owned features, each possibly redefined" -- a purely
  structural claim, carrying none of `Specializes`'s extensional weight
  (`df_specializes`'s `Ct ⊆ Cv`) on its own. Feature redefinition (`df_feature_inherit`,
  `df_feature_inherit_range_merge`, `REDEF`/`REPL`) is licensed by `Matches`, not
  `Specializes` -- `Specializes` between a redefining type and what it redefines is only
  available once `MATCH_SPEC` below discharges a real per-feature variance check, not
  merely assumed from the declaration the way `REDEF`/`REPL` did before this split. -/
  Matches : Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `unions`. -/
  Unions : Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `intersects`. -/
  Intersects : Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `differences`. -/
  Differences : Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `disjoint from`. -/
  Disjoint : Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.3 `type B[n] specializes A`. -/
  TypeMultiplicityExact : Element → ℕ → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.3 `type B[m..n] specializes A`. -/
  TypeMultiplicityRange : Element → ℕ → ℕ → Prop
  /-- SFS.mm `cVF`/`df-feature`'s own `V_F`. -/
  VF : Set Element
  /-- `Chapter/CoreSemanticsChapter.tex` §2.3 `df-featuredby`/`df-domainless`'s shared
  content primitive: a feature's denoted relation (a set of ordered pairs, not a plain
  `Set Element`, so independent of `Design`'s own triple shape). -/
  FeatureContent : Element → Set (Element × Element) → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.3 `feature x typed by Y featured by Z;`. -/
  FeaturedByDecl : Element → Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.3 `feature x typed by Y;` (no `featured by`
  clause). -/
  DomainlessDecl : Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 "Feature Member": the shared primitive
  `df-featuremember`/`df-featureoffeature`/`df-typebody` all build on. -/
  FeatureMemberOf : Element → Element → Set (Element × Element) → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type Z { feature x typed by Y; }`. -/
  OwnedFeatureTypedBy : Element → Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type Z { feature x[k] typed by Y; }`. -/
  OwnedFeatureTypedByExact : Element → Element → Element → ℕ → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type Z { feature x[*] typed by Y; }`. -/
  OwnedFeatureTypedByStar : Element → Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type Z { feature x[l..u] typed by Y; }`. -/
  OwnedFeatureTypedByRange : Element → Element → Element → ℕ → ℕ → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type Z { feature x[l..*] typed by Y; }`. -/
  OwnedFeatureTypedByRangeStar : Element → Element → Element → ℕ → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type B { member feature g typed by C
  featured by A; }` -- ordinary (non-feature) membership, distinct from
  `FeatureMemberOf`/`OwnedFeatureTypedBy`. No `df_*` axiom of its own even before this
  conversion (`df_membershipfeature` below is already a real theorem not needing one). -/
  MemberOf : Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type Z { feature x1 typed by Y1; ...;
  feature xj typed by Yj; }`, arity sidestepped via a `List`. -/
  OwnedFeatures : Element → List (Element × Element) → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 "ordered": `OrderedOn Y a b` means `a < b`
  under `Y`'s own (type-relative) ordering. No `df_*` axiom of its own (only used as a
  hypothesis inside the already-`theorem` `df_ordered` below). -/
  OrderedOn : Element → Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `type Z { feature x[*] ordered typed by
  Y; }`. No `df_*` axiom of its own, same reasoning as `OrderedOn`. -/
  OrderedDecl : Element → Element → Element → Prop
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `feature a chains b.c;`. -/
  ChainsDecl : Element → Element → Element → Prop
  /-- SFS.mm `cVC`/`df-classifier`'s own `V_C`. -/
  VC : Set Element
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `df-specializes`: a type's
  specialization implies its extension is a subset of its generalization's. -/
  df_specializes : ∀ {ts tg : Element} {Cs Cg : Set Element},
      (DesignKind.type, ts, Cs) ∈ Design → (DesignKind.type, tg, Cg) ∈ Design →
      Specializes ts tg → Cs ⊆ Cg
  /-- `Chapter/KerMLTypeInferencing.tex` §4.1 `TRANS`: specialization is transitive --
  `T :> U ∧ U :> V → T :> V`. A law about `Specializes` itself (unlike `df_specializes`,
  which is about the *extensions* `Specializes` implies), so it needs its own field
  rather than following from `df_specializes` -- `Cs ⊆ Cg` and `Cg ⊆ Ch` compose into
  `Cs ⊆ Ch` for free, but that says nothing about whether `Specializes ts th` itself
  holds, since `Specializes` is not *defined* as extension-subset here, only related to
  it by `df_specializes`'s one-way implication. -/
  TRANS : ∀ {T U V : Element}, Specializes T U → Specializes U V → Specializes T V
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `df-unions`. -/
  df_unions : ∀ {ta tb tc : Element} {Ca Cb Cc : Set Element},
      (DesignKind.type, ta, Ca) ∈ Design → (DesignKind.type, tb, Cb) ∈ Design →
      (DesignKind.type, tc, Cc) ∈ Design → Specializes ta tb → Unions ta tc →
      Ca = Cb ∪ Cc
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `df-intersects`. -/
  df_intersects : ∀ {ta tb tc : Element} {Ca Cb Cc : Set Element},
      (DesignKind.type, ta, Ca) ∈ Design → (DesignKind.type, tb, Cb) ∈ Design →
      (DesignKind.type, tc, Cc) ∈ Design → Specializes ta tb → Intersects ta tc →
      Ca = Cb ∩ Cc
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `df-differences`. -/
  df_differences : ∀ {ta tb tc : Element} {Ca Cb Cc : Set Element},
      (DesignKind.type, ta, Ca) ∈ Design → (DesignKind.type, tb, Cb) ∈ Design →
      (DesignKind.type, tc, Cc) ∈ Design → Specializes ta tb → Differences ta tc →
      Ca = Cb \ Cc
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `df-disjoint`. -/
  df_disjoint : ∀ {ta tb tc : Element} {Ca Cb Cc : Set Element},
      (DesignKind.type, ta, Ca) ∈ Design → (DesignKind.type, tb, Cb) ∈ Design →
      (DesignKind.type, tc, Cc) ∈ Design → Specializes ta tb → Disjoint ta tc →
      Ca ⊆ Cb ∧ Ca ∩ Cc = ∅
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.3 `df-typemultiplicity`. -/
  df_typemultiplicity : ∀ {A B : Element} {Ca Cb : Set Element} {n : ℕ},
      (DesignKind.type, A, Ca) ∈ Design → (DesignKind.type, B, Cb) ∈ Design →
      Specializes B A → TypeMultiplicityExact B n →
      Cb ⊆ Ca ∧ n ≤ cardElem Ca ∧ cardElem Cb = n
  /-- `Chapter/CoreSemanticsChapter.tex` §2.2.3 `df-typemultiplicityrange`. -/
  df_typemultiplicityrange : ∀ {A B : Element} {Ca Cb : Set Element} {m n : ℕ},
      (DesignKind.type, A, Ca) ∈ Design → (DesignKind.type, B, Cb) ∈ Design →
      Specializes B A → TypeMultiplicityRange B m n →
      Cb ⊆ Ca ∧ n ≤ cardElem Ca ∧ m ≤ cardElem Cb ∧ cardElem Cb ≤ n
  /-- SFS.mm `df-types`: for every `e` declared with the bare `type` keyword, `e ∈ VT`.
  Moved here from `SFS.lean` (2026-08-26) -- see this class's own doc comment above. -/
  df_types : ∀ e : Element,
      (∃ C : Set Element, (DesignKind.type, e, C) ∈ Design) → e ∈ VT
  /-- `Chapter/CoreSemanticsChapter.tex` §2.3 `df-feature`: exact parallel of
  `df_types`, one `ElementKind` tag down. -/
  df_feature : ∀ e : Element,
      (∃ C : Set Element, (DesignKind.ofElementKind ElementKind.Feature, e, C) ∈ Design) →
      e ∈ VF
  /-- `Chapter/CoreSemanticsChapter.tex` §2.3 `df-featuredby`. -/
  df_featuredby : ∀ {x y z : Element} {Cy Cz : Set Element},
      (DesignKind.type, y, Cy) ∈ Design → (DesignKind.type, z, Cz) ∈ Design →
      FeaturedByDecl x y z → FeatureContent x {p : Element × Element | p.1 ∈ Cz ∧ p.2 ∈ Cy}
  /-- `Chapter/CoreSemanticsChapter.tex` §2.3 `df-domainless`. -/
  df_domainless : ∀ {x y : Element} {Cy : Set Element},
      (DesignKind.type, y, Cy) ∈ Design →
      DomainlessDecl x y → FeatureContent x {p : Element × Element | p.2 ∈ Cy}
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-featuremember`. -/
  df_featuremember : ∀ {Z T x Y' : Element} {Ct Cy : Set Element},
      (DesignKind.type, T, Ct) ∈ Design → (DesignKind.type, Y', Cy) ∈ Design →
      Specializes Z T → OwnedFeatureTypedBy Z x Y' →
      FeatureMemberOf Z x {p : Element × Element | p.1 ∈ Ct ∧ p.2 ∈ Cy}
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-featureoffeature`. References the
  still-standalone `encodePair` axiom above (`w`'s domain is one of `x`'s own encoded
  pairs, not a plain `Element`). -/
  df_featureoffeature : ∀ {x w Y' Z' : Element} {Cy Cz : Set Element},
      (DesignKind.type, Y', Cy) ∈ Design → (DesignKind.type, Z', Cz) ∈ Design →
      DomainlessDecl x Y' → OwnedFeatureTypedBy x w Z' →
      FeatureContent x {p : Element × Element | p.2 ∈ Cy} ∧
      FeatureMemberOf x w {q : Element × Element |
        (∃ v y, q.1 = encodePair v y ∧ y ∈ Cy) ∧ q.2 ∈ Cz}
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-fixedfeaturemultiplicity`. -/
  df_fixedfeaturemultiplicity : ∀ {Z x Y' : Element} {Cy : Set Element}
      {R : Set (Element × Element)} {k : ℕ}, (DesignKind.type, Y', Cy) ∈ Design →
      OwnedFeatureTypedByExact Z x Y' k → FeatureMemberOf Z x R →
      R.ncard = k ∧ ∀ p ∈ R, p.2 ∈ Cy
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-undefinedfeaturemultiplicity`. -/
  df_undefinedfeaturemultiplicity : ∀ {Z x Y' : Element} {Cy : Set Element}
      {R : Set (Element × Element)}, (DesignKind.type, Y', Cy) ∈ Design →
      OwnedFeatureTypedByStar Z x Y' → FeatureMemberOf Z x R → ∀ p ∈ R, p.2 ∈ Cy
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-featuremultiplicityrange`. -/
  df_featuremultiplicityrange : ∀ {Z x Y' : Element} {Cy : Set Element}
      {R : Set (Element × Element)} {l u : ℕ}, (DesignKind.type, Y', Cy) ∈ Design →
      OwnedFeatureTypedByRange Z x Y' l u → FeatureMemberOf Z x R →
      l ≤ R.ncard ∧ R.ncard ≤ u ∧ ∀ p ∈ R, p.2 ∈ Cy
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-featuremultiplicityrangestar`. -/
  df_featuremultiplicityrangestar : ∀ {Z x Y' : Element} {Cy : Set Element}
      {R : Set (Element × Element)} {l : ℕ}, (DesignKind.type, Y', Cy) ∈ Design →
      OwnedFeatureTypedByRangeStar Z x Y' l → FeatureMemberOf Z x R →
      l ≤ R.ncard ∧ ∀ p ∈ R, p.2 ∈ Cy
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-typebody`. -/
  df_typebody : ∀ {Z : Element} {feats : List (Element × Element)} {Cz : Set Element},
      (DesignKind.type, Z, Cz) ∈ Design →
      OwnedFeatures Z feats → ∀ p ∈ feats, ∃ Cy : Set Element,
        (DesignKind.type, p.2, Cy) ∈ Design ∧
        FeatureMemberOf Z p.1 {q : Element × Element | q.1 ∈ Cz ∧ q.2 ∈ Cy}
  /-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-featurechaining`. Its hypotheses are
  `FeatureContent`-shaped, not `Design`-membership-shaped, unlike every other
  constraint above -- still discharged by the same trick, via `FeatureContent`'s own
  vacuity rather than `Design`'s. -/
  df_featurechaining : ∀ {a b c : Element} {Rb Rc : Set (Element × Element)},
      FeatureContent b Rb → FeatureContent c Rc →
      ChainsDecl a b c → FeatureContent a (relCompose Rc Rb)
  /-- `Chapter/ClassifierSemantics.tex` §2.5 `df-classifier`: exact parallel of
  `df_types`/`df_feature`, one more `ElementKind` tag down. -/
  df_classifier : ∀ e : Element,
      (∃ C : Set Element, (DesignKind.ofElementKind ElementKind.Classifier, e, C) ∈ Design) →
      e ∈ VC
  /-- `Chapter/ClassifierSemantics.tex` §2.5 `df-classifier2`: every `Classifier` is
  also a `Type`. Doesn't mention `Design` at all -- the one constraint in this cluster
  not discharged by the `Design := ∅` trick, but still trivial (`VC := ∅` makes
  `VC ⊆ VT` hold for any `VT` whatsoever). -/
  df_classifier2 : VC ⊆ VT
  /-- `Chapter/KerMLTypeInferencing.tex` §4.4 `REPL`'s own semantic content: purely
  renaming a feature label doesn't change which elements are instances of a type, so
  `T(f ↓ g)` (`relabel T f g`) shares `T`'s own extension. Needed as its own field,
  same reason as `TRANS` above -- a genuine new modeling commitment about `relabel`,
  not derivable from anything already in this class. -/
  df_relabel : ∀ {T f g : Element} {Ct : Set Element},
      (DesignKind.type, T, Ct) ∈ Design → (DesignKind.type, relabel T f g, Ct) ∈ Design
  /-- `Chapter/CoreSemanticsChapter.tex` §2.1 `design-id-unique`: `df-rep`'s second
  component is a *unique* identifier. Two `Design` triples whose elements share a nonempty
  `elementId` have the same element and the same extent. Kinds may differ, since one element
  may carry one triple per kind it is (a `Classifier` also has a `type` triple, the shape
  `Specializes`' rules use). Elements with an empty `elementId` are exempt: every
  `encodePair` result (and so every `relabel`/`arrow` element) has `elementId := ""`,
  and `df_relabel` puts many of them, all distinct by `encodePair_inj`, into `Design`.
  A genuine new modeling commitment, same status as `df_relabel` -- nothing else in this
  class ties `Design` to `Element.elementId`. -/
  design_id_unique : ∀ {k k' : DesignKind} {A A' : Element} {C C' : Set Element},
      (k, A, C) ∈ Design → (k', A', C') ∈ Design →
      A.elementId ≠ "" → A.elementId = A'.elementId → A = A' ∧ C = C'
  /-- `Chapter/KerMLTypeInferencing.tex` §4.9: ordinary specialization without any
  feature redefinition is automatically a (trivial) matching relationship -- `Matches`
  only becomes strictly weaker than `Specializes` once redefinition enters the picture
  (see `MATCH_SPEC`). A genuine new modeling commitment (nothing about `Matches` being a
  fresh primitive lets this be derived), but a minimal, expected one: it's what lets
  `MULTF`/`MULTS`/`MULTM` keep feeding their existing `Specializes`-typed chains into
  `df_feature_inherit`/`df_feature_inherit_range_merge` below now that those are stated
  over `Matches`, for the ordinary (non-redefining) inheritance those rules perform. -/
  matches_of_specializes : ∀ {Z W : Element}, Specializes Z W → Matches Z W
  /-- `Chapter/KerMLTypeInferencing.tex` §4.6 `MULTF`/`MULTS`'s own semantic content:
  a directly-owned feature is inherited down every structural match -- if `Z` matches
  `W` and `W` owns feature `f` typed `X`, then `Z` owns (inherits) `f` typed `X` too.
  Every prior rule's `OwnedFeatureTypedBy` hypothesis was about a type owning its own
  feature directly (`FEAT`/`REDEF`/`REPL` all state it of the type doing the adding,
  never propagate it to a further specializer), so this is a genuine new modeling
  commitment, same status as `TRANS`/`df_relabel` above -- not derivable from anything
  already in this class. Stated over `Matches` rather than `Specializes` (as of the
  §4.9 matching split): feature inheritance is a structural fact about the declaration,
  not something that should presuppose the extensional consequence (`Specializes`) the
  declaration may or may not actually earn once redefinition is checked. -/
  df_feature_inherit : ∀ {Z W f X : Element},
      Matches Z W → OwnedFeatureTypedBy W f X → OwnedFeatureTypedBy Z f X
  /-- `Chapter/KerMLTypeInferencing.tex` §4.7 `MULTM`'s own semantic content: when the
  same feature label `f` is inherited from two different ancestors, each with a
  multiplicity given as a range (per direct request, multiplicities here are always
  ranges, not the book's fully general "single number or range" -- an exact multiplicity
  `k` is the degenerate range `[k,k]`, so this loses no generality this class already
  has), the two ranges intersect. Unlike `df_feature_inherit` above (simple
  single-path propagation), this is a genuine *merge* of two facts, not derivable from
  it -- a different new modeling commitment, same status as `TRANS`/`df_relabel`/
  `df_feature_inherit`. `max l1 l2 ≤ min u1 u2` (the intersection is nonempty) is a
  hypothesis, not something the rule derives -- matching the book's own note that an
  empty intersection must be a type error, not multiplicity `[0]`; a rule that produced
  a value regardless would be silently accepting exactly what the book says must be
  rejected. Stated over `Matches`, same reasoning as `df_feature_inherit` above. -/
  df_feature_inherit_range_merge : ∀ {Z W1 W2 f X1 X2 : Element} {l1 u1 l2 u2 : ℕ},
      Matches Z W1 → OwnedFeatureTypedByRange W1 f X1 l1 u1 →
      Matches Z W2 → OwnedFeatureTypedByRange W2 f X2 l2 u2 →
      max l1 l2 ≤ min u1 u2 →
      OwnedFeatureTypedByRange Z f X1 (max l1 l2) (min u1 u2) ∧
      OwnedFeatureTypedByRange Z f X2 (max l1 l2) (min u1 u2)
  /-- `Chapter/KerMLTypeInferencing.tex` §4.9 `MATCH_SPEC`: matching plus a *checked*
  covariant redefinition of a single feature together produce specialization -- the
  derivation missing behind `REDEF`/`REPL`'s previously-assumed `Specializes W T`
  premise. `f`/`g` may differ (covering `REPL`'s renaming case as well as `REDEF`'s
  same-name case): `Z` matches `W`, `W` owns `f` typed `V`, `Z` owns some feature `g`
  typed `X` -- if `X` specializes `V`, `Z` specializes `W`. This is a genuine new
  modeling commitment, same status as `TRANS`/`df_relabel`/`df_feature_inherit` --
  `Matches` alone carries no extensional content, so nothing about it could derive a
  `Specializes` fact without one. Its point is exactly what it rules out: a redefinition
  whose new feature type does *not* specialize the old one (a `DataValue` feature
  redefined into an unrelated `Apple`) never lets `Specializes Z W` be established via
  this route -- there is no longer any way to obtain it except by discharging this
  hypothesis for real. -/
  MATCH_SPEC : ∀ {Z W f g X V : Element},
      Matches Z W → OwnedFeatureTypedBy W f V → OwnedFeatureTypedBy Z g X →
      Specializes X V → Specializes Z W
  /-- `Chapter/KerMLTypeInferencing.tex` §4.8 `CONTRA`: specialization of arrow
  (expression/function) types is contravariant in the input, covariant in the result
  -- if `S1` specializes `T1` and `T2` specializes `S2`, then `T1 → T2` specializes
  `S1 → S2`. A genuine new modeling commitment, same status as `TRANS` above --
  `CoreDesignModel` has no notion of function/expression types otherwise, and nothing
  about plain `Specializes` on the components could ever derive a fact about
  `Specializes` on the constructed `arrow` types without one. -/
  CONTRA : ∀ {S1 T1 T2 S2 : Element},
      Specializes S1 T1 → Specializes T2 S2 → Specializes (arrow T1 T2) (arrow S1 S2)

export CoreDesignModel (Design VT Specializes Matches Unions Intersects Differences
  Disjoint TypeMultiplicityExact TypeMultiplicityRange VF FeatureContent FeaturedByDecl
  DomainlessDecl FeatureMemberOf OwnedFeatureTypedBy OwnedFeatureTypedByExact
  OwnedFeatureTypedByStar OwnedFeatureTypedByRange OwnedFeatureTypedByRangeStar
  MemberOf OwnedFeatures OrderedOn OrderedDecl ChainsDecl VC
  df_specializes TRANS df_unions df_intersects df_differences df_disjoint
  df_typemultiplicity df_typemultiplicityrange df_types df_feature df_featuredby
  df_domainless df_featuremember df_featureoffeature df_fixedfeaturemultiplicity
  df_undefinedfeaturemultiplicity df_featuremultiplicityrange
  df_featuremultiplicityrangestar df_typebody df_featurechaining df_classifier
  df_classifier2 df_relabel design_id_unique matches_of_specializes df_feature_inherit
  df_feature_inherit_range_merge MATCH_SPEC CONTRA)

/-- The consistency certificate: `Design := ∅` and `FeatureContent := fun _ _ => False`
make every `df_*` constraint field above provable by contradiction on its own
`Design`/`FeatureContent` hypothesis (checked individually per field, via `simp` on
`Set.mem_empty_iff_false` -- not assumed from the shared hypothesis shape alone); every
other primitive is left as an arbitrary trivial value of the right type (`False` for
`Prop`-valued ones, `∅` for `Set Element`-valued ones), since nothing constrains them
once their own `df_*` axiom is vacuous. `df_classifier2` (`VC ⊆ VT`) is the one field
not resting on `Design`'s vacuity -- `VC := ∅` handles it directly. This doesn't commit
the class's fields to these specific values (`coreDesignModelInstance` below goes
through `Classical.choice`, same opacity guarantee as every other model in this
project) -- it only certifies *a* model exists. -/
theorem coreDesignModel_nonempty : Nonempty CoreDesignModel :=
  ⟨{ Design := ∅
     VT := ∅
     Specializes := fun _ _ => False
     Matches := fun _ _ => False
     Unions := fun _ _ => False
     Intersects := fun _ _ => False
     Differences := fun _ _ => False
     Disjoint := fun _ _ => False
     TypeMultiplicityExact := fun _ _ => False
     TypeMultiplicityRange := fun _ _ _ => False
     VF := ∅
     FeatureContent := fun _ _ => False
     FeaturedByDecl := fun _ _ _ => False
     DomainlessDecl := fun _ _ => False
     FeatureMemberOf := fun _ _ _ => False
     OwnedFeatureTypedBy := fun _ _ _ => False
     OwnedFeatureTypedByExact := fun _ _ _ _ => False
     OwnedFeatureTypedByStar := fun _ _ _ => False
     OwnedFeatureTypedByRange := fun _ _ _ _ _ => False
     OwnedFeatureTypedByRangeStar := fun _ _ _ _ => False
     MemberOf := fun _ _ => False
     OwnedFeatures := fun _ _ => False
     OrderedOn := fun _ _ _ => False
     OrderedDecl := fun _ _ _ => False
     ChainsDecl := fun _ _ _ => False
     VC := ∅
     df_specializes := by intro _ _ _ _ hs _ _; exact absurd hs (by simp)
     TRANS := by intro _ _ _ hTU _; exact absurd hTU (by simp)
     df_unions := by intro _ _ _ _ _ _ ha _ _ _ _; exact absurd ha (by simp)
     df_intersects := by intro _ _ _ _ _ _ ha _ _ _ _; exact absurd ha (by simp)
     df_differences := by intro _ _ _ _ _ _ ha _ _ _ _; exact absurd ha (by simp)
     df_disjoint := by intro _ _ _ _ _ _ ha _ _ _ _; exact absurd ha (by simp)
     df_typemultiplicity := by intro _ _ _ _ _ hA _ _ _; exact absurd hA (by simp)
     df_typemultiplicityrange := by
       intro _ _ _ _ _ _ hA _ _ _; exact absurd hA (by simp)
     df_types := by intro _ h; obtain ⟨_, hC⟩ := h; exact absurd hC (by simp)
     df_feature := by intro _ h; obtain ⟨_, hC⟩ := h; exact absurd hC (by simp)
     df_featuredby := by intro _ _ _ _ _ hy _ _; exact absurd hy (by simp)
     df_domainless := by intro _ _ _ hy _; exact absurd hy (by simp)
     df_featuremember := by intro _ _ _ _ _ _ ht _ _ _; exact absurd ht (by simp)
     df_featureoffeature := by
       intro _ _ _ _ _ _ hy _ _ _; exact absurd hy (by simp)
     df_fixedfeaturemultiplicity := by
       intro _ _ _ _ _ _ hy _ _; exact absurd hy (by simp)
     df_undefinedfeaturemultiplicity := by
       intro _ _ _ _ _ hy _ _; exact absurd hy (by simp)
     df_featuremultiplicityrange := by
       intro _ _ _ _ _ _ _ hy _ _; exact absurd hy (by simp)
     df_featuremultiplicityrangestar := by
       intro _ _ _ _ _ _ hy _ _; exact absurd hy (by simp)
     df_typebody := by intro _ _ _ hz _; exact absurd hz (by simp)
     df_featurechaining := by intro _ _ _ _ _ hb _ _; exact hb.elim
     df_classifier := by intro _ h; obtain ⟨_, hC⟩ := h; exact absurd hC (by simp)
     df_classifier2 := Set.empty_subset _
     df_relabel := by intro _ _ _ _ h; exact absurd h (by simp)
     design_id_unique := by intro _ _ _ _ _ _ h; exact absurd h (by simp)
     matches_of_specializes := by intro _ _ h; exact absurd h (by simp)
     df_feature_inherit := by intro _ _ _ _ h _; exact absurd h (by simp)
     df_feature_inherit_range_merge := by
       intro _ _ _ _ _ _ _ _ _ _ h _ _ _ _; exact absurd h (by simp)
     MATCH_SPEC := by intro _ _ _ _ _ _ h _ _ _; exact absurd h (by simp)
     CONTRA := by intro _ _ _ _ h _; exact absurd h (by simp) }⟩

noncomputable instance coreDesignModelInstance : CoreDesignModel :=
  Classical.choice coreDesignModel_nonempty

/-- `Chapter/KerMLTypeInferencing.tex` §4.2 `SUBS`: if `a` has type `T` and `T`
specializes `V`, then `a` also has type `V` -- proved directly from `df_specializes`,
unlike `TRANS` above (which needed its own field): `df_specializes` already gives
`Ct ⊆ Cv`, and plain subset-membership (`a ∈ Ct → a ∈ Cv`) finishes it, no extra
primitive needed. -/
theorem SUBS {T V a : Element} {Ct Cv : Set Element}
    (hT : (DesignKind.type, T, Ct) ∈ Design) (hV : (DesignKind.type, V, Cv) ∈ Design)
    (hspec : Specializes T V) (ha : a ∈ Ct) : a ∈ Cv :=
  df_specializes hT hV hspec ha

/-- `Chapter/KerMLTypeInferencing.tex` §4.3 `FEAT`: if `T` specializes `U` by adding
feature `f` typed by `V`, and `a` has type `T`, then `a` also has type `U`. The
`OwnedFeatureTypedBy` hypothesis (the "adds feature `f`" half of the premise) plays no
role in this particular conclusion -- it doesn't mention `f`/`V` at all -- so `FEAT`
reduces to `SUBS` exactly, same as `REDEF` right below (though `REPL` in §4.4, whose
conclusion is parametrized by a feature-relabeling operation, genuinely does depend on
its own added feature). Kept as its own theorem, with the unused hypothesis still named
(`_hf`), to state the book's actual compound premise faithfully rather than silently
dropping to `SUBS`. -/
theorem FEAT {T U f V a : Element} {Ct Cu : Set Element}
    (hT : (DesignKind.type, T, Ct) ∈ Design) (hU : (DesignKind.type, U, Cu) ∈ Design)
    (hspec : Specializes T U) (_hf : OwnedFeatureTypedBy T f V) (ha : a ∈ Ct) : a ∈ Cu :=
  SUBS hT hU hspec ha

/-- `Chapter/KerMLTypeInferencing.tex` §4.4 `REDEF`: if `T` specializes `U` by adding
feature `f` typed by `V`, and `W` *matches* `T` by redefining feature `f` to be typed by
`X`, and `a` has type `W`, then `a` also has type `T` -- but only once `X` is checked to
specialize `V`. As of the §4.9 matching split, `Specializes W T` is no longer a premise
here: it's `MATCH_SPEC`'s conclusion, derived from `Matches W T` plus this very
`X`-specializes-`V` check, rather than assumed outright the way this rule stated it
before the split (which let a redefinition into an unrelated type, e.g. a `DataValue`
feature redefined into an `Apple`, be treated as sound merely because `Specializes W T`
was handed in for free). `T`'s own relationship to `U` remains inert for this
conclusion, same as before. -/
theorem REDEF {T U f V W X a : Element} {Ct Cu Cw : Set Element}
    (hT : (DesignKind.type, T, Ct) ∈ Design) (_hU : (DesignKind.type, U, Cu) ∈ Design)
    (hW : (DesignKind.type, W, Cw) ∈ Design)
    (_hspecTU : Specializes T U) (hfTU : OwnedFeatureTypedBy T f V)
    (hmatchWT : Matches W T) (hfWT : OwnedFeatureTypedBy W f X)
    (hspecXV : Specializes X V) (ha : a ∈ Cw) : a ∈ Ct :=
  SUBS hW hT (MATCH_SPEC hmatchWT hfTU hfWT hspecXV) ha

/-- `Chapter/KerMLTypeInferencing.tex` §4.4 `REPL`: same setup as `REDEF` (`W` matches
`T`, redefining `f`), except `W`'s own feature is labeled `g`, not `f`, and the
conclusion is about `T(f ↓ g)` (`relabel T f g`), not `T` itself -- the one rule in this
section whose conclusion genuinely depends on the redefinition, since `relabel` names a
different `Element` than `T`. `CoreDesignModel`'s `Design` triples carry no notion of
"type identity beyond extension" (nothing here distinguishes `T` from a relabeled
variant except by literally constructing a different name for it, which `relabel` does),
and `Design` is not functional on the elements `relabel` builds -- `design_id_unique` makes
it functional only for elements with a nonempty `elementId`, and every `relabel` element's is
empty -- so instead of claiming `T(f ↓ g)`'s
extension definitionally *equals* `T`'s, the conclusion pairs the same `a ∈ Ct` fact
`REDEF` proves with `df_relabel`'s own witness that `Ct` genuinely is one of
`relabel T f g`'s extensions. `MATCH_SPEC`'s `f`/`g` genuinely differing is exactly this
rule's own renaming case -- the "new feature type must specialize the old one" check
spans the rename, comparing `W`'s `g`-typed `X` against `T`'s `f`-typed `V`. -/
theorem REPL {T U f V W X g a : Element} {Ct Cu Cw : Set Element}
    (hT : (DesignKind.type, T, Ct) ∈ Design) (_hU : (DesignKind.type, U, Cu) ∈ Design)
    (hW : (DesignKind.type, W, Cw) ∈ Design)
    (_hspecTU : Specializes T U) (hfTU : OwnedFeatureTypedBy T f V)
    (hmatchWT : Matches W T) (hfWT : OwnedFeatureTypedBy W g X)
    (hspecXV : Specializes X V) (ha : a ∈ Cw) :
    a ∈ Ct ∧ (DesignKind.type, relabel T f g, Ct) ∈ Design :=
  ⟨SUBS hW hT (MATCH_SPEC hmatchWT hfTU hfWT hspecXV) ha, df_relabel hT⟩

/-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `df-multspec`, the two-generalization
case: proved directly from `df_specializes` applied to each generalization
independently. Kept alongside `df_multspec_n` below (its true n-ary generalization,
added 2026-09-09) since the book's own §2.2.1 entry already cites this exact two-`Element`
signature. -/
theorem df_multspec {ts tg th : Element} {Cs Cg Ch : Set Element}
    (hs : (DesignKind.type, ts, Cs) ∈ Design) (hg : (DesignKind.type, tg, Cg) ∈ Design)
    (hh : (DesignKind.type, th, Ch) ∈ Design)
    (hsg : Specializes ts tg) (hsh : Specializes ts th) : Cs ⊆ Cg ∩ Ch :=
  fun _ hx => ⟨df_specializes hs hg hsg hx, df_specializes hs hh hsh hx⟩

/-- `Chapter/CoreSemanticsChapter.tex` §2.2.1 `df-multspec`'s own formula already
claims full n-ary generality (`type t_s specializes t_g,...,t_j → t_s ⊆ t_g ∩ ... ∩
t_j`), but `df_multspec` above only ever implemented the two-generalization case --
this genuinely generalizes it, indexed over `Fin n` rather than a fixed pair, proved
by the identical one-line argument (`df_specializes` applied to each generalization
independently) now closed under `Set.mem_iInter` instead of manual pairing. -/
theorem df_multspec_n {n : ℕ} {ts : Element} {Cs : Set Element}
    {tg : Fin n → Element} {Cg : Fin n → Set Element}
    (hs : (DesignKind.type, ts, Cs) ∈ Design)
    (hg : ∀ i, (DesignKind.type, tg i, Cg i) ∈ Design)
    (hspec : ∀ i, Specializes ts (tg i)) :
    Cs ⊆ ⋂ i, Cg i := by
  intro x hx
  simp only [Set.mem_iInter]
  intro i
  exact df_specializes hs (hg i) (hspec i) hx

/-- `Chapter/KerMLTypeInferencing.tex` §4.5 `MULTI`: the `df_multspec`/`MULTN` pattern
restated elementwise for exactly two generalizations, matching how the book presents
`MULTI` before its own n-ary generalization `MULTN` right below. -/
theorem MULTI {T U V a : Element} {Ct Cu Cv : Set Element}
    (hT : (DesignKind.type, T, Ct) ∈ Design) (hU : (DesignKind.type, U, Cu) ∈ Design)
    (hV : (DesignKind.type, V, Cv) ∈ Design)
    (hspecU : Specializes T U) (hspecV : Specializes T V) (ha : a ∈ Ct) :
    a ∈ Cu ∧ a ∈ Cv :=
  Set.mem_inter_iff .. |>.mp (df_multspec hT hU hV hspecU hspecV ha)

/-- `Chapter/KerMLTypeInferencing.tex` §4.5 `MULTN`: if `T` specializes each of
`U_1,...,U_n` and `a` has type `T`, then `a` has each `U_i` too -- proved directly
from `df_specializes` applied pointwise, same as `df_multspec_n` (whose conclusion
this is the elementwise unfolding of, via `Set.mem_iInter`). -/
theorem MULTN {n : ℕ} {ts a : Element} {Cs : Set Element}
    {tg : Fin n → Element} {Cg : Fin n → Set Element}
    (hs : (DesignKind.type, ts, Cs) ∈ Design)
    (hg : ∀ i, (DesignKind.type, tg i, Cg i) ∈ Design)
    (hspec : ∀ i, Specializes ts (tg i)) (ha : a ∈ Cs) :
    ∀ i, a ∈ Cg i :=
  fun i => df_specializes hs (hg i) (hspec i) ha

/-- `Chapter/KerMLTypeInferencing.tex` §4.6 `MULTF`: if `T` specializes both `U1` and
`V1`, `U1` specializes `U2` adding feature `f:U3`, `V1` specializes `V2` adding feature
`g:V3`, and `f ≠ g`, then `T` specializes both `U2`/`V2` and inherits both features.
The `Specializes` half of the conclusion is two applications of `TRANS`; the feature
half is two applications of the new `df_feature_inherit`, fed via `matches_of_specializes`
(plain, non-redefining specialization is trivially a match -- see §4.9). `f ≠ g` (kept as
`_hne`, unused) plays no logical role in deriving either half individually -- it only
distinguishes this rule from `MULTS` below, which merges a *shared* label instead. -/
theorem MULTF {T U1 U2 U3 V1 V2 V3 f g : Element}
    (hspecTU1 : Specializes T U1) (hspecU1U2 : Specializes U1 U2)
    (hfU1 : OwnedFeatureTypedBy U1 f U3)
    (hspecTV1 : Specializes T V1) (hspecV1V2 : Specializes V1 V2)
    (hgV1 : OwnedFeatureTypedBy V1 g V3)
    (_hne : f ≠ g) :
    Specializes T U2 ∧ Specializes T V2 ∧
      OwnedFeatureTypedBy T f U3 ∧ OwnedFeatureTypedBy T g V3 :=
  ⟨TRANS hspecTU1 hspecU1U2, TRANS hspecTV1 hspecV1V2,
   df_feature_inherit (matches_of_specializes hspecTU1) hfU1,
   df_feature_inherit (matches_of_specializes hspecTV1) hgV1⟩

/-- `Chapter/KerMLTypeInferencing.tex` §4.6 `MULTS`: same setup as `MULTF`, except both
branches redefine the *same* label `f` -- `T` ends up inheriting `f` typed by both `U3`
and `V3` simultaneously (the multi-typing a real KerML redefinition merge produces),
proved by the identical `TRANS`/`df_feature_inherit`-via-`matches_of_specializes`
combination. -/
theorem MULTS {T U1 U2 U3 V1 V2 V3 f : Element}
    (hspecTU1 : Specializes T U1) (hspecU1U2 : Specializes U1 U2)
    (hfU1 : OwnedFeatureTypedBy U1 f U3)
    (hspecTV1 : Specializes T V1) (hspecV1V2 : Specializes V1 V2)
    (hfV1 : OwnedFeatureTypedBy V1 f V3) :
    Specializes T U2 ∧ Specializes T V2 ∧
      OwnedFeatureTypedBy T f U3 ∧ OwnedFeatureTypedBy T f V3 :=
  ⟨TRANS hspecTU1 hspecU1U2, TRANS hspecTV1 hspecV1V2,
   df_feature_inherit (matches_of_specializes hspecTU1) hfU1,
   df_feature_inherit (matches_of_specializes hspecTV1) hfV1⟩

/-- `Chapter/KerMLTypeInferencing.tex` §4.7 `MULTM`: same setup as `MULTS`, except the
inherited feature's multiplicity is a range on both branches, and the conclusion's
multiplicity is their intersection. The `Specializes`/feature-typing halves are the
same `TRANS`/`df_feature_inherit_range_merge`-via-`matches_of_specializes` combination
as `MULTS`'s; `hoverlap` is required, not derived, matching the book's own note that an
empty intersection is a type error rather than a valid conclusion. -/
theorem MULTM {T U1 U2 U3 V1 V2 V3 f : Element} {lu uu lv uv : ℕ}
    (hspecTU1 : Specializes T U1) (hspecU1U2 : Specializes U1 U2)
    (hfU1 : OwnedFeatureTypedByRange U1 f U3 lu uu)
    (hspecTV1 : Specializes T V1) (hspecV1V2 : Specializes V1 V2)
    (hfV1 : OwnedFeatureTypedByRange V1 f V3 lv uv)
    (hoverlap : max lu lv ≤ min uu uv) :
    Specializes T U2 ∧ Specializes T V2 ∧
      OwnedFeatureTypedByRange T f U3 (max lu lv) (min uu uv) ∧
      OwnedFeatureTypedByRange T f V3 (max lu lv) (min uu uv) :=
  ⟨TRANS hspecTU1 hspecU1U2, TRANS hspecTV1 hspecV1V2,
   (df_feature_inherit_range_merge (matches_of_specializes hspecTU1) hfU1
     (matches_of_specializes hspecTV1) hfV1 hoverlap).1,
   (df_feature_inherit_range_merge (matches_of_specializes hspecTU1) hfU1
     (matches_of_specializes hspecTV1) hfV1 hoverlap).2⟩

/-- `Chapter/CoreSemanticsChapter.tex` §2.4 "Feature Member" ordering: pairs sharing
the same first component are ordered by their second component's own (`Y`-relative)
order. A genuine `def`, not an axiom. -/
def PairOrderedOn (Y : Element) (p q : Element × Element) : Prop := p.1 = q.1 ∧ OrderedOn Y p.2 q.2

/-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-ordered`: free directly from
`PairOrderedOn`'s own definition. -/
theorem df_ordered {Z x Y' : Element} {R : Set (Element × Element)} {z y1 y2 : Element}
    (_hR : FeatureMemberOf Z x R) (_hDecl : OrderedDecl Z x Y')
    (_h1 : (z, y1) ∈ R) (_h2 : (z, y2) ∈ R) (hlt : OrderedOn Y' y1 y2) :
    PairOrderedOn Y' (z, y1) (z, y2) :=
  ⟨rfl, hlt⟩

/-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-specializationwithfeatures`: exactly
`df_featuremember` applied with `T := Z`. -/
theorem df_specializationwithfeatures {Z Y u B : Element} {Cz Cb : Set Element}
    (hz : (DesignKind.type, Z, Cz) ∈ Design) (hb : (DesignKind.type, B, Cb) ∈ Design)
    (hspec : Specializes Y Z) (hyu : OwnedFeatureTypedBy Y u B) :
    FeatureMemberOf Y u {p : Element × Element | p.1 ∈ Cz ∧ p.2 ∈ Cb} :=
  df_featuremember hz hb hspec hyu

/-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-membershipfeature`: exactly
`df_featuredby`'s own conclusion, applied to `g`. `MemberOf B g` is included only for
faithfulness to the concrete-syntax shape, not because the proof needs it. -/
theorem df_membershipfeature {B g C' A' : Element} {Cc Ca : Set Element}
    (hc : (DesignKind.type, C', Cc) ∈ Design) (ha : (DesignKind.type, A', Ca) ∈ Design)
    (_hmem : MemberOf B g) (hfbd : FeaturedByDecl g C' A') :
    FeatureContent g {p : Element × Element | p.1 ∈ Ca ∧ p.2 ∈ Cc} :=
  df_featuredby hc ha hfbd

/-- `Chapter/CoreSemanticsChapter.tex` §2.4 `df-featureinverting`: both halves reduce
straight to `df_featuredby`, applied twice. -/
theorem df_featureinverting {x w y z : Element} {Cy Cz : Set Element}
    (hy : (DesignKind.type, y, Cy) ∈ Design) (hz : (DesignKind.type, z, Cz) ∈ Design)
    (hxfb : FeaturedByDecl x y z) (hwfb : FeaturedByDecl w z y) :
    FeatureContent x {p : Element × Element | p.1 ∈ Cz ∧ p.2 ∈ Cy} ∧
    FeatureContent w {p : Element × Element | p.1 ∈ Cy ∧ p.2 ∈ Cz} :=
  ⟨df_featuredby hy hz hxfb, df_featuredby hz hy hwfb⟩


/-- Minimal stub values standing in for a bare identifier *reference* in the concrete
syntax below (see the scope note above: these represent something already visible in
scope, not a fresh declaration -- this project just has no symbol table to actually
resolve the reference, so the stub carries only the referenced name). -/
def mkKTypeStub (name : String) : KType := { elementId := name, declaredName := some name }
def mkClassifierStub (name : String) : Classifier := { elementId := name, declaredName := some name }
def mkFeatureStub (name : String) : Feature := { elementId := name, declaredName := some name }
/-- Like `mkFeatureStub`, but with `direction` actually set -- unlike `abstract`/
`nonunique`/etc. (parsed-but-discarded prefix flags noted throughout this file's
scope notes), `direction` is the entire point of the `in`/`out`/`inout`-prefixed
short `Feature` form below, so it's threaded through, not dropped. -/
def mkDirFeatureStub (name : String) (dir : FeatureDirectionKind) : Feature :=
  { elementId := name, declaredName := some name, direction := some dir }
/-- An anonymous `Feature` -- no declared name at all, `Regions.kerml`'s own real
`feature :>> clock = universalClock;` (redefining `FrameOfReference`'s inherited
`clock` with a different default, without a name of its own -- real KerML per
`FeatureDeclaration`'s optional `Identification`, same legitimacy as
`Kernel.lean`'s own direction-prefixed anonymous form, `mkAnonDirFeatureStub`, just
without a `direction`). `elemId` synthesized, `declaredName` genuinely `none`. -/
def mkAnonFeatureStub (elemId : String) : Feature := { elementId := elemId, declaredName := none }

/-- `.toElement` composed through each structure's `extends` chain, so every metaclass
constructed below can be placed in a single flat `List Element` result. -/
def KType.elt (t : KType) : Element := t.toNamespace.toElement
def Classifier.elt (c : Classifier) : Element := c.toKType.elt
def Feature.elt (f : Feature) : Element := f.toKType.elt
def Specialization.elt (s : Specialization) : Element := s.toRelationship.toElement
def Subclassification.elt (s : Subclassification) : Element := s.toSpecialization.elt
def FeatureTyping.elt (t : FeatureTyping) : Element := t.toSpecialization.elt
def Subsetting.elt (s : Subsetting) : Element := s.toSpecialization.elt
def Redefinition.elt (r : Redefinition) : Element := r.toSubsetting.elt
def ReferenceSubsetting.elt (r : ReferenceSubsetting) : Element := r.toSubsetting.elt
def CrossSubsetting.elt (r : CrossSubsetting) : Element := r.toSubsetting.elt
def Conjugation.elt (c : Conjugation) : Element := c.toRelationship.toElement
def Disjoining.elt (d : Disjoining) : Element := d.toRelationship.toElement
def Unioning.elt (u : Unioning) : Element := u.toRelationship.toElement
def Intersecting.elt (i : Intersecting) : Element := i.toRelationship.toElement
def Differencing.elt (d : Differencing) : Element := d.toRelationship.toElement
def FeatureChaining.elt (f : FeatureChaining) : Element := f.toRelationship.toElement
def FeatureInverting.elt (f : FeatureInverting) : Element := f.toRelationship.toElement
def TypeFeaturing.elt (t : TypeFeaturing) : Element := t.toRelationship.toElement

/-- A synthesized `elementId` for a relationship object built below, since
`elementId : String` has no default and this layer has no real ID-generation
tooling -- just a readable `A-kind-B` tag, uniqueness not enforced (matching this
file's "structural only" scope generally). -/
def relElementId (a b kind : String) : String := a ++ "-" ++ kind ++ "-" ++ b

def kTypeStubTerm (i : TSyntax `ident) : MacroM (TSyntax `term) :=
  `(mkKTypeStub $(quote i.getId.toString))
def classifierStubTerm (i : TSyntax `ident) : MacroM (TSyntax `term) :=
  `(mkClassifierStub $(quote i.getId.toString))
def featureStubTerm (i : TSyntax `ident) : MacroM (TSyntax `term) :=
  `(mkFeatureStub $(quote i.getId.toString))

/-- A feature carrying its `FeaturePrefix` (KerML §8.2.4.3.1, 2026-09-24): direction,
`isEnd`, `isDerived`, `isAbstract`, `isComposite`/`isPortion`, `isVariable`/`isConstant`.
`const` sets `isVariable` too, whether written in `EndFeaturePrefix` or
`BasicFeaturePrefix` -- the spec's `{ isVariable = true }` action, and its
`validateFeatureConstantIsVariable`, `isConstant implies isVariable`. -/
def mkPrefixedFeatureStub (name : String) (dir : Option FeatureDirectionKind)
    (isEnd isDerived isAbstract isComposite isPortion isVariable isConstant : Bool) : Feature :=
  { mkFeatureStub name with
      direction := dir, isEnd := isEnd, isDerived := isDerived, isAbstract := isAbstract,
      isComposite := isComposite, isPortion := isPortion,
      isVariable := isVariable || isConstant, isConstant := isConstant }

def mkSpecializationTerm (aT bT : TSyntax `term) (an bn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId an bn "specializes")),
       specific := $aT, general := $bT } : Specialization))
def mkSubclassificationTerm (aT bT : TSyntax `term) (an bn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId an bn "subclassifies")),
       subclassifier := $aT, superclassifier := $bT,
       specific := ($aT).toKType, general := ($bT).toKType } : Subclassification))
def mkFeatureTypingTerm (fT tT : TSyntax `term) (fn tn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn tn "typedby")),
       typedFeature := $fT, type := $tT,
       specific := ($fT).toKType, general := $tT } : FeatureTyping))
def mkSubsettingTerm (fT gT : TSyntax `term) (fn gn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn gn "subsets")),
       subsettingFeature := $fT, subsettedFeature := $gT,
       specific := ($fT).toKType, general := ($gT).toKType } : Subsetting))
def mkRedefinitionTerm (fT gT : TSyntax `term) (fn gn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn gn "redefines")),
       redefiningFeature := $fT, redefinedFeature := $gT,
       subsettingFeature := $fT, subsettedFeature := $gT,
       specific := ($fT).toKType, general := ($gT).toKType } : Redefinition))
def mkReferenceSubsettingTerm (fT gT : TSyntax `term) (fn gn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn gn "references")),
       referencedFeature := $gT,
       subsettingFeature := $fT, subsettedFeature := $gT,
       specific := ($fT).toKType, general := ($gT).toKType } : ReferenceSubsetting))
def mkCrossSubsettingTerm (fT gT : TSyntax `term) (fn gn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn gn "crosses")),
       crossedFeature := $gT,
       subsettingFeature := $fT, subsettedFeature := $gT,
       specific := ($fT).toKType, general := ($gT).toKType } : CrossSubsetting))
def mkConjugationTerm (aT bT : TSyntax `term) (an bn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId an bn "conjugates")),
       conjugatedType := $aT, originalType := $bT } : Conjugation))
def mkDisjoiningTerm (aT bT : TSyntax `term) (an bn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId an bn "disjoint")),
       typeDisjoined := $aT, disjoiningType := $bT } : Disjoining))
def mkUnioningTerm (bT : TSyntax `term) (bn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (bn ++ "-unioning")), unioningType := $bT } : Unioning))
def mkIntersectingTerm (bT : TSyntax `term) (bn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (bn ++ "-intersecting")), intersectingType := $bT } : Intersecting))
def mkDifferencingTerm (bT : TSyntax `term) (bn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (bn ++ "-differencing")), differencingType := $bT } : Differencing))
def mkFeatureChainingTerm (_fT gT : TSyntax `term) (fn gn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn gn "chains")),
       chainingFeature := $gT } : FeatureChaining))
def mkFeatureInvertingTerm (fT gT : TSyntax `term) (fn gn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn gn "inverseof")),
       featureInverted := $fT, invertingFeature := $gT } : FeatureInverting))
def mkTypeFeaturingTerm (fT tT : TSyntax `term) (fn tn : String) : MacroM (TSyntax `term) :=
  `(({ elementId := $(quote (relElementId fn tn "featuredby")),
       featureOfType := $fT, featuringType := $tT } : TypeFeaturing))

/-- `[t1, t2, ...] : List Element`, built as nested `::`, matching `Assert.lean`'s own
`foldrM`-over-a-collection idiom for assembling syntax incrementally. -/
partial def mkListTerm : List (TSyntax `term) → MacroM (TSyntax `term)
  | [] => `([])
  | t :: ts => do `($t :: $(← mkListTerm ts))

end KerML.Core
