/- RootAS: KerML §8.3.2 Root **abstract syntax** only (split out of `Root.lean`
2026-09-24, with the stub helpers its concrete syntax builds on).  No `syntax` here:
SysML imports this module, and must not inherit KerML's keywords -- `Root.lean` holds
KerML's Root concrete syntax. -/

/-
Lean 4 formalization of the KerML (Kernel Modeling Language, OMG SysML v2 Release,
"Kernel Modeling Language v1.0 Beta 3") **Root** package's metamodel: KerML §8.2.3
"Root Concrete Syntax" and §8.3.2 "Root Abstract Syntax".

This is a *different* formalization concern from `SFS.lean`: `SFS.lean` translates
`~/git3/set.mm/SFS.mm`'s Metamath-level Supplemental Formal Semantics content (BLESS
Logic, Mereology, `df-model`, `df-rep`/`ElementRep`, `df-kind`/`ElementKind`, ...).
*This* file instead formalizes the real KerML metamodel itself -- the actual
`Element`/`Relationship`/`Namespace`/... metaclasses the OMG spec defines -- as its own
independent structure. Originally `SFS.lean` had its own separate, deliberately opaque
`KElement` stand-in ("SFS.mm has no Element/design primitive to reuse"), not identified
with this file's `Element`; as of 2026-08-20 (a full-replacement redesign, once this
file existed to replace it with), `KElement` is gone and `SFS.lean` now uses `Element`
here directly (`open KerML.Root (Element)`) wherever it used to use `KElement` --
`ElementRep`/`Model` in `SFS.lean`, and `ElementKind`/`Design`/`VT` in `Core.lean`
(moved there 2026-08-21), all reference this file's real `Element` now, not an opaque
placeholder.

## Scope (structural only, matching this project's established `Design`-for-`df-type`
precedent in `SFS.lean` for "whole containment graph" complexity)

Each metaclass below is a Lean `structure`, using `extends` to mirror KerML's
generalization hierarchy directly (Lean 4 structure extension gives real
subtyping-like projections, unlike a flat translation). Only **non-derived** (stored)
attributes are given fields; attributes marked `/` in the spec (derived, computed by
an OCL formula from other model state -- `owner`, `qualifiedName`, `ownedElement`,
`member`, effectively all of `Namespace`'s own attributes, etc.) are *not* included as
fields. Most of what's dropped this way is exactly the containment-graph structure
(`Element.ownedRelationship`, `Relationship.ownedRelatedElement`/`owningRelatedElement`
/`relatedElement`, `Namespace.member`/`ownedMember`/...): faithfully modeling that
graph would need `Element` and `Relationship` to reference each other, and doing that
justice (well-formedness of the ownership tree, name resolution, `qualifiedName`
computation, ...) is a substantially bigger project, deliberately out of scope here,
the same judgment call this project already made for `SFS.lean`'s `Design`. What *is*
kept: every metaclass's own non-derived, non-graph-structural
attributes (`elementId`, `declaredName`, `client`/`supplier`, `memberName`,
`visibility`, ...) and the generalization hierarchy itself.

OCL **constraints** (derivation/semantic/validation) are noted in prose in each
metaclass's doc comment, not encoded as Lean propositions or proved -- consistent with
the same "structural, not deeply verified" scope already used for `ElementRep`/`Model`
in `SFS.lean` and `ElementKind` in `Core.lean`.

Imported by `Core.lean` (KerML §8.2.4/§8.3.3) and, as of the `KElement` replacement
above, by `SFS.lean` and (transitively, via `SFS.lean`) `Assert.lean` too.
-/

import Lean

namespace KerML.Root

/-- KerML §8.3.2.1.2 `Element`. "A constituent of a model that is uniquely identified
relative to all other Elements. It can have Relationships with other Elements. Some of
these Relationships might imply ownership of other Elements, which means that if an
Element is deleted from a model, then so are all the Elements that it owns."
Non-derived attributes only (see file header) -- `ownedRelationship`, `/owner`,
`/qualifiedName`, `/name`, `/ownedElement`, `/documentation`, etc. are all omitted. -/
structure Element where
  /-- The globally unique identifier for this Element (set by tooling, must not
  change during the Element's lifetime). -/
  elementId : String
  /-- Alternative identifiers for this Element, generally set by tools. -/
  aliasIds : List String := []
  /-- The declared name of this Element. -/
  declaredName : Option String := none
  /-- An optional shorter/more succinct alternative name. -/
  declaredShortName : Option String := none
  deriving Repr

/-- KerML §8.3.2.1.3 `Relationship`. "An Element that relates other Element[s]. Some
of its relatedElements may be owned, in which case those ownedRelatedElements will be
deleted from a model if their owningRelationship is. ... The relatedElements of a
Relationship are divided into source and target Elements." Per the file header,
`ownedRelatedElement`/`owningRelatedElement`/`source`/`target`/`/relatedElement`
(the containment-graph edges) are deliberately omitted -- only `isImplied` is kept. -/
structure Relationship extends Element where
  /-- Whether this Relationship was generated by tooling to meet semantic rules,
  rather than being directly created by a modeler. -/
  isImplied : Bool := false
  deriving Repr

/-- KerML §8.3.2.2.2 `Dependency`. "A Relationship that indicates that one or more
client Elements require one more supplier Elements for their complete specification.
... entirely a model-level Relationship, without instance-level semantics." `client`
redefines `source`, `supplier` redefines `target` (both spec multiplicity `[1..*]`,
not enforced here). -/
structure Dependency extends Relationship where
  client : List Element
  supplier : List Element
  deriving Repr

/-- KerML §8.3.2.3.2 `AnnotatingElement`. "An Element that provides additional
description of or metadata on some other Element. ... either attached to its
annotatedElements by Annotation Relationships, or it implicitly annotates its
owningNamespace." Abstract in the spec (only `Comment`/`Documentation`/
`TextualRepresentation`/`MetadataFeature` are concretely instantiated); Lean doesn't
enforce that. All its own attributes (`annotatedElement`, `annotation`, ...) are
derived, so no extra fields beyond `Element`'s. -/
structure AnnotatingElement extends Element where
  deriving Repr

/-- KerML §8.3.2.3 `Annotation` (the Relationship an `AnnotatingElement` uses to
attach to what it annotates). `annotatedElement` redefines `target`. Spec constraint:
exactly one of `ownedAnnotatingElement`/`owningAnnotatingElement` is non-null (both
derived, not encoded here). -/
structure Annotation extends Relationship where
  annotatedElement : Element
  deriving Repr

/-- KerML §8.3.2.3.3/8.2.3.3.2 `Comment`. An `AnnotatingElement` whose `body` is
free-text (possibly marked-up, e.g. HTML) annotation content. -/
structure Comment extends AnnotatingElement where
  body : String
  /-- POSIX locale of `body`'s natural-language text, if specified. -/
  locale : Option String := none
  deriving Repr

/-- KerML §8.3.2.3.3/8.2.3.3.2 `Documentation`, a `Comment` whose `documentedElement`
(derived = its `owner`) is what it documents -- no extra stored attributes. -/
structure Documentation extends Comment where
  deriving Repr

/-- KerML §8.3.2.3.3/8.2.3.3.3 `TextualRepresentation`. An `AnnotatingElement` giving
an alternate textual notation (in `language`, e.g. `"kerml"`/`"ocl"`/`"alf"`) for the
Element it represents (derived `representedElement` = its `owner`). -/
structure TextualRepresentation extends AnnotatingElement where
  body : String
  language : String
  deriving Repr

/-- KerML §8.3.2.4.4 `Namespace`. A named container of `Membership`s. Per the file
header, every one of `Namespace`'s own attributes in the spec (`member`, `ownedMember`,
`ownedMembership`, `importedMembership`, `/import`...) is derived from the
containment/import graph, so this adds no fields beyond `Element`'s -- it exists here
purely to anchor the generalization hierarchy (`Type` below specializes it). -/
structure Namespace extends Element where
  deriving Repr

/-- KerML §8.3.2.4.4 `VisibilityKind`: `private` (not visible outside the owning
Namespace), `protected` (default; equivalent to `private` for ordinary access/import),
`public` (publicly visible). -/
inductive VisibilityKind
  | «private» | «protected» | «public»
  deriving DecidableEq, Repr

/-- KerML §8.3.2.4.6 `Membership`. A `Relationship` making an Element (`memberElement`,
redefines `target`) a member of a `Namespace` (`membershipOwningNamespace`, derived).
`memberName`/`memberShortName` are the names used for resolution within that owning
Namespace. -/
structure Membership extends Relationship where
  memberElement : Element
  memberName : Option String := none
  memberShortName : Option String := none
  /-- Default `private` per KerML §8.3.2.4.6. -/
  visibility : VisibilityKind := .private
  deriving Repr

/-- KerML §8.3.2.4.9 `OwningMembership`, a `Membership` where the member is *owned*
(its `ownedMemberElement`/`ownedMemberElementId`/... are all `memberElement`-derived,
so no extra fields here). -/
structure OwningMembership extends Membership where
  deriving Repr

/-- KerML §8.3.2.4.2 `Import`. Abstract in the spec (only `MembershipImport`/
`NamespaceImport` are concrete). `isImportAll`: ignore declared visibility if true.
`isRecursive`: recursively import from owned sub-Namespaces. Spec constraint: a
root-namespace-owned `Import` must have `visibility = private` (not encoded here). -/
structure Import extends Relationship where
  isImportAll : Bool := false
  isRecursive : Bool := false
  /-- Default `private` per KerML §8.3.2.4.2. -/
  visibility : VisibilityKind := .private
  deriving Repr

/-- KerML §8.3.2.4.7 `MembershipImport`: imports a single `Membership`
(`importedMembership`, redefines `target`), recursively if `isRecursive` and its
target is itself a `Namespace`. -/
structure MembershipImport extends Import where
  importedMembership : Membership
  deriving Repr

/-- KerML §8.3.2.4.8 `NamespaceImport`: imports all visible memberships of a
`Namespace` (`importedNamespace`, redefines `target`), recursively if `isRecursive`. -/
structure NamespaceImport extends Import where
  importedNamespace : Namespace
  deriving Repr

/-- KerML §8.2.5.13 `ElementFilterMembership` (also SysML's own identically-shaped
`ElementFilterMember`, BNF §8.2.2.5.1): an `OwningMembership` whose owned member is a
Boolean-valued filter condition expression, restricting which members of a Package/
`library package`/View are visible. Concrete syntax (`filter <Expr> ;`, needing `kermlExpr`)
lives in `Kernel.lean` instead of alongside `Import`'s own concrete syntax below, since
`kermlExpr` isn't declared until that file -- structural-only here, matching this file's own
Root/concrete-syntax split precedent elsewhere. As with `MembershipImport`/`NamespaceImport`
above, `memberElement` is a freshly-built minimal placeholder (no symbol table); the condition
expression's own elaboration is a separate, appended sibling `Element` (`elabKermlExpr`), not
embedded here -- this grammar's usual "no containment graph" convention. No attempt at the real
namespace-visibility-filtering semantics this implies -- this project's flat elaboration model
has no member-visibility computation at all. -/
structure ElementFilterMembership extends OwningMembership where
  deriving Repr
def mkElementFilterMembershipStub (name : String := "filter") : ElementFilterMembership :=
  { elementId := name, memberElement := { elementId := name ++ "-condition" } }
def ElementFilterMembership.elt (m : ElementFilterMembership) : Element :=
  m.toOwningMembership.toMembership.toRelationship.toElement


/-- `doc "..."` stub for KerML `Documentation` (§8.2.3.3.2). Real KerML writes
`doc /* ... */`, a C-style block comment whose contents *are* the documentation
text -- lexing that needs a custom low-level parser this project doesn't attempt
(every other production here is built from existing token categories --
`ident`/`num`/`str`/literal keyword atoms -- never a raw custom one). `doc "..."`
(a plain quoted string, Lean's own `str` token) stands in for it: same
simplified-surface/faithful-structure trade this grammar already makes throughout
(`;` for `{ ... }`, bare `ident` for `QualifiedName`) -- `Base.kerml`'s literal
`doc /* This package defines... */` becomes `doc "This package defines..."` in the
smoke tests, not its exact text. `elementId` is a fixed placeholder (uniqueness not
enforced anywhere else in this grammar either). -/
def mkDocumentationStub (body : String) (name : Option String := none) (shortName : Option String := none)
    (locale : Option String := none) : Documentation :=
  { elementId := name.getD "doc", declaredName := name, declaredShortName := shortName, body := body,
    locale := locale }
/-- A `comment` (KerML §8.2.3.3.2), named or not, with its `locale`. -/
def mkCommentStub (name : Option String) (body : String) (locale : Option String := none) : Comment :=
  { elementId := name.getD "comment", declaredName := name, body := body, locale := locale }
def Comment.elt (c : Comment) : Element := c.toAnnotatingElement.toElement
/-- A comment's `Annotation` of `target` (`comment ... about target`). -/
def mkAnnotationStub (commentId target : String) : Annotation :=
  { elementId := commentId ++ "-about-" ++ target, annotatedElement := { elementId := target } }
def Annotation.elt (a : Annotation) : Element := a.toRelationship.toElement
/-- A textual representation (KerML §8.2.3.3.3, `rep name? language "l" /* body */`). -/
def mkTextualRepresentationStub (name : Option String) (language body : String) : TextualRepresentation :=
  { elementId := name.getD "rep", declaredName := name, language := language, body := body }
def TextualRepresentation.elt (r : TextualRepresentation) : Element := r.toAnnotatingElement.toElement
/-- A dependency (KerML §8.2.3.3.1, `dependency name? from? C,+ to S,+`). -/
def mkDependencyStub (name : Option String) (clients suppliers : List String) : Dependency :=
  { elementId := name.getD ("dependency-" ++ String.intercalate "," clients), declaredName := name,
    client := clients.map ({ elementId := · }), supplier := suppliers.map ({ elementId := · }) }
def Dependency.elt (d : Dependency) : Element := d.toRelationship.toElement

/-- The recursion depth `kerml%`/`kernel%`/`sysml%` elaborate with (2026-09-25): a whole library
package (`KerML.kerml`, `Occurrences.kerml`, `SIPrefixes.sysml`) elaborates to one list term of
hundreds of elements, deeper than Lean's default `maxRecDepth` (512). -/
def kermlElabRecDepth : Nat := 100000
def Documentation.elt (d : Documentation) : Element := d.toComment.toAnnotatingElement.toElement

/-- An alias (KerML §8.2.3.4.1 / SysML §8.2.2.4.1 `AliasMember`, `alias N for Q;`): a
non-owning `Membership` giving `target` the name `name` (and `shortName`) in its namespace. -/
def mkAliasMembershipStub (name target : String) (shortName : Option String := none) : Membership :=
  { elementId := "alias-" ++ name, memberName := some name, memberShortName := shortName,
    memberElement := { elementId := target } }
def Membership.elt (m : Membership) : Element := m.toRelationship.toElement

/-- `MembershipImport`/`NamespaceImport` (§8.3.2.4.7/§8.3.2.4.8) stubs for
`import A::B ;` / `import A::* ;` respectively. As with every other reference in
this grammar, no symbol table means `importedMembership`/`importedNamespace` are
freshly-built minimal stub values (`memberElement`/nothing extra) carrying just the
referenced name, not real lookups. -/
def mkMembershipImportStub (name : String) (isRecursive : Bool := false) : MembershipImport :=
  { elementId := "import-" ++ name, isRecursive := isRecursive,
    importedMembership := { elementId := name, memberElement := { elementId := name } } }
def mkNamespaceImportStub (name : String) (isRecursive : Bool := false) : NamespaceImport :=
  { elementId := "import-" ++ name, isRecursive := isRecursive, importedNamespace := { elementId := name } }
def MembershipImport.elt (m : MembershipImport) : Element :=
  m.toImport.toRelationship.toElement
def NamespaceImport.elt (n : NamespaceImport) : Element :=
  n.toImport.toRelationship.toElement

end KerML.Root
