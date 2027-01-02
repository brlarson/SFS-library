//Hoare.kerml


library package Hoare {
  doc /* SFS:  Hoare triples for proof outlines, after BLESS.
    *
    * BLESS treats every behavior as a Hoare triple <<P>> S <<Q>>, gives each construct an
    * axiom or inference rule, and proves a behavior correct by applying the rules backwards:
    * a triple about a composite action is replaced by triples about its parts, until only
    * atomic actions remain; each atomic action is then reduced to an implication between
    * assertions (<<P>> v:=e <<Q>> becomes P -> WP(v:=e,Q)).
    *
    * Here an assertion is a Condition:  what is true at an instant.  A triple relates an
    * action's start (birth) to its done (effectiveEnd).  A proof outline is written with
    * @Assert metadata, whose formula <<phi>> is read as the Condition true at instant t when
    * phi holds with now = t:  a feature's value there is I[[d::f,now]], and a numeral its value
    * set (I[[d::f,now]] = 5).  Its other free names are the outline's scope, as for any
    * @Assert:
    *   - k=AssertKind::pre / k=AssertKind::post on an action usage:  true when it starts /
    *     is done;
    *   - an @Assert with no kind on a succession:  true at the time of the transition.
    *     Successions are taken to be immediate (Immediate:  the later action starts at the
    *     tick next after the earlier one is done, with nothing in between), so that assertion
    *     is the earlier action's postcondition and, carried across the step (Carry), the later
    *     one's precondition.  An assertion about feature values carries, since nothing happens
    *     in between; one about the time itself (now), such as a deadline, must be re-established;
    *   - k=AssertKind::invariant / k=AssertKind::bound on a loop:  the bound is a Measure that
    *     every iteration decreases (Variant), which gives total correctness (TotalTriple).  It is
    *     a value, written with :=, <<V : := I[[d::n,now]] >>, read as a natural number
    *     at each instant.  Values compute as integers:  + - * and < <= > >= are
    *     IntegerFunctions' (Lean SFS.IntItems);
    *   - k=AssertKind::stateAssertion on a usage of a FlatStates state:  true at every
    *     instant that state is active.
    * Each action definition in the Actions library carries its semantics (an @Assert with
    * no kind:  what every performance of it does) and its reduction rule
    * (k=AssertKind::rule:  premises implies Triple(P,self,Q)).
    *
    * Every rule's soundness is a theorem in Lean4SFS/SFS.lean ("Hoare triples over
    * timelines"), named by its t=.
    *
    * Concurrent actions -- parallel branches between a fork and a join -- are supported when
    * they are disjoint, as BLESS's concurrent composition (&) is (2026-12-07, Action's ForkJoin):
    * no branch writes a feature, or sends via a port, that another branch reads, writes or sends
    * via.  Then each branch's assertions read only features (ReadsOnly) the others do not change,
    * and carry across their steps as an assertion on a succession carries across it.  Branches
    * that share features (Owicki-Gries interference) are not supported.
    *
    * An action's frame (Frame, Unchanged) is its context, Context(a) = a.this:  the part owning
    * it, or else the top-level action or state machine it belongs to.  Only the occurrences
    * sharing that context -- the context and the actions and state machines it performs -- are
    * framed; state machines and actions in other parts may operate freely.
    */

  private import Assertion::Assert;
  private import Base::Anything;
  private import Occurrences::Occurrence;
  private import Domain::Instant;
  private import ScalarValues::Natural;

  predicate Condition {
    doc /* an assertion:  a proposition about the state at instant t (Lean:  SFS.Condition) */
    in t : Instant[1];
  }

  predicate Triple {
    doc /* <<P>> a <<Q>>:  if P holds when a starts, Q holds when a is done */
    @Assert{n="Triple"; f="<<Triple : P~Condition, a~Occurrence, Q~Condition :"+
      " P@birth(a) implies Q@effectiveEnd(a) >>"; t="Triple";}
    in P : Condition[1];
    in a : Occurrence[1];
    in Q : Condition[1];
  }

  predicate WP {
    doc /* weakest precondition of Q for a, at instant t:  if a starts at t, Q holds when a is
      * done.  <<P>> a <<Q>> holds exactly when P -> WP(a,Q) at every instant (TripleIffWP). */
    @Assert{n="WP"; f="<<WP : a~Occurrence, Q~Condition, t~Instant :"+
      " birth(a) = t implies Q@effectiveEnd(a) >>"; t="WP";}
    @Assert{n="TripleIffWP"; f="<<TripleIffWP : P,Q~Condition, a~Occurrence :"+
      " Triple(P,a,Q) iff forall t~Instant are P@t implies WP(a,Q,t) >>"; t="triple_iff_wp";}
    in a : Occurrence[1];
    in Q : Condition[1];
    in t : Instant[1];
  }

  function Context {
    doc /* the context of a, a.this (Occurrences::Occurrence::this):  the part owning a, if
      * there is one (Parts::Part::ownedActions::this), otherwise the top-level action or state
      * machine a is a subperformance of (Performances::Performance::subperformances::this),
      * otherwise a itself.  Frame and Unchanged constrain only occurrences that share a's
      * context:  state machines and actions in other parts may operate freely. */
    in a : Occurrence[1];
    return : Occurrence[1];
    a.this
  }

  function TargetOf {
    doc /* the target of assignment a when none is written:  the nearest occurrence around a that
      * has the feature a assigns -- the action a is in, or else what that action is in, and so
      * on out to the part.  Primitive, like HasSuccession:  read from the model. */
    in a : Occurrence[1];
    return : Occurrence[1];
  }

  function ThingChanged {
    doc /* what assignment a changes:  the occurrence that has the feature assigned.  Of assign w.mass := m it is
      * w's value, though w is written as part of the feature, and the target is what has w.  Primitive, like
      * TargetOf:  read from the model (2027-01-02). */
    in a : Occurrence[1];
    return : Occurrence[1];
  }

  predicate Subst {
    doc /* BLESS's substitution Q|^{d::f}_v, the weakest precondition of an assignment
      * d::f := v for Q:  Q holds at every instant at which what a is part of in its context
      * has its values at t, except that d::f is v.  A Condition is any proposition about an
      * instant, so Q is not rewritten syntactically; it is evaluated at the instant whose state
      * is the substituted one, which for a performed assignment is the instant it is done
      * (Lean:  subst_wp). */
    @Assert{n="Subst"; f="<<Subst : Q~Condition, a~Occurrence, d~Occurrence, f~AFeature,"+
      " v~Values, t~Instant : forall t2~Instant are (forall o~Occurrence, g~AFeature are"+
      " Context(o) = Context(a) implies ((o = d and g = f) implies I[[o::g,t2]] = v) and"+
      " (not (o = d and g = f) and PartOf(a,o) implies"+
      " I[[o::g,t2]] = I[[o::g,t]])) implies Q@t2 >>";
      t=("Subst","subst_wp");}
    in Q : Condition[1];
    in a : Occurrence[1];
    in d : Occurrence[1];
    in f : Anything[1];
    in v : Anything[0..*];
    in t : Instant[1];
  }

  predicate Unchanged {
    doc /* during a, no feature changes value of what a is part of in its context (Context(a)):
      * the context itself, and the actions and state machines around a, with the features they
      * own.  a's own parameters, and the steps it is made of, do change.  So may those of other
      * actions of the context going on meanwhile, in a fork's other branches, and occurrences in
      * other contexts -- other parts, subparts included, and buffer objects. */
//SFS (2026-12-31):  PartOf(a,o);  it was every o sharing the context, a and its steps among them, so no
//SFS:  send, accept or assignment could satisfy it.  Likewise UnchangedExcept, Frame and Subst.
    @Assert{n="Unchanged"; f="<<Unchanged : a~Occurrence : forall o~Occurrence, g~AFeature are"+
      " Context(o) = Context(a) and PartOf(a,o) implies"+
      " I[[o::g,effectiveEnd(a)]] = I[[o::g,birth(a)]] >>"; t="Unchanged";}
    in a : Occurrence[1];
  }

  predicate UnchangedBut {
    doc /* Unchanged, but that x, which a feature may have had, it need not have any more:  the frame of sending x
      * (2027-01-02).  A physical thing sent leaves the composite feature it was a value of
      * (Tangibility::Physical's PartOfItsHolder).  What is sent for a virtual thing is a copy just made,
      * which no feature of the sender has, so of it this is Unchanged. */
    @Assert{n="UnchangedBut"; f="<<UnchangedBut : a~Occurrence, x~Item : forall o~Occurrence, g~AFeature, v~Item are"+
      " Context(o) = Context(a) and PartOf(a,o) and not (v = x) implies"+
      " (v in I[[o::g,effectiveEnd(a)]] iff v in I[[o::g,birth(a)]]) >>"; t="UnchangedBut";}
    in a : Occurrence[1];
    in x : Anything[1];
  }

  predicate UnchangedExcept {
    doc /* Unchanged except for x and its parts:  the frame of terminating x, which ends x and,
      * with it, the suboccurrences still in it (Occurrences::Occurrence::suboccurrencesEnd).
      * destroy takes x out of no group, so no other feature changes. */
    @Assert{n="UnchangedExcept"; f="<<UnchangedExcept : a~Occurrence, x~Occurrence :"+
      " forall o~Occurrence, g~AFeature are Context(o) = Context(a) and not (o = x or"+
      " PartOf(o,x)) and PartOf(a,o) implies"+
      " I[[o::g,effectiveEnd(a)]] = I[[o::g,birth(a)]] >>";
      t="UnchangedExcept";}
    in a : Occurrence[1];
    in x : Occurrence[1];
  }

  predicate Frame {
    doc /* during a, no feature of what a is part of in its context (Context(a)) changes value
      * except feature f of d:  the frame of an assignment */
    @Assert{n="Frame"; f="<<Frame : a~Occurrence, d~Occurrence, f~AFeature :"+
      " forall o~Occurrence, g~AFeature are Context(o) = Context(a) and not (o = d and g = f)"+
      " and PartOf(a,o) implies I[[o::g,effectiveEnd(a)]] = I[[o::g,birth(a)]] >>"; t="Frame";}
    in a : Occurrence[1];
    in d : Occurrence[1];
    in f : Anything[1];
  }

  function Measure {
    doc /* a loop's bound:  a natural number at instant t (Lean:  SFS.Measure) */
    in t : Instant[1];
    return : Natural[1];
  }

  predicate Variant {
    doc /* V is a variant of b under Pb:  if Pb holds when b starts, V is smaller when b is done.
      * For a loop's body, every iteration then decreases its bound, so the loop ends. */
    @Assert{n="Variant"; f="<<Variant : Pb~Condition, b~Occurrence, V~Measure :"+
      " Pb@birth(b) implies V(effectiveEnd(b)) < V(birth(b)) >>"; t="Variant";}
    in Pb : Condition[1];
    in b : Occurrence[1];
    in V : Measure[1];
  }

  predicate TotalTriple {
    doc /* total correctness [P] a [Q]:  if P holds when a starts, a ends (it is no longer
      * active) and Q holds when it is done.  A proved Triple and termination give it
      * (TotalOfPartial). */
    @Assert{n="TotalTriple"; f="<<TotalTriple : P~Condition, a~Occurrence, Q~Condition :"+
      " P@birth(a) implies not activeNow(a) and Q@effectiveEnd(a) >>"; t="TotalTriple";}
    @Assert{n="TotalOfPartial"; f="<<TotalOfPartial : P,Q~Condition, a~Occurrence :"+
      " Triple(P,a,Q) and (P@birth(a) implies not activeNow(a)) implies TotalTriple(P,a,Q) >>";
      t="totalTriple_of_triple";}
    in P : Condition[1];
    in a : Occurrence[1];
    in Q : Condition[1];
  }

  predicate Immediate {
    doc /* immediate succession "first a then b":  b starts at the tick next after a is done,
      * with nothing in between (Domain::next) */
    @Assert{n="Immediate"; f="<<Immediate : a~Occurrence, b~Occurrence :"+
      " next(effectiveEnd(a), birth(b)) >>"; t="Immediate";}
    in a : Occurrence[1];
    in b : Occurrence[1];
  }

  predicate HasSuccession {
    doc /* s owns a succession "first a then b" -- one written in its body, a short-form
      * "then b" after a included.  Primitive:  which successions a model has is its structure,
      * read from the model.  What a succession asserts, HappensBefore, is its law:  a precedes
      * b.  A short-form "then" cannot be typed HJB, so FlatStates' transitions assert instead
      * that every succession their effect owns is Immediate (EffectImmediate). */
    @Assert{n="HasSuccessionPrecedes"; f="<<HasSuccessionPrecedes : s,a,b~Occurrence :"+
      " HasSuccession(s,a,b) implies precedes(a,b) >>"; t="hasSuccession_precedes";}
    in s : Occurrence[1];
    in a : Occurrence[1];
    in b : Occurrence[1];
  }

  predicate EventPortAssertion {
    doc /* M is the assertion on event port p, BLESS's M(p):  p is typed by a specialization of
      * IPI::EventPort (sender :> EventPort), and M is the conjunction of p's guaranties, its
      * @Asserts with k=AssertKind::guaranty (true when it has none), such as VVI's port p, whose
      * guaranty is VP().  It is
      * what a receiver may rely on when an event arrives at p, so a send via p must establish it:
      * Actions::SendAction's rule SendEventPort.  Primitive, like HasSuccession:  read from the
      * model, not derived (2026-11-10). */
    in p : Occurrence[1];
    in M : Condition[1];
  }

  predicate OwnPort {
    doc /* p is a port of something a is in:  the part a is performed by, or an action around a, a
      * feature group's members included, but not a port of a subpart.  A part sends and receives through its
      * own ports without knowing what, if anything, they are connected to, so it can be used where
      * others are, or none:  a send via its own port names no receiver, and is done when its payload
      * is loaded (Actions::SendAction).  Primitive, like HasSuccession:  read from the model
      * (2027-01-01). */
    @Assert{n="OwnPortPartOf"; f="<<OwnPortPartOf : p~Occurrence, a~Occurrence :"+
      " OwnPort(p,a) implies PartOf(p,Context(a)) >>"; t="ownPort_partOf";}
    in p : Occurrence[1];
    in a : Occurrence[1];
  }

  predicate Negligible {
    doc /* a takes negligible time:  it starts and is done at the same seconds, taking only
      * microsteps (superdense time, Domain::Instant).  A transition (FlatStates::Transition,
      * DispatchTransition) is negligible, and so is an execution state:  real time advances only
      * while waiting, in a complete state.  So everything within a transition -- its effect's
      * subactions, and the immediate successions between them -- is at the same seconds
      * (NegligibleWithin, NegligibleStep), and an assertion comparing an instant held in a feature
      * with now, I[[d::f,now]] = now (which compares seconds), carries across them when the
      * feature is unchanged. */
    @Assert{n="Negligible"; f="<<Negligible : a~Occurrence :"+
      " seconds(birth(a)) = seconds(effectiveEnd(a)) >>"; t="Negligible";}
    @Assert{n="NegligibleWithin"; f="<<NegligibleWithin : a,b~Occurrence : Negligible(a) and"+
      " birth(a) <= birth(b) and birth(b) <= effectiveEnd(a) and"+
      " birth(a) <= effectiveEnd(b) and effectiveEnd(b) <= effectiveEnd(a)"+
      " implies Negligible(b) and seconds(birth(b)) = seconds(birth(a)) >>"; t="negligible_within";}
    @Assert{n="NegligibleStep"; f="<<NegligibleStep : s,a,b~Occurrence : Negligible(s) and"+
      " birth(s) <= effectiveEnd(a) and effectiveEnd(a) <= effectiveEnd(s) and"+
      " birth(s) <= birth(b) and birth(b) <= effectiveEnd(s)"+
      " implies seconds(effectiveEnd(a)) = seconds(birth(b)) >>"; t="negligible_step";}
    in a : Occurrence[1];
  }

  predicate Microstep {
    doc /* the step from a done to b started takes no real time:  b starts at the seconds a is
      * done (superdense time).  A transition's step into its target state is a microstep
      * (FlatStates' EntrySemantics), as are the steps within it (NegligibleStep):  only a
      * complete state waits for real time to pass. */
    @Assert{n="Microstep"; f="<<Microstep : a~Occurrence, b~Occurrence :"+
      " seconds(effectiveEnd(a)) = seconds(birth(b)) >>"; t="Microstep";}
    in a : Occurrence[1];
    in b : Occurrence[1];
  }

  predicate Carry {
    doc /* across the immediate succession from a to b, assertion R still holds:  true when a is
      * done, true when b starts */
    @Assert{n="Carry"; f="<<Carry : R~Condition, a~Occurrence, b~Occurrence :"+
      " R@effectiveEnd(a) implies R@birth(b) >>"; t="Carry";}
    in R : Condition[1];
    in a : Occurrence[1];
    in b : Occurrence[1];
  }

  predicate CarryBranch {
    doc /* from a fork's start to its branch b's (2026-12-07):  assertion R, true when s starts,
      * still holds when b starts, the other branches -- disjoint from b -- not changing what R
      * reads */
    @Assert{n="CarryBranch"; f="<<CarryBranch : R~Condition, s~Occurrence, b~Occurrence :"+
      " R@birth(s) implies R@birth(b) >>"; t="CarryBranch";}
    in R : Condition[1];
    in s : Occurrence[1];
    in b : Occurrence[1];
  }

  predicate CarryFrame {
    doc /* from a fork's branch b done to the fork's done, at its join (2026-12-07):  assertion R,
      * true when b is done, still holds when s is, the other branches not changing what R
      * reads */
    @Assert{n="CarryFrame"; f="<<CarryFrame : R~Condition, b~Occurrence, s~Occurrence :"+
      " R@effectiveEnd(b) implies R@effectiveEnd(s) >>"; t="CarryFrame";}
    in R : Condition[1];
    in b : Occurrence[1];
    in s : Occurrence[1];
  }

  predicate CarryThrough {
    doc /* across all of s (2026-12-07):  assertion R, true when s starts, still holds when it is
      * done -- what of a fork's precondition no branch writes */
    @Assert{n="CarryThrough"; f="<<CarryThrough : R~Condition, s~Occurrence :"+
      " R@birth(s) implies R@effectiveEnd(s) >>"; t="CarryThrough";}
    in R : Condition[1];
    in s : Occurrence[1];
  }

  predicate CarryTest {
    doc /* across the immediate succession from a's test -- an if's ifTest or a transition's guard,
      * evaluated instantaneously when a starts -- to b, assertion R still holds:  true when a
      * starts, true when b starts (the tick next after;  from a state transition's guard to its
      * effect, the tick after the source state ends, which is between them) */
    @Assert{n="CarryTest"; f="<<CarryTest : R~Condition, a~Occurrence, b~Occurrence :"+
      " R@birth(a) implies R@birth(b) >>"; t="CarryTest";}
    in R : Condition[1];
    in a : Occurrence[1];
    in b : Occurrence[1];
  }

  predicate CarryStart {
    doc /* from s's start to its first subaction a, "first start then a" (immediate, so a starts
      * the tick next after s does), assertion R still holds:  true when s starts, true when a
      * starts */
    @Assert{n="CarryStart"; f="<<CarryStart : R~Condition, s~Occurrence, a~Occurrence :"+
      " R@birth(s) implies R@birth(a) >>"; t="CarryStart";}
    in R : Condition[1];
    in s : Occurrence[1];
    in a : Occurrence[1];
  }
  predicate CarryDone {
    doc /* from s's last subaction a to s's done, "first a then done" (immediate, so s is done
      * the tick next after a is), assertion R still holds:  true when a is done, true when s
      * is done */
    @Assert{n="CarryDone"; f="<<CarryDone : R~Condition, a~Occurrence, s~Occurrence :"+
      " R@effectiveEnd(a) implies R@effectiveEnd(s) >>"; t="CarryDone";}
    in R : Condition[1];
    in a : Occurrence[1];
    in s : Occurrence[1];
  }
  predicate Span {
    doc /* <<P>> a ... b <<Q>>:  a chain of actions in immediate succession from a to b; if P
      * holds when a starts, Q holds when b is done.  A single action is a span (SpanOne), and a
      * span extends across a succession asserting R to the next action (SpanStep). */
    @Assert{n="Span"; f="<<Span : P~Condition, a~Occurrence, b~Occurrence, Q~Condition :"+
      " P@birth(a) implies Q@effectiveEnd(b) >>"; t="Span";}
    @Assert{n="SpanOne"; f="<<SpanOne : P,Q~Condition, a~Occurrence :"+
      " Triple(P,a,Q) implies Span(P,a,a,Q) >>"; t="span_one";}
    @Assert{n="SpanStep"; f="<<SpanStep : P,R,Q~Condition, a1,a2,a3~Occurrence :"+
      " Span(P,a1,a2,R) and Carry(R,a2,a3) and Triple(R,a3,Q) implies Span(P,a1,a3,Q) >>";
      t="span_step";}
    in P : Condition[1];
    in a : Occurrence[1];
    in b : Occurrence[1];
    in Q : Condition[1];
  }
  predicate NoneSince {
    doc /* D held at no instant from s's start until t:  BLESS's "not exists u in tops,,now that
      * D@u", tops being the start of complete state s.  A dispatch transition leaving s is taken
      * at the first instant one of the dispatch conditions leaving s holds
      * (TransitionPerformances::TransitionPerformance::waitsForGuard, FlatStates) */
    @Assert{n="NoneSince"; f="<<NoneSince : D~Condition, s~Occurrence, t~Instant :"+
      " forall u~Instant in birth(s) ., t are not D@u >>"; t="NoneSince";}
    in D : Condition[1];
    in s : Occurrence[1];
    in t : Instant[1];
  }
  predicate CarryBound {
    doc /* across the immediate succession from a to b, the measure V does not grow */
    @Assert{n="CarryBound"; f="<<CarryBound : V~Measure, a~Occurrence, b~Occurrence :"+
      " V(birth(b)) <= V(effectiveEnd(a)) >>"; t="CarryBound";}
    in V : Measure[1];
    in a : Occurrence[1];
    in b : Occurrence[1];
  }

}
