library package FlatStates {
  doc
  /*
   * This package contains specializations of States::StateAction and States::StateTransitionAction
   * which correspond to AADL state machines, BA or BLESS.
   * Such state machines have no substates, nor entry/do/exit actions.
   * Therefore, an @Assert formula can hold for the duration of the state:  annotate a state
   * usage with @Assert{k=AssertKind::stateAssertion; ...}, what is true of the system while it
   * is active (BLESS's state assertion), e.g.
   *   state s1 : CompleteState {
   *     @Assert{k=AssertKind::stateAssertion;
   *       f="<<S1 : : I[[Thread::x,now]] > 0 >>";}
   *   }
   *
   * Dispatch:  entering a complete state suspends the thread until the first instant one of the
   * dispatch conditions of the transitions leaving it holds.  A dispatch condition is a
   * DispatchTransition's guard, a disjunction of conjunctions of dispatch triggers, BLESS's
   * "on dispatch a and b or timeout (a b) 5 ms" written
   *   transition t : DispatchTransition first s1 if Arrived(a) and Arrived(b) or
   *     Timeout((a,b), 0.005) then s2;
   * A trigger does not take the event that satisfies it:  the effect does, with "accept via a",
   * which does not wait, the event being there.
   */

  private import States::StateAction;
  private import States::StateTransitionAction;
  private import Occurrences::Occurrence;
  private import ScalarValues::*;
  private import Assert::*;
  private import AssertKinds::*;
  // the dispatch triggers Arrived, Timeout and Elapsed, for the guards of DispatchTransitions:
  // SFS:  KerML predicates, immediate, as SysML has no notation for a function
  public import DispatchTriggers::*;
  
  state def FlatState :> States::StateAction {
    doc /* Flat state without substates or actions. */

    :>> entryAction[0];
    :>> doAction[0];
    :>> exitAction[0];
    :>> subactions[0];
    :>> substates[0];
    :>> stateTransitions[0];
//    :>> stateSequencing[0]; error found by Brian Moberly 1/1/2027
  }

  state def StateMachine :> States::StateAction {
    doc /* State machine having only flat states as substates and
      * transitions limited to flat states.
      * Must have exactly one InitialState. */

    :>> entryAction[0];
    :>> doAction[0];
    :>> exitAction[0];
//    :>> subactions[0];  error found by SSR 1/1/2027
    substates : FlatState :>> substates;
    stateTransitions : DispatchTransition, Transition :>> stateTransitions;
//    :>> stateSequencing[0]; error found by Brian Moberly 1/1/2027
    initialState [1] : InitialState :> substates;
  }



  state def <IS> InitialState :> FlatState {
    doc /* Initial state, which may only have an incoming transition from start:  it is entered at
      * start, when the system starts, so a StateMachine needs no entry action to say so */
    //SFS (2026-12-31):  a succession from the state machine's start would put it after start
    //SFS:  (HappensBefore:  strictly before).  It lasts until the tick after the transition leaving
    //SFS:  it starts, so an assertion of it is of start's seconds, seconds(now) = 0, not now = start
    @Assert{n="InitialSemantics"; f="<<InitialSemantics : : birth(self) = start >>";
      t="InitialSemantics";}
  }

  state def <FS> FinalState :> FlatState {
    doc /* Final state, which may only have an outgoing transition to done */
  }

  state def <CS> CompleteState :> FlatState {
    doc /* Complete state, entry suspends execution until next dispatch.
      * May only leave by DispatchTransition */
    //SFS:  a history assertion (2026-11-29), a state assertion with a shift, BLESS's x^(-k) (the
    //SFS:  DSL's ^, backward only:  x at the dispatch k periods before now's), holds at the
    //SFS:  state's entry.  Nothing in the thread runs while it waits, so at the dispatch that
    //SFS:  leaves it, a period of a periodic thread later, it holds AGED:  each shift a period
    //SFS:  longer (Lean SFS.ago_rebase, aging), the SFS Proof Assistant's dispatch precondition.
    //SFS:  Inputs arrive while it waits, so it reads them only under a shift (x^0, x at the
    //SFS:  dispatch before its entry).  BLESS, without microsteps, read the state's assertion at
    //SFS:  the next dispatch, ^1, which reads the future.
  }

  state def <ES> ExecutionState :> FlatState {
    doc /* Transitory state, must have enabled, outgoing Transition */
    //SFS:  superdense time (2026-11-09):  an execution state takes negligible time, only
    //SFS:  microsteps; real time advances only while waiting, in a complete state.  Loops of
    //SFS:  execution states are not supported (the SFS Proof Assistant rejects them).
    @Assert{n="NegligibleSemantics"; f="<<NegligibleSemantics : : Negligible(self) >>";}
  }

  action def <DT> DispatchTransition :> States::StateTransitionAction {
    doc /* Complete states must only have dispatch transitions outgoing.
      * Guard must be a dispatch condition. */
    //SFS:  semantics:  it waits for its guard (waitsForGuard):  it starts at the first instant,
    //SFS:  from the complete state's start (BLESS tops), at which its dispatch condition holds.
    //SFS:  Every dispatch transition leaving a complete state is evaluated at the same instant,
    //SFS:  the tick before the state ends, so none of their conditions held earlier.  Rule:  D is
    //SFS:  the disjunction of the dispatch conditions of all the transitions leaving the source;
    //SFS:  reduces to BLESS's precondition for the action of a transition leaving a complete
    //SFS:  state (the state's assertion, G now, no dispatch condition since tops), a carry from
    //SFS:  the guard to the effect, and a triple about the effect.
    @Assert{n="DispatchSemantics";
      f="<<DispatchSemantics : : next(birth(self), effectiveEnd(transitionLinkSource)) >>";}
    @Assert{k=AssertKind::rule; n="Dispatch";
      f="<<Dispatch : P,P1,Q,G,D~Condition : (forall t~Instant are P@t and G@t and "+
        "NoneSince(D,transitionLinkSource,t) implies P1@t) and CarryTest(P1,self,effect) and "+
        "Triple(P1,effect,Q) implies Triple(P,self,Q) >>";
      t="triple_dispatch";}
    //SFS:  superdense time (2026-11-09):  a transition takes negligible time, only microsteps;
    //SFS:  real time advances only while waiting, in a complete state.  So its effect's
    //SFS:  subactions, and the immediate successions between them, are at the seconds it starts
    //SFS:  (Hoare::NegligibleWithin, NegligibleStep).
    @Assert{n="NegligibleSemantics"; f="<<NegligibleSemantics : : Negligible(self) >>";}

    :>> waitsForGuard = true;
    in transitionLinkSource[1] : CompleteState :>> transitionLinkSource;
    //SFS:  the state it enters, transitionLink's laterOccurrence (TransitionPerformance:
    //SFS:  effect then transitionLink.laterOccurrence, HJB), starts at the seconds it is done:
    //SFS:  entering the target state is a microstep (superdense time, 2026-11-09).
    @Assert{n="EntrySemantics"; f="<<EntrySemantics : : Microstep(self, transitionLinkTarget) >>";}
    //SFS:  the successions in its effect (do action) are immediate (Hoare::Immediate), as if
    //SFS:  typed HJB:  each step starts the tick after the one before is done.  A short-form
    //SFS:  "first start; then send ...; then assign ...; then done;" cannot be typed HJB.  With
    //SFS:  NegligibleSemantics, each such step is a microstep (Hoare::NegligibleStep).
    @Assert{n="EffectImmediateSemantics"; f="<<EffectImmediateSemantics : : "+
      "forall a,b~Occurrence are HasSuccession(effect,a,b) implies Immediate(a,b) >>";}
    ref transitionLinkTarget : Domain::Successive[0..1] = transitionLink.laterOccurrence;
    inout :>> payload[0..1];
    in receiver : FinalState, CompleteState, ExecutionState :>> receiver;

  }

  action def <Tr> Transition :> States::StateTransitionAction {
    doc /* Execution and initial states must have Transition outgoing.
      * Guard must be boolean expression (no accept) */
    //SFS:  superdense time (2026-11-09):  a transition takes negligible time, only microsteps;
    //SFS:  real time advances only while waiting, in a complete state.  So its effect's
    //SFS:  subactions, and the immediate successions between them, are at the seconds it starts
    //SFS:  (Hoare::NegligibleWithin, NegligibleStep).
    @Assert{n="NegligibleSemantics"; f="<<NegligibleSemantics : : Negligible(self) >>";}

    in transitionLinkSource[1] : InitialState, ExecutionState :>> transitionLinkSource;
    //SFS:  the state it enters, transitionLink's laterOccurrence (TransitionPerformance:
    //SFS:  effect then transitionLink.laterOccurrence, HJB), starts at the seconds it is done:
    //SFS:  entering the target state is a microstep (superdense time, 2026-11-09).
    @Assert{n="EntrySemantics"; f="<<EntrySemantics : : Microstep(self, transitionLinkTarget) >>";}
    //SFS:  the successions in its effect (do action) are immediate (Hoare::Immediate), as if
    //SFS:  typed HJB:  each step starts the tick after the one before is done.  A short-form
    //SFS:  "first start; then send ...; then assign ...; then done;" cannot be typed HJB.  With
    //SFS:  NegligibleSemantics, each such step is a microstep (Hoare::NegligibleStep).
    @Assert{n="EffectImmediateSemantics"; f="<<EffectImmediateSemantics : : "+
      "forall a,b~Occurrence are HasSuccession(effect,a,b) implies Immediate(a,b) >>";}
    ref transitionLinkTarget : Domain::Successive[0..1] = transitionLink.laterOccurrence;
    inout :>> payload[0];
    in receiver : FinalState, CompleteState, ExecutionState :>> receiver;
  

  }

}
