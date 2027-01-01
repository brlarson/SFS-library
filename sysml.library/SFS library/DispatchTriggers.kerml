library package DispatchTriggers {
  doc
  /*
   * The dispatch triggers of AADL/BLESS, from which FlatStates' DispatchTransitions' guards are
   * built.  FlatStates imports them publicly, so a model importing FlatStates::* has them.
   *
   * SFS:  each is a predicate, a Boolean-valued function, not a calc (2026-12-28).  A guard is
   * evaluated at each instant its transition waits, and is no occurrence (TransitionPerformances);
   * a calc is a Computation, a Performance, which happens over time.  So a trigger has no birth:
   * it is true or false now, the instant its guard is evaluated.
   */

  private import Occurrences::Occurrence;
  private import ScalarValues::Boolean;
  private import ScalarValues::Real;
  private import Assertion::Assert;

  predicate Arrived {
    doc /* dispatch trigger "p" (BLESS):  an event arrived at aport now, BLESS's p@now, and is
      * queued in its incomingBuffer, not yet taken.  The thread waits in a complete state while
      * real time passes, so an event that arrives while it waits dispatches it then, at whatever
      * microstep (Domain::Arrives; 2027-01-01, before only at microstep 0); one arriving at the seconds of a
      * transition is observed at those seconds (an event is seen at every microstep of its
      * seconds), so it dispatches the thread from the state the transition enters.  A
      * transition dispatched on it takes the event in its effect, accept via aport (2026-11-13;
      * before, an event queued at any earlier time). */
    @Assert{n="ArrivedSemantics";
      f="<<ArrivedSemantics : : (arrived = true) iff (aport@now and "+
        "(exists v~Item that v in I[[aport::incomingBuffer::elements,now]])) >>";}
    in aport : Occurrence[1];
    return arrived : Boolean[1];
  }

  predicate Timeout {
    doc /* dispatch trigger "timeout (p q) d" (BLESS):  the latest event at any of ports was
      * duration seconds ago, and none has occurred since, up to and including the dispatch
      * (Domain::Occurs, 2026-11-17):  an event earlier in the dispatch's own seconds restarts
      * the timer, but the events its effect sends, later, do not count.  An event at a port is a
      * transfer to it done (an arrival) or a send via it done (a departure) (Lean:
      * SFS.PortEvent, SFS.Occurs, SFS.TimedOut). */
    @Assert{n="TimeoutSemantics";
      f="<<TimeoutSemantics : : (timedOut = true) iff TimedOut(ports,duration,now) >>";}
    in ports : Occurrence[1..*];
    in duration : Real[1];
    return timedOut : Boolean[1];
  }

  predicate Elapsed {
    doc /* dispatch trigger "timeout d" (BLESS), with no ports:  duration seconds since since
      * started, BLESS's tops = now - d.  In a dispatch transition's guard, since is its
      * transitionLinkSource, the complete state, which started when the thread suspended. */
    @Assert{n="ElapsedSemantics";
      f="<<ElapsedSemantics : : (elapsed = true) iff ElapsedSince(since,duration,now) >>";}
    in since : Occurrence[1];
    in duration : Real[1];
    return elapsed : Boolean[1];
  }

}
