library package Domain {
  private import ScalarValues::Real;
  private import ScalarValues::Natural;
  private import ScalarValues::Boolean;
  private import Base::DataValue;
  private import Assertion::Assert;
 	private import Occurrences::Occurrence;
	private import Performances::BooleanEvaluation;
	private import Base::Anything;

//SFS new (2026-12-18):  a time, the real number of seconds since start-of-operation, as seconds(t)
//SFS:  gives an instant's and instant(s) takes;  not a duration, a difference of two of them.
  datatype TimeInSeconds specializes Real {
    doc /* a time:  the real number of seconds since start-of-operation (start is 0.0 s) */
  }

//SFS new (2026-12-18):  a duration, how long something lasts, in seconds:  the difference of two
//SFS:  TimeInSeconds (seconds(o.endShot) - seconds(o.startShot)), not a time since start.
  datatype DurationInSeconds specializes Real {
    doc /* a duration:  a real number of seconds */
  }
  
//SFS new:  the admissibility constraint for the ends of a HappensLink (Allen's relations);
//SFS:  a succession's ends are narrowed further, to Successive (below).
  abstract classifier Temporal {
    doc /* Anything bearing a temporal extent, and therefore admissible at either end
      * of a HappensLink (HappensDuring, HappensBefore, ...).
      *
      * KerML states WHICH arguments are admissible; the Lean model (Temporal.lean,
      * classes HasStart/HasEnd) states HOW the predicate reads them.
      *
      * Must be `classifier`, not `type`: `classifier Interval specializes Temporal`
      * below is rejected against a `type` with
      *   error (reference-error): Expected Classifier element but found Type
      */
  }

//SFS:  Instant is Temporal -- the degenerate extent, starting and ending at itself.  At a
//SFS:  succession end only a Shot (an occurrence's startShot or endShot, below) is admissible,
//SFS:  which is what lets Actions::Action::start (an Instant since 9df1741) sit in
//SFS:  `first start then putIt`, but not an arbitrary Instant.
//SFS:  An Instant is a world of the modal logic, where the interpretation I[[d::f,t]] is
//SFS:  evaluated -- not a Real (2026-11-04).  Its time is a real number of seconds since
//SFS:  start-of-operation, seconds(t) (start is 0.0 s).  Time is superdense (2026-11-09):
//SFS:  several instants share the same seconds, told apart by their microstep(t), and
//SFS:  instant(s) is the first of them, microstep 0 (all below).  Instants at fewer seconds are
//SFS:  earlier; instants at the same seconds are ordered by microstep.  Real time advances only
//SFS:  while waiting -- a DispatchTransition waiting in a CompleteState for its guard, an accept
//SFS:  waiting for its payload; the actions of a transition and the execution states it passes
//SFS:  through take microsteps at the same seconds, so a transition takes negligible time
//SFS:  (BLESS's `now` does not change during a transition).  Input arrivals are recognized only
//SFS:  at microstep 0.  A value set holds only an instant's seconds, and an event at a port is
//SFS:  observed at its seconds, whatever the microstep.  Arithmetic is on seconds:
//SFS:  instant(seconds(t) + d).  Lean4SFS:  SFS.Time, a point of TIME := [0, now] in
//SFS:  Instant := ℝ ×ₗ ℕ, and SFS.seconds/SFS.microstep/SFS.instant.  Not an ISQ TimeValue
//SFS:  either:  that is an alias of DurationValue, a quantity with a unit.
//SFS:  A datatype, so that an attribute may be an Instant (a variable holding a time, as
//SFS:  Clocks::Clock::currentTime, or a model's `attribute last_beat : Instant`).
  datatype Instant specializes Temporal {
    doc /* an instant of time:  a world of the modal logic; its time is seconds(t), and
      * microstep(t) orders the instants at the same seconds (superdense time) */
  }
  
//SFS:  what a succession may connect:  an Occurrence, or one of an occurrence's shots --
//SFS:  not an arbitrary Instant or Interval.  Temporal stays the wider type of Allen's
//SFS:  arguments (HappensLink, HappensDuring, ...).
  abstract classifier Successive specializes Temporal {
    doc /* Admissible at either end of a HappensBefore, i.e. of a "first _ then _" succession. */
  }

//SFS:  a Shot is an Instant that is an occurrence's startShot or endShot (Actions::Action::start
//SFS:  and done redefine them).  As a value it is just an Instant; the type is what marks the
//SFS:  feature as a shot, so only shots, of all the Instants, may be succession ends.
  classifier Shot specializes Instant, Successive {
    doc /* the instant an occurrence starts (startShot) or ends (endShot) */
  }

//SFS:  Interval :> Temporal, hence Occurrence :> Interval :> Temporal -- every
//SFS:  Occurrence stays admissible exactly as before.
  classifier Interval specializes Temporal
  {
    doc /* an interval is a duration between two instants */
    feature lowerBound : Instant;
    feature upperBound : Instant;
    feature openLeft : Boolean;
    feature openRight : Boolean; 
    inv {lowerBound <= upperBound}   
  }

	feature now : Instant {
		doc /* the current instant of time */
	}	

	feature start : Instant = instant(0.0 as TimeInSeconds) {
		doc /* the beginning of system operation:  the instant at 0.0 s, from which seconds are counted */
	}

//SFS new:  translating between an Instant and its time in seconds (2026-11-04).  instant(s) is
//SFS:  meant only for 0.0 <= s <= seconds(now):  a formula using it says s is in range.
//SFS:  Superdense (2026-11-09):  microstep(t); SecondsOrder was "t1 < t2 iff seconds(t1) <
//SFS:  seconds(t2)", and InstantSeconds held for every instant.
	function seconds {
		doc /* the time of instant t, in seconds since start-of-operation */
		@Assert{n="SecondsStart"; f="<< SecondsStart : : seconds(start) = 0 >>"; t="seconds_start";}
		@Assert{n="SecondsOrder"; f="<< SecondsOrder : t1,t2~Instant : "+
				"seconds(t1) < seconds(t2) implies t1 < t2 >>"; t="seconds_lt";}
		@Assert{n="SecondsMono"; f="<< SecondsMono : t1,t2~Instant : "+
				"t1 <= t2 implies seconds(t1) <= seconds(t2) >>"; t="seconds_le_of_le";}
		in feature t : Instant[1];
		return : TimeInSeconds[1];
	}

	function microstep {
		doc /* which of the instants at seconds(t) the instant t is:  0 for the first */
		@Assert{n="MicrostepOrder"; f="<< MicrostepOrder : t1,t2~Instant : seconds(t1) = seconds(t2) "+
				"implies (t1 < t2 iff microstep(t1) < microstep(t2)) >>"; t="lt_iff_microstep";}
		in feature t : Instant[1];
		return : Natural[1];
	}

	function instant {
		doc /* the first instant s seconds after start-of-operation, at microstep 0, for
		  * 0.0 <= s <= seconds(now) */
		@Assert{n="InstantSeconds"; f="<< InstantSeconds : t~Instant : "+
				"microstep(t) = 0 implies instant(seconds(t)) = t >>"; t="instant_seconds";}
		@Assert{n="MicrostepInstant"; f="<< MicrostepInstant : s~Real : microstep(instant(s)) = 0 >>";
				t="microstep_instant";}
		@Assert{n="SecondsInstant"; f="<< SecondsInstant : s~Real : "+
				"0 <= s and s <= seconds(now) implies seconds(instant(s)) = s >>"; t="seconds_instant";}
		in feature s : TimeInSeconds[1];
		return : Instant[1];
	}

//SFS new:  an event occurs at an instant, to the microstep (2026-11-17).  Lean4SFS:  SFS.Occurs,
//SFS:  primitive, in PortEventFn with SFS.PortEvent, its observation in real time.
	predicate Occurs {
		doc /* an event at port p occurs at instant t, at that microstep:  a transfer to p done at t
		  * (it arrives), or one from p starting at t (it leaves).  p@t, the port event, observes it
		  * in real time, at every microstep of its seconds; Occurs tells an event earlier in an
		  * instant's seconds from one later in them, so a timeout counts the events that occurred
		  * before it (FlatStates::Timeout, SFS.TimedOut), not those its own effect sends. */
		@Assert{n="OccursPortEvent"; f="<< OccursPortEvent : p~Occurrence, t~Instant : "+
				"Occurs(p,t) implies p@t >>"; t="occurs_portEvent";}
		@Assert{n="PortEventOccurs"; f="<< PortEventOccurs : p~Occurrence, t~Instant : "+
				"p@t implies (exists u~Instant that seconds(u) = seconds(t) and Occurs(p,u)) >>";
				t="portEvent_occurs";}
		in feature p : Occurrence[1];
		in feature t : Instant[1];
	}

//SFS new:  inputs arrive only at microstep 0 (superdense time, 2026-11-09).  Lean4SFS:
//SFS:  SFS.Arrives, primitive like SFS.PortEvent, with its laws arrives_microstep and
//SFS:  arrives_occurs (2026-11-17; arrives_portEvent follows).
	predicate Arrives {
		doc /* an input arrives at port p at instant t:  a transfer from outside the part owning p,
		  * to p, is done at t.  Inputs arrive only at microstep 0:  real time passes between them,
		  * while a transition's microsteps see none arrive, so a thread recognizes its inputs only
		  * when it dispatches; an input sent at a later microstep arrives at a later real time.
		  * Transfers within a part (a flow inside a transition's effect) are not arrivals. */
		@Assert{n="ArrivesMicrostep"; f="<< ArrivesMicrostep : p~Occurrence, t~Instant : "+
				"Arrives(p,t) implies microstep(t) = 0 >>"; t="arrives_microstep";}
		@Assert{n="ArrivesPortEvent"; f="<< ArrivesPortEvent : p~Occurrence, t~Instant : "+
				"Arrives(p,t) implies p@t >>"; t="arrives_portEvent";}
		@Assert{n="ArrivesOccurs"; f="<< ArrivesOccurs : p~Occurrence, t~Instant : "+
				"Arrives(p,t) implies Occurs(p,t) >>"; t="arrives_occurs";}
		in feature p : Occurrence[1];
		in feature t : Instant[1];
	}

//SFS new (2026-11-11):  an occurrence exists at an instant -- SFS.mm exists(A,t).  Lean4SFS:
//SFS:  SFS.existsAt, its extent there non-empty, and the law existsAt_birth.
	predicate existsAt {
		doc /* occurrence A exists at instant t:  its extent there is not empty (SFS.mm
		  * exists(A,t)).  A's birth is the first instant it exists, when it exists at all
		  * (SFS.lean's birthIff); an occurrence that never exists has a birth and an end about
		  * which nothing is said.  So A occurs -- for a performance, it is performed -- when it
		  * exists at some instant, exists t~Instant that existsAt(A,t) (and then it exists at its
		  * birth, ExistsAtBirth), and an empty optional occurrence feature (an if's thenClause
		  * when its test is false) is one that never exists:  forall t are not existsAt(A,t). */
		@Assert{n="ExistsAtBirth"; f="<< ExistsAtBirth : A~Occurrence : (exists t~Instant that "+
				"existsAt(A,t)) implies existsAt(A,birth(A)) >>"; t="existsAt_birth";}
		in feature A : Occurrence[1];
		in feature t : Instant[1];
	}

	feature ticks : Instant[0..*] ordered {
		doc /* the ticks of the timeline, the shared finite partition of time, in order */
		@Assert{n="ticks"; f="<< forall t~Instant are t in ticks iff isTick(t) >>"; t="df-istick";}
	}

	predicate next {
		doc /* tau1 and tau2 are ticks, tau1 precedes tau2, and there is no tick in between.
		     * SFS:  "no instants in between" (the earlier reading) is false for every
		     * tau1 < tau2 because Instant is dense -- there is always an instant between
		     * two others -- so next could never hold.  Adjacency is between TICKS, the
		     * shared finite partition of time; see SFS.mm df-next and df-istick. */
		@Assert{n="next"; f="<<next : tau1~Instant, tau2~Instant : isTick(tau1) and isTick(tau2)"+
			" and tau1 < tau2 and not exists tau~Instant that (isTick(tau) and tau1 < tau and tau < tau2) >>";
				t="next";}
		in feature tau1 : Instant;
		in feature tau2 : Instant;
	}

//SFS new:  the type of a formula's header name that is a feature -- the f of I[[d::f,t]], a model
//SFS:  element, KerML's reflective Feature -- as opposed to a value (~Anything).  Lean SFS.AFeature.
	alias AFeature for KerML::Core::Feature;

	function Get { // replaces FeatureReferencingPerformances::FeatureReadEvaluation
		doc /* Get(d,f,tau) returns the value of the feature d::f at time tau. */
		@Assert{n="Get"; f="<<Get : d~Occurrence, f~AFeature, tau~Instant := I[[d::f,tau]] >>";
				t="Get";}
		in feature d : Occurrence[1] {  //onOccurrence
		  feature f : Anything[1];  //accessedFeature
		}
		in feature tau : Instant[1];   //startingAt    
		return result : Anything[0..1];
	}

	function GetNow {
		doc /* GetNow(d,f) returns the value of the feature d::f at the current time, now. */
		@Assert{n="GetNow"; f="<<GetNow : d~Occurrence, f~AFeature := I[[d::f,now]] >>"; 
				t=("Get","now");}
		in feature d : Occurrence[1] {  //onOccurrence
		  feature f : Anything[1];  //accessedFeature
		}
		return result : Anything[0..1] = Get(d, now);
	}

	behavior SetNow {  // replaces FeatureReferencingPerformances::FeatureWritePerformance
		doc /* SetNow(d,f,v) sets the value of the feature d::f to v at the current time, now. */
		@Assert{n="SetNow"; f="<<SetNow : d~Occurrence, f~AFeature : I[[d::f,now]] = v >>";
				t="SetNow";}
		in feature d : Occurrence[1] {  //onOccurrence
		  feature f : Anything[1];  //accessedFeature
		}
		in feature v : Anything[1];  //replacementValues
	}

  behavior GetChange {
		doc /* GetChange(d,f) waits for value of the feature d::f to change
		     * from its value at time tau. */
		@Assert{n="GetChange"; f="<<GetChange : d~Occurrence, f~AFeature, tau~Instant : "+
				"(I[[d::f,tau]] <> I[[d::f,now]] and forall t~Instant in tau ., now are I[[d::f,t]] = I[[d::f,tau]])"+
				" implies v = I[[d::f,now]] >>";
				t="GetChange";}
		in feature d : Occurrence[1] {  //onOccurrence
		  feature f : Anything[1];  //accessedFeature
		}
		in feature tau : Instant[1];   //startingAt    
		out feature v : Anything[0..1];  //values
	}

	behavior GetBooleanChange :> GetChange {
		doc /* GetBooleanChange, like GetChange, waits for d::e to toggle */
		@Assert{n="GetBooleanChange"; f="<<GetBooleanChange : d~Occurrence, e~BooleanEvaluation, tau~Instant : "+
				"(I[[d::e,tau]] <> I[[d::e,now]] and forall t~Instant in tau ., now are I[[d::e,t]] = I[[d::e,tau]])"+
				" implies b = I[[d::e,now]] >>";
				t="GetBooleanChange";}
		in feature :>> d {
			feature e : BooleanEvaluation[1] :>> f;
		}
		in feature tau : Instant[1];   //startingAt    
		out feature b : Boolean[1] :>> v;
	}

	behavior GetChangeToTrue :> GetBooleanChange{
		doc /* GetChangeToTrue does not wait if d::e is already true */
		@Assert{n="GetChangeToTrue"; f="<<GetChangeToTrue : d~Occurrence, e~BooleanEvaluation, tau~Instant : "+
				"(I[[d::e,now]] and forall t~Instant in tau ., now are not I[[d::e,t]] )"+ 
				" implies b = true >>";
				t="GetChangeToTrue";}
	}

	behavior GetChangeToFalse :> GetBooleanChange{
		doc /* GetChangeToFalse does not wait if d::e is already false */
		@Assert{n="GetChangeToFalse"; f="<<GetChangeToFalse : d~Occurrence, e~BooleanEvaluation, tau~Instant : "+
				"(not I[[d::e,now]] and forall t~Instant in tau ., now are I[[d::e,t]] )"+ 
				" implies b = false >>";
				t="GetChangeToFalse";}
	}

}