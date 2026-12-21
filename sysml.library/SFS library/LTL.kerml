library package LTL {
	doc
	/*
	 * Linear temporal logic over SFS timelines.
	 *
	 * An SFS timeline gives each design element an interpretation at each instant,
	 * I[[d::f,tau]], read by Domain::Get, and time is partitioned into ticks, which
	 * Domain::next relates in sequence.  An LTL trace is a timeline's sequence of ticks,
	 * and an operand a::f, a Boolean expression f of an occurrence a, holds at tick t when
	 * Get(a, t) is true.
	 *
	 * Each operator is evaluated from an instant tau, by default Domain::start, the first
	 * instant of operation, t = 0.  Future operators range over the ticks from tau on; past
	 * operators over the ticks from the start of operation up to tau, which in SFS are
	 * always determined.
	 *
	 * Unlike TemporalLogic.kerml's laterSnapshots and selectEarliest, which recover a trace
	 * from the M0 features successors and predecessors of snapshot occurrences, these
	 * operators need no snapshots and no ordering of occurrences: instants are ordered, and
	 * the trace is the ticks.
	 */

	private import Occurrences::Occurrence;
	private import Performances::BooleanEvaluation;
	private import ScalarValues::Boolean;
	private import ControlFunctions::exists;
	private import ControlFunctions::forAll;
	private import Domain::Instant;
	private import Domain::start;
	private import Domain::next;
	private import Domain::Get;
	private import Domain::ticks;
	private import Assertion::Assert;

	abstract predicate UnaryLTL {
		doc /* an LTL operator applied to the operand a::f from instant tau */
		in feature a : Occurrence[1] {
			feature f : BooleanEvaluation[1];
		}
		in feature tau : Instant[1] default start;
	}

	abstract predicate BinaryLTL {
		doc /* an LTL operator applied to the operands a::f and b::f from instant tau */
		in feature a : Occurrence[1] {
			feature f : BooleanEvaluation[1];
		}
		in feature b : Occurrence[1] {
			feature f : BooleanEvaluation[1];
		}
		in feature tau : Instant[1] default start;
	}

	// Future operators

	predicate <X> Next :> UnaryLTL {
		doc /* strong next: there is a tick after tau, and a::f holds at it */
		@Assert{n="Next"; f="<<Next : a~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"exists t2~Instant that (next(tau,t2) and I[[a::f,t2]]) >>"; t="Next";}
		ticks->exists{in t2 : Instant; next(tau, t2) and Get(a, t2) == true}
	}

	predicate <WX> WeakNext :> UnaryLTL {
		doc /* weak next: a::f holds at the tick after tau, if there is one */
		@Assert{n="WeakNext"; f="<<WeakNext : a~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"forall t2~Instant are next(tau,t2) implies I[[a::f,t2]] >>"; t="WeakNext";}
		ticks->forAll{in t2 : Instant; next(tau, t2) implies Get(a, t2) == true}
	}

	predicate <F> Eventually :> UnaryLTL {
		doc /* a::f holds at some tick from tau on */
		@Assert{n="Eventually"; f="<<Eventually : a~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"exists t~Instant that (isTick(t) and tau <= t and I[[a::f,t]]) >>"; t="Eventually";}
		ticks->exists{in t : Instant; tau <= t and Get(a, t) == true}
	}

	predicate <G> Globally :> UnaryLTL {
		doc /* a::f holds at every tick from tau on */
		@Assert{n="Globally"; f="<<Globally : a~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"forall t~Instant are (isTick(t) and tau <= t) implies I[[a::f,t]] >>"; t="Globally";}
		ticks->forAll{in t : Instant; tau <= t implies Get(a, t) == true}
	}

	predicate <U> Until :> BinaryLTL {
		doc /* strong until: b::f holds at some tick from tau on, and a::f at every tick before it */
		@Assert{n="Until"; f="<<Until : a~Occurrence, b~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"exists t2~Instant that (isTick(t2) and tau <= t2 and I[[b::f,t2]] and "+
			"forall t1~Instant are (isTick(t1) and tau <= t1 and t1 < t2) implies I[[a::f,t1]]) >>";
			t="Until";}
		ticks->exists{in t2 : Instant; tau <= t2 and Get(b, t2) == true and
			ticks->forAll{in t1 : Instant; (tau <= t1 and t1 < t2) implies Get(a, t1) == true}}
	}

	predicate <W> WeakUntil :> BinaryLTL {
		doc /* weak until: a::f until b::f, or a::f at every tick from tau on */
		@Assert{n="WeakUntil"; f="<<WeakUntil : a~Occurrence, b~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"(exists t2~Instant that (isTick(t2) and tau <= t2 and I[[b::f,t2]] and "+
			"forall t1~Instant are (isTick(t1) and tau <= t1 and t1 < t2) implies I[[a::f,t1]])) or "+
			"(forall t~Instant are (isTick(t) and tau <= t) implies I[[a::f,t]]) >>";
			t="WeakUntil";}
		Until(a, b, tau) or Globally(a, tau)
	}

	predicate <R> Release :> BinaryLTL {
		doc /* release: b::f holds at every tick from tau on up to and including the first at which
		     * a::f holds, or at every tick if a::f never does */
		@Assert{n="Release"; f="<<Release : a~Occurrence, b~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"forall t2~Instant are (isTick(t2) and tau <= t2) implies "+
			"(I[[b::f,t2]] or exists t1~Instant that (isTick(t1) and tau <= t1 and t1 < t2 and I[[a::f,t1]])) >>";
			t="Release";}
		ticks->forAll{in t2 : Instant; tau <= t2 implies (Get(b, t2) == true or
			ticks->exists{in t1 : Instant; tau <= t1 and t1 < t2 and Get(a, t1) == true})}
	}

	// Past operators

	predicate <Y> Previous :> UnaryLTL {
		doc /* strong previous: there is a tick before tau, and a::f held at it */
		@Assert{n="Previous"; f="<<Previous : a~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"exists t1~Instant that (next(t1,tau) and I[[a::f,t1]]) >>"; t="Previous";}
		ticks->exists{in t1 : Instant; next(t1, tau) and Get(a, t1) == true}
	}

	predicate <O> Once :> UnaryLTL {
		doc /* a::f held at some tick up to tau */
		@Assert{n="Once"; f="<<Once : a~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"exists t~Instant that (isTick(t) and t <= tau and I[[a::f,t]]) >>"; t="Once";}
		ticks->exists{in t : Instant; t <= tau and Get(a, t) == true}
	}

	predicate <H> Historically :> UnaryLTL {
		doc /* a::f held at every tick up to tau */
		@Assert{n="Historically"; f="<<Historically : a~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"forall t~Instant are (isTick(t) and t <= tau) implies I[[a::f,t]] >>"; t="Historically";}
		ticks->forAll{in t : Instant; t <= tau implies Get(a, t) == true}
	}

	predicate <S> Since :> BinaryLTL {
		doc /* b::f held at some tick up to tau, and a::f at every tick after it up to tau */
		@Assert{n="Since"; f="<<Since : a~Occurrence, b~Occurrence, f~BooleanEvaluation, tau~Instant : "+
			"exists t2~Instant that (isTick(t2) and t2 <= tau and I[[b::f,t2]] and "+
			"forall t1~Instant are (isTick(t1) and t2 < t1 and t1 <= tau) implies I[[a::f,t1]]) >>";
			t="Since";}
		ticks->exists{in t2 : Instant; t2 <= tau and Get(b, t2) == true and
			ticks->forAll{in t1 : Instant; (t2 < t1 and t1 <= tau) implies Get(a, t1) == true}}
	}
}
