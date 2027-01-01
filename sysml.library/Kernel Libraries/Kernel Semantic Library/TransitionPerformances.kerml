standard library package TransitionPerformances {
	doc
	/*
	 * This package contains a library model of the semantics of conditional transitions between occurrences, 
	 * including the performance of specified Behaviors when the transition occurs.
	 */

	private import ScalarValues::Boolean;
	private import ScalarValues::Natural;
	private import SequenceFunctions::isEmpty;
	private import Occurrences::Occurrence;
	private import Occurrences::HappensBefore;
	private import Occurrences::HJB;
	private import Performances::Performance;
	private import Performances::Evaluation;
	private import Transfers::MessageTransfer;
	private import Transfers::AcceptPerformance;
	private import Transfers::acceptPerformances;
	private import ControlFunctions::allTrue;
	private import SequenceFunctions::size;
	private import Assertion::Assert;

	abstract behavior TransitionPerformance {
		in feature transitionLinkSource: Performance[1];
		
		feature trigger: MessageTransfer[*];
//SFS:  the guard is an immediate evaluation, not an occurrence:  it is evaluated when the
//SFS:  transition starts (at each instant while it waits, if waitsForGuard), so it is in no
//SFS:  succession;  the successions that had it as an end have the transition's startShot.
//SFS:  The effect is a performance, typed so:  enclosedPerformances is Anything (Performances.kerml).
		bool guard[*] subsets enclosedPerformances;
		step effect : Performance [*] subsets enclosedPerformances;

//SFS:  new:  a transition that waits for its guard, rather than evaluating it once when it starts
//SFS:  and not being taken if it is false:  an AADL/BLESS dispatch transition, whose guard is a
//SFS:  dispatch condition (FlatStates::DispatchTransition).  It starts at the first instant,
//SFS:  from its source's start, at which its guard holds (G the guard as a Condition, as in
//SFS:  Actions::TransitionAction's TransitionSemantics).
		feature waitsForGuard : Boolean[1] default false;
		@Assert{n="WaitForGuard";
			f="<<WaitForGuard : G~Condition, guard~BooleanEvaluation : waitsForGuard = true implies "+
				"((forall t~Instant are G@t iff I[[self::guard,t]] = true) and "+
				"NoneSince(G,transitionLinkSource,birth(self))) >>";}

		feature triggerTarget : Occurrence [1] default this;
		feature transitionLink: HappensBefore[0..1];
		
		private binding [0..1] transitionLink.earlierOccurrence = [1] transitionLinkSource;
		private succession [1] transitionLinkSource then [*] effect;
		private succession : HJB first [*] effect then [1] transitionLink.laterOccurrence;
		
		private connector [0..1] transitionLink to [1..*] trigger;
		private connector all guardConstraint: TPCGuardConstraint[*] 
			from [0..1] transitionLink to [*] guard;
			
		private succession all [*] trigger then [1] startShot;
		private succession [1] startShot then [*] effect;

		feature accNum: Natural [1] = if isEmpty(trigger) ? 0 else 1;
		step accept: AcceptPerformance[accNum] subsets //timeEnclosedOccurrences, 
		  acceptPerformances {
			feature redefines acceptedTransfer = trigger;
		}
        binding accept.receiver = triggerTarget;

		private succession : HJB first [1] startShot then [accNum] accept;
//SFS:  new:  the accept is done before the effect starts.  Without it nothing ordered them (only
//SFS:  guard then effect), though a transition accepts its trigger before performing its effect.
//SFS:  Not HJB, as it was until 2026-12-31:  a state transition's source ends between the two, the tick
//SFS:  after the accept (StateTransitionPerformance), and the source is done before the effect starts
//SFS:  (above), so no transition with a trigger and an effect could be performed.
		private succession [accNum] accept then [*] effect;
	}
	
	behavior NonStateTransitionPerformance specializes TransitionPerformance {
		feature isTriggerAfter: Boolean default true;
		private succession : HJB first [1] transitionLinkSource then [1] Performance::self;
		private feature taNum: Natural [1] = if isTriggerAfter ? size(trigger) else 0;
//SFS
//		private succession triggerAfter [taNum] first [0..1] transitionLinkSource then [*] trigger.endShot;
				
		private succession [1] startShot then [0..1] transitionLink.laterOccurrence;
	}
	
	assoc struct TPCGuardConstraint {
		end guardedLink [0..1] feature constrainedHBLink: HappensBefore;
		end bool constrainedGuard;
		
		private inv { allTrue(constrainedGuard()) }
	}	
}