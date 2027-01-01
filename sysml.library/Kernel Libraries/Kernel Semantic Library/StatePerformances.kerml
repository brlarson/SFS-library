standard library package StatePerformances {
	doc
	/*
	 * This package contains a library model of the semantics of state-based behavior,
	 * including the performance of (behavioral) states and the transitions between them.
	 */

	private import ScalarValues::Boolean;
	private import ScalarValues::Natural;
	private import TransitionPerformances::TransitionPerformance;
	private import Occurrences::Occurrence;
	private import Occurrences::HappensDuring;
	private import Occurrences::HJB;
	private import Transfers::Transfer;
	private import Transfers::MessageTransfer;
	private import Performances::Performance;
	private import ControlPerformances::DecisionPerformance;
	private import ControlFunctions::forAll;
	private import ControlFunctions::select;
	private import ControlFunctions::collect;
	private import SequenceFunctions::*;
//SFS:
  private import Allen::precedes;	
	
	behavior StatePerformance specializes DecisionPerformance {
		feature isTriggerDuring: Boolean default true;

//SFS:  multiplicites on steps changed to make them optional
//SFS:  entry, do, exit and middle typed Performance:  untyped, they would be typed by what they
//SFS:  implicitly subset, enclosedPerformances, which is Anything (Performances.kerml), and they are in
//SFS:  successions, whose ends are Successive.  Within a transition they are negligible, so the
//SFS:  successions between them are microsteps (Hoare.kerml's NegligibleStep).
		abstract step middle : Performance [0..*] {
			doc
			/*
			 * All modeler-defined steps must subset this.
			 */
		}
		
		/* 
		 * Note: All steps are implicitly considered to be enclosedPerformances,
		 * and hence happening during the state performance.
		 */
		
		step entry : Performance [0..1];
		step do : Performance [0..1] subsets middle;
		step exit : Performance [0..1];
		
		step nonDoMiddle : Performance [*] subsets middle = middle->excluding(do);

//SFS:  entry, do, and exit are optional; order them whenever present
		private feature entNum: Natural [1] = size(entry);
		private feature doNum: Natural [1] = size(do);
		private feature exNum: Natural [1] = size(exit);
		private succession [entNum] entry then [*] middle;
		private succession [doNum] do then [*] nonDoMiddle;
//		private succession [1] do.startShot then [*] nonDoMiddle.startShot;
		private succession [*] middle then [exNum] exit;


		feature incomingTransitionTrigger : MessageTransfer [0..1] default null {
			doc
			/*
			 * Transfer that triggered a transition into this state performance. 
			 */
		}

		private inv { isEmpty(accepted) == isEmpty(acceptable) }
		feature accepted: Transfer[0..1] subsets acceptable {
			doc
			/* A transfer to the trigger target of an outgoing transition performance
			 * for an outgoing successon that is taken for this state occurrence.
			 */
		}
		feature deferrable: Transfer[0..*] subsets acceptable {
			doc
			/* Transfers to trigger targets of outgoing transition performances can be
			 * considered for acceptance more than once.
			 */
		}
		abstract feature acceptable: Transfer[*] {
			doc
			/*
			 * Transfers that might be accepted. 
			 */
			feature thatSP : StatePerformance [1] = that as StatePerformance;
			feature accableT : Transfer redefines self;
			feature accT : Transfer = thatSP.accepted;
			inv { accableT == accT | incomingTransferSort(accT, accableT) }  
//SFS:  need to reformulate for SFS			
			inv { not isDispatch implies
				     allSubstatePerformances(dispatchScope as Performance)->forAll{in oSP : StatePerformance;
//				     allSubstatePerformances(dispatchScope)->forAll{in oSP : StatePerformance;						
						  oSP == thatSP | isEmpty(oSP.accepted) |
//SFS:  use Instant inequality for precedence, comparing endShots since exit is optional;
//SFS:  a state performance that has not ended is later than one that has
							oSP.endShot < thatSP.endShot | isEmpty(thatSP.endShot) |
//	   					  includes(thatSP.exit.startShot.successors, oSP.exit.startShot) |
						  ( oSP.accepted != accableT & 
							( incomingTransferSort(oSP.accepted, accableT) |
							  includes(oSP.deferrable, accableT) ) ) } }
		}
		
		function allSubstatePerformances {
			in p : Performance [1];
			feature substatePerformances: StatePerformance [*] =
				p.subperformances->select{in subp:Performance; subp istype StatePerformance};
			return  : StatePerformance [*] =
				union(substatePerformances,  
					  substatePerformances->collect{in sp:StatePerformance; allSubstatePerformances(sp) } );
		}
		
//SFS
		private succession [*] acceptable then [exNum] exit;
		
		feature redefines isRunToCompletion default this.isRunToCompletion;
		feature redefines runToCompletionScope default this.runToCompletionScope; 
//		inv { isRunToCompletion implies
//			     allSubtransitionPerformances(runToCompletionScope as Performance)->forAll{in tp : TransitionPerformance;
//			     allSubtransitionPerformances(runToCompletionScope)->forAll{in tp : TransitionPerformance;
//				    includes(tp.successors, entry) | includes(tp.predecessors, entry) }
//		}
		
		function allSubtransitionPerformances {
			in p : Performance [1];
			feature subtransitionPerformances: TransitionPerformance [*] =
	 			 p.subperformances->select{in subp:Performance;
		 			   subp istype StateTransitionPerformance };
			return  : TransitionPerformance [*] =
				union(subtransitionPerformances,  
		      		subtransitionPerformances->collect{in sp:TransitionPerformance; 
							 		allSubtransitionPerformances(sp) } ); 
 		}
	}
	
	behavior StateTransitionPerformance specializes TransitionPerformance {
		feature isTriggerDuring: Boolean[1];
		inv { not transitionLinkSource.isTriggerDuring | isTriggerDuring  }

		in feature transitionLinkSource: StatePerformance redefines TransitionPerformance::transitionLinkSource {
			feature redefines accepted;
			feature redefines StatePerformance::acceptable;
		}
		private succession [*] transitionLinkSource.nonDoMiddle then [1] Performance::self;

//SFS:  Occurrence -> Domain::Successive, forced by widening HappensBefore's ends: once
//SFS:  laterOccurrence may be a Shot, this feature can no longer be declared
//SFS:  Occurrence.  The inv below is already guarded by `istype StatePerformance`, so
//SFS:  it needs no change.  This is the ONLY site in the library the widening forces.
		private feature transitionLinkTarget [0..1] : Domain::Successive = transitionLink.laterOccurrence {
			inv { (that istype StatePerformance) implies
			      (that as StatePerformance).incomingTransitionTrigger == trigger }
		}
		
		feature acceptable: Transfer [*] subsets transitionLinkSource.acceptable, triggerTarget.incomingTransfersToSelf;

		feature trigger redefines TransitionPerformance::trigger subsets acceptable, transitionLinkSource.accepted {
			feature redefines endShot;
		}
		
		private feature tdNum: Natural [1] = if not isTriggerDuring ? 0 else size(trigger);
//SFS
//		private connector linkTriggerDuring: HappensDuring[tdNum] from [*] trigger.endShot to [0..1] transitionLinkSource;
		
//SFS:  the guard is evaluated when the transition starts (TransitionPerformance), so its
//SFS:  successions are the transition's startShot's
		private succession all [*] acceptable then [1] startShot;
//SFS:  anchor to the source's endShot, since its exit is optional
		private succession [1] startShot then [1] transitionLinkSource.endShot;

		private succession : HJB first [accNum] accept then [1] transitionLinkSource.endShot;
//SFS:  new (2026-12-31):  the effect starts the tick after the source state ends, whether or not
//SFS:  there is a trigger.  TransitionPerformance says only that it starts later.  So, in successive ticks:
//SFS:  the transition starts;  it accepts its trigger, if it has one;  the source ends;  the effect.
		private succession : HJB first [1] transitionLinkSource.endShot then [*] effect;
	}
}