standard library package Actions {
	doc
	/*
	 * This package defines the base types for actions and related behavioral elements in the
	 * SysML language.
	 */

	private import Base::Anything;
	private import ScalarValues::Positive;
	private import ScalarValues::Natural;
	private import SequenceFunctions::size;
	private import SequenceFunctions::isEmpty;
	private import Occurrences::Occurrence;
	private import Occurrences::HappensWhile;
	private import Performances::Performance;
	private import Performances::performances;
	private import Transfers::SendPerformance;
	private import Transfers::sendPerformances;
	private import Transfers::AcceptPerformance;
	private import Transfers::acceptPerformances;
//	private import FeatureReferencingPerformances::FeatureWritePerformance;
	private import ControlPerformances::MergePerformance;
	private import ControlPerformances::DecisionPerformance;
	private import ControlPerformances::IfThenPerformance;
	private import ControlPerformances::IfThenElsePerformance;
	private import ControlPerformances::LoopPerformance;
	private import TransitionPerformances::TransitionPerformance;
	private import TransitionPerformances::NonStateTransitionPerformance;
	private import Transfers::MessageTransfer;
	private import Flows::MessageAction;
	private import OccurrenceFunctions::destroy;

//SFS
	private import Domain::SetNow;	
	private import Hoare::TargetOf;
	private import Domain::Instant;
	private import Assert::*;  //SFS:  @Assert
	private import AssertKinds::*;  //SFS:  @Assert{k=...}
	
	abstract action def Action :> Performance {
		doc
		/*
		 * Action is the most general class of Performances of ActionDefinitions in a system or 
		 * part of a system. Action is the base class of all ActionDefinitions.
		 */
		//SFS:  reduction rules for any action:  Consequence (also for an action carrying its own
		//SFS:  k=pre/k=post assertions, and for performing an action proved against its pre/post), and
		//SFS:  Sequence for a body "first start then a1 then ... then a2 then done" of subactions in
		//SFS:  immediate succession:  P, true when self starts, still holds when a1 starts the tick
		//SFS:  after (CarryStart); the chain from a1 to a2 is a Span, built by SpanOne and SpanStep,
		//SFS:  each succession's assertion R carried across it (Carry); and Q, true when a2 is done,
		//SFS:  still holds when self is done the tick after (CarryDone).  a1 and a2 may be the same
		//SFS:  subaction.  See Hoare.kerml.
		//SFS:  ForkJoin (2026-12-07) for a body "first start then fork f then b1 ... then bn, each bi
		//SFS:  then join j, join j then done" whose branches are disjoint (BLESS's concurrent
		//SFS:  composition, &):  no branch writes a feature, or sends via a port, that another reads,
		//SFS:  writes or sends via.  P implies each branch's precondition Pb(i), each branch is a
		//SFS:  triple, and F (what of P no branch writes) and the branches' postconditions Qb(i)
		//SFS:  imply Q.  That Pb(i) still holds when bi starts, Qb(i) when self is done, and F
		//SFS:  throughout (CarryBranch, CarryFrame, CarryThrough) is not an obligation:  the branches being
		//SFS:  disjoint, each reads only features (ReadsOnly) the others do not change, at the
		//SFS:  seconds the effect is at, as an assertion on a succession carries across it.
		@Assert{k=AssertKind::rule; n="Consequence";
			f="<<Consequence : P,P1,Q1,Q~Condition : (forall t~Instant are P@t implies P1@t) and "+
				"Triple(P1,self,Q1) and (forall t~Instant are Q1@t implies Q@t) implies "+
				"Triple(P,self,Q) >>"; t="triple_consequence";}
		@Assert{k=AssertKind::rule; n="Sequence";
			f="<<Sequence : P,Q~Condition, a1,a2~Occurrence : CarryStart(P,self,a1) and "+
				"Span(P,a1,a2,Q) and CarryDone(Q,a2,self) implies Triple(P,self,Q) >>";
			t="triple_sequence";}
		@Assert{k=AssertKind::rule; n="ForkJoin";
			f="<<ForkJoin : P,F,Q~Condition, b~Occurrence[*], Pb,Qb~Condition[*] : (forall i~Nat "+
				"in 1 .. size(b) are (forall t~Instant are P@t implies Pb#(i)@t) and "+
				"Triple(Pb#(i),b#(i),Qb#(i)) and CarryBranch(Pb#(i),self,b#(i)) and "+
				"CarryFrame(Qb#(i),b#(i),self)) and (forall t~Instant are P@t implies F@t) and "+
				"CarryThrough(F,self) and (forall t~Instant are F@t and (forall i~Nat in 1 .. "+
				"size(b) are Qb#(i)@t) implies Q@t) implies Triple(P,self,Q) >>";
			t="triple_fork_join";}
	
		ref action self: Action :>> Performance::self;
		ref action incomingTransfers :>> Performance::incomingTransfers;
		
		//SFS:  keep start and done Instants
		start : Instant :>> startShot {
//		action start: Action :>> startShot {
			doc
			/*
			 * The starting snapshot of an Action. 
			 */
		}
		
		done : Instant :>> endShot {
//		action done: Action :>> endShot {
			doc
			/*
			 * The ending snapshot of an Action.
			 */
		}

		action subactions: Action[0..*] :> actions, subperformances {
			doc
			/*
			 * The subperformances of this Action that are Actions. 
			 */
		
			ref occurrence :>> Action::this, subperformances::this = (that as Action).this {
				doc
				/*
				 * The "this" reference of a subaction is always the same as that of
				 * its owning Action.
				 */
			}
		}
	
		action sendSubactions: SendAction[0..*] :> subactions, sendActions {
			doc
			/*
			 * The subactions of this Action that are SendActions. 
			 */
		}
	
		action acceptSubactions: AcceptAction[0..*] :> subactions, acceptActions {
			doc
			/*
			 * The subactions of this Action that are AcceptActions. 
			 */
		}
		
		abstract action terminateSubactions : TerminateAction[0..*] :> subactions, terminateActions {
			doc
			/*
			 * The subactions of this Action that are TerminateActions.
			 */
		}
		
		abstract action controls : ControlAction[0..*] :> subactions {
			doc
			/*
			 * The subactions of this Action that are ControlActions.
			 */
		}
		
		abstract action merges : MergeAction[0..*] :> controls {
			doc
			/*
			 * The controls of this Action that are MergeActions.
			 */
		}
		
		abstract action decisions : DecisionAction :> controls {
			doc
			/*
			 * The controls of this Action that are DecisionActions.
			 */
		}
		
		abstract action joins : JoinAction :> controls {
			doc
			/*
			 * The controls of this Action that are JoinActions.
			 */
		}
		
		abstract action forks : ForkAction :> controls {
			doc
			/*
			 * The controls of this Action that are ForkActions.
			 */
		}
		
		abstract action transitions : TransitionAction[0..*] :> subactions, transitionActions {
			doc
			/*
			 * The subactions of this Action that are TransitionActions. 
			 */
		}
		
		abstract action decisionTransitions : DecisionTransitionAction[0..*] :> transitions {
			doc
			/*
			 * The subactions of this Action that are DecisionTransitionActions. 
			 */
		}
		
		abstract action assignments : AssignmentAction[0..*] :> subactions, assignmentActions {
			doc
			/*
			 * The subactions of this Action that are AssignmentActions.
			 */
			 
			 in target;
		}
		
		abstract action ifSubactions : IfThenAction[0..*] :> subactions, ifThenActions {
			doc
			/*
			 * The subactions of this Action that are IfThenActions (including IfThenElseActions).
			 */
		}
		
		abstract action loops : LoopAction[0..*] :> subactions, loopActions {
			doc
			/*
			 * The subactions of this Action that are LoopActions.
			 */
		}
		
		abstract action whileLoops : WhileLoopAction[0..*] :> loops, whileLoopActions {
			doc
			/*
			 * The loops of this Action that are WhileLoopActions.
			 */
		}
		
		abstract action forLoops : ForLoopAction[0..*] :> loops, forLoopActions {
			doc
			/*
			 * The loops of this Action that are ForLoopActions.
			 */
		}
	}
	
	abstract action actions: Action[0..*] nonunique :> performances {
		doc
		/*
		 * actions is the base feature for all ActionUsages.
		 */
	}

//SFS:  actually move the payload from sender to receiver	
	action def SendAction :> Action, SendPerformance {
		doc
		/*
		 * A SendAction is an Action used to type SendActionUsages. It initiates a Transfer
		 * from a designated sender Occurrence with a given payload, optionally to a designated receiver.
		 */
		//SFS:  semantics:  when its loadOutgoingBuffer is done, the payload is held in the sender's own
		//SFS:  outgoingBuffer (its element), as BLESS's port output p!(e) leaves e on the port, and when
		//SFS:  the send is done nothing in its context (this) has changed, but that it no longer has a physical
		//SFS:  thing it sent (UnchangedBut, 2027-01-02).  A send to a receiver is not
		//SFS:  done until its transfer is, and by then another send may have replaced what is in the
		//SFS:  buffer, so until 2026-12-31, when this said effectiveEnd(self), it could be false.  Nothing is said of the receiver:  it is usually another
		//SFS:  part, which may already have taken the payload out of its incomingBuffer.  Rule:
		//SFS:  reduces to an implication, as BLESS reduces port output.
		//SFS (2027-01-02):  what is held there is what is sent (Transfers::SendPerformance):  the payload, if it
		//SFS:  is physical, or a copy of it, if it is virtual.
		@Assert{n="SendSemantics";
			f="<<SendSemantics : sent~Item : sent in "+
				"I[[sender::outgoingBuffer::element,effectiveEnd(loadOutgoingBuffer)]] and UnchangedBut(self,sent) >>";
			t="SendSemantics";}
		@Assert{n="SendVirtualSemantics";
			f="<<SendVirtualSemantics : sent~Occurrence : Virtual(sent) implies Unchanged(self) >>"; t="SendVirtualSemantics";}
		@Assert{k=AssertKind::rule; n="Send";
			f="<<Send : P,Q~Condition, sent~Item : "+
				"(P@birth(self) and sent in I[[sender::outgoingBuffer::element,effectiveEnd(loadOutgoingBuffer)]] "+
				"and UnchangedBut(self,sent) implies Q@effectiveEnd(self)) implies Triple(P,self,Q) >>";
			t="triple_send";}
		//SFS:  a send via an event port (Hoare::EventPortAssertion, M its guaranty) is an event there,
		//SFS:  occurring when the payload is loaded, so that the port then holds it (2026-12-31;  until
		//SFS:  then only the SFS Proof Assistant's reduction of SendEventPort and Domain::Occurs' doc
		//SFS:  said that it is an event, when the send is done:  for a send via the part's own port, the
		//SFS:  same, SendViaPortSemantics).  A data port has no event.
		@Assert{n="SendEventSemantics";
			f="<<SendEventSemantics : M~Condition : EventPortAssertion(sender,M) implies "+
				"Occurs(sender,effectiveEnd(loadOutgoingBuffer)) >>"; t="SendEventSemantics";}
		//SFS (2027-01-01):  two kinds of send.  Via one of the part's own ports (Hoare::OwnPort), the
		//SFS:  part does not know who receives, deliberately:  the port may be connected to nothing, when
		//SFS:  what is sent disappears, or by any number of interfaces, each of which moves it on
		//SFS:  (IPI::MessageInterface), perhaps through other ports, where it is forwarded (IPI::Forward).
		//SFS:  So such a send names no receiver, and is done when its payload is loaded.  Via anything
		//SFS:  else, or with no via, it names one, and is done when its own transfer is.
		@Assert{n="SendReceiverSemantics";
			f="<<SendReceiverSemantics : : (exists r~Item that r in I[[self::receiver,birth(self)]]) "+
				"iff not OwnPort(sender,self) >>"; t="SendReceiverSemantics";}
		@Assert{n="SendViaPortSemantics";
			f="<<SendViaPortSemantics : : OwnPort(sender,self) implies "+
				"effectiveEnd(self) = effectiveEnd(loadOutgoingBuffer) >>"; t="SendViaPortSemantics";}
		//SFS:  rule for a send via an event port (sender :> IPI::EventPort), applied exclusively in
		//SFS:  place of Send:  M is the port's guaranty (k=AssertKind::guaranty;
		//SFS:  Hoare::EventPortAssertion, BLESS's M(p)),
		//SFS:  what a receiver may rely on when the event arrives, so the precondition must also
		//SFS:  imply it, as BLESS's port output requires <<A>> -> <<M(p)>>.
		@Assert{k=AssertKind::rule; n="SendEventPort";
			f="<<SendEventPort : P,Q,M~Condition, sent~Item : EventPortAssertion(sender,M) and "+
				"(forall t~Instant are P@t implies M@t) and "+
				"(P@birth(self) and sent in I[[sender::outgoingBuffer::element,effectiveEnd(loadOutgoingBuffer)]] "+
				"and UnchangedBut(self,sent) implies Q@effectiveEnd(self)) implies Triple(P,self,Q) >>";
			t="triple_send_event_port";}
	
		//SFS (2027-01-02):  a physical thing is sent only by what has it, which then has it no longer.
		@Assert{n="SendHolds";
			f="<<SendHolds : sent~Occurrence : Physical(sent) implies Holds(Context(self),sent,birth(self)) >>";
			t="SendHolds";}

		in :>> payload: Anything[1];
		in :>> sender: Occurrence[1] default this;
		in :>> receiver: Occurrence[0..1];

//	    ref sentMessage :>> sentTransfer: MessageTransfer, MessageAction {
//	        in :>> MessageTransfer::payload, MessageAction::payload, Transfers::SendPerformance::sentTransfer::payload;
//	        in :>> MessageTransfer::payload, MessageAction::payload;
//	    }
	}
	
	abstract action sendActions: SendAction[0..*] nonunique :> actions, sendPerformances {
		doc
		/*
		 * sendActions is the base feature for all SendActionUsages.
		 */
	}

//SFS:  get payload from receiver's incomingBuffer	
	action def AcceptMessageAction :> Action, AcceptPerformance {
		doc
		/*
		 * An AcceptMessageAction is an Action that identifies an incomingTransferToSelf
		 * of a designated receiver Occurrence, retrieving its payload from the receiver's
		 * incomingBuffer.
		 */
		//SFS:  semantics:  at some instant while the accept is performed -- after any wait -- the
		//SFS:  payload is among the contents (elements) of the receiver's incomingBuffer, and nothing
		//SFS:  in the accept's context (this) changes.  It need not be there when the accept starts.
		//SFS:  That it is then removed is not stated:  other parts may put an equal item into the
		//SFS:  buffer meanwhile.  Rule:  reduces to an implication, as BLESS reduces port input.
		@Assert{n="AcceptSemantics";
			f="<<AcceptSemantics : payload~Item : (exists "+
				"t~Instant that (birth(self) <= t and t <= effectiveEnd(self) and payload in "+
				"I[[receiver::incomingBuffer::elements,t]])) and Unchanged(self) >>";
			t="AcceptSemantics";}
		@Assert{k=AssertKind::rule; n="Accept";
			f="<<Accept : P,Q~Condition, payload~Item : "+
				"(P@birth(self) and (exists t~Instant that (birth(self) <= t and t <= "+
				"effectiveEnd(self) and payload in I[[receiver::incomingBuffer::elements,t]])) and "+
				"Unchanged(self) implies Q@effectiveEnd(self)) implies Triple(P,self,Q) >>";
			t="triple_accept";}
//SFS:  payload [1], as AcceptPerformance::payload:  every accept takes exactly one item, even
//SFS:  accept when/at/after (a ChangeSignal or TimeSignal).  receiver keeps AcceptPerformance's
//SFS:  default, this:  a redefinition with no value of its own does not inherit one.
		inout :>> payload: Anything[1];  //changed from [0..*]
		in :>> receiver: Occurrence[1] default this;
		ref acceptedMessage :>> acceptedTransfer: MessageTransfer, MessageAction {
            in :>> MessageTransfer::payload, MessageAction::payload;
        }
	}

//SFS:  AcceptAction adds nothing to AcceptMessageAction.  In the standard library an
//SFS:  AcceptMessageAction only identifies an incoming transfer, so AcceptAction waited for and
//SFS:  chose one with a nested state transition.  Here AcceptPerformance itself waits until the
//SFS:  receiver's incomingBuffer holds the payload and takes it, so a standalone accept and a
//SFS:  transition's accepter are the same behavior (AcceptSemantics, rule Accept).  Both names
//SFS:  stay:  SysML types a standalone AcceptActionUsage by AcceptAction (acceptActions) and a
//SFS:  transition's accepter by AcceptMessageAction (TransitionAction::accepter).
	action def AcceptAction :> AcceptMessageAction {
		doc
		/*
		 * An AcceptAction is an AcceptMessageAction used to type AcceptActionUsages that are
		 * not accepters for TransitionActions. It waits until a payload of the specified kind
		 * is in the receiver's incomingBuffer, then takes it.
		 */
	}
	
	abstract action acceptActions: AcceptAction[0..*] nonunique :> actions, acceptPerformances {
		doc
		/*
		 * acceptActions is the base feature for standalone AcceptActionUsages.
		 */
	}
	
	abstract action def TerminateAction :> Action {
		doc
		/*
		 * A TerminateAction is an Action that terminates a given Occurrence, meaning 
		 * that the Occurrence ends during the performance of this Action. TerminateAction
		 * is the base type for all TerminateActionUsages.
		 */
		//SFS:  semantics:  the terminated occurrence has ended by the time the terminate action is
		//SFS:  done, and nothing in its context (this) changes but the terminated occurrence and its
		//SFS:  parts, which end with it (UnchangedExcept).  Rule:  reduces to an implication.
		@Assert{n="TerminateSemantics";
			f="<<TerminateSemantics : : effectiveEnd(terminatedOccurrence) <= effectiveEnd(self) "+
				"and UnchangedExcept(self,terminatedOccurrence) >>"; t="TerminateSemantics";}
		@Assert{k=AssertKind::rule; n="Terminate";
			f="<<Terminate : P,Q~Condition : (P@birth(self) and effectiveEnd(terminatedOccurrence) "+
				"<= effectiveEnd(self) and UnchangedExcept(self,terminatedOccurrence) implies "+
				"Q@effectiveEnd(self)) implies Triple(P,self,Q) >>"; t="triple_terminate";}
		 
		in occurrence terminatedOccurrence[1] {
			doc
			/*
			 * The Occurrence to be terminated.
			 */
		}
		
		action terminateOccurrence : destroy[1] {
			in occ = terminatedOccurrence;
		}
	}
	
	abstract action terminateActions : TerminateAction[0..*] nonunique :> actions {
		doc
		/*
		 * terminateActions is the base feature for all TerminateActionUsages.
		 */
		 
		in occurrence terminatedOccurrence default that as Occurrence {
			doc
			/*
			 * The default terminatedOccurrence for a terminateAction is its
			 * featuring occurrence (which will generally be a containing Action).
			 */
		}
	}
	
	abstract action def ControlAction :> Action {
		doc
		/*
		 * A ControlAction is the Action of a control node, which has no inherent behavior.
		 */
		//SFS:  semantics:  a control node is instantaneous (start = done) and changes nothing.  Rule:
		//SFS:  a triple about it reduces to an implication.
		@Assert{n="ControlSemantics";
			f="<<ControlSemantics : : birth(self) = effectiveEnd(self) and Unchanged(self) >>";
			t="ControlSemantics";}
		@Assert{k=AssertKind::rule; n="Instantaneous";
			f="<<Instantaneous : P,Q~Condition : (forall t~Instant are P@t implies Q@t) implies "+
				"Triple(P,self,Q) >>"; t="triple_instantaneous";}
	
		bind start = done {
			doc
			/*
			 * A ControlAction is instantaneous.
			 */
		}
	}
	
	action def MergeAction :> ControlAction, MergePerformance {
		doc
		/*
		 * A MergeAction is the ControlAction for a merge node.
		 * 
		 * Note: Incoming succession connectors to a MergeAction must have source multiplicity 
		 * 0..1 and subset the incomingHBLink feature inherited from MergePerformance.
		 */
		//SFS:  rule:  a merge passes on whichever incoming branch arrived, so its precondition is the
		//SFS:  disjunction (tor) of the incoming successions' assertions; nest tor for more branches.
		@Assert{k=AssertKind::rule; n="Merge";
			f="<<Merge : P1,P2,Q~Condition : (forall t~Instant are P1@t implies Q@t) and (forall "+
				"t~Instant are P2@t implies Q@t) implies Triple(tor(P1,P2),self,Q) >>"; t="triple_merge";}
	}
	
	action def DecisionAction :> ControlAction, DecisionPerformance {
		doc
		/*
		 * A DecisionAction is the ControlAction for a decision node.
		 * 
		 * Note: Outgoing succession connectors from a DecisionAction must have target multiplicity
		 * 0..1 and subset the outgoingHBLink feature inherited from DecisionPerformance.
		 * If an outgoing succession has a guard, it should have a transitionStep typed by 
		 * DecisionTransition.
		 */
		//SFS:  rule:  some outgoing branch must be enabled -- the decision's precondition implies the
		//SFS:  disjunction G of its outgoing guards (tor(G1,...,Gn)), as BLESS requires of an execution
		//SFS:  state.  Each branch is then a DecisionTransitionAction.
		@Assert{k=AssertKind::rule; n="DecisionEnabled";
			f="<<DecisionEnabled : P,G~Condition : forall t~Instant are P@t implies G@t >>";
			t="DecisionEnabled";}
	}
	
	action def JoinAction :> ControlAction {
		doc
		/*
		 * A JoinAction is the ControlAction for a JoinNode.
		 * 
		 * Note: Join behavior results from requiring that the source multiplicity of all
		 * incoming succession connectors be 1..1.
		 */
		//SFS:  no rule of its own:  a fork and its join, with disjoint branches between them (BLESS's
		//SFS:  concurrent composition), reduce by Action's ForkJoin (2026-12-07);  branches that
		//SFS:  share features are not supported for formal verification (Hoare.kerml).
	}
	
	action def ForkAction :> ControlAction {
		doc
		/*
		 * A ForkAction is the ControlAction for a ForkNode.
		 * 
		 * Note: Fork behavior results from requiring that the target multiplicity of all
		 * outgoing succession connectors be 1..1.
		 */
		//SFS:  no rule of its own:  a fork and its join, with disjoint branches between them (BLESS's
		//SFS:  concurrent composition), reduce by Action's ForkJoin (2026-12-07);  branches that
		//SFS:  share features are not supported for formal verification (Hoare.kerml).
	}
	
	abstract action def TransitionAction :> Action, TransitionPerformance {
		doc
		/*
		 * A TransitionAction is a TransitionPerformance with an Action as transitionLinkSource.
		 * It is the base type of all TransitionUsages.
		 */
		//SFS:  semantics:  taken only when its guard holds (G is the guard as a Condition), evaluated
		//SFS:  instantaneously when the transition starts; the accepter starts the tick after (guard
		//SFS:  then accept, HJB), the effect after the accepter is done (accept then effect;  of a state
		//SFS:  transition, the source state ends the tick after the accept, and the effect starts the
		//SFS:  tick after that), and the transition is done when the effect is.  Rule:  reduces to the
		//SFS:  guard implication, carries from the guard to the accepter and from it to the effect
		//SFS:  (CarryTest, Carry), nothing in its context happening between, and triples about the
		//SFS:  accepter and the effect.
		@Assert{n="TransitionSemantics";
			f="<<TransitionSemantics : G~Condition, guard~BooleanEvaluation : (forall t~Instant are G@t "+
				"iff I[[self::guard,t]] = true) and G@birth(self) and effectiveEnd(effect) = "+
				"effectiveEnd(self) >>"; t="TransitionSemantics";}
		//SFS:  the trigger is done before the accepter starts (TransitionPerformance:  trigger, then
		//SFS:  guard, then accept), and the accepter's acceptedTransfer is the trigger, whose last
		//SFS:  step puts the payload in the receiver's incomingBuffer:  a transition's accepter does
		//SFS:  not wait, unlike a standalone accept (AcceptSemantics allows a wait).
		@Assert{n="TransitionTriggered";
			f="<<TransitionTriggered : : effectiveEnd(acceptedMessage) <= birth(accepter) >>";
			t="TransitionTriggered";}
		@Assert{k=AssertKind::rule; n="Transition";
			f="<<Transition : P,P1,R,Q,G~Condition : (forall t~Instant are P@t and G@t implies "+
				"P1@t) and CarryTest(P1,self,accepter) and Triple(P1,accepter,R) and "+
				"Carry(R,accepter,effect) and Triple(R,effect,Q) implies Triple(P,self,Q) >>";
			t="triple_transition";}
	
		in transitionLinkSource : Action :>> TransitionPerformance::transitionLinkSource;
		ref acceptedMessage : MessageTransfer, MessageAction :>> trigger {
            in :>> MessageTransfer::payload, MessageAction::payload;
        }
		
		ref receiver :>> triggerTarget;

		action accepter : AcceptMessageAction :>> 'accept';
		
		bind receiver = accepter.receiver;
		bind acceptedMessage = accepter.acceptedMessage;
		
		action effect: Action :>> TransitionPerformance::effect;		
	}
	
	action def DecisionTransitionAction :> TransitionAction, NonStateTransitionPerformance {
		doc
		/*
		 * A DecisionTransitionAction is a TransitionAction and NonStateTransitionPerformance that has a 
		 * guard, but no trigger or effects. It is the base type of TransitionUsages used as 
		 * conditional successions in action models.
		 */
		//SFS:  semantics:  a guarded succession (no trigger, no effect):  taken only when its guard G
		//SFS:  holds; instantaneous, changing nothing in its context (this).  Rule:  reduces to P and
		//SFS:  G implies Q.
		@Assert{n="GuardedTransitionSemantics";
			f="<<GuardedTransitionSemantics : G~Condition, guard~BooleanEvaluation : (forall t~Instant "+
				"are G@t iff I[[self::guard,t]] = true) and G@birth(self) and birth(self) = "+
				"effectiveEnd(self) and Unchanged(self) >>"; t="GuardedTransitionSemantics";}
		@Assert{k=AssertKind::rule; n="GuardedTransition";
			f="<<GuardedTransition : P,G,Q~Condition : (forall t~Instant are P@t and G@t implies "+
				"Q@t) implies Triple(P,self,Q) >>"; t="triple_guarded";}
	
		ref action :>> accepter[0..0];
		ref action :>> effect[0..0];
	}

	abstract action transitionActions: TransitionAction[0..*] nonunique :> actions {
		doc
		/*
		 * transitionActions is the base feature for all TransitionUsages.
		 */
	}

//SFS replace FeatureWritePerformance with SetNow	
	action def AssignmentAction :> SetNow, //FeatureWritePerformance, 
			Action {
		doc
		/*
		 * An AssignmentAction is an Action, used to type an AssignmentActionUsage. It is also a
		 * SetNow that updates the accessedFeature of its target Occurrence with
		 * the given replacementValues.
		 */
		//SFS:  semantics:  when done, the assigned feature f of the target (target::f, the usage's
		//SFS:  referent) has the replacementValues it started with, and nothing else in the
		//SFS:  assignment's context (this) has changed (Frame); state machines and actions in other
		//SFS:  parts may change freely.  replacementValues is a parameter, the value of the
		//SFS:  assignment's expression (v := b:  b's value), so it is read when the assignment starts.
		//SFS:  Rule:  BLESS's assignment axiom:  <<P>> target::f := replacementValues <<Q>> reduces
		//SFS:  to P -> WP(target::f := replacementValues, Q), the weakest precondition being the
		//SFS:  substitution Q|^{target::f}_{replacementValues} (Hoare::Subst):  Q at the state that is
		//SFS:  the start's, in the assignment's context, but with target::f = replacementValues.  Only
		//SFS:  the start matters:  P must give Subst there, where replacementValues has the value P
		//SFS:  constrains (for v := b, b's), not at every instant P holds.
		@Assert{n="AssignmentSemantics";
			f="<<AssignmentSemantics : : "+
				"I[[target::f,effectiveEnd(self)]] = I[[self::replacementValues,birth(self)]] and "+
				"Frame(self,target,f) >>"; t="AssignmentSemantics";}
		//SFS (2027-01-02):  a physical thing is changed only by what has it (Tangibility::Has), or is it.  So
		//SFS:  from its being sent until it is accepted it does not change, but for its place and its
		//SFS:  holder:  a buffer or a transfer has it, and neither assigns.
		@Assert{n="ChangesWhatItHas";
			f="<<ChangesWhatItHas : : Physical(ThingChanged(self)) implies ThingChanged(self) = Context(self) or "+
				"Has(Context(self),ThingChanged(self),birth(self)) >>";
			t="ChangesWhatItHas";}
		@Assert{k=AssertKind::rule; n="Assignment";
			f="<<Assignment : P,Q~Condition : (P@birth(self) implies "+
				"Subst(Q,self,target,f,I[[self::replacementValues,birth(self)]],birth(self))) "+
				"implies Triple(P,self,Q) >>"; t="triple_assignment";}
	
		//SFS:  target and replacementValues ARE SetNow's d and v (redefinitions, not parallel
		//SFS:  features), so the target inherits d's accessed feature f:  the referent is target.f
		in target : Occurrence[1] :>> d;
		in replacementValues : Anything[1] :>> v;
	}
	
	abstract action assignmentActions : AssignmentAction[0..*] nonunique :> actions {
		doc
		/*
		 * assignmentActions is the base feature for all AssignmentActionsUsages.
		 */
		 
//SFS (2026-12-31):  TargetOf(self), not that as Occurrence, the action the assignment is in:  the
//SFS:  assigned feature is usually the part's, which that action does not have.
        in target : Occurrence[1] default TargetOf(self) {
            doc
            /*
             * The default target for assignmentActions is the nearest occurrence around it that has
             * the assigned feature.
             */
        }
	}
	
	action def IfThenAction :> Action, IfThenPerformance {
		doc
		/*
		 * An IfThenAction is a Kernel IfThenPerformance that is also an Action. 
		 * It is the base type for all IfActionUsages.
		 */
		//SFS:  semantics:  G is ifTest as a Condition, evaluated instantaneously when the if starts.
		//SFS:  If G holds, thenClause is performed (it exists at some instant:  Domain::existsAt),
		//SFS:  starting the tick after (ifTest then thenClause, HJB:  next), and the if is done when
		//SFS:  it is.  Otherwise there is no thenClause (it never exists:  IfThenPerformance's
		//SFS:  ifTest() == thenClause->notEmpty()) and the if is instantaneous.  Rule:  BLESS's
		//SFS:  alternative with an empty else, carrying PT across the immediate succession (CarryTest).
		@Assert{n="IfThenSemantics";
			f="<<IfThenSemantics : G~Condition, ifTest~BooleanEvaluation : (forall t~Instant are G@t "+
				"iff I[[self::ifTest,t]] = true) and (G@birth(self) implies "+
				"((exists t~Instant that existsAt(thenClause,t)) and next(birth(self),birth(thenClause)) "+
				"and effectiveEnd(thenClause) = effectiveEnd(self))) and (not (G@birth(self)) implies "+
				"(birth(self) = effectiveEnd(self) and (forall t~Instant are not "+
				"existsAt(thenClause,t)))) >>"; t="IfThenSemantics";}
		@Assert{k=AssertKind::rule; n="IfThen";
			f="<<IfThen : P,PT,Q,G~Condition : (forall t~Instant are P@t and G@t implies PT@t) and "+
				"CarryTest(PT,self,thenClause) and Triple(PT,thenClause,Q) and (forall t~Instant are "+
				"P@t and not (G@t) implies Q@t) implies Triple(P,self,Q) >>"; t="triple_ifThen";}
	
		in ifTest[1];
		in action thenClause[0..1];
	}
	
	action def IfThenElseAction :> IfThenAction, IfThenElsePerformance {
		doc
		/*
		 * An IfThenElseAction is a Kernel IfThenElsePeformance that is also an IfThenAction. 
		 * It is the base type for all IfActionUsages that have an elseAction.
		 */
		//SFS:  semantics:  G is ifTest as a Condition, evaluated instantaneously when the if starts;
		//SFS:  the branch it selects is performed (it exists at some instant:  Domain::existsAt),
		//SFS:  starting the tick after (ifTest then thenClause/elseClause, HJB:  next), and the if is
		//SFS:  done when it is; the other branch never exists.  Rule:  BLESS's alternative with two
		//SFS:  guarded branches, carrying PT or PE across the immediate succession (CarryTest).
		@Assert{n="IfThenElseSemantics";
			f="<<IfThenElseSemantics : G~Condition, ifTest~BooleanEvaluation : (forall t~Instant are "+
				"G@t iff I[[self::ifTest,t]] = true) and (G@birth(self) implies "+
				"((exists t~Instant that existsAt(thenClause,t)) and next(birth(self),birth(thenClause)) "+
				"and effectiveEnd(thenClause) = effectiveEnd(self) and (forall t~Instant are not "+
				"existsAt(elseClause,t)))) and (not (G@birth(self)) implies "+
				"((exists t~Instant that existsAt(elseClause,t)) and next(birth(self),birth(elseClause)) "+
				"and effectiveEnd(elseClause) = effectiveEnd(self) and (forall t~Instant are not "+
				"existsAt(thenClause,t)))) >>"; t="IfThenElseSemantics";}
		@Assert{k=AssertKind::rule; n="IfThenElse";
			f="<<IfThenElse : P,PT,PE,Q,G~Condition : (forall t~Instant are P@t and G@t implies "+
				"PT@t) and CarryTest(PT,self,thenClause) and Triple(PT,thenClause,Q) and (forall "+
				"t~Instant are P@t and not (G@t) implies PE@t) and CarryTest(PE,self,elseClause) and "+
				"Triple(PE,elseClause,Q) implies Triple(P,self,Q) >>"; t="triple_ifThenElse";}
	
		in ifTest[1];
		in action thenClause[0..1];
		in action elseClause[0..1];
	}
	
	abstract action ifThenActions : IfThenAction[0..*] nonunique :> actions {
		doc
		/*
		 * ifThenActions is the base feature for all IfActionUsages.
		 */
	}
	
	abstract action ifThenElseActions : IfThenElseAction[0..*] nonunique :> actions {
		doc
		/*
		 * ifThenElseActions is the base feature for all IfActionUsages that have an elseAction.
		 */
	}
	
	abstract action def LoopAction :> Action {
		doc
		/*
		 * A LoopAction is the base type for all LoopActionUsages.
		 */
	
    in ref iterator;
		
		in action body[0..*] {
			doc
			/*
			 * The action that is performed repeatedly in the loop.
			 */
		}		
	}
	
	action def WhileLoopAction :> LoopAction, LoopPerformance {
		doc
		/*
		 * A WhileLoopAction is a Kernel LoopPerformance that is also a LoopAction.
		 * It is the base type for all WhileLoopActionUsages.
		 */
		//SFS:  semantics:  W and U are whileTest and untilTest as Conditions; iterations of body follow
		//SFS:  one another immediately, W tested before each and U after.  Rule (partial correctness):
		//SFS:  I is the loop's k=invariant assertion, Pb and J the body's pre- and postcondition;
		//SFS:  Carry(I,body,body):  I, true when one iteration is done, still holds when the next starts.
		//SFS:  Rule (total correctness):  WhileLoopTotal adds V, the loop's k=bound measure, which
		//SFS:  every iteration decreases (Variant) and that does not grow from one iteration to the next
		//SFS:  (CarryBound); the loop then ends after at most V iterations.
		@Assert{n="WhileLoopTests";
			f="<<WhileLoopTests : W,U~Condition, whileTest,untilTest~BooleanEvaluation : forall "+
				"t~Instant are (W@t iff I[[self::whileTest,t]] = true) and (U@t iff "+
				"I[[self::untilTest,t]] = true) >>"; t="WhileLoopTests";}
		@Assert{k=AssertKind::rule; n="WhileLoop";
			f="<<WhileLoop : P,I,Pb,J,Q,W,U~Condition : (forall t~Instant are P@t implies I@t) and "+
				"(forall t~Instant are I@t and W@t implies Pb@t) and Triple(Pb,body,J) and (forall "+
				"t~Instant are J@t and not (U@t) implies I@t) and Carry(I,body,body) and (forall "+
				"t~Instant are I@t and not (W@t) implies Q@t) and (forall t~Instant are J@t and U@t "+
				"implies Q@t) implies Triple(P,self,Q) >>"; t="triple_while";}
		@Assert{k=AssertKind::rule; n="WhileLoopTotal";
			f="<<WhileLoopTotal : P,I,Pb,J,Q,W,U~Condition, V~Measure : (forall t~Instant are P@t "+
				"implies I@t) and (forall t~Instant are I@t and W@t implies Pb@t) and "+
				"Triple(Pb,body,J) and (forall t~Instant are J@t and not (U@t) implies I@t) and "+
				"Carry(I,body,body) and (forall t~Instant are I@t and not (W@t) implies Q@t) and "+
				"(forall t~Instant are J@t and U@t implies Q@t) and Variant(Pb,body,V) and "+
				"CarryBound(V,body,body) implies TotalTriple(P,self,Q) >>"; t="triple_while_total";}

//SFS:  use trueComputations instead of {true}	
		in whileTest default Performances::trueComputations {  //{true} {
			doc
			/*
			 * A Boolean expression that must be true for the loop to continue.
			 * It is evaluated before the body is performed and is always evaluated at 
			 * least once.
			 */
		}
		
		in action body {
			doc
			/*
			 * The action that is performed while the whileTest is true and the
			 * untilTest is false.
			 */
		}

//SFS:  use falseComputations instead of {false}		
		in untilTest default Performances::falseComputations {  //{false} {
			doc
			/*
			 * A Boolean expression that must be false for the loop to continue.
			 * It is evaluated after the body is performed.
			 */
		}
	}
	
	action def ForLoopAction :> LoopAction {
		doc
		/*
		 * A ForLoopAction is a LoopAction that iterates over an ordered sequence of values.
		 * It is the base type for all ForLoopActionUsages.
		 */
		//SFS:  no rule of its own:  a for loop is eliminated through its definition below --
		//SFS:  initialization then whileLoop, whose body assigns var, performs body, and assigns index
		//SFS:  -- by the Sequence, WhileLoop, and Assignment rules.
	
		protected ref var[0..1] :> seq {
			doc
			/*
			 * The loop variable that is assigned successive elements of seq on each
			 * iteration of the loop.
			 */
		}
		
		in ref seq {
			doc
			/*
			 * The sequence of values over which the loop iterates.
			 */
		}
		
		in action body {
			doc
			/*
			 * The action that is performed on each iteration of the loop.
			 */
		}
		
		private attribute index : Positive {
			doc
			/*
			 * The index of the element of seq assigned to var on the current iteration
			 * of the loop.
			 */
		}
		
		private action initialization
			assign index := 1;
		then private action whileLoop
			while index <= size(seq) {
				assign var := seq#(index);
				then perform body;
				then assign index := index + 1;
			}
	}
	
	abstract action loopActions : LoopAction[0..*] nonunique :> actions {
		doc
		/*
		 * loopActions is the base feature for all LoopActionUsages.
		 */
	}
	
	abstract action whileLoopActions : WhileLoopAction[0..*] nonunique :> loopActions {
		doc
		/*
		 * whileLoopActions is the base feature for all WhileLoopActionUsages.
		 */
	}
	
	abstract action forLoopActions : ForLoopAction[0..*] nonunique :> loopActions {
		doc
		/*
		 * forLoopActions is the base feature for all ForLoopActionUsages.
		 */
	}
}