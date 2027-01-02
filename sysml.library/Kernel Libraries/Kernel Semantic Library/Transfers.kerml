standard library package Transfers {
    doc
    /*
     * This package defines the transfer interactions used to type flows.
     */

    private import Base::Anything;
    private import Occurrences::*;
    private import Links::*;
    private import Objects::BinaryLinkObject;
    private import Performances::Performance;
    private import Performances::performances;
    private import ScalarValues::Boolean;
    private import ScalarValues::Natural;
    private import SequenceFunctions::*;
//SFS:
    private import ScalarValues::NumericalValue;
    private import QuantityCalculations::ConvertQuantity;
    private import Domain::seconds;
    private import Performances::BooleanEvaluation;
    private import ISQBase::DurationValue;
    private import ControlFunctions::select;
    private import Tangibility::Physical;
    private import Tangibility::Virtual;
    private import Tangibility::copy;
    private import Assertion::Assert;
    private import AssertKinds::*;  //SFS:  @Assert{k=...}
    private import Occurrences::HJB;
   
    
    interaction Transfer specializes Performance, BinaryLink {
        doc
        /*
         * A Transfer represents the transfer of a payload from the source of the interaction 
         * to the target of the interaction.
         */
    
        end feature source: Occurrence redefines BinaryLink::source {
            doc
            /*
             * The entity whose output is the source of the payload to be transferred.
             */
//SFS:  replace sourceOutput with Occurrence.outgoingBuffer        
            feature sourceOutput: Anything[0..*];
        }
        
        end feature target: Occurrence redefines BinaryLink::target {
            doc
            /*
             * The entity whose input is the target of the payload to be transferred.
             */
//SFS:  replace targetInput with Occurrence.incomingBuffer        
            feature targetInput: Anything[0..*];
        }
        
        feature isInstant: Boolean[1] {
            doc
            /*
             * If isInstance is true, then the transfer is instantaneous.
             * Alternatively, set transferDuration to 0
             */
//SFS:  `isInstant = true`, not bare `isInstant`:  the DSL has no Boolean-feature-
//SFS:  as-proposition coercion, so a bare name as a whole proposition fails
//SFS:  "unknown identifier" (see Assert.lean's note).  `= true` compares the
//SFS:  feature's value set with `true`'s, which makes the antecedent a genuine Prop.
            @Assert{f="<< isInstant = true implies birth(self) = death(self) >>";}
        }

//SFS:  change from NumericValue to DurationValue which requires a time unit
        feature transferDuration: DurationValue[1] default 0 [SI::s] {
            doc
            /*
             * If isInstant is false, then transferDuration is the duration of the transfer.
             */
        }   

//SFS:  make payload multiplicity 1
        var feature payload: Anything[1] {
            doc
            /*
             * The thing that is to be transferred.
             */
        }

//SFS:  only Virtual payloads can be multicast -- a Physical payload cannot be in two places at
//SFS:  once, so if payload is Physical, no other transfer from source moves it.  Until 2027-01-02
//SFS:  this said that source had no other transfer, of anything, but two trucks that left one dock may be
//SFS:  on the road together.  Keyed on payload's own
//SFS:  type, not source's -- source (the port/item feature acting as the output slot) and payload
//SFS:  (the value actually flowing through it) are different occurrences, and it's payload that a
//SFS:  second transfer would duplicate.  It is so because a transfer that gets it has it (Physical::holder).
        inv { payload istype Physical implies
            size(source.outgoingTransfersFromSelf->select{in t : Transfer; t.payload == payload}) <= 1 }

//SFS:  only a transfer that is not a FlowTransfer -- a message, sent or flowing through a
//SFS:  message connection -- moves its payload through the buffers:  from the source's
//SFS:  outgoingBuffer to the target's incomingBuffer, where an accept takes it.  A FlowTransfer
//SFS:  picks its payload up from the source's output feature and drops it off in the target's
//SFS:  input feature (FlowTransfer's FlowPickUp and FlowDropOff), so flows do not fill buffers.
        private feature bufNum : Natural[1] = if self istype FlowTransfer ? 0 else 1;

//SFS:  the delay is time, not a step:  it was a step typed by TriggerAfter, a function, so under
//SFS:  SFS an immediate evaluation, not an occurrence, and not admissible in a succession.  The
//SFS:  payload is put to the target transferDuration after it is gotten from the source (when the
//SFS:  TimeSignal TriggerAfter returned would have been due);  with no duration, a later microstep.
        succession first [bufNum] getPayloadFromSource then [bufNum] putPayloadToTarget;
        inv { bufNum == 0 or seconds(putPayloadToTarget.startShot) ==
                seconds(getPayloadFromSource.endShot) + ConvertQuantity(transferDuration, SI::s).num }

        private feature mover : Transfer[1] = self;  //SFS (2027-01-02):  this, as a step of it names it

//SFS:  add steps to move payload 
        step getPayloadFromSource[bufNum] : source.outgoingBuffer.get {
            in taker = mover;  //SFS (2027-01-02):  which has it, if it is physical, until it is put
            out payload;
        }

//SFS (2026-12-31):  the payload is what was taken from the source.  Nothing said so:  when a second
//SFS:  send replaced what was in the outgoingBuffer before the first one's transfer got it, that
//SFS:  transfer got the second payload and delivered the first.
        private binding payloadGotten[bufNum] of [0..1] payload = [0..1] getPayloadFromSource.payload;

        step putPayloadToTarget[bufNum] : target.incomingBuffer.put {
//SFS (2026-12-31):  the transfer's payload.  It had no value, so nothing was put to the target.
            in payload = Transfer::payload;
        }   

        // feature payloadNum: Natural [1] = size(payload);
        
        // private instantNum: Natural[1] = if isInstant? 1 else 0;
        // private binding instant[instantNum] of [0..1] startShot = [0..1] endShot {
        //     doc
        //     /*
        //      * If isInstant is true, then the start and end of the transfer happen at the same time.
        //      */
        // }
    }
    
    interaction MessageTransfer specializes Transfer {
        doc
        /*
         * A MessageTransfer is a Transfer that does not specify where the payload is picked
         * up and dropped off (see FlowTransfer). They are sent by SendPerformances and
         * accepted by AcceptPerformances.
         */
    }
     
    interaction FlowTransfer specializes Transfer disjoint from MessageTransfer {
        doc
        /*
         * A FlowTransfer is a Transfer identifying an output feature of the source from which
         * to pick up a payload and an input feature of the target to which to drop it off. They can
         * start when the payload is available at the source and move or copy it to the target.
         */
//SFS:  a flow does not use the buffers (Transfer::bufNum):  its payload is a value of the source's
//SFS:  output feature when it starts, and of the target's input feature when it is done.
        @Assert{n="FlowPickUp"; f="<<FlowPickUp : payload~Item : "+
            "payload in I[[source::sourceOutput,birth(self)]] >>";}
        @Assert{n="FlowDropOff"; f="<<FlowDropOff : payload~Item : "+
            "payload in I[[target::targetInput,effectiveEnd(self)]] >>";}
//SFS (2027-01-02):  a physical payload is then no longer at the source, and while it flows, the flow has it.
        @Assert{n="FlowMoves"; f="<<FlowMoves : payload~Item, physical~Occurrence : Physical(physical) implies "+
            "not (payload in I[[source::sourceOutput,effectiveEnd(self)]]) >>";}
        private feature physical : Physical[0..1] = if payload istype Physical ? payload as Physical else null;

// SFS:  remove isMove and isPush         
        // feature isMove: Boolean[1] default true {
        //     doc
        //     /*
        //      * If isMove is true, then the entire payload leaves the source at the start
        //      * of the transfer.
        //      */
        // }
        
        // feature isPush: Boolean[1] default true {
        //     doc
        //     /*
        //      * If isPush is true, then the transfer begins when the payload is available
        //      * at the source.
        //      */
        // }

//SFS:  remove payloadNum        
//         connector sourceOutputLink: BinaryLinkObject[1] {
// //        connector sourceOutputLink: BinaryLinkObject[payloadNum] {
//             doc
//             /*
//              * The output of the payloads from the sourceOutput.
//              */
        
//             end [1] feature transferSource references source;
//             end [1] feature transferPayload references payload; // subsets transferSource.sourceOutput;
// //            end [payloadNum] feature transferPayload references payload subsets transferSource.sourceOutput;
//         }
        
//         connector targetInputLink: BinaryLinkObject[1] {
// //        connector targetInputLink: BinaryLinkObject[payloadNum] {
//             doc
//             /*
//              * The input of the payload to the targetInput.
//              */
        
//             end [1] feature transferTarget references target;
//             end [1] feature transferPayload references payload; // subsets transferTarget.targetInput;
// //            end [payloadNum] feature transferPayload references payload subsets transferTarget.targetInput;
//         }
        
        // private connector sending: HappensDuring[payloadNum] from [1] startShot to [payloadNum] sourceOutputLink {
        //   doc
        //     /*
        //      * The start of the transfer happens during the output of each of the payloads from the
        //      * source. 
        //      */
        // }
        
        // private connector moving: HappensWhile[0..*] from [0..*] sourceOutputLink.endShot to [0..1] startShot {
        //     doc
        //     /*
        //      * If isMove is true, then all payloads leave the source at the start
        //      * of the transfer.
        //      */
        // }
        // private inv { isMove implies size(moving) == size(sourceOutputLink) }
        
        // private connector pushing: HappensWhile[0..*] from [0..*] sourceOutputLink.startShot to [0..1] startShot {
        //     doc
        //     /*
        //      * If isPush is true, then the transfer begins when the payloads are available
        //      * at the source.
        //      */
        // }
        // private inv { isPush implies size(pushing) == size(sourceOutputLink) }
        
        // private connector delivering: HappensWhile[payloadNum] from [payloadNum] targetInputLink.startShot to [1] endShot {
        //     doc
        //     /*
        //      * The input of each of the payloads to the target starts at the end of the transfer.
        //      */
        // }
    }
    
    interaction TransferBefore specializes Transfer, HappensBefore intersects Transfer, HappensBefore {
        doc
        /*
         * TransferBefore is a specialization of Transfer in which the source happens before
         * the transfer, which happens before the target.
         */
    
        end feature source: Occurrence redefines Transfer::source, HappensBefore::earlierOccurrence;
        end feature target: Occurrence redefines Transfer::target, HappensBefore::laterOccurrence;
        
        feature self: TransferBefore redefines Performance::self;
        
        private succession source then self;
        private succession self then target;
    }
    
    interaction FlowTransferBefore specializes TransferBefore, FlowTransfer intersects FlowTransfer, TransferBefore {
        doc
        /*
         * FlowTransferBefore is a FlowTransfer that is also a TransferBefore. 
         */
         
        end feature source: Occurrence redefines Transfer::source, TransferBefore::source;
        end feature target: Occurrence redefines Transfer::target, TransferBefore::target;

//SFS:  the source is done before this starts, and the target starts after this is done, so the
//SFS:  payload is the source's output when the source is done, and the target's input when the
//SFS:  target starts (KerML 7.4.10's `succession flow focus.image to shoot.image`).  These agree
//SFS:  with FlowTransfer's FlowPickUp and FlowDropOff, at this transfer's own start and end, by the
//SFS:  persistence of parameter values (Book df-param-out, df-param-in):  an output keeps its value
//SFS:  after its performance is done, and an input has its value before its performance starts.
        @Assert{n="FlowPickUpBefore"; f="<<FlowPickUpBefore : payload~Item : "+
            "payload in I[[source::sourceOutput,effectiveEnd(source)]] >>";}
        @Assert{n="FlowDropOffBefore"; f="<<FlowDropOffBefore : payload~Item : "+
            "payload in I[[target::targetInput,birth(target)]] >>";}

//SFS:  semantics:  read through the persistence of parameter values, FlowPickUpBefore and
//SFS:  FlowDropOffBefore make a succession flow an assignment of the source's output to the
//SFS:  target's input:  when it is done, targetInput has the value sourceOutput had when it
//SFS:  started (single-valued output and input), and nothing else in its context (this) has
//SFS:  changed (Frame).  Rule:  the assignment rule (Hoare::Subst) with that value.
        @Assert{n="SuccessionFlowSemantics";
            f="<<SuccessionFlowSemantics : : "+
                "I[[target::targetInput,effectiveEnd(self)]] = I[[source::sourceOutput,birth(self)]] "+
                "and Frame(self,target,targetInput) >>"; t="SuccessionFlowSemantics";}
        @Assert{k=AssertKind::rule; n="SuccessionFlow";
            f="<<SuccessionFlow : P,Q~Condition : "+
                "(forall t~Instant are P@t implies "+
                "Subst(Q,self,target,targetInput,I[[source::sourceOutput,t]],t)) implies "+
                "Triple(P,self,Q) >>"; t="triple_succession_flow";}
    }

//SFS new:  a TransferBefore whose successions are immediate (HJB):  it starts the tick after its
//SFS:  source is done, and its target starts the tick after it is done.  Not itself an HJB link
//SFS:  between source and target:  the transfer takes at least one tick between them.
    interaction TransferJustBefore specializes TransferBefore {
        doc
        /*
         * TransferJustBefore is a TransferBefore in which the source happens just before
         * the transfer, which happens just before the target.
         */

        end feature source: Occurrence redefines TransferBefore::source;
        end feature target: Occurrence redefines TransferBefore::target;

        feature self: TransferJustBefore redefines TransferBefore::self;

        private succession : HJB first source then self;
        private succession : HJB first self then target;
    }

//SFS new
    interaction FlowTransferJustBefore specializes TransferJustBefore, FlowTransferBefore
        intersects TransferJustBefore, FlowTransferBefore {
        doc
        /*
         * FlowTransferJustBefore is a FlowTransferBefore that is also a TransferJustBefore.
         */

        end feature source: Occurrence redefines TransferJustBefore::source, FlowTransferBefore::source;
        end feature target: Occurrence redefines TransferJustBefore::target, FlowTransferBefore::target;
    }

    abstract step transfers: Transfer[0..*] nonunique subsets performances, binaryLinks {
        doc
        /*
         * transfers is a specialization of performances and binaryLinks restricted to type 
         * Transfer.
         */
    
        end feature source: Occurrence redefines Transfer::source, binaryLinks::source;
        end feature target: Occurrence redefines Transfer::target, binaryLinks::target;
    }
    
    abstract step messageTransfers: MessageTransfer[0..*] nonunique subsets transfers {
        doc
        /*
         * messageTransfers is a specialization of transfers restricted to type MessageTransfers.
         */
        
        end feature source: Occurrence redefines MessageTransfer::source, transfers::source;
        end feature target: Occurrence redefines MessageTransfer::target, transfers::target;      
    }
    
    abstract flow flowTransfers: FlowTransfer[0..*] nonunique subsets transfers {
        doc
        /*
         * flowTransfers is a specialization of transfers restricted to type FlowTransfers.
         * It is the default subsetting for non-succession flows.
         */
         
        end feature source: Occurrence redefines FlowTransfer::source, transfers::source;
        end feature target: Occurrence redefines FlowTransfer::target, transfers::target;
    }
      
    abstract flow transfersBefore: TransferBefore[0..*] nonunique subsets transfers, happensBeforeLinks
        intersects transfers, happensBeforeLinks {
        doc
        /*
         * transfersBefore is a specialization of transfers and happensBeforeLinks restricted to
         * type TransferBefore.
         */
    
        end feature source: Occurrence redefines TransferBefore::source, transfers::source, happensBeforeLinks::earlierOccurrence;
        end feature target: Occurrence redefines TransferBefore::target, transfers::target, happensBeforeLinks::laterOccurrence;
    }
    
    abstract flow flowTransfersBefore: FlowTransferBefore[0..*] nonunique subsets flowTransfers, transfersBefore
        intersects flowTransfers, transfersBefore {
        doc
        /*
         * flowTransfersBefore is a specialization of flowTransfers and transfersBefore that is restricted
         * to type FlowTransferBefore. IT is the default subsetting for succession flows.
         */
    
        end feature source: Occurrence redefines FlowTransferBefore::source, flowTransfers::source, transfersBefore::source;
        end feature target: Occurrence redefines FlowTransferBefore::target, flowTransfers::target, transfersBefore::target;
    }

//SFS:  new
    behavior SendPerformance specializes Performance  {
        doc
        /*
         * SendPerformances are Performance that load a payload into the sender's outgoingBuffer
         * then, if there is a receiver, move it there with a MessageTransfer.  A send via one of the
         * part's own ports names none (Actions::SendAction):  the payload stays in the port's
         * outgoingBuffer until the next send, and each interface leaving the port, if there are any,
         * moves it with a message of its own (IPI::MessageInterface).
         */
    
        in feature payload[1];  //changed from [0..*]
//SFS (2027-01-02):  what is sent:  a physical payload itself, which the sender then no longer has, or a copy of a
//SFS:  virtual one, as it is when the send starts.  It was the payload itself, whatever it was, so what its sender
//SFS:  then gave it, its receiver saw, and an item sent twice before it was taken was one item.
//SFS:  So everything sent must be Physical or Virtual (the SFS Proof Assistant's VCgen checks it);  a data value is sent in a Virtual item.
        feature sent : Anything[1] := if payload istype Virtual ? copy(payload as Virtual) else payload;
        in feature sender: Occurrence[1] default this;
//SFS:  [0..1] again (2026-12-31), as the standard library's;  it was [1], which no send via a port gives
        in feature receiver: Occurrence[0..1];
        private feature recNum : Natural[1] = size(receiver);

        succession : HJB first [1] loadOutgoingBuffer then [recNum] sendTransfer;

        step loadOutgoingBuffer[1] : sender.outgoingBuffer.put {
            in value = sent;
        }
        
        step sendTransfer: MessageTransfer [recNum] {
            feature redefines payload = SendPerformance::sent;
            end feature redefines source = sender;
            end feature redefines target = receiver;
        }

    }

    // behavior SendPerformance specializes Performance  {
    //     doc
    //     /*
    //      * SendPerformances are Performance that require an outgoingTransferFromSelf 
    //      * from a designated sender Occurrence carrying a given payload, optionally to a designated receiver.
    //      */
    //     in feature payload [0..*];
    //     in feature sender: Occurrence[1] default this;
    //     in feature receiver: Occurrence[0..1];
    //     feature sentTransfer: MessageTransfer [1] subsets sender.outgoingTransfersFromSelf {
    //         feature redefines payload = SendPerformance::payload;
    //     }
    //     binding [0..1] receiver.incomingTransfersToSelf = [1] sentTransfer;
    //     succession self then sentTransfer;
    // }

//SFS:  new    
    behavior AcceptPerformance specializes Performance {
        doc
        /*
         * A transfer automatically puts the payload in the target's incomingBuffer, so
         * AcceptPerformance takes its payload from the receiver's incomingBuffer with
         * RunTimeServices::Buffer::take, which blocks:  it waits until the payload is there,
         * then removes it.  An accept never returns an empty payload, as a get or matching on a
         * buffer with nothing suitable in it would. The payload's declared type limits what
         * can be taken, as SysML v2 8.4.13.6 requires an incomingTransfer whose transferred
         * values conform to the acceptedItem parameter, rather than whatever is at the head of
         * the buffer. Which conforming item is taken is not determined:  KerML's istype needs
         * a type named in the source, so "the first conforming item" cannot be stated here
         * (see RunTimeServices::Buffer::matching).
         */
        inout feature payload[1];  //changed from [0..*]
        in feature receiver: Occurrence[1] default this;
//SFS:  acceptedTransfer is the transfer that delivered the payload taken from the buffer:  one
//SFS:  to the receiver, carrying that payload, done (its putPayloadToTarget the last step) before
//SFS:  the payload is taken.  Without this it was an arbitrary MessageTransfer, so a transition's
//SFS:  trigger (TransitionPerformance's accept.acceptedTransfer = trigger) meant nothing.
        feature acceptedTransfer: MessageTransfer[1] subsets receiver.incomingTransfersToSelf;
        inv { acceptedTransfer.payload == payload }
        succession acceptedTransfer then takePayload;

//SFS:  one blocking step, not a wait then a separate get:  a GetChangeToFalse wait followed, a
//SFS:  tick later, by a matching whose result was [0..1], so the payload could come back empty
//SFS:  (another accept on the same receiver could take the item in between).
        private feature accepter : Occurrence[1] = this;  //SFS (2027-01-02):  as a step of this names it
        step takePayload : receiver.incomingBuffer.take {
            in sample = payload;
            in taker = accepter;  //SFS (2027-01-02):  which has it, if it is physical
        }
        binding payload = takePayload.taken;
    }
    
    // behavior AcceptPerformance specializes Performance {
    //     doc
    //     /*
    //      * AcceptPerformance is a performance that requires an incomingTransferToSelf
    //      * of a desigated receiver Occurrence, providing its payload as output.
    //      */
    //     inout feature payload[0..*];
    //     in feature receiver: Occurrence[1] default this;
    //     feature acceptedTransfer: MessageTransfer[1] subsets receiver.incomingTransfersToSelf;
    //     succession acceptedTransfer then self.endShot;
    //     binding payload = acceptedTransfer.payload;
    // }

    abstract step sendPerformances: SendPerformance[0..*] nonunique subsets performances {
        doc
        /*
         * sendPerformances is a specialization of performances for SendPerformances.
         */
    }
        
    abstract step acceptPerformances: AcceptPerformance[0..*] nonunique subsets performances {
        doc
        /*
         * acceptPerformances is a specialization of performances for AcceptPerformances.
         */
    }
}