// ItemPortInterface.sysml

package IPI {
  doc /*
   * This package implements AADL-style port comunication differently than AADL.sysml
   * 
   * The differences are:
   *   Items are exchanged between components through ports instead of Parts.
   *   The value of an Item (if any) must be information, specialization of Base::DataValue.
   *   Interfaces are used to connect ports.  (Interfaces have been adopted by AADL.sysml, but differently.)
   *   The biggest difference is the methodology of specializing Item/Port/Interface definitions rather than usages.
   */

//  public import AADL::*;
  private import Interfaces::BinaryInterface;
  private import Transfers::MessageTransfer;
  private import Occurrences::HJB;
  private import Tangibility::Virtual;
//  private import Assertion::Assert;
  private import Assert::*;  //SFS (2026-11-30):  the event connections' semantics

// Items

//SFS (2027-01-02):  an AADL port carries information, so what it carries is virtual, and each send sends
//SFS:  a copy.  A physical thing is sent through a port whose item is Physical (Tangibility).
  item def AadlEvent :> Virtual;
  port def AadlFeature;
  part def Thread;
  part def System;
  part def Process;
  part def Device;
  port def BusAccess;
  
  abstract item def AadlData :> Virtual {
    doc 
    /* specialize AadlData and specialize 'value'
     * to be data type sent/received by the AADL data port
     */
    attribute value : Base::DataValue;
  }
  
  abstract item def AadlEventData :> AadlEvent {
    doc 
    /* specialize AadlEventData and specialize 'value'
     * to be data type sent/received by the AADL event data port
     */
    //SFS (2027-01-02):  an event that has a value is an event, so accept AadlEvent via p takes what
    //SFS:  arrives at an event data port, as at an event port;  it was not one, and the accept waited
    //SFS:  without end
    attribute value : Base::DataValue;
  }

// Ports

  port def EventPort :> AadlFeature {
    out item itm : AadlEvent; 
  }
  port def '~EventPort' :> EventPort::'~EventPort' {
    doc /* needed to avoid multiple inheritance issue with conjugation */
  }

  abstract port def DataPort :> AadlFeature {
    doc
    /*
     * Specialize DataPort for the specialized item
     * AadlData which specifies the data type of the
     * payload of the items sent.
     * Conjugate the DataPort specialization for 'in' ports
     */
    out item itm : AadlData;
//    attribute Base_Address : Memory_Properties::Base_Address;
  }
  port def '~DataPort' :> DataPort::'~DataPort' {
    doc /* needed to avoid multiple inheritance issue with conjugation */
  }
  
  abstract port def EventDataPort :> AadlFeature {
    doc
    /*
     * Specialize EventDataPort for the specialized item
     * AadlEventData which specifies the data type of the
     * payload of the items sent.
     * Conjugate the DataPort specialization for 'in' ports
     */
    out item itm : AadlEventData;
  //  attribute Base_Address : Memory_Properties::Base_Address;
  //  attribute Queue_Size : Communication_Properties::Queue_Size default 1;
  }
  port def '~EventDataPort' :> EventDataPort::'~EventDataPort' {
    doc
    /*
     * needed to avoid multiple inheritance issue with conjugation
     * the item of an 'in' event data port is the one last taken from it, so after accept
     * AadlEvent via p, p.itm.value is the value that came with the event accepted, until the next
     * accept via p;  when several wait, each accept takes one, in order, and itm is that one (AADL's
     * dequeued value).  Before its first accept nothing says what itm is:  read it after an accept,
     * not in a dispatch condition
     */
    //SFS (2027-01-02):  nothing said what itm is
    binding takenItem bind itm = incomingBuffer.lastTaken;
  }

  abstract port def FeatureGroup :> AadlFeature {
    doc
    /*
     * Specialize FeatureGroup by adding SysML ports for AADL features
     */
  }

// Interfaces

  abstract interface def MessageInterface :> BinaryInterface {
    doc
    /*
     * an interface between two ports that moves every payload sent via its source to its target,
     * each by a message of its own:  from the source's outgoing buffer, starting at the tick after the
     * payload is loaded, before another can replace it, to the target's incoming buffer
     * the part sending does not know of it:  any number of interfaces may leave a port, each
     * moving all that is sent via it (a multicast, of what is Virtual), or none, when what is
     * sent disappears, as at a port connected to nothing in AADL
     * what is Physical neither multiplies nor disappears:  exactly one interface must leave the port it is
     * sent via;  with none it waits there, and no other can be sent
     * SFS (2027-01-01):  the message is between the ports, not their items (itm), since it is a
     * port that is sent and accepted via;  there was one 'move' in each interface, and nothing
     * said when, or how often, it is performed
     * it is an action typed MessageTransfer, as SendPerformance's sendTransfer is, not 'flow move :
     * Message':  a flow with ends of its own is a Flow, whatever its type (SysML 8.3.16.3,
     * checkFlowUsageFlowSpecialization), and a Flow does not use the buffers (Transfers::Transfer)
     */
    action move : MessageTransfer[0..*] {
        end :>> source ::> MessageInterface::source;
        end :>> target ::> MessageInterface::target;
      }
    // each payload loaded is followed by exactly one move, and each move follows one
    succession moveEach : HJB first [1] source.outgoingBuffer.put then [1] move;
  }

  interface def EventConnection :> MessageInterface {
    doc
    /*
     * use EventConnection to connect an 'out' event port to an 'in' event port
     * 'move' performs message transfer from source to target, immediately (MessageInterface)
     * each event sent at source arrives at target no earlier (Domain::Arrives)
     */
    end source : EventPort :>> source;
    end target : '~EventPort' :>> target; 
    
    //SFS (2026-11-30):  what it does with its event (Lean SFS.EventConnectionSemantics)
    @Assert{n="EventConnectionSemantics";
      f="<< EventConnectionSemantics : source,target~Occurrence : forall t~Instant are "+
        "Occurs(source,t) implies (exists u~Instant that t <= u and Arrives(target,u)) >>";
      t="EventConnectionSemantics";}
  }

  interface def EventConnectionOut :> MessageInterface {
    doc
    /*
     * use EventConnectionOut to connect an 'out' event port of a contained part
     * to an 'out' event port of the containing part
     * each event occurring at source occurs at target, no earlier, at the same seconds:  the
     * containing part's Forward takes microsteps
     */
    end source : EventPort :>> source;
    end target : EventPort :>> target; 
    
    //SFS (2026-11-30):  what it does with its event (Lean SFS.EventConnectionOutSemantics)
    @Assert{n="EventConnectionOutSemantics";
      f="<< EventConnectionOutSemantics : source,target~Occurrence : forall t~Instant are "+
        "Occurs(source,t) implies (exists u~Instant that t <= u and seconds(u) = seconds(t) and "+
        "Occurs(target,u)) >>";
      t="EventConnectionOutSemantics";}
  }

  interface def EventConnectionIn :> MessageInterface {
    doc
    /*
     * use EventConnectionIn to connect an 'in' event port of a containing part
     * to an 'in' event port of the contained part
     * each event arriving at source arrives at target, no earlier, at the same seconds:  the
     * containing part's Forward takes microsteps
     */
    end source : '~EventPort' :>> source;
    end target : '~EventPort' :>> target; 
    
    //SFS (2026-11-30):  what it does with its event (Lean SFS.EventConnectionInSemantics)
    @Assert{n="EventConnectionInSemantics";
      f="<< EventConnectionInSemantics : source,target~Occurrence : forall t~Instant are "+
        "Arrives(source,t) implies (exists u~Instant that t <= u and seconds(u) = seconds(t) and "+
        "Arrives(target,u)) >>";
      t="EventConnectionInSemantics";}
  }

  interface def DataConnection :> BinaryInterface {
    doc
    /*
     * use DataConnection to connect an 'out' data port to an 'in' data port
     * DataConnection is used to read a value at will:  the target's item has the value last sent
     * 'move' sets the value of the target's item to that of the source's, after each send via source,
     * starting at the next tick;  as with a MessageInterface, any number may leave a port, or none
     * SFS (2027-01-01):  it was a message, which put the item in the target's incoming buffer, where
     * nothing takes it, since a data port is read, not accepted via;  it is the value that is set, not
     * the item, so what the source's part assigns to its own item is not seen until it is sent
     */
    end source : DataPort :>> source;
    end target : '~DataPort' :>> target; 

    action move[0..*] {
      // what was sent:  read when move starts, before anything can be assigned after the send
      attribute sent : Base::DataValue := DataConnection::source.itm.value;
      action setItem assign DataConnection::target.itm.value := sent;
      succession : HJB first start then setItem;
      succession : HJB first setItem then done;
    }
    // each send via source is followed by exactly one move, and each move follows one
    succession moveEach : HJB first [1] source.outgoingBuffer.put then [1] move;
  }

  interface def DataConnectionOut :> BinaryInterface {
    doc
    /*
     * use DataConnectionOut to connect an 'out' data port of a contained part
     * to an 'out' data port of a containing part
     * the container's port is the contained part's, seen from outside:  they have the same item, and
     * what is sent via one is sent via the other, so nothing is forwarded (2027-01-01)
     */
    end source : DataPort :>> source;
    end target : DataPort :>> target; 

    binding sameItem bind target.itm = source.itm;
    binding sameSends bind target.outgoingBuffer = source.outgoingBuffer;
  }

  interface def DataConnectionIn :> BinaryInterface {
    doc
    /*
     * use DataConnectionIn to connect an 'in' data port of a containing part
     * to an 'in' data port of a contained part
     * the contained part's port is the container's, seen from inside:  they have the same item, so
     * nothing is forwarded (2027-01-01)
     */
    end source : '~DataPort' :>> source;
    end target : '~DataPort' :>> target; 

    binding sameItem bind target.itm = source.itm;
  }

  interface def EventDataConnection :> MessageInterface {
    doc
    /*
     * use EventDataConnection to connect an 'out' event-data port to an 'in' event-data port
     * 'move' performs message transfer from source to target
     */
    end source : EventDataPort :>> source;
    end target : ~EventDataPort :>> target; 
  }

  interface def EventDataConnectionOut :> MessageInterface {
    doc
    /*
     * use EventDataConnectionOut to connect an 'out' event-data port of a contained part
     * to an 'out' event-data port of a containing part
     */
    end source : EventDataPort :>> source;
    end target : EventDataPort :>> target; 
  }

  interface def EventDataConnectionIn :> MessageInterface {
    doc
    /*
     * use EventDataConnectionin to connect an 'in' event-data port of a containing part
     * to an 'in' event-data port of a contained part
     */
    end source : '~EventDataPort' :>> source;
    end target : '~EventDataPort' :>> target; 
  }

  interface def FeatureGroupConnection :> BinaryInterface {
    doc
    /*
     * use FeatureGroupConnection to connect a feature group to its conjugate
     *
     * must add an interface for each port in the feature group, in its own direction:
     * "interface x : EventConnection connect source.x to target.x;"
     */
    end source : FeatureGroup :>> source;
    end target : ~FeatureGroup :>> target;
  }

// Forwarding

  action def Forward {
    doc
    /*
     * use Forward, an action of a part, at each of its event and event data ports with connections on
     * both sides (a data port needs none:  its delegations are bindings):
     * a delegation inside the part and a connection outside it, up or down the hierarchy (an
     * 'in' port delegated in, an 'out' port delegated out);  port_item is the port (each of a
     * feature group's members has its own Forward), not its item, itm (2027-01-01)
     * each item a connection's 'move' brings to port_item, into its incoming buffer, Forward
     * accepts and sends on via port_item, from its outgoing buffer, where the connections on
     * the other side, one or more, move it on;  without it, the item stays at the port, where
     * nothing of the part's takes it
     * SFS (2026-12-15):  a port cannot own an action (its usages other than ports are
     * referential), so the part owning the port does the forwarding
     */
    in port port_item;
    first start then again;
    merge again;
    then action receive accept received : Base::Anything via port_item;
    then action pass send receive.received via port_item;
    then again;
  }

}