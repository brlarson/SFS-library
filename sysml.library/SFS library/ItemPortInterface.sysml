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
  private import Flows::Message;
//  private import Assertion::Assert;
  private import Assert::*;  //SFS (2026-11-30):  the event connections' semantics

// Items

  item def AadlEvent;
  port def AadlFeature;
  part def Thread;
  part def System;
  part def Process;
  part def Device;
  port def BusAccess;
  
  abstract item def AadlData {
    doc 
    /* specialize AadlData and specialize 'value'
     * to be data type sent/received by the AADL data port
     */
    attribute value : Base::DataValue;
  }
  
  abstract item def AadlEventData {
    doc 
    /* specialize AadlEventData and specialize 'value'
     * to be data type sent/received by the AADL event data port
     */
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
    doc /* needed to avoid multiple inheritance issue with conjugation */
  }

  abstract port def FeatureGroup :> AadlFeature {
    doc
    /*
     * Specialize FeatureGroup by adding SysML ports for AADL features
     */
  }

// Interfaces

  interface def EventConnection :> BinaryInterface {
    doc
    /*
     * use EventConnection to connect an 'out' event port to an 'in' event port
     * 'move' performs message transfer from source to target, immediately
     * 'move' is invoked by the sender (source)
     * each event sent at source arrives at target no earlier, at microstep 0 (Domain::Arrives):
     * an input to the part owning target, so one sent at a later microstep arrives later
     */
    end source : EventPort :>> source;
    end target : '~EventPort' :>> target; 
    
    //SFS (2026-11-30):  what it does with its event (Lean SFS.EventConnectionSemantics)
    @Assert{n="EventConnectionSemantics";
      f="<< EventConnectionSemantics : source,target~Occurrence : forall t~Instant are "+
        "Occurs(source,t) implies (exists u~Instant that t <= u and Arrives(target,u)) >>";
      t="EventConnectionSemantics";}
    flow move : Message {
        end occurrence source : AadlEvent ::> source.itm;
        end occurrence target : AadlEvent ::> target.itm;
      }
  }

  interface def EventConnectionOut :> BinaryInterface {
    doc
    /*
     * use EventConnectionOut to connect an 'out' event port of a contained part
     * to an 'out' event port of the containing part
     * each event occurring at source occurs at target, at the same instant
     */
    end source : EventPort :>> source;
    end target : EventPort :>> target; 
    
    //SFS (2026-11-30):  what it does with its event (Lean SFS.EventConnectionOutSemantics)
    @Assert{n="EventConnectionOutSemantics";
      f="<< EventConnectionOutSemantics : source,target~Occurrence : forall t~Instant are "+
        "Occurs(source,t) implies Occurs(target,t) >>";
      t="EventConnectionOutSemantics";}
    flow move : Message {
        end occurrence source : AadlEvent ::> source.itm;
        end occurrence target : AadlEvent ::> target.itm;
      }
  }

  interface def EventConnectionIn :> BinaryInterface {
    doc
    /*
     * use EventConnectionIn to connect an 'in' event port of a containing part
     * to an 'in' event port of the contained part
     * each event arriving at source arrives at target, at the same instant
     */
    end source : '~EventPort' :>> source;
    end target : '~EventPort' :>> target; 
    
    //SFS (2026-11-30):  what it does with its event (Lean SFS.EventConnectionInSemantics)
    @Assert{n="EventConnectionInSemantics";
      f="<< EventConnectionInSemantics : source,target~Occurrence : forall t~Instant are "+
        "Arrives(source,t) implies Arrives(target,t) >>";
      t="EventConnectionInSemantics";}
    flow move : Message {
        end occurrence source : AadlEvent ::> source.itm;
        end occurrence target : AadlEvent ::> target.itm;
      }
  }

  interface def DataConnection :> BinaryInterface {
    doc
    /*
     * use DataConnection to connect an 'out' data port to an 'in' data port
     * DataConnection is used to read a value at will
     * 'move' performs message transfer from source to target
     */
    end source : DataPort :>> source;
    end target : '~DataPort' :>> target; 
    
    flow move : Message {
        end occurrence source : AadlData ::> source.itm;
        end occurrence target : AadlData ::> target.itm;
      }
  }

  interface def DataConnectionOut :> BinaryInterface {
    doc
    /*
     * use DataConnectionOut to connect an 'out' data port of a contained part
     * to an 'out' data port of a containing part
     */
    end source : DataPort :>> source;
    end target : DataPort :>> target; 
    
    flow move : Message {
        end occurrence source : AadlData ::> source.itm;
        end occurrence target : AadlData ::> target.itm;
      }
  }

  interface def DataConnectionIn :> BinaryInterface {
    doc
    /*
     * use DataConnectionIn to connect an 'in' data port of a containing part
     * to an 'in' data port of a contained part
     */
    end source : '~DataPort' :>> source;
    end target : '~DataPort' :>> target; 
    
    flow move : Message {
        end occurrence source : AadlData ::> source.itm;
        end occurrence target : AadlData ::> target.itm;
      }
  }

  interface def EventDataConnection :> BinaryInterface {
    doc
    /*
     * use EventDataConnection to connect an 'out' event-data port to an 'in' event-data port
     * 'move' performs message transfer from source to target
     */
    end source : EventDataPort :>> source;
    end target : ~EventDataPort :>> target; 
    
    flow move : Message {
        end occurrence source : AadlEventData ::> source.itm;
        end occurrence target : AadlEventData ::> target.itm;
      }
  }

  interface def EventDataConnectionOut :> BinaryInterface {
    doc
    /*
     * use EventDataConnectionOut to connect an 'out' event-data port of a contained part
     * to an 'out' event-data port of a containing part
     */
    end source : EventDataPort :>> source;
    end target : EventDataPort :>> target; 
    
    flow move : Message {
        end occurrence source : AadlEventData ::> source.itm;
        end occurrence target : AadlEventData ::> target.itm;
      }
  }

  interface def EventDataConnectionIn :> BinaryInterface {
    doc
    /*
     * use EventDataConnectionin to connect an 'in' event-data port of a containing part
     * to an 'in' event-data port of a contained part
     */
    end source : '~EventDataPort' :>> source;
    end target : '~EventDataPort' :>> target; 
    
    flow move : Message {
        end occurrence source : AadlEventData ::> source.itm;
        end occurrence target : AadlEventData ::> target.itm;
      }
  }

  interface def FeatureGroupConnection :> BinaryInterface {
    doc
    /*
     * use FeatureGroupConnection to connect a feature group to its conjugate
     *
     * must add "flow moveX : Message" for each item in the feature group
     */
    end source : FeatureGroup :>> source;
    end target : ~FeatureGroup :>> target; 
    
  }

// Forwarding

  action def Forward {
    doc
    /*
     * use Forward, an action of a part, at each of its ports with connections on both sides:
     * a delegation inside the part and a connection outside it, up or down the hierarchy (an
     * 'in' port delegated in, an 'out' port delegated out);  port_item is the port's item, itm
     * (a feature group's member's, for a feature group)
     * each item a connection's 'move' brings to port_item, into its incoming buffer, Forward
     * accepts and sends on through port_item, from its outgoing buffer, where the connection on
     * the other side moves it on;  without it, the item stays at the port, where nothing of the
     * part's takes it
     * SFS (2026-12-15):  a port cannot own an action (its usages other than ports are
     * referential), so the part owning the port does the forwarding
     */
    in item port_item;
    first start then again;
    merge again;
    then action receive accept received : Base::Anything via port_item;
    then action pass send receive.received via port_item;
    then again;
  }

}