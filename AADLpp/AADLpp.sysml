// AADLpp.sysml

library package <AADLpp> 'AADL++' {
  doc
  /*
   * AADL++ specializes AADL.sysml of the AADL-Library (github.com/Systems-Modeling/AADL-Library,
   * main branch) to have the effect of AADL.sysml on its multitude branch, combined with
   * ItemPortInterface.sysml (IPI) and FlatStates.sysml.  A model imports it alone:
   *   private import AADLpp::*;
   * which gives the AADL++ components, features and connections, the AADL property sets, the
   * IPI items exchanged through ports, and the flat state machines of FlatStates.
   *
   * Each AADL++ definition specializes the AADL definition of the same name (and the IPI one,
   * if there is one), so a model built from AADL++ is also an AADL (and IPI) model.  A port
   * definition is named Aadlpp<name> (AadlppEventPort, '~AadlppEventPort') and aliased with the
   * AADL name (EventPort, '~EventPort'), which a model uses:  named as the one it specializes, it
   * would own an implicit conjugate '~<name>' shadowing the inherited one.  What
   * multitude changed, AADL++ redefines or adds:
   *   - the components' constraints on their ports, subparts and connections, multitude's, in
   *     terms of the AADL++ categories, named <multitude's name>PP.  They are added to AADL's,
   *     not put in their place:  a constraint with a body cannot be redefined with another
   *     (an expression may own or inherit only one result expression), so both hold.  Where
   *     AADL's is stricter, it prevails:  a virtual bus cannot have feature groups or abstract
   *     features; a device cannot contain a bus, nor bus or virtual bus access connections; a
   *     memory cannot contain a memory, nor feature group connections;
   *   - features:  Feature is abstract, with the AADL 8 properties; AbstractFeature (AADL 8.1)
   *     is a kind of Feature; AadlPort is the root of the ports, with the AADL 8.3 properties;
   *     an event data port is an event port; each access feature has Requires and Provides
   *     specializations, directional; there is no DataAccess;
   *   - connections are interfaces between ports, with an access connection for each kind of
   *     access, from a Provides to a Requires feature; there is no AccessConnection;
   *   - a thread has no Compute_Entry_Point:  its behavior is a FlatStates::StateMachine.
   * AADL++ adds #blackbox, #graybox and #whitebox, OOSEM v2's boxes, for a component type, an
   * implementation of next-level black boxes, and one integrating next-level designs.
   * Multitude's removals cannot be done by specialization:  AADL::DataAccess,
   * AADL::AccessConnection, AADL::Mode and AADL::Thread::Compute_Entry_Point remain in AADL,
   * but AADL++ neither specializes nor exports the first three, and the constraints of AADL++
   * components exclude DataAccess ports and AccessConnections that are not AADL++ access
   * connections.
   *
   * From IPI (the SFS methodology, used by the SFS Proof Assistant):  items are exchanged
   * through ports, an event port's item is an IPI::AadlEvent and a data port's an AadlData whose
   * value is information (Base::DataValue); ports are out and conjugated (~) for in; and
   * definitions are specialized, not usages:  DataPort, EventDataPort and FeatureGroup are
   * abstract, specialized for the item they carry.  A send via an AADL++ event port is a send
   * via an IPI::EventPort, reduced by Actions::SendAction's rule SendEventPort.
   */

  // the AADL standard property sets, re-exported as AADL does
  public import AADL_Project::*;
  public import Deployment_Properties::*;
  public import Thread_Properties::*;
  public import Timing_Properties::*;
  public import Communication_Properties::*;
  public import Memory_Properties::*;
  public import Programming_Properties::*;
  public import Data_Model::*;
  public import Behavior_Properties::*;
  public import AADL::ComponentCategory;
  public import AADL::Property;

  // the IPI items exchanged through ports
  public import IPI::AadlEvent;
  public import IPI::AadlData;
  public import IPI::AadlEventData;

  // AADL state machines (BA, BLESS):  flat states, dispatch transitions and triggers
  public import FlatStates::*;

  private import Interfaces::BinaryInterface;
  private import ControlFunctions::*;

  // Components

  abstract part def Component :> AADL::Component;

  part def Abstract :> Component, AADL::Abstract;

  part def Bus :> Component, AADL::Bus {
    assert constraint checkBusesOwnedPortsPP {
      doc /* checkBusesOwnedPortsPP: A bus can have virtual bus access, bus access and feature
        * group features */
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype ProvidesVirtualBusAccess or p istype ProvidesBusAccess or
         p istype RequiresVirtualBusAccess or p istype RequiresBusAccess or
         p istype FeatureGroup) }
    }

    assert constraint checkBusesSubpartsPP {
      doc /* checkBusesSubpartsPP: A bus can contain virtual bus and abstract subcomponents */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype VirtualBus or p istype Abstract) }
    }

    assert constraint checkBusesConnectionsPP {
      doc /* checkBusesConnectionsPP: A bus cannot contain connection usages */
      not subparts->exists { in p ; (p istype AADL::Connection) }
    }
  }

  part def Data :> Component, AADL::Data {
    assert constraint checkDataOwnedPortsPP {
      doc /* checkDataOwnedPortsPP: A data can contain subprogram access or subprogram group
        * access */
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype SubprogramAccess or p istype SubprogramGroupAccess) }
    }

    assert constraint checkDataSubpartsPP {
      doc /* checkDataSubpartsPP: A data can contain data, subprogram and abstract subparts */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Data or p istype Subprogram or p istype Abstract) }
    }

    assert constraint checkDataConnectionsPP {
      doc /* checkDataConnectionsPP: A data can contain access connections */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype SubprogramAccessConnection or p istype SubprogramGroupAccessConnection) }
    }
  }

  part def Device :> Component, AADL::Device {
    assert constraint checkDevicesOwnedPortsPP {
      doc /* checkDevicesOwnedPortsPP: A device can contain port, abstract feature,
        * provides/requires subprogram access, provides/requires subprogram group access, and
        * provides/requires (virtual) bus access usages */
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype ProvidesSubprogramAccess or
         p istype ProvidesSubprogramGroupAccess or p istype RequiresSubprogramAccess or
         p istype RequiresSubprogramGroupAccess or p istype ProvidesBusAccess or
         p istype ProvidesVirtualBusAccess or p istype RequiresBusAccess or
         p istype RequiresVirtualBusAccess or p istype AbstractFeature) }
    }

    assert constraint checkDevicesSubpartsPP {
      doc /* checkDevicesSubpartsPP: A device can contain bus, virtual bus, data or abstract
        * usages */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Bus or p istype VirtualBus or p istype Data or p istype Abstract) }
    }

    assert constraint checkDevicesConnectionsPP {
      doc /* checkDevicesConnectionsPP: A device can contain port, bus access, and virtual bus
        * access connection usages */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype PortConnection or p istype BusAccessConnection or
         p istype VirtualBusAccessConnection) }
    }
  }

  part def Memory :> Component, AADL::Memory {
    assert constraint checkMemoryOwnedPortsPP {
      doc /* checkMemoryOwnedPortsPP: A memory can contain bus access, virtual bus access, abstract
        * feature, and port usages */
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype RequiresVirtualBusAccess or
         p istype ProvidesVirtualBusAccess or p istype RequiresBusAccess or
         p istype ProvidesBusAccess or p istype AbstractFeature) }
    }

    assert constraint checkMemorySubpartsPP {
      doc /* checkMemorySubpartsPP: A memory can contain memory, bus and abstract usages */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Memory or p istype Bus or p istype Abstract) }
    }

    assert constraint checkMemoryConnectionsPP {
      doc /* checkMemoryConnectionsPP: A memory can contain port connection, bus access, or
        * feature group connection usages */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype PortConnection or p istype BusAccessConnection or
         p istype FeatureGroupConnection) }
    }
  }

  part def Process :> Component, AADL::Process {
    assert constraint checkProcessPortsPP {
      doc /* checkProcessPortsPP: A process can contain port, feature group, abstract feature,
        * provides/requires subprogram access, and provides/requires subprogram group access
        * usages */
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype FeatureGroup or p istype AbstractFeature or
         p istype ProvidesSubprogramAccess or p istype RequiresSubprogramAccess or
         p istype ProvidesSubprogramGroupAccess or p istype RequiresSubprogramGroupAccess) }
    }

    assert constraint checkProcessPartsPP {
      doc /* checkProcessPartsPP: A process can contain thread, thread group, subprogram,
        * subprogram group, data, and abstract subparts */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Thread or p istype ThreadGroup or
         p istype Subprogram or p istype SubprogramGroup or
         p istype Data or p istype Abstract) }
    }

    assert constraint checkProcessConnectionsPP {
      doc /* checkProcessConnectionsPP: A process can contain port connection, subprogram access,
        * and subprogram group access usages */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype PortConnection or
         p istype SubprogramAccessConnection or p istype SubprogramGroupAccessConnection) }
    }
  }

  part def Processor :> Component, AADL::Processor {
    assert constraint checkProcessorOwnedPortsPP {
      doc /* checkProcessorOwnedPortsPP: A processor can contain port, provides subprogram access,
        * provides subprogram group access, provides/requires virtual bus access, feature group,
        * abstract feature, and provides/requires bus access usages. */
      //BRL:  How can a processor provide subprogram access when it can contain no subprograms?
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype FeatureGroup or
         p istype ProvidesSubprogramAccess or p istype ProvidesSubprogramGroupAccess or
         p istype ProvidesVirtualBusAccess or p istype RequiresVirtualBusAccess or
         p istype ProvidesBusAccess or p istype RequiresBusAccess or
         p istype AbstractFeature) }
    }

    assert constraint checkProcessorSubpartsPP {
      doc /* checkProcessorSubpartsPP: A processor can contain usages of memory, bus, virtual bus,
        * virtual processor, and abstract subparts.  */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Memory or p istype Bus or p istype VirtualBus or
         p istype VirtualProcessor or p istype Abstract) }
    }

    assert constraint checkProcessorConnectionsPP {
      doc /* checkProcessorConnectionsPP: A processor can contain bus access, subprogram access,
        * subprogram group access, port, feature group, and virtual bus access connection
        * usages. */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype BusAccessConnection or p istype SubprogramAccessConnection or
         p istype SubprogramGroupAccessConnection or p istype PortConnection or
         p istype FeatureGroupConnection or p istype VirtualBusAccessConnection) }
    }
  }

  part def Subprogram :> Component, AADL::Subprogram {
    // A subprogram may have out event ports, and out event data ports, but not in or inout.
    // These cannot be distinguished given SysML v2 specialization.
    assert constraint checkSubprogramOwnedPortsPP {
      doc /* checkSubprogramOwnedPortsPP: A subprogram can contain out event port, out event data
        * port, requires subprogram access, feature group, requires subprogram group access, and
        * parameter usages.*/
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype EventPort or p istype EventDataPort or p istype FeatureGroup or
         p istype RequiresSubprogramAccess or
         p istype RequiresSubprogramGroupAccess or p istype Parameter) }
    }

    assert constraint checkSubprogramSubpartsPP {
      doc /* checkSubprogramSubpartsPP: A subprogram can contain usages of data, subprogram, and
        * abstract subparts.  */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Data or p istype Subprogram or p istype Abstract) }
    }

    assert constraint checkSubprogramConnectionsPP {
      doc /* checkSubprogramConnectionsPP: A subprogram can contain subprogram access, port, and
        * parameter connection usages. */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype SubprogramAccessConnection or
         p istype PortConnection or p istype ParameterConnection) }
    }
  }

  part def SubprogramGroup :> Component, AADL::SubprogramGroup {
    //AADL++:  multitude has these constraints in System, evidently meant for SubprogramGroup
    assert constraint checkSubprogramGroupOwnedPortsPP {
      doc /* checkSubprogramGroupOwnedPortsPP: A subprogram group can contain
        * provides/requires subprogram access, feature group,
        * and provides/requires subprogram group access usages.*/
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype FeatureGroup or
         p istype ProvidesSubprogramAccess or p istype RequiresSubprogramAccess or
         p istype ProvidesSubprogramGroupAccess or p istype RequiresSubprogramGroupAccess) }
    }

    assert constraint checkSubprogramGroupSubpartsPP {
      doc /* checkSubprogramGroupSubpartsPP: A subprogram group can contain usages of data,
        * subprogram, subprogram group and abstract subparts.  */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Data or p istype Subprogram or p istype SubprogramGroup or p istype Abstract) }
    }

    assert constraint checkSubprogramGroupConnectionsPP {
      doc /* checkSubprogramGroupConnectionsPP: A subprogram group can contain subprogram access,
        * subprogram group access, port, and parameter connection usages. */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype SubprogramAccessConnection or p istype SubprogramGroupAccessConnection or
         p istype PortConnection or p istype ParameterConnection) }
    }
  }

  part def System :> Component, AADL::System, IPI::System;

  part def Thread :> Component, AADL::Thread, IPI::Thread {
    doc /* A thread's behavior is a state machine, FlatStates::StateMachine (AADL BA, BLESS),
      * e.g.  state behavior : StateMachine { ... }  */
    //AADL++:  multitude removes Compute_Entry_Point
    action :>> Compute_Entry_Point[0];

    assert constraint checkThreadPortsPP {
      doc /* checkThreadPortsPP: A thread can contain port, feature group, abstract feature,
        * provides/requires subprogram access, and provides/requires subprogram group access
        * usages */
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype FeatureGroup or
         p istype AbstractFeature or
         p istype ProvidesSubprogramAccess or p istype RequiresSubprogramAccess or
         p istype ProvidesSubprogramGroupAccess or p istype RequiresSubprogramGroupAccess) }
    }

    assert constraint checkThreadPartsPP {
      doc /* checkThreadPartsPP: A thread can contain subprogram, subprogram group, data, and
        * abstract subparts */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Subprogram or p istype SubprogramGroup or
         p istype Data or p istype Abstract) }
    }

    assert constraint checkThreadConnectionsPP {
      doc /* checkThreadConnectionsPP: A thread can contain port connection, subprogram access,
        * and subprogram group access usages */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype PortConnection or
         p istype SubprogramAccessConnection or p istype SubprogramGroupAccessConnection) }
    }
  }

  part def ThreadGroup :> Component, AADL::ThreadGroup {
    assert constraint checkThreadGroupPortsPP {
      doc /* checkThreadGroupPortsPP: A thread group can contain port, feature group, abstract
        * feature, provides/requires subprogram access, and provides/requires subprogram group
        * access usages */
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype FeatureGroup or
         p istype AbstractFeature or
         p istype ProvidesSubprogramAccess or p istype RequiresSubprogramAccess or
         p istype ProvidesSubprogramGroupAccess or p istype RequiresSubprogramGroupAccess) }
    }

    assert constraint checkThreadGroupPartsPP {
      doc /* checkThreadGroupPartsPP: A thread group can contain subprogram, subprogram group,
        * thread, thread group, data, and abstract subparts */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype Subprogram or p istype SubprogramGroup or
         p istype Thread or p istype ThreadGroup or
         p istype Data or p istype Abstract) }
    }

    assert constraint checkThreadGroupConnectionsPP {
      doc /* checkThreadGroupConnectionsPP: A thread group can contain port connection,
        * subprogram access, and subprogram group access usages */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype PortConnection or
         p istype SubprogramAccessConnection or p istype SubprogramGroupAccessConnection) }
    }
  }

  part def VirtualBus :> Component, AADL::VirtualBus {
    assert constraint checkVirtualBusesOwnedPortsPP {
      doc /* checkVirtualBusesOwnedPortsPP: A virtual bus can have port, feature group, abstract
        * feature, and virtual bus access feature usages.*/
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype FeatureGroup or p istype AbstractFeature or
         p istype ProvidesVirtualBusAccess or p istype RequiresVirtualBusAccess) }
    }

    assert constraint checkVirtualBusesSubpartsPP {
      doc /* checkVirtualBusesSubpartsPP: A virtual bus can contain virtual bus and abstract
        * usages */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype VirtualBus or p istype Abstract) }
    }

    assert constraint checkVirtualBusesConnectionsPP {
      doc /* checkVirtualBusesConnectionsPP: A virtual bus can contain port connection and
        * virtual bus access usages. */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype PortConnection or p istype VirtualBusAccessConnection) }
    }
  }

  part def VirtualProcessor :> Component, AADL::VirtualProcessor {
    assert constraint checkVirtualProcessorOwnedPortsPP {
      doc /* checkVirtualProcessorOwnedPortsPP: A virtual processor can contain port, provides
        * subprogram access, provides subprogram group access, provides/requires virtual bus
        * access, feature group, and abstract feature usages. */
      //BRL:  How can a virtual processor provide subprogram access when it can contain no
      //BRL:  subprograms?
      ownedPorts->forAll { in p ; (p istype AADL::Feature) implies
        (p istype AadlPort or p istype FeatureGroup or p istype AbstractFeature or
         p istype ProvidesSubprogramAccess or p istype ProvidesSubprogramGroupAccess or
         p istype ProvidesVirtualBusAccess or p istype RequiresVirtualBusAccess) }
    }

    assert constraint checkVirtualProcessorSubpartsPP {
      doc /* checkVirtualProcessorSubpartsPP: A virtual processor can contain usages of virtual
        * bus, virtual processor, and abstract subparts.  */
      subparts->forAll { in p ; (p istype AADL::Component) implies
        (p istype VirtualBus or p istype VirtualProcessor or p istype Abstract) }
    }

    assert constraint checkVirtualProcessorConnectionsPP {
      doc /* checkVirtualProcessorConnectionsPP: A virtual processor can contain port, feature
        * group, and virtual bus access connection usages. */
      subparts->forAll { in p ; (p istype AADL::Connection) implies
        (p istype PortConnection or p istype FeatureGroupConnection or
         p istype VirtualBusAccessConnection) }
    }
  }

  // Black, gray and white boxes (OOSEM v2's recursive decomposition pattern, Friedenthal,
  // "Object-Oriented Systems Engineering Method (OOSEM v2)", 2026-08-31, slides 70, 108, 114-116):
  // AADL's separation of a component type from its implementations.  Each box specializes the
  // one before it, as an AADL implementation extends its type:  'X.i' :> X.

  metadata def <blackbox> BlackBox {
    doc
    /*
     * "#blackbox part def X :> System { ... }":  a component type, the specification of a
     * component at level N, its externally observable behavior and characteristics:  features
     * (ports, feature groups, access), properties, and the contracts on them (@Assert guaranties
     * and assumptions on its ports), but no subcomponents, connections, or state machine.
     * Requirements are allocated to its features.
     */
  }

  metadata def <graybox> GrayBox {
    doc
    /*
     * "#graybox part def 'X.i' :> X { ... }":  an implementation decomposed into the next level's
     * (N+1) black boxes:  its subcomponents are typed by component types, not implementations, and
     * it connects their features to its own and to one another.  Proving a gray box uses only its
     * subcomponents' contracts, never their designs.
     */
  }

  metadata def <whitebox> WhiteBox {
    doc
    /*
     * "#whitebox part def 'X.wb' :> 'X.i' { part p : 'P.i' :>> p; }":  an implementation that
     * integrates the next level's designs into this level's:  it redefines its gray box's
     * subcomponents, typed by component types, with implementations of them (AADL's "extends" and
     * "refined to"), or is typed by implementations from the start.  It may go on being refined.
     * A component with a state machine (FlatStates::StateMachine, AADL BA or BLESS) is a white
     * box, its design given, even a component type with no implementation (Failure_LED).
     */
  }

  // Features

  abstract port def AadlppFeature :> AADL::Feature, IPI::AadlFeature {
    doc /* Feature, see AADLv2.3 (8) */
    attribute Acceptable_Array_Size [0..*] : NaturalRange;
    attribute Required_Connection_Quality_Of_Service [0..1] : Supported_Connection_QoS;
    ref part Required_Virtual_Bus_Class [0..*] : VirtualBus;
  }

  attribute def NaturalRange {
    doc /* Range for Acceptable_Array_Size */
    attribute lb [1] : ScalarValues::Natural;
    attribute ub [0..1] : ScalarValues::Natural;
  }

  port def AadlppAbstractFeature :> AadlppFeature {
    doc /* Abstract Feature, see AADLv2.3 (8.1) */
  }

  abstract port def AadlPort :> AadlppFeature {
    doc /* Common AADL properties for ports AADLv2.3 (8.3) */
    attribute Required_Connection : ScalarValues::Boolean default false;
    ref part Allowed_Connection_Binding_Class [0..*] : Component;
    attribute Timing : Supported_Timing_Protocols default Sampled;
    attribute Input_Rate [0..1] : Communication_Properties::Data_Rate;
      //: Rate_Spec => [ Value_Range => 1.0 .. 1.0; Rate_Unit => PerDispatch;
      //  Rate_Distribution => Fixed; ]
    attribute Input_Time [0..*];
      //: list of IO_Time_Spec => ([ Time => Dispatch; Offset => 0.0 ns .. 0.0 ns;])
    attribute Output_Rate [0..1] : Communication_Properties::Data_Rate;
      //: Rate_Spec => [ Value_Range => 1.0 .. 1.0; Rate_Unit => PerDispatch;
      //  Rate_Distribution => Fixed; ]
    attribute Output_Time [0..*];
      //: list of IO_Time_Spec => ([ Time => Completion; Offset => 0.0 ns .. 0.0 ns;])
    ref part Compute_Entrypoint [0..1] : Subprogram;
    attribute Compute_Execution_Time [0..1] : Time_Range;
    attribute Allowed_Memory_Binding_Class [0..4] : ComponentCategory;
      //memory, system, processor, virtual processor
    attribute Allowed_Memory_Binding [0..4] : ComponentCategory;
      //memory, system, processor, virtual processor
    attribute Actual_Memory_Binding [0..4] : ComponentCategory;
      //memory, system, processor, virtual processor
  }

  port def AadlppEventPort :> AadlPort, AADL::EventPort, IPI::EventPort {
    doc /* Event Port, see AADLv2.3 (8.3); its item is an IPI::AadlEvent, out (IPI::EventPort),
      * conjugated for in:  '~EventPort' */
    //AADL++:  an event port carries an AadlEvent, its item itm, not a type
    inout item :>> type[0];
    attribute :>> AadlPort::Compute_Execution_Time, AADL::EventPort::Compute_Execution_Time;
    attribute :>> Queue_Size[0..1];
  }
  port def '~AadlppEventPort' :> AadlppEventPort::'~AadlppEventPort',
      IPI::'~EventPort' {
    doc /* needed to avoid multiple inheritance issue with conjugation */
  }

  abstract port def AadlppDataPort :> AadlPort, AADL::DataPort, IPI::DataPort {
    doc /* Data Port, see AADLv2.3 (8.3); specialize DataPort for a specialization of AadlData,
      * the item it sends, whose value is the data type (IPI::DataPort); conjugate it for in
      * ports */
  }
  port def '~AadlppDataPort' :> AadlppDataPort::'~AadlppDataPort',
      IPI::'~DataPort' {
    doc /* needed to avoid multiple inheritance issue with conjugation */
  }

  abstract port def AadlppEventDataPort :> AadlppEventPort, AADL::EventDataPort,
      IPI::EventDataPort {
    doc /* Event Data Port, see AADLv2.3 (8.3); an event port whose item is an AadlEventData;
      * specialize EventDataPort for a specialization of AadlEventData, the item it sends, whose
      * value is the data type (IPI::EventDataPort); conjugate it for in ports */
    out item :>> IPI::EventPort::itm, IPI::EventDataPort::itm;
    inout part :>> AadlppEventPort::type, AADL::EventDataPort::type [1];
  }
  port def '~AadlppEventDataPort' :> AadlppEventDataPort::'~AadlppEventDataPort',
      IPI::'~EventDataPort' {
    doc /* needed to avoid multiple inheritance issue with conjugation */
  }

  abstract port def AadlppFeatureGroup :> AadlppFeature, AADL::FeatureGroup, IPI::FeatureGroup {
    doc /* Feature Group, see AADLv2.3 (8.2):  specialize FeatureGroup by adding SysML ports
      * for AADL features (IPI::FeatureGroup) */
  }
  port def '~AadlppFeatureGroup' :> AadlppFeatureGroup::'~AadlppFeatureGroup',
      IPI::FeatureGroup::'~FeatureGroup' {
    doc /* needed to avoid multiple inheritance issue with conjugation */
  }

  port def AadlppParameter :> AadlppFeature, AADL::Parameter {
    doc /* Subprogram Parameter, see AADLv2.3 (8.5) */
  }

  port def AadlppBusAccess :> AadlppFeature, AADL::BusAccess, IPI::BusAccess {
    doc /* Bus Access, see AADLv2.3 (8.7) */
    inout ref :>> AADL::Feature::type, AADL::BusAccess::type : Bus;
    attribute :>> Access_Right[0..1];
  }
  port def RequiresBusAccess :> AadlppBusAccess {
    in ref :>> type : Bus;
  }
  port def ProvidesBusAccess :> AadlppBusAccess {
    out ref :>> type : Bus;
  }

  port def AadlppVirtualBusAccess :> AadlppFeature, AADL::VirtualBusAccess {
    doc /* Virtual Bus Access, see AADLv2.3 (8.8) */
    inout ref :>> AADL::Feature::type, AADL::VirtualBusAccess::type : VirtualBus;
  }
  port def RequiresVirtualBusAccess :> AadlppVirtualBusAccess {
    in ref :>> type : VirtualBus;
  }
  port def ProvidesVirtualBusAccess :> AadlppVirtualBusAccess {
    out ref :>> type : VirtualBus;
  }

  port def AadlppSubprogramAccess :> AadlppFeature, AADL::SubprogramAccess {
    doc /* Subprogram Access, see AADLv2.3 (8.4) */
    //AADL++:  multitude types it SubprogramAccess, evidently meaning Subprogram
    inout ref :>> AADL::Feature::type, AADL::SubprogramAccess::type : Subprogram;
    attribute :>> Queue_Size[0..1];
  }
  port def RequiresSubprogramAccess :> AadlppSubprogramAccess {
    in ref :>> type : Subprogram;
  }
  port def ProvidesSubprogramAccess :> AadlppSubprogramAccess {
    out ref :>> type : Subprogram;
  }

  port def AadlppSubprogramGroupAccess :> AadlppFeature, AADL::SubprogramGroupAccess {
    doc /* Subprogram Group Access, see AADLv2.3 (8.4) */
    inout ref :>> AADL::Feature::type, AADL::SubprogramGroupAccess::type : SubprogramGroup;
    attribute :>> Queue_Size[0..1];
  }
  port def RequiresSubprogramGroupAccess :> AadlppSubprogramGroupAccess {
    //AADL++:  multitude types it SubprogramGroupAccess, evidently meaning SubprogramGroup
    in ref :>> type : SubprogramGroup;
  }
  port def ProvidesSubprogramGroupAccess :> AadlppSubprogramGroupAccess {
    out ref :>> type : SubprogramGroup;
  }

  // The AADL++ port definitions are named Aadlpp<name> and aliased <name>, the name a model
  // uses.  A port definition named as the one it specializes (AADL's, or IPI's) would own an
  // implicit conjugate '~<name>' shadowing the inherited one (namespace-distinguishability).

  alias Feature for AadlppFeature;
  alias AbstractFeature for AadlppAbstractFeature;
  alias EventPort for AadlppEventPort;
  alias DataPort for AadlppDataPort;
  alias EventDataPort for AadlppEventDataPort;
  alias FeatureGroup for AadlppFeatureGroup;
  alias Parameter for AadlppParameter;
  alias BusAccess for AadlppBusAccess;
  alias VirtualBusAccess for AadlppVirtualBusAccess;
  alias SubprogramAccess for AadlppSubprogramAccess;
  alias SubprogramGroupAccess for AadlppSubprogramGroupAccess;
  alias '~EventPort' for '~AadlppEventPort';
  alias '~DataPort' for '~AadlppDataPort';
  alias '~EventDataPort' for '~AadlppEventDataPort';
  alias '~FeatureGroup' for '~AadlppFeatureGroup';
  alias Forward for IPI::Forward;  // forwarding at a port with connections on both sides

  // Connections

  abstract interface def Connection :> AADL::Connection, BinaryInterface {
    doc /* AADL connection, see AADLv2.3 (9):  an interface between ports */
  }

  interface def FeatureConnection :> Connection, AADL::FeatureConnection {
    doc /* Feature connection, see AADLv2.3 (9.1) */
    end port source : Feature :>> AADL::FeatureConnection::source, BinaryInterface::source,
      Connections::BinaryConnection::source;
    end port target : Feature :>> AADL::FeatureConnection::target, BinaryInterface::target,
      Connections::BinaryConnection::target;
  }

  interface def PortConnection :> FeatureConnection, AADL::PortConnection {
    doc /* Port connection, see AADLv2.3 (9.2) */
    end port source : AadlPort;
    end port target : AadlPort;
  }

  interface def ParameterConnection :> FeatureConnection, AADL::ParameterConnection {
    doc /* Parameter connection, see AADLv2.3 (9.3) */
    end port source : Parameter;
    end port target : Parameter;
  }

  interface def BusAccessConnection :> FeatureConnection, AADL::AccessConnection {
    doc /* Access connection, see AADLv2.3 (9.4) */
    end port source : ProvidesBusAccess;
    end port target : RequiresBusAccess;
  }

  interface def VirtualBusAccessConnection :> FeatureConnection, AADL::AccessConnection {
    doc /* Access connection, see AADLv2.3 (9.4) */
    end port source : ProvidesVirtualBusAccess;
    end port target : RequiresVirtualBusAccess;
  }

  interface def SubprogramAccessConnection :> FeatureConnection, AADL::AccessConnection {
    doc /* Access connection, see AADLv2.3 (9.4) */
    end port source : ProvidesSubprogramAccess;
    end port target : RequiresSubprogramAccess;
  }

  interface def SubprogramGroupAccessConnection :> FeatureConnection, AADL::AccessConnection {
    doc /* Access connection, see AADLv2.3 (9.4) */
    end port source : ProvidesSubprogramGroupAccess;
    end port target : RequiresSubprogramGroupAccess;
  }

  interface def FeatureGroupConnection :> FeatureConnection, AADL::FeatureGroupConnection,
      IPI::FeatureGroupConnection {
    doc /* Feature Group connection, see AADLv2.3 (9.5):  connects a feature group to its
      * conjugate; add "flow moveX : Message" for each item in the feature group
      * (IPI::FeatureGroupConnection) */
    end port source : FeatureGroup;
    end port target : '~FeatureGroup';
  }

  // Port connections, IPI:  each has a flow, move, transferring the item from source to target

  interface def EventConnection :> PortConnection, IPI::EventConnection {
    doc /* connects an 'out' event port to an 'in' event port (IPI::EventConnection) */
    end port source : EventPort;
    end port target : '~EventPort';
  }

  interface def EventConnectionOut :> PortConnection, IPI::EventConnectionOut {
    doc /* connects an 'out' event port of a contained part to an 'out' event port of the
      * containing part (IPI::EventConnectionOut) */
    end port source : EventPort;
    end port target : EventPort;
  }

  interface def EventConnectionIn :> PortConnection, IPI::EventConnectionIn {
    doc /* connects an 'in' event port of a containing part to an 'in' event port of the
      * contained part (IPI::EventConnectionIn) */
    end port source : '~EventPort';
    end port target : '~EventPort';
  }

  interface def DataConnection :> PortConnection, IPI::DataConnection {
    doc /* connects an 'out' data port to an 'in' data port (IPI::DataConnection) */
    end port source : DataPort;
    end port target : '~DataPort';
  }

  interface def DataConnectionOut :> PortConnection, IPI::DataConnectionOut {
    doc /* connects an 'out' data port of a contained part to an 'out' data port of a
      * containing part (IPI::DataConnectionOut) */
    end port source : DataPort;
    end port target : DataPort;
  }

  interface def DataConnectionIn :> PortConnection, IPI::DataConnectionIn {
    doc /* connects an 'in' data port of a containing part to an 'in' data port of a contained
      * part (IPI::DataConnectionIn) */
    end port source : '~DataPort';
    end port target : '~DataPort';
  }

  interface def EventDataConnection :> PortConnection, IPI::EventDataConnection {
    doc /* connects an 'out' event-data port to an 'in' event-data port
      * (IPI::EventDataConnection) */
    end port source : EventDataPort;
    end port target : '~EventDataPort';
  }

  interface def EventDataConnectionOut :> PortConnection, IPI::EventDataConnectionOut {
    doc /* connects an 'out' event-data port of a contained part to an 'out' event-data port of
      * a containing part (IPI::EventDataConnectionOut) */
    end port source : EventDataPort;
    end port target : EventDataPort;
  }

  interface def EventDataConnectionIn :> PortConnection, IPI::EventDataConnectionIn {
    doc /* connects an 'in' event-data port of a containing part to an 'in' event-data port of
      * a contained part (IPI::EventDataConnectionIn) */
    end port source : '~EventDataPort';
    end port target : '~EventDataPort';
  }

}
