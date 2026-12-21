standard library package Allocations {
	doc
	/*
	 * This package defines the base types for allocations and related structural elements
	 * in the SysML language.
	 */

	private import Base::Anything;
	private import Connections::*;
	private import Tangibility::Physical;
	private import Tangibility::Virtual;

	allocation def Allocation :> BinaryConnection {
		doc
		/*
		 * Allocation is the most general class of allocation, represented as a connection 
		 * between the source of the allocation and the target. Allocation is the base type 
		 * of all AllocationDefinitions.
		 */
	
		end source: Anything :>> BinaryConnection::source;
		end target: Anything :>> BinaryConnection::target;
	}
	
	allocation def VPAllocation :> Allocation, Tangibility::VPAllocation {
		doc /* allocate a virtual thing to a physical thing */
		end source : Virtual :>> Allocation::source, Tangibility::VPAllocation::virtualThing;
		end target : Physical :>> Allocation::target, Tangibility::VPAllocation::physicalThing;
	}

	allocation def VVDelegation :> Allocation, Tangibility::VVDelegation {
		doc /* delegate one virtual thing to another */
		end source : Virtual :>> Allocation::source, Tangibility::VVDelegation::oneVirtualThing;
		end target : Virtual :>> Allocation::target, Tangibility::VVDelegation::anotherVirtualThing;
	}


	abstract allocation allocations: Allocation[0..*] nonunique :> binaryConnections {
		doc
		/*
		 * allocations is the base feature of all AllocationUsages.
		 */
	}
}