standard library package Calculations {
	doc
	/*
	 * This package defines the base types for calculations and related behavioral elements in the
	 * SysML language.
	 */

	private import Performances::Evaluation;
//SFS:  a Calculation is a Computation, performed by the system
	private import Performances::Computation;
	private import Performances::computations;
	private import Actions::Action;
	private import Actions::actions;
	
//SFS:  Computation, rather than Evaluation, so that a Calculation is a Performance
	abstract calc def Calculation :> Action, Computation {
		doc
		/*
		 * Calculation is the most general class of evaluations of CalculationDefinitions in a
		 * system or part of a system. Calculation is the base class of all CalculationDefinitions.
		 */
	
		ref calc self: Calculation :>> Action::self, Evaluation::self;
		
		abstract calc subcalculations: Calculation :> calculations, subactions {
			doc
			/*
			 * The subactions of this Calculation that are Calculations.
			 */
		}
		
	}
	
//SFS:  computations, which subsets both performances and evaluations
	abstract calc calculations: Calculation[0..*] nonunique :> actions, computations {
		doc
		/*
		 * calculations is the base Feature for all CalculationUsages.
		 */
	}
}