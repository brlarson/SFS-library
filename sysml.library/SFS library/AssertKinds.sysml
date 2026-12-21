library package AssertKinds {
	doc
	/*
	 * SFS:  the optional kind of an @Assert (Assertion::Assert::k).  An @Assert with no kind is a
	 * definition:  what its formula states is true of the annotated element (as every @Assert was
	 * before kinds existed).  On a succession, an @Assert with no kind states what is true at
	 * the time of the transition -- the postcondition of the earlier action and, carried across
	 * the step to the next tick (Hoare::Carry), the precondition of the later one.
	 *
	 * Defined in SysML because KerML has no enumerations; Assertion.kerml imports it, as
	 * Domain.kerml imports ISQSpaceTime.
	 */

	enum def AssertKind {
		doc
		/*
		 * How an assertion takes part in a Hoare-triple proof outline (see Hoare.kerml).
		 */
		enum pre {
			doc /* precondition:  true when the annotated action starts */
		}
		enum post {
			doc /* postcondition:  true when the annotated action is done */
		}
		enum invariant {
			doc /* loop invariant:  true before and after every iteration of the annotated loop */
		}
		enum bound {
			doc
			/*
			 * loop bound:  a natural-number measure (Hoare::Measure) that every iteration
			 * decreases (Hoare::Variant); with it, WhileLoopTotal gives total correctness
			 */
		}
		enum rule {
			doc
			/*
			 * an inference rule for the annotated action definition:  premises implies
			 * Triple(P,self,Q).  A proof applies it backwards, replacing the triple by its
			 * premises, until only implications between assertions remain.
			 */
		}
		enum stateAssertion {
			doc
			/*
			 * state assertion:  on a usage of a FlatStates state, what is true of the system at
			 * every instant that state is active, from when it is entered until it is left
			 * (BLESS's state assertion).  A flat state has no substates nor entry/do/exit
			 * actions, so it holds for the duration of the state.
			 */
		}
		enum 'assume' {
			doc
			/*
			 * assumption (2026-11-10):  on a part definition or one of its ports, what the part
			 * may take to be true of its environment at every instant, not proved but relied on,
			 * e.g. that an input value is in range.  Every proof obligation of the part has it as
			 * a hypothesis (the SFS Proof Assistant's Assume lines, PO.lean).  Quoted:  assume is
			 * a SysML keyword, so it is written k=AssertKind::'assume'.  On an in event data port it
			 * is a predicate about the event;  what the event carries is the port's value.
			 */
		}
		enum guaranty {
			doc
			/*
			 * guaranty (2026-11-10):  on an output port, what the part guarantees when an event
			 * is at it, what a receiver may rely on (BLESS's port assertion M(p),
			 * Hoare::EventPortAssertion).  A send via the port must establish it:
			 * Actions::SendAction's rule SendEventPort.  On an event data port it is a predicate
			 * about the event, its timing;  what the event carries is the port's value.
			 */
		}
		enum value {
			doc
			/*
			 * value (2026-11-28):  on a data port or an event data port, the value it carries, an
			 * expression rather than a predicate (BLESS's BLESS::Value property, "<< returns T :=
			 * e >>"), written as a named value, "<< HeartRateTrendValue : := HEART_RATE_HISTORY
			 * >>"; its type is the port's item's.  An event data port may have both a guaranty
			 * (out) or an assumption (in), a predicate about when an event is at it, and a value,
			 * what the event carries.
			 */
		}
	}

}
