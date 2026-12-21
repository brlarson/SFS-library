library package UseCaseConformance {
  doc
  /*
   * Where a part's state machine is in a use case:  the conformance of its states and transitions
   * to the use case's graph, for a part whose states assert nothing and which is checked against a
   * use case instead of proved Hoare-style.  A state's @At names the node of the use case's graph it
   * is at:  a step it carries out or waits on (an action or an included use case), or a decide or
   * merge node it waits at.  A transition's @Takes names the steps it carries out, in order, and
   * what its dispatch condition means there:  a condition over the use case's scenario variables
   * (its vars), written as the use case's guards are.  Apply them apart from the design, so the
   * design does not depend on the use cases (e.g. the Open PCA Pump's BossConformance, Boss_Thread
   * in Normal_Operation).
   *
   * The SFS Proof Assistant's Conform.py checks the relation:
   *   - soundness:  each transition from s to t is a path of the use case from s's node to t's,
   *     through decide, merge, fork and join nodes and the steps the transition takes (or passes,
   *     its passes), its meaning implying the guard of each branch it takes;
   *   - completeness:  from each state's node, each branch of the use case is taken by one of the
   *     state's transitions, or is carried out elsewhere (its @At's elsewhere);
   *   - traceability:  a use case node's @CarriedOutBy, the reference back from the use case to the
   *     design, names the states at it (their @At's node) and the transitions that carry it out
   *     (their @Takes' steps), exactly;  checked when the machine has any.
   */
  metadata def At {
    doc /* on a state:  the use case node it is at, and the nodes reached from there that other
      * parts carry out */
    ref node : SysML::Usage[1];
    ref elsewhere : SysML::Usage[0..*];
  }
  metadata def Takes {
    doc /* on a transition:  the steps it carries out, in order;  the steps it passes, which the
      * design does not carry out;  and the meaning of its dispatch condition, a condition over the
      * use case's vars (none:  true) */
    ref steps : SysML::Usage[0..*] ordered;
    ref passes : SysML::Usage[0..*];
    attribute means : ScalarValues::String[0..1];
  }
  metadata def CarriedOutBy {
    doc /* on a use case node (a step, or a decide or merge node):  the design's states at it and
      * transitions that carry it out, the inverse of their @At and @Takes */
    ref states : SysML::Usage[0..*];
    ref transitions : SysML::Usage[0..*];
  }
}
