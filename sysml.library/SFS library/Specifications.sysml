library package Specifications {
  doc
  /*
   * SFS (2026-12-20):  formal specifications, the low-level requirements that formal behavior
   * specifications state.  Many low-level requirements are expressed by @Assert formulas on a
   * design element:  a port's guaranty or assumption, a part's invariant, a thread's state
   * assertions.  A Specification ties such a formula to the natural-language requirement it
   * expresses, to the design element that implements it, and to the theorems that prove it and
   * that depend on it, so a reviewer can go from a requirement to the formula that states it
   * precisely and to its proof.
   *
   * A Specification is a requirement usage of Specification.  Its formula is the @Assert that
   * annotates it (Assert::Assert, "private import Assert::*;"), as on any element:  n its name,
   * f its formula, k its kind.  Its subject is the design element, mostly a part or a port,
   * referred to as @Satisfies refers to a step:  by its metaobject (design = Drug_Library_Thread
   * meta KerML::Element, or Drug_Library_Thread::no_drug_found meta SysML::Usage), since a
   * definition is not a value, nor a usage owned by one outside its context.  Its nlRequirement is
   * the natural-language requirement it expresses, a requirement usage of the model's
   * requirements.  The Open PCA Pump's no-drug-found guaranty:
   *
   *   requirement <S_NDF> 'no drug found' : Specification {
   *     @Assert{k=AssertKind::guaranty; n="NDF"; f="<< NDF(DLS()) >>";}
   *     subject design = Drug_Library_Thread::no_drug_found meta SysML::Usage;
   *     ref requirement :>> nlRequirement = PCARequirements::unknown_drug;
   *     attribute :>> proof = "DL.DL_correct";
   *     attribute :>> usedBy = "OpenPCA_correct";
   *   }
   *
   * proof names the theorems that prove it, as an @Assert's t names those that attest to that
   * assertion;  usedBy names the theorems that take it as a hypothesis, e.g. the composition
   * theorems of the parts that contain the design element, so a change to it shows which proofs
   * must be redone.  Both are names, Strings, because the theorems are Lean's, not the model's.
   * A Specification with no proof is not yet proved;  one with no usedBy is relied on by no
   * proof.
   */

  private import ScalarValues::String;
  private import Base::Anything;
  private import Requirements::RequirementCheck;

  requirement def Specification {
    doc
    /*
     * A low-level requirement expressed by a formal behavior specification, the @Assert that
     * annotates it:  what the design element, its subject, must make true
     */

    subject design : Anything[1] {
      doc
      /*
       * the design element that implements it, mostly a part or a port, by its metaobject
       */
    }

    ref requirement nlRequirement : RequirementCheck[1] {
      doc /* the natural-language requirement it expresses */
    }

    attribute proof : String[0..*] {
      doc /* the names of the theorems that prove it */
    }

    attribute usedBy : String[0..*] {
      doc /* the names of the theorems that depend on it:  that take it as a hypothesis */
    }
  }
}
