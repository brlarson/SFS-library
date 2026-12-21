library package Assurance {
  doc
  /*
   * SFS (2026-12-16):  assurance cases in the TRUST-IT style of Argevide's PREMIS ("Assurance Case
   * Guide, Part 1. Argument Structure", 12.06.2025, Annex 1), whose metamodel the guide says is
   * compliant with ISO/IEC/IEEE 15026-2 ("Systems and software assurance -- Part 2:  Assurance
   * case") and partially implements OMG SACM 2.3.  It is meant for assurance cases kept in step
   * with ones authored in PREMIS.
   *
   * An assurance case is a structured, compelling argument, supported by evidence, that a system
   * has the properties its goals state, in its environment.  An AssuranceCase is a Case:  its
   * subject is the system, its objective the top claim (the goal), and its result the assessment.
   *
   * The argument is a tree of usages, as in PREMIS's argument tree:  an element owns the elements
   * that support it, each a usage subsetting the feature that holds that kind of support
   * (strategies, premises, evidence, ...).  An element supporting more than one other, a PREMIS
   * link (Guide 7.7), is owned once and referenced elsewhere by a ref usage bound to it (ref item
   * ev2 :> evidence = Str1.J1.Ev2;);  any element but a rationale may be linked.  The element's
   * PREMIS identifier is its short name, its statement its name, and any longer description its
   * doc:
   *
   *   case deviceSafety : AssuranceCase {
   *     subject device : Device;
   *     objective <C1> 'Device is adequately safe' :>> goal {
   *       item <Cxt1> 'Device specification' : Information :> information;
   *       #Strategy <Str1> 'Ensure device safety with effective safety functions' :> strategies {
   *         requirement <J1> 'All safety functions have been identified in Hazard Analysis'
   *           :>> rationale;
   *         requirement <C2> 'All safety functions are effective' : Claim :> premises {
   *           #Strategy <Str2> 'Implement safety functions according to safety requirements'
   *               :> strategies {
   *             requirement <J2> '...' :>> rationale;
   *             requirement <A1> 'Reliable tools have been used' : Assumption :> premises;
   *             requirement <F1> 'Safety requirements are specified according to the results of
   *                 Hazard Analysis' : Fact :> premises {
   *               item <Ev1> 'Safety Requirements Specification' : Reference :> evidence;
   *             }
   *             ...
   *
   * The elements, with the GSN and CAE elements the Guide's Table B1 puts beside them, and the
   * nearest SACM 2.3 Argumentation elements:
   *
   *   TRUST-IT                 GSN            CAE             SACM
   *   Claim                    Goal           Claim           Claim (asserted)
   *   Fact (base claim)        Goal           Claim           Claim, by AssertedEvidence
   *   ArgumentationStrategy    Strategy       Argument        ArgumentReasoning, AssertedInference
   *   Rationale                Justification  Side claim      Claim, by AssertedContext
   *   Assumption               Assumption     Assumed claim   Claim (assumed)
   *   Reference                Solution       Evidence        ArtifactReference
   *   Information              Context        Information     ArtifactReference, by AssertedContext
   *
   * What a complete argument must have (Guide, Annex 1, 7.1-7.6) is in the multiplicities:  a claim
   * is supported by one or more strategies, never directly by other claims;  each strategy has a
   * rationale and one or more premises (claims, facts or assumptions);  a fact is supported by one
   * or more references, an assumption by any number;  a rationale by references or by strategies
   * (a confidence argument);  information may be attached to any element.  An argument being
   * developed top-down falls short of them until it is done.
   *
   * A strategy is neither a statement nor something the system performs, so it is neither a
   * requirement nor a calc (under SFS a calc is a Computation, a Performance, an Occurrence):  it
   * is a usage of the user keyword #Strategy, a plain Usage subsetting strategies, defined by
   * ArgumentationStrategy, a plain definition (#StrategyDefinition def), so neither is an
   * Occurrence.  The keyword gives no Claim or Rationale feature by itself, so a strategy also
   * subsets its owner's strategies explicitly (:> strategies).
   */

  private import ScalarValues::Boolean;
  private import ScalarValues::String;
  private import Base::Anything;
  private import Cases::Case;
  private import Metaobjects::SemanticMetadata;

  abstract case def AssuranceCase :> Case {
    doc
    /*
     * A structured argument, supported by evidence, that its subject, the system, achieves its
     * goal, the top claim, in its environment.  Its result is the assessment:  whether the
     * argument and evidence fully support the goal.
     */

    subject subj :>> Case::subj {
      doc /* the system:  a device, a system of systems, an organization or a process */
    }

    ref environment : Anything[0..*] {
      doc
      /*
       * What the system operates in:  operational physical objects, regulations, any information
       * external to the system
       */
    }

    objective goal : Claim :>> obj {
      doc /* the top claim, about the system */
      subject subj = AssuranceCase::subj;
    }

    ref item information : Information[0..*] {
      doc /* context information about the whole case:  what PREMIS puts beside the top claim */
    }
  }

  abstract requirement def Statement {
    doc
    /*
     * A true-false statement, a predicate, about some property:  a claim, a fact, an assumption or
     * a rationale.  Its text is its name (with any longer text in its doc);  its formal predicate,
     * if any, its required constraints or @Assert.
     */

    ref item information : Information[0..*] {
      doc /* context information attached to it (Guide 7.5) */
    }
  }

  abstract requirement def Premise :> Statement {
    doc /* a statement a strategy may rest on:  a claim, a fact or an assumption (Guide 7.3) */
  }

  requirement def Claim :> Premise {
    doc
    /*
     * A statement about some property that requires argumentation and evidence to demonstrate
     * that the system satisfies it.  It is supported by one or more strategies, each an
     * independent way of reasoning (Guide 7.1), never directly by claims or evidence.
     */

    ref strategies : ArgumentationStrategy[1..*] :> Assurance::strategies {
      doc /* the strategies that support it */
    }
  }

  requirement def Fact :> Premise {
    doc
    /*
     * A base claim:  a statement about some property supported directly by evidence, so needing
     * no argumentation step.  Evidence for it is mandatory (Guide 7.4).
     */

    ref item evidence : Reference[1..*] {
      doc /* the evidence that supports it */
    }
  }

  requirement def Assumption :> Premise {
    doc
    /*
     * A statement about some property assumed to be true without argument or evidence, usually
     * assured by the environment.  Evidence for it is optional (Guide 7.4).
     */

    ref item evidence : Reference[0..*] {
      doc /* any evidence that supports it */
    }
  }

  requirement def Rationale :> Statement {
    doc
    /*
     * A statement that justifies the reasoning a strategy sets down for a claim:  that the
     * strategy is correct and applicable to the claim, and correctly applied.  It bears on
     * confidence in the reasoning, not on the claim itself.  It is supported by evidence or, where
     * confidence needs it, by a confidence argument (Guide 7.6).  It is never linked:  each
     * strategy owns its own (Guide 7.7).
     */

    ref item evidence : Reference[0..*] {
      doc /* the evidence that supports it */
    }

    ref strategies : ArgumentationStrategy[0..*] :> Assurance::strategies {
      doc /* the strategies of a confidence argument that supports it */
    }
  }

  metadata def StrategyDefinition {
    doc /* the user keyword of ArgumentationStrategy's definition, a plain definition */
  }

  #StrategyDefinition def ArgumentationStrategy {
    doc
    /*
     * The inference rule by which its premises support the claim that owns it:  the line of
     * reasoning, neither a statement nor a performance.  A counter-argumentation strategy
     * concludes, instead, that the claim is not satisfied.
     */

    attribute isCounter : Boolean default false {
      doc /* whether it is a counter-argumentation strategy (SACM's isCounter) */
    }

    requirement rationale : Rationale[1] {
      doc /* why the strategy is correct, applicable and correctly applied (Guide 7.2) */
    }

    ref requirement premises : Premise[1..*] {
      doc /* the claims, facts and assumptions it rests on (Guide 7.3) */
    }

    ref item information : Information[0..*] {
      doc /* context information attached to it (Guide 7.5) */
    }
  }

  item def Reference {
    doc
    /*
     * A reference to an evidence item, a piece of information in any form available to the
     * assurance case's users:  a document (usually electronic), data, photos, video, a
     * measurement report, a proof.  To be valid, the evidence must be up to date and consistent
     * with the system as it is.
     */

    attribute location : String[0..1] {
      doc /* where the evidence item is:  its URL, or a description of where it is kept */
    }

    ref artifacts : Anything[0..*] {
      doc
      /*
       * model elements that are the evidence item:  a verification case, an analysis, a part, ...
       * A usage is itself (artifacts = pump.func.power_subsystem.pwr);  a package or definition,
       * not being a value, is its metaobject (artifacts = iPCA_Power meta KerML::Element).
       */
    }

    ref item information : Information[0..*] {
      doc /* context information attached to it (Guide 7.5) */
    }
  }

  item def Information {
    doc
    /*
     * Additional description of the argument element it is attached to, supplementing its
     * definition so that it is interpreted precisely:  context.
     */

    ref item evidence : Reference[0..*] {
      doc /* documentation that supports it */
    }

    ref item information : Information[0..*] {
      doc /* further information attached to it (Guide 7.5) */
    }

    ref requirement claims : Claim[0..*] {
      doc /* claims made about the context, each argued as any claim is */
    }
  }

  abstract ref strategies : ArgumentationStrategy[0..*] nonunique {
    doc /* strategies:  the base feature of every #Strategy usage */
  }

  metadata def Strategy :> SemanticMetadata {
    doc
    /*
     * The user keyword of a strategy:  "#Strategy <Str1> '...' :> strategies { ... }" is a plain
     * Usage subsetting strategies, so defined by ArgumentationStrategy
     */
    :>> baseType = strategies meta SysML::Usage;
  }
}
