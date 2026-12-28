library package AssurancePremis {
  doc
  /*
   * Assurance cases as exported from Argevide's PREMIS in the Simple JSON format, schema version
   * 1.0.0.  This is an extension (2026-12-28) of the SFS library Assurance (2026-12-17), which
   * follows the "Assurance Case Guide, Part 1. Argument Structure" (12.06.2025).  It is a separate
   * package, so that both libraries can be loaded together;  a model imports one or the other.
   *
   * Assurance describes a complete argument.  A PREMIS export may hold an argument that is still
   * being developed, or one that does not follow every rule of the Guide.  This library can
   * represent any such argument with one top claim.  The differences from Assurance are:
   *
   *   1. The multiplicities of support are relaxed to 0..*.  The rules of the Guide (Annex 1,
   *      7.1-7.7) are completeness checks to be made by a tool, not multiplicities.
   *   2. A claim may also be supported directly by premises, rationales and evidence.
   *   3. Fact specializes Claim, so that the top claim may be a fact.
   *   4. Claim has isCounter (a defeater) and isUndeveloped.
   *   5. A strategy may have any number of rationales, held by reference like all other support, so
   *      each subsets rationale (: Rationale :> rationale) rather than redefining it.  A rationale
   *      may be linked.
   *   6. Every element has an optional statement, for text that cannot be the element's name.
   *   7. ReviewComment holds a PREMIS comment and its priority.
   *
   * In all else it is Assurance, whose doc has the corresponding GSN, CAE and SACM elements.
   *
   * As there, a strategy is neither a statement nor something the system performs, so it is neither
   * a requirement nor a calc (under SFS a calc is a Computation, a Performance, an Occurrence):  it
   * is a usage of the user keyword #Strategy, a plain Usage defined by ArgumentationStrategy, a
   * plain definition.  It also subsets its owner's strategies explicitly (:> strategies).  Each
   * library has its own #Strategy, the one its import gives.
   *
   * The argument is a tree of usages:  an element owns the elements that support it, each a usage
   * subsetting the feature that holds that kind of support.  An element supporting more than one
   * other is owned once, and referenced elsewhere by a ref usage bound to it.  The PREMIS label is
   * the short name, the statement the name, and the description the doc:
   *
   *   case pumpSafety : AssuranceCase {
   *     subject pump : Pump;
   *     objective <G1> 'The pump is acceptably safe' :>> goal {
   *       #Strategy <S1> 'Argue over hazards' :> strategies {
   *         requirement <J1> 'All hazards are identified' : Rationale :> rationale;
   *         requirement <G2> 'Hazard H1 is mitigated' : Fact :> premises {
   *           item <Ev1> 'Test report' : Reference :> evidence {
   *             attribute :>> location = "TR-01.pdf";
   *           }
   *         }
   *         requirement <G3> 'Hazard H2 is mitigated' : Fact :> premises {
   *           ref item :> evidence = G2.Ev1;
   *         }
   *         requirement <G4> 'Hazard H3 is mitigated' : Claim :> premises {
   *           attribute :>> isUndeveloped = true;
   *         }
   *       }
   *     }
   *   }
   *
   * The conversion rules are in premis-json-to-sysml2-mapping.md.
   *
   * The library describes the structure of an argument;  it does not compute its assessment.  A
   * claim with no formal constraints states no condition that a tool could evaluate, so a tool
   * reporting it as satisfied says nothing about the strength of the argument.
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
      doc /* the top claim, about the system;  it may be a Fact */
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
     * a rationale.  Its text is its name, or its statement where that is given;  its formal
     * predicate, if any, its required constraints or @Assert.
     */

    attribute statement : String[0..1] {
      doc /* its text, given only when the text cannot be its name */
    }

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
     * that the system satisfies it.  In a complete argument it is supported by one or more
     * strategies (Guide 7.1).  PREMIS also allows direct support by premises, rationales and
     * evidence, alone or beside strategies.
     */

    attribute isCounter : Boolean default false {
      doc /* whether it is a defeater, a claim that challenges what it is attached to */
    }

    attribute isUndeveloped : Boolean default false {
      doc /* whether it is marked in PREMIS as undeveloped */
    }

    ref strategies : ArgumentationStrategy[0..*] :> AssurancePremis::strategies {
      doc /* the strategies that support it or, if they are counter-strategies, oppose it */
    }

    ref requirement premises : Premise[0..*] {
      doc /* the claims, facts and assumptions attached to it directly, without a strategy */
    }

    ref requirement rationale : Rationale[0..*] {
      doc /* the rationales attached to it directly, without a strategy */
    }

    ref item evidence : Reference[0..*] {
      doc /* the evidence that supports it directly */
    }
  }

  requirement def Fact :> Claim {
    doc
    /*
     * A base claim:  a claim supported directly by evidence, and by nothing else, so needing no
     * argumentation step.  Evidence for it is mandatory in a complete argument (Guide 7.4).
     */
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
     * confidence needs it, by a confidence argument (Guide 7.6).  By the Guide (7.7) it is never
     * linked;  the Simple JSON format does not forbid it.
     */

    ref item evidence : Reference[0..*] {
      doc /* the evidence that supports it */
    }

    ref strategies : ArgumentationStrategy[0..*] :> AssurancePremis::strategies {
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

    attribute statement : String[0..1] {
      doc /* its text, given only when the text cannot be its name */
    }

    attribute isCounter : Boolean default false {
      doc /* whether it is a counter-argumentation strategy (SACM's isCounter) */
    }

    ref requirement rationale : Rationale[0..*] {
      doc
      /*
       * Why the strategy is correct, applicable and correctly applied.  A complete argument has
       * exactly one for each strategy (Guide 7.2).
       */
    }

    ref requirement premises : Premise[0..*] {
      doc
      /*
       * The claims, facts and assumptions it rests on.  A complete argument has at least one for
       * each strategy (Guide 7.3).
       */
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

    attribute statement : String[0..1] {
      doc /* its title, given only when the title cannot be its name */
    }

    attribute location : String[0..1] {
      doc /* where the evidence item is:  its URL or file name (address in PREMIS) */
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

    attribute statement : String[0..1] {
      doc /* its title, given only when the title cannot be its name */
    }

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

  metadata def ReviewComment {
    doc /* a comment attached to an argument element in PREMIS;  not part of the argument */

    attribute text : String[0..1] {
      doc /* the comment */
    }

    attribute priority : String[0..1] {
      doc /* its priority as PREMIS writes it, e.g. low, high */
    }
  }
}
