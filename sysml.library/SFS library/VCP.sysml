//VCP.sysml

library package VCP {
  private import VerificationCases::*;
  private import ScalarValues::Boolean;
  private import ScalarValues::String;

  abstract constraint def Criterion {
    doc /* A Criterion determines whether an actual value passes VCP.
     * It is a constraint, not a calc, so that it is immediate:  a value is judged as part of
     * a verification case, not by something performed during it.  (A calc is a Performance.) */
    in actualValue {
      doc /* specialize actualValue for the type of measurement */
    }
    attribute passes : Boolean { doc /* whether actualValue passes */ }
    passes
  }
  
  abstract verification def VCP {
    doc /* VCP pattern has a subject, the attribute being evaluated,
     * the criterion applied, and returns a verdict.  Proof may be cited as evidence beside it:
     * the verdict is the criterion's alone. */
    subject mySystem; 
    attribute actualValue;
    constraint criterion : Criterion {
      in :>> actualValue = VCP::actualValue;
    }
    attribute proof : String[0..*] {
      doc /* names of the theorems that bear on what is verified, if any */ }
    attribute po : String[0..*] {
      doc /* names of the proof obligations those theorems rest on, if any */ }
    
    return verdict : VerdictKind = PassIf(criterion.passes);
  }
  
  constraint def RangeCriterion :> Criterion {
    doc /* range criterion is one kind of criterion */
    attribute lowerBound;
    attribute upperBound;
    
    attribute :>> passes = lowerBound <= actualValue and actualValue <= upperBound;
  }

}
