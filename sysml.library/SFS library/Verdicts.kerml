library package Verdicts {
  doc
  /*
   * The function giving a verification case's verdict.  VerificationCases imports it publicly, so
   * it is still VerificationCases::PassIf.
   *
   * SFS:  a function, not the standard library's calc def (2026-12-28).  Giving a verdict for what
   * was found is immediate;  a calc is a Computation, a Performance, which happens over time, as
   * the verification case itself does.  SysML has no notation for a function, hence this file.
   */

  private import VerificationCases::VerdictKind;
  private import ScalarValues::Boolean;

  function PassIf {
    doc
    /*
     * PassIf returns a pass or fail VerdictKind depending on whether its argument is
     * true or false.
     */

    in isPassing : Boolean[1];
    return verdict : VerdictKind[1] = if isPassing? VerdictKind::pass else VerdictKind::fail;
  }

}
