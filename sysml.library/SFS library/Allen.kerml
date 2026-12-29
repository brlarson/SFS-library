//Allen.kerml


library package Allen {
  doc /* SFS:  Allen's Intervals
    * "death" defined by df-bl.death; "birth" defined by df-bl.birth
    */
  
  private import Assertion::Assert;
  private import Occurrences::Occurrence;
  private import Domain::next;
  private import Domain::Temporal;
  private import Domain::Instant;
  private import ScalarValues::Boolean;
  
//SFS:  each predicate declares its result, return : Boolean[1] (2026-12-07), as it inherits from
//SFS:  Performances::BooleanEvaluation:  Syside (1.0) types a call of it by its declared result, so
//SFS:  a bool whose body is a bare call (Occurrences' predecessor, precedes(o,this)) is Boolean.
  predicate precedes {
    @Assert{n="precedes"; f="<<precedes : x~Occurrence, y~Occurrence :"+
      " death(x) < birth(y) >>"; t="precedes";}
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    x.endShot < y.startShot
  }
  
  predicate meets {
    @Assert{n="meets"; f="<<meets : x~Occurrence, y~Occurrence :"+
      " death(x) = birth(y)"+
      " and not x.openRight and not y.openLeft >>"; t="meets";}
    doc /* x must not be open-right, and y must not be open-left */
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    x.endShot == y.startShot and not x.openRight and not y.openLeft
  }

  predicate overlaps {
    @Assert{n="overlaps"; f="<<overlaps : x~Occurrence, y~Occurrence :"+
      " birth(y) <  death(x)>>"; t="overlaps";}
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    y.startShot < x.endShot 
  }

//SFS:  x starts y when they begin together and x ends first, as Allen has it (2026-12-29:  it was
//SFS:  the converse, started by)
  predicate starts {
    @Assert{n="starts"; f="<<starts : x~Occurrence, y~Occurrence :"+
      " birth(x) = birth(y) and death(x) < death(y)"+
      " and x.openLeft = y.openLeft >>"; t="starts";}
    doc /* both should be the same for open-left */
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    (x.startShot == y.startShot) and (x.endShot < y.endShot)
      and x.openLeft == y.openLeft
  }

  predicate during {
    @Assert{n="during"; f="<<during : x~Occurrence, y~Occurrence :"+
      " birth(y) <= birth(x) and death(x) <= death(y)>>"; t="during";}
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    (y.startShot <= x.startShot) and (x.endShot <= y.endShot)
  }

  predicate finishes {
    @Assert{n="finishes"; f="<<finishes : x~Occurrence, y~Occurrence :"+
      " birth(y) < birth(x) and death(x) = death(y)"+
      " and x.openRight = y.openRight >>"; t="finishes";}
    doc /* both should be the same for open-right */
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    y.startShot < x.startShot and x.endShot == y.endShot
      and x.openRight==y.openRight
  }

  predicate coincident {
    @Assert{n="coincident"; f="<<coincident : x~Occurrence, y~Occurrence :"+
      " birth(y) = birth(x) and death(x) = death(y)"+
      " and x.openLeft = y.openLeft and x.openRight = y.openRight >>"; t="coincident";}
    doc /* both should be the same for open-left and open-right */
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    y.startShot == x.startShot and x.endShot == y.endShot
      and x.openLeft == y.openLeft and x.openRight==y.openRight
  }

  predicate nonoverlaps {
    @Assert{n="nonoverlaps"; f="<<nonoverlaps : x~Occurrence, y~Occurrence :"+
      " birth(y) > death(x) or birth(x) > death(y)>>"; t="nonoverlaps";}
    in x : Occurrence;
    in y : Occurrence;
    return : Boolean[1];
    (y.startShot > x.endShot) or (x.startShot > y.endShot)
  }
  
//SFS:  the start, end and open boundaries of a Domain::Temporal:  an Occurrence's own, or for an
//SFS:  Instant the instant itself, with closed boundaries (Lean:  Temporal.HasStart, HasEnd,
//SFS:  HasBoundary).  They let nearlyMeets take either, as HappensJustBefore's ends need.
  function startOf {
    in x : Temporal[1];
    return : Instant[1] = if x istype Instant ? x as Instant else (x as Occurrence).startShot;
  }
  function endOf {
    in x : Temporal[1];
    return : Instant[1] = if x istype Instant ? x as Instant else (x as Occurrence).endShot;
  }
  function openLeftOf {
    in x : Temporal[1];
    return : Boolean[1] = if x istype Occurrence ? (x as Occurrence).openLeft else false;
  }
  function openRightOf {
    in x : Temporal[1];
    return : Boolean[1] = if x istype Occurrence ? (x as Occurrence).openRight else false;
  }

//SFS:  x and y widened from Occurrence to Domain::Temporal (2026-10-22), so that
//SFS:  HappensJustBefore (HJB), whose @Assert is nearlyMeets(earlierOccurrence,laterOccurrence),
//SFS:  can have an Instant at either end, as HappensBefore can.  The @Assert states the
//SFS:  Occurrence case; Lean's Temporal.nearlyMeets is the general one, and
//SFS:  nearlyMeets_iff_temporal shows they agree on Occurrences.
  predicate nearlyMeets {
    @Assert{n="nearlyMeets"; f="<<nearlyMeets : x~Occurrence, y~Occurrence :"+
      " (birth(y) = death(x) and (x.openRight or y.openLeft)) or next(death(x), birth(y))>>";
      t=("nearlyMeets","nearlyMeets_iff_temporal");}
    doc /*  don't meet, but no instants between the end of x and the start of y */
    in x : Temporal;
    in y : Temporal;
    return : Boolean[1];
    ( endOf(x) == startOf(y) and ( openRightOf(x) or openLeftOf(y) ) )
      or next(endOf(x), startOf(y))
  }


}
