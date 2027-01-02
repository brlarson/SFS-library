library package Tangibility {
  doc /* Whether something is virtual or physical, and if physical, solid, liquid, or etherial */
  
  private import Regions::Region;
  private import ISQ::VolumeValue;
  private import SI::L;
  private import Occurrences::Occurrence;
  private import Base::noValue;
  private import Assertion::Assert;
  private import SequenceFunctions::notEmpty;
  private import Base::Anything;
  private import ScalarValues::Natural;
  private import Domain::Instant;
  private import RunTimeServices::replace;

  abstract classifier Virtual :> Occurrence {
    doc /* something without physical existence itself, and can only exist if allocated to something physical */

    var feature allocatedTo[0..1] : Physical {
      doc /* physical thing which hosts or performs this virtual thing allowing it to exist */
    }

    var feature delegatedTo[0..1] : Virtual {
      doc /* may be delegated to another virtual thing, but must eventually be allocated to 
       * something physical to exist */
    }

    var feature delegations[0..*] : Virtual {
      doc /* other virtual things which delegate their existence to this virtual thing */
    }

    inv { notEmpty(allocatedTo) != notEmpty(delegatedTo) }

    @Assert{n="Virtual location"; f="<< (notEmpty(allocatedTo) implies "+
      " exists p~Occurrence that (allocatedTo=p and Location(self) = Location(p))) and"+
      " (notEmpty(delegatedTo) implies "+
      " exists q~Occurrence that (delegatedTo=q and Location(self) = Location(q))) >>";}
  }

  abstract classifier Physical :> Occurrence disjoint from Virtual {
    doc /* something which occupies a 3D region in some frame-of-reference*/

    var feature location[1] : Region default noValue as Region {
      doc /* where this thing exists, default no where */
    }
    @Assert{n="Physical location"; f="<< Location(self) = location >>";}

    var feature allocations[0..*] : Virtual {
      doc /* the virtual things this physical thing hosts or performs */
    }

//SFS (2027-01-02):  a physical thing cannot be copied, or be in two places, so at every instant at most
//SFS:  one thing has it.  Having is not referring:  any number of features may refer to it.
    var feature holder[0..1] : Occurrence {
      doc
      /*
       * what has this thing:  the part that made it, or last accepted it;  the buffer in which it waits,
       * once it is sent, or when it has come;  the transfer that moves it from one to the other.  It changes only by
       * being handed over (HandOver), so what sends a thing no longer has it, and cannot send it again.
       * What makes a thing (new) has it:  the context (Hoare::Context) in which it is made.
       */
    }
    @Assert{n="OneHolder"; f="<< OneHolder : x,y~Occurrence, t~Instant : "+
      "Holds(x,self,t) and Holds(y,self,t) implies x = y >>"; t="one_holder";}
    @Assert{ doc /* what this is part of has it.  So when it is handed over it leaves the composite feature it was a
      * value of (Occurrence::suboccurrences is var), which must allow for that:  item w : Widget [0..1].  Nothing need be
      * assigned.  What only refers to it, ref item, still does */
      n="PartOfItsHolder"; f="<< PartOfItsHolder : x~Occurrence : superoccurrence = x implies Holds(x,self,now) >>";}
  }

  predicate Holds {
    doc /* x has the physical thing p at instant t:  it is p's holder then.  Primitive (Lean:  SFS.Holds), as
      * the formula language cannot compare a feature's value with an occurrence */
    in x : Occurrence[1];
    in p : Physical[1];
    in t : Instant[1];
  }

  predicate Has {
    doc /* x has p at t, or has a physical thing that has it:  a car its wheel's nuts.  Not what a buffer or a
      * transfer has, whatever they are part of, as neither is physical:  once sent, a thing is out of its sender's hands */
    @Assert{n="Has"; f="<< Has : x,p~Occurrence, t~Instant : Holds(x,p,t) or "+
      "(exists y~Occurrence that Physical(y) and Holds(y,p,t) and Has(x,y,t)) >>"; t="Has";}
    in x : Occurrence[1];
    in p : Physical[1];
    in t : Instant[1];
  }

  behavior HandOver {
    doc /* taker has thing from now on, if it is physical;  nothing is to be done for a virtual thing */
    in thing : Anything[1];
    in taker : Occurrence[1];
    private feature physical : Natural[1] = if thing istype Physical ? 1 else 0;
    step [physical] : replace {
      inout seq = (thing as Physical).holder;
      in values = taker;
    }
  }

  function copy {
    doc
    /*
     * another virtual thing like v, as it is now:  of the same types, and with the same values of the features
     * they give it (OwnFeature).  What v is then given, the copy is not.  As new does, it makes a
     * thing:  each evaluation makes another.  There is no such function of a physical thing.
     */
    in v : Virtual[1];
    return c : Virtual[1];
    @Assert{n="CopySemantics"; f="<< CopySemantics : c,v~Occurrence : not (c = v) and "+
      "(forall f~AFeature are OwnFeature(v,f) implies I[[c::f,now]] = I[[v::f,now]]) >>"; t="CopyOf";}
  }

  predicate OwnFeature {
    doc /* f is a feature that the types of v, a virtual thing, give it, its value or its name, and is no part of it:  not one that
      * every occurrence or every virtual thing has (its identity, life, buffers and allocation).  A virtual
      * part of v is copied, not shared.  Primitive, like Hoare::HasSuccession:  read from the model */
    in v : Virtual[1];
    in f : Anything[1];
  }

  abstract classifier Solid :> Physical {
    doc /* something that might bend or deform, but not flow */
  }

  abstract classifier Fluid :> Physical disjoint from Solid {
    doc /* something that flows; liquid or gas*/

    feature amount : VolumeValue[1] default 0 [L] {
      doc /* volume of fluid held in its location */
    }
  }

  abstract classifier Etherial :> Physical disjoint from Solid, Fluid {
    doc /* medium for the transmission of radiation:  light, radio, heat, cosmic rays */
  }

  assoc VPAllocation {
    doc /* association of a virtual thing to the physical thing to which it's allocated */
    end feature virtualThing : Virtual crosses physicalThing.allocations;
    end feature physicalThing : Physical crosses virtualThing.allocatedTo;
  }

  assoc VVDelegation {
    doc /* delegate one virtual thing to another */
    end feature oneVirtualThing : Virtual crosses anotherVirtualThing.delegations;
    end feature anotherVirtualThing : Virtual crosses oneVirtualThing.delegatedTo;
  }

}

