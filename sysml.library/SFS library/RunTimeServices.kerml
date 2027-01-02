/* standard */ library package RunTimeServices {
  doc 
  /*
   * RunTimeServices defines classes to perform operations
   * as similar to AADL Run-Time Services (RTS) as possible.
  */

  private import Collections::List;
  private import ScalarValues::Natural;
  private import Occurrences::HappensJustBefore;
  private import Performances::Performance;
  private import Performances::Computation;
  private import Base::Anything;
  private import ScalarValues::Boolean;
  private import SequenceFunctions::*;
  private import Occurrences::Occurrence;
  private import Tangibility::Physical;
  private import Tangibility::HandOver;
  private import ControlFunctions::select;
	private import Assertion::Assert;
	private import Assertion::Lean;

//SFS (2026-12-31):  a queue may hold the same thing twice, and what is taken from it is one of them.
//SFS:  SequenceFunctions::excluding, and so remove, which Buffer used until then, leaves out every
//SFS:  element equal to one of values, so a get or take would have lost both.
  function excludingFirst {
    doc /* seq without its first element equal to value;  seq itself if it has none */
    in seq : Anything[0..*] ordered nonunique;
    in value : Anything[0..1];
    return : Anything[0..*] ordered nonunique =
      if isEmpty(seq) ? ()
      else if head(seq) == value ? tail(seq)
      else (head(seq), excludingFirst(tail(seq), value));
    @Lean{l="List.erase";}
  }

  behavior removeFirst {
    doc /* takes the first element equal to value, if there is one, out of seq:  as
      * SequenceFunctions::remove, which takes out every one */
    inout seq : Anything[0..*] ordered nonunique;
    in value : Anything[0..1];
    @Assert{n="removeFirst shrinks seq"; f="<<removeFirst : :"+
        " subsetOf(I[[self::seq,endShot]],I[[self::seq,startShot]]) >>";}
    succession : HappensJustBefore first calcNewSeq then bindNewSeq;
    private step calcNewSeq : Computation {
      feature newSeq = excludingFirst(seq, value);
    }
    step bindNewSeq : Performance {
      binding seq = calcNewSeq.newSeq;
    }
  }

  behavior replace {
    doc /* seq becomes values, in one step:  it is never empty between */
    inout seq : Anything[0..*] ordered nonunique;
    in values : Anything[0..*] ordered nonunique;
    succession : HappensJustBefore first calcNewSeq then bindNewSeq;
    private step calcNewSeq : Computation {
      feature newSeq [0..*] = values;
    }
    step bindNewSeq : Performance {
      binding seq = calcNewSeq.newSeq;
    }
  }

  struct Buffer {
    doc /* FIFO buffer.  It may hold the same thing more than once;  get, evict and take each take
      * out one. */
    // default, so that a usage can pre-load the buffer: item b : Buffer { :>> elements := ...; }
    var feature elements[0..*] ordered nonunique : Anything default := ();

    private feature buffer : Buffer[1] = self;  // this, as a step of it names it

//SFS (2027-01-02):  kept, so that a part can read of its port what it accepted there, after the
//SFS:  accept is done (IPI::'~EventDataPort'::itm)
    var feature lastTaken[0..1] : Anything {
      doc /* what was last taken (take).  Nothing says what it is before the first take. */
    }

    bool isEmpty {
      return : Boolean[1] = elements == null;
    }

//SFS (2026-12-31):  two puts at once left one element if they were equal, and contradicted if not.
    private feature changes : Performance[0..*] = (put, get, evict, take.removal) {
      doc /* what changes elements.  Of a take, only the removal:  puts are performed while it waits. */
    }

    @Assert{ doc /* the changes of one buffer do not overlap:  of two at once, one waits for the other */
      n="OneAtATime"; f="<< OneAtATime : : forall a,b~Performance in changes are"+
        " a = b or precedes(a,b) or precedes(b,a) >>"; t="OneAtATime"; }

    @Assert{ doc /* any get returns was put previously */
      n="GetWhatsPut"; f="<< GetWhatsPut : : forall v~Anything, t1~Instant are (v <> null and get(v)@t1) "+
        " implies exists t2~Instant in t2<t1 that put(v)@t2 >>"; t="GetWhatsPut"; }

    @Assert{ doc /* buffer is first-in first-out*/
      n="FIFO"; f="<< FIFO : : forall v1,v2~Anything, t1,t2~Instant in t1<t2 are "+
        " (v1 <> null and v2 <> null and get(v1)@t1 and get(v2)@t2) implies "+
        " exists t3~Instant in t3<t1 that exists t4~Instant in t4<t2 that "+
        " (t3<t4 and put(v1)@t3 and put(v2)@t4) >>"; t="FIFO";}

    @Assert{ doc /* anything evicted was put previously */
      n="EvictWhatsPut"; f="<< EvictWhatsPut : : forall v~Anything, t1~Instant are (v <> null and evict(v)@t1) "+
        " implies exists t2~Instant in t2<t1 that put(v)@t2 >>"; t="EvictWhatsPut"; }

    @Assert{ doc /* anything returned by matching was put previously */
      n="MatchingWhatsPut"; f="<< MatchingWhatsPut : : forall v~Anything, sample~Anything, t1~Instant are "+
        " (v in matching(sample)@t1) implies exists t2~Instant in t2<t1 that put(v)@t2 >>"; t="MatchingWhatsPut"; }

    @Assert{ doc /* take blocks:  it returns a value only once that value is in the buffer, and
        * never returns null */
      n="TakeBlocks"; f="<< TakeBlocks : : forall v~Anything, t1~Instant are take(v)@t1 implies "+
        " (v <> null and v in matching(v)@t1) >>"; t="TakeBlocks"; }

    step put {
      in value : Anything[1];
      step : add {
        inout seq = elements;
        in values = value;
      } 
//SFS (2027-01-02):  of a physical thing, the buffer has it
      private feature physical : Natural[1] = if value istype Physical ? 1 else 0;
      step having[physical] : HandOver {
        in thing = value;
        in taker = buffer;
      }
    } 

    step get {
//SFS (2026-12-31):  the head is read once, by a step.  As value's own default it held for as long as
//SFS:  get did, so a get that had taken the head out ended with the element after it.
      out value : Anything[0..1] = reading.item;
      private step reading : Computation {
        feature item : Anything[0..1] = if isEmpty()?  null else head(elements);
      }
      step : removeAt {
        inout seq = elements;
        in startIndex = 1;
      }
      doc /* when get returns a value, that value was put previously */
    }

    step evict {
      doc /* removes a specific, previously-identified value from the buffer, if any (one of it) */
      in value : Anything[0..1];
      step : removeFirst {
        inout seq = elements;
        in value = evict::value;
      }
    }

    step matching {
      doc /* sample, if it is currently in the buffer, else null:  matching does not wait (take
       * does).  An accept, through take, passes its own payload as sample,
       * so what it can take is limited by its payload's declared type.  `x istype sample` was
       * written here, but istype needs a type named in the source:  given the feature sample, it
       * tested membership in the values sample takes in any matching, not the type of this one.
       * Hence "the first element conforming to the payload's type" (SysML v2 8.4.13.6) cannot be
       * stated in this library, and an accept may take any conforming element, not only the
       * first. */
      in sample : Anything[1];
      out matched : Anything[0..1] default head(elements->select{in x : Anything; x == sample});
    }

    step take {
      doc /* blocking:  waits until sample is in the buffer, then removes it and returns it.  get
       * and matching do not wait:  from a buffer with nothing suitable in it they return null, the
       * empty sequence.  take does not end until it has an element to return (TakeBlocks), so
       * taken is never empty.  An accept takes its payload this way.  As it is removed, it becomes
       * the buffer's lastTaken. */
      in sample : Anything[1];
      in taker : Occurrence[0..1] {
        doc /* who takes it, and has it then, if it is physical (2027-01-02) */
      }
      out taken : Anything[1];
      private feature hands : Natural[1] = size(taker);
      step having[hands] : HandOver {
        in thing = taken;
        in taker = take::taker;
      }
      step removal : removeFirst {
        inout seq = elements;
        in value = taken;
      }
      step keeping : replace {
        inout seq = lastTaken;
        in values = taken;
      }
    }

  }

  struct OutBuffer {
    doc /* an outgoing buffer never needs to hold more than one pending value -- unlike Buffer (a
     * destructive FIFO, sized for a queue of pending incoming transfers), OutBuffer holds at most
     * one element, and get() does not remove it. That makes get() idempotent and safe for multiple
     * independent readers: a single put fans the same value out to every flow that reads it, until
     * the next put overwrites it. This is what lets one outgoing port feed several connected flows
     * (multicast) from a single send.
     *
     * Duplicating a value to more than one reader this way is only meaningful for Virtual payloads
     * (see Tangibility::Virtual) -- a Physical occurrence cannot actually be in two places at once.
     * So get takes a Physical element out, and hands it over to who gets it (2027-01-02):  a second
     * reader finds nothing.  Nor can a Physical element be replaced, as that would destroy it:  the next
     * put waits until it is moved on (PhysicalNotReplaced), without end if nothing leaves.
     */
    private var feature element[0..1] : Anything := ();

    private feature buffer : OutBuffer[1] = self;  // this, as a step of it names it

    bool isEmpty {
      return : Boolean[1] = element == null;
    }

    private feature changes : Performance[0..*] = (put, get.removal);

    @Assert{ doc /* the changes of one buffer do not overlap:  of two at once, one waits for the other */
      n="OneAtATime"; f="<< OneAtATime : : forall a,b~Performance in changes are"+
        " a = b or precedes(a,b) or precedes(b,a) >>"; t="OneAtATime"; }

    @Assert{ doc /* any get returns was put previously */
      n="OutGetWhatsPut"; f="<< OutGetWhatsPut : : forall v~Anything, t1~Instant are"+
        " (v <> null and get(v)@t1) implies exists t2~Instant in t2<=t1 that put(v)@t2 >>"; t="OutGetWhatsPut"; }

    @Assert{ doc /* get is non-destructive, of a virtual element: repeated gets with no intervening
        * put return the same value */
      n="OutGetIdempotent"; f="<< OutGetIdempotent : : forall v1,v2~Anything, t1,t2~Instant"+
        " in t1<t2 are (get(v1)@t1 and get(v2)@t2 and not exists t3~Instant in (t1<t3 and t3<=t2)"+
        " that exists v3~Anything that put(v3)@t3) implies v1=v2 >>"; t="OutGetIdempotent"; }

    step put {
      doc /* replaces whatever is currently held, rather than queueing alongside it */
      in value : Anything[1];
//SFS (2026-12-31):  one step.  It was a remove and then an add, and a get between them found nothing.
      step : replace {
        inout seq = element;
        in values = value;
      }
//SFS (2027-01-02):  of a physical thing, the buffer has it
      private feature physical : Natural[1] = if value istype Physical ? 1 else 0;
      step having[physical] : HandOver {
        in thing = value;
        in taker = buffer;
      }
      private feature replaced : Anything[0..1] := element;
      @Assert{ doc /* a physical thing still waiting to be moved on is not replaced, as it would be lost:  a
          * put starts only once it is gone */
        n="PhysicalNotReplaced"; f="<< PhysicalNotReplaced : : not Physical(replaced) >>";}
    }

    step get {
      doc /* non-destructive of a virtual element: does not remove it, so every connected reader sees it;  a
        * physical one is taken out, by who gets it */
      in taker : Occurrence[0..1] {
        doc /* who gets it, and has it then, if it is physical (2027-01-02) */
      }
//SFS (2027-01-02):  read once, when it starts:  a physical element is gone when it is done
      private feature found : Anything[0..1] := if isEmpty()? null else head(element);
      out value : Anything[0..1] = found;
      private feature physical : Natural[1] := if notEmpty(found) and found istype Physical ? 1 else 0;
      step removal[physical] : replace {
        inout seq = element;
        in values = ();
      }
      step having[physical] : HandOver {
        in thing = found;
        in taker = get::taker;
      }
    }

  }

}