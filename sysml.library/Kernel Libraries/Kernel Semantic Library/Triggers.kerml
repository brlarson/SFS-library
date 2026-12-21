standard library package Triggers {
	doc
	/*
	 * This package contains functions that return ChangeSignals for triggering
	 * when a Boolean condition changes from false to true, at a specific time
	 * or after a specific time delay.
	 */

	private import ScalarValues::Boolean;
	private import Occurrences::Occurrence;
	
	public import Clocks::*;
	public import Observation::*;
//SFS:
	public import Performances::Computation;
  private import ISQBase::DurationValue;
  private import QuantityCalculations::ConvertQuantity;
  private import Domain::seconds;
  private import Domain::TimeInSeconds;

	
	struct TimeSignal :> ChangeSignal {
		doc
		/*
		 * A TimeSignal is a ChangeSignal whose condition is the currentTime
		 * of a given Clock reaching a specific signalTime.
		 */
	
//SFS:  a time in seconds since start-of-operation, compared with seconds(signalClock.currentTime)
		feature signalTime : TimeInSeconds[1] {
			doc
			/*
			 * The time at which the TimeSignal should be sent.
			 */
		}
		
		feature signalClock : Clock[1] {
			doc
			/*
			 * The Clock whose currentTime is being monitored.
			 */
		}
		
		private bool :>> signalCondition {
			doc
			/*
			 * The Boolean condition of the currentTime of the signalClock being
			 * equal to the signalTime.
			 */
		
//SFS:  currentTime is an Instant, a world; signalTime a number of seconds
			seconds(signalClock.currentTime) == signalTime
		}
	}

	function TriggerWhen {
		doc
		/*
		 * TriggerWhen returns a monitored ChangeSignal for a given condition,
		 * to be sent to a given receiver when the condition occurs.
		 */
	
		in bool condition[1] {
			doc
			/*
			 * The BooleanExpression to be monitored for changing from 
			 * false to true.
		 */
		}
		
		in feature receiver : Occurrence [1] {
			doc
			/*
			 * The Occurrence to which the ChangeSignal is to be sent.
			 */
		}
		
		in feature monitor : ChangeMonitor[1] default defaultMonitor {
			doc
			/*
			 * The ChangeMonitor to be used to monitor the ChangeSignal condition.
			 * The default is the Observation::defaultMonitor.
			 */
		}
		
		out feature changeSignal : ChangeSignal[1] :>> result = new ChangeSignal(condition, monitor) {
			doc
			/*
			 * The ChangeSignal for the condition, as monitored by the monitor.
			 */
		}
		
		step :> monitor.startObservation {
			in observer = receiver;
			in signal = changeSignal;
		}		
	}
	
	function TriggerAt {
		doc
		/*
		 * TriggerAt returns a monitored TimeSignal to be sent to a receiver when
		 * the currentTime of a given Clock reaches a specific timeInstant. 
		 */
	
//SFS:  a time in seconds since start-of-operation, the TimeSignal's signalTime
		in feature timeInstant : TimeInSeconds[1] {
			doc
			/*
			 * The time instant, relative to the clock, at which the TimeSignal should be sent. 
			 */
		}
		
		in feature receiver : Occurrence[1] {
			doc
			/*
			 * The Occurrence to which the TimeSignal is to be sent.
			 */
		}
		
//SFS:  change default to universalClock		
		in feature clock : Clock[1] default universalClock {  //localClock {
			doc
			/*
			 * The Clock to be used as the reference for the timeInstant. The default is
			 * the localClock, which will be bound when the function is invoked. 
			 */
		}
		
		in feature monitor : ChangeMonitor[1] default defaultMonitor {
			doc
			/*
			 * The ChangeMonitor to be used to monitor the TimeSignal condition.
			 * The default is the Observation::defaultMonitor.
			 */
		}
		
		out feature timeSignal : TimeSignal[1] :>> result = new TimeSignal(timeInstant, clock, monitor) {
			doc
			/*
			 * The TimeSignal for the given timeInstant, as monitored by the monitor.
			 */
		}
		
		step :> monitor.startObservation {
			in observer = receiver;
			in signal = timeSignal;
		}
	}
	
//SFS:  All three triggers stay functions.  Each is reached from SysML's
//SFS:  "accept after/at/when <expr>" surface syntax, which desugars to a
//SFS:  TriggerInvocationExpression -- an InvocationExpression, hence an Expression,
//SFS:  hence a Step typed by a Function.  Typing them by behaviors (the earlier
//SFS:  "make Computation to occur over time" change) made each invocation's
//SFS:  arguments and the trigger's own in features disagree on featuring type,
//SFS:  so every accept-with-trigger raised "subsetting-featuring-types".  The
//SFS:  waiting these triggers name is still temporally extended -- that is carried
//SFS:  by the TimeSignal/ChangeSignal they return and by the monitor's own
//SFS:  startObservation step, not by the trigger itself.  Reverted 2026-09-23 at
//SFS:  direct request.
	function TriggerAfter {
		doc
		/*
		 * TriggerAfter returns a monitored TimeSignal to be sent to a receiver after
		 * a certain time delay relative to a given Clock.
		 */
	
		in feature delay : DurationValue[1] {
			doc
			/*
			 * The time duration, relative to the clock, after which the TimeSignal is sent.
			 */
		}
		
		in feature receiver : Occurrence[1] {
			doc
			/*
			 * The Occurrence to which the TimeSignal is to be sent.
			 */
		}

//SFS:  change default to universalClock		
		in feature clock : Clock[1] default universalClock {  //localClock {
			doc
			/*
			 * The Clock to be used as the reference for the time delay. The default is
			 * the localClock, which will be bound when the function is invoked. 
			 */
		}
		
		in feature monitor : ChangeMonitor[1] default defaultMonitor {
			doc
			/*
			 * The ChangeMonitor to be used to monitor the TimeSignal condition.
			 * The default is the Observation::defaultMonitor.
			 */
		}
		
//SFS:  currentTime is an Instant, whose time is seconds(currentTime), and delay a DurationValue,
//SFS:  a quantity with a unit:  add delay's number of seconds.
		out feature signal : TimeSignal[1] :>> result =
			new TimeSignal((seconds(clock.currentTime) + ConvertQuantity(delay, SI::s).num) as TimeInSeconds,
				clock, monitor) {
//			TriggerAt(clock.currentTime + delay, receiver, clock, monitor) {
			doc
			/*
			 * The TimeSignal for the currentTime of the clock when the function is invoked
			 * plus the given time delay, as monitored by the monitor.
			 */
		}
	}	
	
}