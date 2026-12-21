library package Assertion {

private import Metaobjects::Metaobject;
private import ScalarValues::String;
private import AssertKinds::AssertKind;

metaclass Assert specializes Metaobject {
	doc
	/*
	 * Assert attaches temporal logic formulas to KerML elements.
	 */
	feature n[0..1] : String;  //name
	feature f[1..*] : String;  //formula
	feature t[0..*] : String;  //theorem name which attests to this @Assert
	feature k[0..1] : AssertKind;  //kind (AssertKinds.sysml); none for a definition
}

metaclass Invariant specializes Assert;

metaclass Ghost specializes Metaobject {
	doc
	/*
	 * SFS (2026-11-28):  a ghost variable, BLESS's "ghost variables":  a feature that only
	 * @Assert formulas use.  Apply it as a keyword, "#Ghost attribute SPO2 : Percent;", to an
	 * ordinary feature of a part, whose value set a formula reads as any feature's,
	 * I[[Part::SPO2,now]].  SysML/KerML name resolution never reads a formula (a string), so it
	 * cannot hide the feature from the model's own expressions:  the SFS tools reject an
	 * expression that refers to a ghost (a guard, an if test, an assignment, a send), but for
	 * one within a ghost's own value, which defines it ("= SpO2.itm.value").
	 */
	feature :>> annotatedElement : KerML::Core::Feature;
}

metaclass Lean specializes Metaobject {
	doc 
	/*
	 * Lean attaches formulas in the Lean language to define formal semantics.
	 * Most formulas invoke "MathLib", a proved-correct library of theorems.
	 */
	feature l : String; 
}

}