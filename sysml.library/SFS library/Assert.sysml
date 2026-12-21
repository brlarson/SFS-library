library package Assert {
	doc
	/*
	 * SFS:  SysML-side entry point for Assertion.kerml's metaclasses.
	 *
	 * A .sysml file cannot apply Assertion::Assert directly.  An "@X{...}" in SysML is a
	 * MetadataUsage, which implicitly specializes Metadata::MetadataItem; since
	 * Assertion::Assert is a KerML "metaclass specializes Metaobject" and never passes
	 * under MetadataItem, the usage ends up typed by two metaclasses and fails
	 * "Metadata feature must be typed by exactly one metaclass".
	 *
	 * The "metadata def"s below SPECIALIZE Assertion's metaclasses rather than
	 * restating them -- the point is that @Assert and @Invariant are the SAME in a
	 * .sysml file as in a .kerml one, not merely parallel.  Their bodies are empty, so
	 * n/f/t are not re-declared here:  "@Assert{f=...}" in .sysml binds
	 * Assertion::Assert::f, the very same Feature .kerml binds, and there is nothing
	 * that could drift.  Being a "metadata def" is what puts them under MetadataItem,
	 * so exactly one metaclass types the usage; specializing is what keeps them the
	 * same metaclass family, so every Assert::Assert conforms to Assertion::Assert
	 * (and Assert::Invariant to Assertion::Invariant to Assertion::Assert -- which is
	 * how @Invariant{f=...} reaches f from .sysml at all).
	 *
	 * An alias would make them literally one element, but an alias is not a
	 * "metadata def", so it would not sit under MetadataItem and the
	 * exactly-one-metaclass failure would return.  Specialization is the only
	 * mechanism that gets sameness here.
	 *
	 * Import as "private import Assert::*;".  Do NOT import Assert::Assert by name --
	 * that binds the simple name Assert to the metadata def and shadows this package,
	 * so any following "Assert::Invariant" fails with "No Membership named 'Invariant'".
	 *
	 * Lean is deliberately not mirrored here:  @Lean has no .sysml usage, only .kerml.
	 *
	 * Satisfies and Upholds tie a requirement to the use case steps it bears on, for
	 * "private import Assert::*;" or by name.
	 */

	metadata def Assert :> Assertion::Assert;

	metadata def Invariant :> Assertion::Invariant;

	metadata def Ghost :> Assertion::Ghost {
		doc
		/*
		 * A ghost variable (Assertion::Ghost):  "#Ghost attribute SPO2 : Percent;", a feature
		 * only @Assert formulas use.
		 */
	}

	metadata def Satisfies {
		doc /* the use case steps that carry out what the annotated requirement demands */
		ref steps : SysML::Usage[1..*];
	}

	metadata def Upholds {
		doc /* the use case steps the annotated requirement constrains:  it must stay true while
			* they run */
		ref steps : SysML::Usage[1..*];
	}

}
