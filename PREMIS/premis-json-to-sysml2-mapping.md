# Mapping of the PREMIS Simple JSON format to SysML v2

- Source: Simple JSON format of a GSN argument, schema version 1.0.0.
- Target: SysML v2 textual notation with the library [`AssurancePremis.sysml`](AssurancePremis.sysml).
- Status: draft, 2026-12-28. The library and the examples have been checked with Syside, against the SFS
  library.

The figures given for "the PCA file" come from `Open PCA Pump Assurance Case.json`
(706 element rows, 3 relation rows). "The PCA export with context" is a fuller export,
`Open PCA Pump Assurance Case (Brian Larson).json` in the `PREMIS` folder of the
[Open PCA Pump](https://github.com/brlarson/Open-PCA-Pump) (748 element rows, 12 relation rows),
whose root is a `Context` that holds the top claim and nested `Context` rows.

## 1. Input beyond the JSON file

The JSON file holds only the argument. The converter needs these parameters:

| Parameter | Used for |
|---|---|
| package name | the generated `package` |
| case name | the `case` usage |
| subject name and type | the `subject` of the case, i.e. the system |

## 2. Overall structure

```sysml
package OpenPCAPumpAssurance {
  private import AssurancePremis::*;

  part def PCAPump;

  case pcaPumpSafety : AssuranceCase {
    subject pump : PCAPump;

    objective <'Claim 0'> 'PCA pump is effective in its medical function and is acceptably safe' :>> goal {
      doc /* ... */
      item <Cxt3> 'Guidance for the Content of Premarket Submissions for Software Contained in Medical FDA Devices'
        : Information :> information;
      #Strategy <'Strategy 0'> 'Argue for safety and effectiveness separately, but coordinated'
        :> strategies {
        // ...
      }
    }
  }
}
```

The top claim is the `objective`. If it is a fact (section 4), it is written
`objective <...> '...' : Fact :>> goal`.

A context without a parent is about the whole case. It is written beside the objective, as
`item <...> '...' : Information :> information` of the case. An assumption or justification without a
parent is attached to the top claim, as in the GSN viewer. If more than one Claim, Strategy or
Evidence has no parent, the converter reports an error, because a case has one goal.

In the PCA export with context no Claim is without a parent: the top claim, `Claim 0`, is a child of
the root context `Cxt1`. When this is so, the top claim is the one Claim that is a child of a context
without a parent. It becomes the objective, beside that context's `information`, not one of its
`claims`. Zero or several such Claims are an error. Claims under any other context, such as `G1`
under `Cxt6`, are `claims` of that context.

## 3. Keys

| JSON key | SysML v2 | Notes |
|---|---|---|
| `label` | short name `<...>` | Quoted unless it is a basic name (section 5). |
| `name` | name | See section 6 for the exceptions. |
| `type` | usage kind and definition | Section 4. |
| `parent` | ownership and `:>` | The element is nested in its parent and subsets the parent's feature. |
| `description` | `doc` | Section 7. |
| `address` | `attribute :>> location = "...";` | Copied unchanged, including the `#...` part. |
| `isCounter` | `attribute :>> isCounter = true;` | Written only when `true`. |
| `isUndeveloped` | `attribute :>> isUndeveloped = true;` | Written only when `true`. |
| `comment` | `@ReviewComment { text = "..."; }` | |
| `commentPriority` | `priority = "...";` in the same `@ReviewComment` | |
| order of rows | order of declarations | Children of one parent, of all kinds, keep the order of their rows. |

## 4. Element types

| JSON `type` | Usage | Definition | Feature of the parent |
|---|---|---|---|
| `Claim` | `requirement` | `Fact` or `Claim`, see below | `premises`; `claims` when the parent is a `Context` |
| `Strategy` | `#Strategy` | none written: the keyword gives `ArgumentationStrategy` | `strategies` |
| `Assumption` | `requirement` | `Assumption` | `premises` |
| `Justification` | `requirement` | `Rationale` | `rationale` |
| `Evidence` | `item` | `Reference` | `evidence` |
| `Context` | `item` | `Information` | `information` |

**Strategies.** A strategy is not a `calc`: under SFS a `calc` is a Performance, and a line of reasoning is
not something performed. `#Strategy <...> '...' :> strategies { ... }` is a plain usage, whose keyword the
library declares. The `:> strategies` is still written, because the keyword does not attach the strategy
to its parent.

**Fact or Claim.** A JSON `Claim` becomes a `Fact` when it has at least one `Evidence` child and no
`Claim`, `Strategy`, `Assumption` or `Justification` child. `Context` children do not matter. Otherwise
it becomes a `Claim`. Children given by relation rows count: in the PCA file `G12` is a fact only
because of the relation row `Ev13` → `G12`.

### Parent–child pairs

A child can be attached only where the parent has the feature:

| Parent | `premises` or `claims` | `strategies` | `rationale` | `evidence` | `information` |
|---|---|---|---|---|---|
| Claim, Fact | yes | yes | yes | yes | yes |
| Strategy | yes | – | yes | – | yes |
| Assumption | – | – | – | yes | yes |
| Justification | – | yes | – | yes | yes |
| Evidence | – | – | – | – | yes |
| Context | `claims`: Claim only | – | – | yes | yes |

This covers every pair in the editing table of the JSON format, and all pairs in the PCA file,
including `Context` under `Justification` (17) and `Evidence` under `Context` (9), which that table
does not list. It also covers those of the PCA export with context, which adds `Context` under `Context`
(16) and `Claim` under `Context` (2, one of them the top claim). For any other pair, e.g. `Evidence` under `Strategy`, the converter reports an error;
it must not drop the element.

## 5. Names and strings

- A label or name that is not a basic name (letters, digits and `_`, not starting with a digit) or that is a
  SysML keyword is written in single quotes. In the PCA file this concerns 286 labels. The converter
  may simply quote all of them.
- In a quoted name, `\` is written `\\`, `'` is written `\'`, and a line break is written `\n`.
- In a string, `\` is written `\\`, `"` is written `\"`, and a line break is written `\n`.
- Names and labels are compared exactly, with case.
- A label equal to a feature inherited from the library (e.g. `evidence`) is an error.

## 6. When the text cannot be the name

SysML requires the names and short names in one namespace to be distinct, and links (section 8)
are resolved by label. The text is therefore written as `attribute :>> statement = "...";`, and the
element keeps only its short name, when `name`:

1. is the same as the `name` of another child of the same parent (all such children are treated alike),
2. is the same as any label in the file, or
3. is the same as a feature inherited from the library.

In the PCA file, rule 1 applies to `Ev111` and `Ev115`, and rule 2 to `Ev67`, `Ev69`, `Ev71` and `Ev73`
(named `Labeling`, which is also a label).

```sysml
item <Ev111> : Reference :> evidence {
  attribute :>> statement = "Requirement R6.1.0(1) Safety Architecture";
  attribute :>> location = "ICE-PCA-Requirements.pdf#nameddest=safety%20architecture";
}
```

If `name` is missing or empty, the element has only its short name and no `statement`, and the
converter gives a warning, since the JSON schema requires `name`. In the PCA file `name` is missing in
`Requirements`, `Ev1`, `Ev2` and `Cxt2`.

## 7. Description

- The description is written to `doc` unchanged, as HTML or plain text.
- A description with no content is omitted: nothing is left after removing tags, `&nbsp;` and white space.
  In the PCA file 59 of 687 descriptions have content.
- `*/` would end the comment, so it is written `*&#47;`. It does not occur in the PCA file.
- Each line of the body starts with ` * `, because SysML removes that prefix when it reads the text.

## 8. Shared elements (relation rows)

The element is owned by the parent in its element row. Each relation row becomes an unnamed `ref`
usage in the additional parent, of the same usage kind and subsetting the feature given in section 4:

| Type of the shared element | Written in the additional parent |
|---|---|
| `Evidence` | `ref item :> evidence = <path>;` |
| `Context` | `ref item :> information = <path>;` |
| `Claim`, `Assumption` | `ref requirement :> premises = <path>;` |
| `Justification` | `ref requirement :> rationale = <path>;` |
| `Strategy` | `ref :> strategies = <path>;` |

A `Claim` shared with a `Context` is written `ref requirement :> claims = <path>;`.

The path consists of labels joined by `.`. It starts below the closest common ancestor of the shared
element and the additional parent, and leads down to the shared element. If that ancestor is the case
itself, the path starts with the label of the top claim or of the context below the case; `goal` cannot
be used, because the objective redefines it. For the relation row
`{ "label": "Ev13", "parent": "G12" }` the closest common ancestor is `S1`:

```sysml
requirement <G12> 'Patient-Bolus Request  System Feature Test Report' : Fact :> premises {
  ref item :> evidence = 'Claim 1.1.6'.'Strategy 1.1.6'.G9.Ev13;
}
```

A relation row that repeats an existing parent of the element is skipped with a warning.

## 9. Examples

Fact with evidence:

```sysml
requirement <G2> 'Basal Rate System Feature Test Report' : Fact :> premises {
  item <Ev4> 'Basal Rate System Feature Test Report' : Reference :> evidence {
    doc
    /*
     * System feature test of basal rate infusion<br/>
     */
    attribute :>> location = "Basal Rate SFT.txt";
  }
}
```

Counter-strategy (`Ev186`–`Ev188` left out):

```sysml
requirement <'Claim 2.2.H.6'> 'Physical set up is correct' : Claim :> premises {
  #Strategy <'Mitigation 2.2.H.6'>
    'Physical set up, such as routing of tubing or selection of appropriate tubing set cannot be assured'
    :> strategies {
    attribute :>> isCounter = true;
    requirement <'Rationale 2.2.H.6'>
      'Clinicians administering PCA must do it right; nothing in pump design can help'
      : Rationale :> rationale;
    requirement <G105> 'Clinicians are authenticated before use allowed' : Fact :> premises {
      item <Ev185> 'Clinician Authentication' : Reference :> evidence {
        attribute :>> location = "ICE-PCA-Requirements.pdf#nameddest=clinician%20authentication";
      }
    }
    requirement <G106> 'Clinicians are properly trained' : Fact :> premises;
  }
}
```

Defeater, undeveloped claim and comment (invented; none occur in the PCA file):

```sysml
requirement <D1> 'Unless H1 is not detected in time' : Claim :> premises {
  attribute :>> isCounter = true;
  requirement <G3> 'Detection time is verified' : Claim :> premises {
    attribute :>> isUndeveloped = true;
    @ReviewComment { text = "Waiting for the test report"; priority = "high"; }
  }
}
```

Context with nested context, and a claim about it (from the PCA export with context, texts shortened):

```sysml
item <Cxt1> 'An argument that the design is acceptably safe and effective' : Information :> information {
  item <Cxt6> 'Major Level of Concern' : Information :> information {
    requirement <G1> 'PCA Pump is Major Level of Concern as defined by FDA' : Claim :> claims {
      // <S1>
    }
  }
}
```

## 10. Checks

**Errors** (no output): duplicate label, unknown `parent`, cycle, no top claim or several top elements,
a pair not allowed in section 4, a label equal to an inherited feature.

**Warnings**: missing `name`, repeated relation.

**Completeness report**: rules of the Guide that the library no longer expresses as multiplicities.
They do not stop the conversion.

| Rule | Guide | PCA file |
|---|---|---|
| A claim has a strategy or evidence | 7.1, 7.4 | 13 claims do not |
| A claim is not supported directly by premises | 7.1 | none |
| A claim does not have both strategies and direct evidence | 7.1, 7.4 | none |
| A strategy has exactly one rationale | 7.2 | all 97 do |
| A strategy has at least one premise | 7.3 | 10 strategies do not |
| A rationale is not shared | 7.7 | none is |

The 13 unsupported claims are not marked `isUndeveloped` in the JSON file. The converter must not set the
attribute on its own.

## 11. Conversion back to JSON

`Fact` and `Claim` both become `Claim`, and `statement`, where given, becomes `name`. Relation rows are written
after all element rows, as PREMIS does. The following is not preserved:

- empty descriptions, and the white space and entity details changed by section 7,
- SysML content with no JSON key: `subject`, `environment`, `artifacts`, formal constraints.

`Context` under `Evidence` can be written to JSON, but the PREMIS editing table does not list that pair.

## 12. Changing a model from `Assurance` to `AssurancePremis`

1. Change the import to `AssurancePremis::*`.
2. Write rationales as `requirement <J1> '...' : Rationale :> rationale` instead of
   `requirement <J1> '...' :>> rationale`.

Nothing else changes: `#Strategy`, `information` and `claims` are the same in both.

[`Assurance.sysml`](../sysml.library/SFS%20library/Assurance.sysml) itself is unchanged.
