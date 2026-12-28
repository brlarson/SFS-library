# SFS library

The libraries of **Supplemental Formal Semantics (SFS)** for KerML and SysML v2: formal,
machine-checkable semantics added to the standard library's informal definitions, and the
`@Assert` formulas that state a model's behavior so that it can be proved.

| Folder | What it holds |
|--------|---------------|
| `sysml.library/` | The `.kerml` and `.sysml` sources: the OMG standard library (from [Systems-Modeling/SysML-v2-Release](https://github.com/Systems-Modeling/SysML-v2-Release)) with SFS changes in place, each marked by a `//SFS` comment, and the SFS's own libraries in `sysml.library/SFS library/`. |
| `Lean4SFS/` | The public part of Lean4SFS, the Lean 4 formalization of the SFS. It is enough for `lake` to check a model's proofs (see `Lean4SFS/README.md`). |
| `AADLpp/` | AADL++ (`AADLpp.sysml`), which specializes `AADL.sysml` of the [AADL-Library](https://github.com/Systems-Modeling/AADL-Library) with SFS's item ports and flat state machines. A model imports `AADLpp::*` alone. |
| `PREMIS/` | `AssurancePremis.sysml`, a looser form of the SFS library's `Assurance` that can hold any assurance case exported from Argevide's PREMIS, even an unfinished one, and how to map PREMIS's Simple JSON format to it. |

The [Open PCA Pump](https://github.com/brlarson/Open-PCA-Pump) is a complete model built with these
libraries, with its proofs.

## Installing

Clone this repository and, if you use AADL++, the AADL-Library beside it:

    git clone https://github.com/brlarson/SFS-library.git
    git clone https://github.com/Systems-Modeling/AADL-Library.git

The relative paths in the `syside.toml` files assume these two folders are side by side.

### SysML v2 with Syside

The library is written and checked with [Syside](https://syside.sensmetry.com) from Sensmetry,
either the VS Code extension or the `syside` command-line tool. A model uses this library in place
of the standard library. To do that, put a `syside.toml` in the model's folder with `std` set to
`sysml.library`. Add the AADL-Library and AADL++ under `include` if the model uses them. Paths may be
absolute or relative to the `syside.toml`:

    std = "../SFS-library/sysml.library"
    include = ["../AADL-Library/aadl.library", "../SFS-library/AADLpp"]

A model that imports `AssurancePremis::*` adds `"../SFS-library/PREMIS"` to `include`.

Then check the model:

    syside check .

### Lean

See `Lean4SFS/README.md`. In short, install [elan](https://github.com/leanprover/elan), then:

    cd Lean4SFS
    lake exe cache get
    lake build

## License

Eclipse Public License 2.0 (`LICENSE`). The standard library files are under that license from
the OMG SysML v2 release, and the SFS changes to them and the rest of this repository are under it
too.
