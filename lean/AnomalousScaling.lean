module

/-!
# AnomalousScaling

Formalization of S. Armstrong and S. Zahedi, *Anomalous scaling of structure functions in
self-similar random incompressible flows*. In all the libraries of this package this paper is called
AZ.

`AnomalousScaling.Frozen` holds the statements of the paper, one declaration per file, and
`AnomalousScaling.Frozen.Defs` the definitions which they use. The other folders hold the proofs, by
section of the paper.

ABK26 is S. Armstrong, A. Bou-Rabee and T. Kuusi, *Superdiffusion and anomalous regularization in
self-similar random incompressible flows* (arXiv:2601.22142); its formalization is the
Superdiffusion library, with the root namespace `Algsuperdiff`.

References to the source have the form `(08:488)`, line 488 of the section file whose name begins
with `08`, or `sections/08-weighted.tex:488`. The numbers of lines, theorems and sections in the
comments sometimes differ from the current ones. The tables in the folder `docs` lead from the
numbers in the paper to the files.
-/
