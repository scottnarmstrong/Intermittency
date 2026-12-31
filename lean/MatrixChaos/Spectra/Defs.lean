module

public import MatrixChaos.Frozen.Defs.openCube
public import MatrixChaos.Frozen.Defs.qrCone
public import MatrixChaos.Frozen.Defs.qrDrift
public import MatrixChaos.Frozen.Defs.qrLevel
public import MatrixChaos.Frozen.Defs.qrRate
public import MatrixChaos.Frozen.Defs.spectraB
public import MatrixChaos.Frozen.Defs.spectraK
public import MatrixChaos.Frozen.Defs.sumZero
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Deterministic objects of §4.4 and §12

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex` and `sections/12-spectra.tex`.

* the triple cube (`12-spectra.tex:25`);
* `𝔞, P_𝔞, θ_e, z_θ, S_m, S*_m` (`12-spectra.tex:47`), `Λ` (`12-spectra.tex:43`), `K_e, K_tr`
  (`12-spectra.tex:93`), the admissible tilt domains `𝒟_tr, 𝒟_ξ` (`12-spectra.tex:114`).

All of `B, k, ℓ, I, A, …` are functions of `d` and of `v = a_E = energyExponent d σ_S² β`; every
statement that uses them puts `v := energyExponent d σS2 β` with `0 < v < 2d`. -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

/-! ### Cubes -/

/-- `3Q` for `Q = closedCube a r`: the open cube with the centre of `Q` and three times its side
(`12-spectra.tex:25`). -/
def tripleCube (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  openCube (a - WithLp.toLp 2 (fun _ : Fin d => r)) (3 * r) (by positivity)

/-! ### The objects of §12 (`12-spectra.tex:43-47, 93, 114`) -/

/-- The orthogonal projection `P_𝔞` onto `𝔞` (`12-spectra.tex:47`). -/
noncomputable def projSumZero (d : ℕ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i => z i - (∑ j, z j) / d

/-- `θ_e := P_𝔞(2 e_1)` (`12-spectra.tex:47`). -/
noncomputable def thetaE (d : ℕ) [NeZero d] : Fin d → ℝ := projSumZero d (Pi.single 0 2)

/-- `z_θ := ℓ + k θ` (`12-spectra.tex:47`); `I_θ := I(z_θ)` and `α_θ := A(z_θ)` are written out
where used. -/
noncomputable def tiltPoint (d : ℕ) (hd : 2 ≤ d) (v : ℝ)
    (θ : Fin d → ℝ) (_hθ : θ ∈ sumZero d) : Fin d → ℝ :=
  qrDrift d hd v + spectraK d hd v • θ

/-- `S_m(z) := Σ_{i ≤ m} z_i` (`12-spectra.tex:47`). -/
def prefixSum (m : ℕ) (_hm : m ≤ d) (z : Fin d → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < m), z i

/-- `S*_m(z)`: the sum of the `m` largest coordinates of `z` (`12-spectra.tex:47`), for `m ≤ d`. -/
noncomputable def topSum (m : ℕ) (_hm : m ≤ d) (z : Fin d → ℝ) : ℝ :=
  ⨆ s : {s : Finset (Fin d) // s.card = m}, ∑ i ∈ s.1, z i

/-- `Λ(p) := p ℓ_1 + (v/8) p²` (`12-spectra.tex:43`). -/
noncomputable def momentRate (d : ℕ) [NeZero d] (hd : 2 ≤ d) (v p : ℝ) : ℝ :=
  p * qrDrift d hd v 0 + v / 8 * p ^ 2

/-- `K_e(q) := (v/2) q (q - 1)` (`12-spectra.tex:93`); `K_{𝓜^ξ} := K_e`. -/
noncomputable def energyK (v q : ℝ) : ℝ := v / 2 * q * (q - 1)

/-- `K_tr(q) := sup {q (2 z_1 - B) - I(z) : z ∈ W}` (`12-spectra.tex:93`); `K_{𝓜^tr} := K_tr`. The
set is bounded above for `v > 0` (`I` is a positive quadratic form in `z - ℓ`). -/
noncomputable def traceK (d : ℕ) [NeZero d] (hd : 2 ≤ d) (v : ℝ) (hv : 0 < v)
    (q : ℝ) : ℝ :=
  sSup ((fun z => q * (2 * z 0 - spectraB d v) - qrRate d hd v hv z) '' qrCone d)

/-- The tilt domain of the trace, `𝒟_tr := {θ ∈ 𝔞 : z_θ ∈ W, I_θ < d}` (`12-spectra.tex:114`). -/
def traceTiltDomain (d : ℕ) (hd : 2 ≤ d) (v : ℝ) (hv : 0 < v) : Set (Fin d → ℝ) :=
  {θ | ∃ hθ : θ ∈ sumZero d,
    tiltPoint d hd v θ hθ ∈ qrCone d ∧ qrRate d hd v hv (tiltPoint d hd v θ hθ) < d}

/-- The tilt domain of one direction,
`𝒟_ξ := {q θ_e : q ≥ -(1 + 1/k)/2, (v/2) q² < d}` (`12-spectra.tex:114`); it does not depend on `ξ`. -/
def dirTiltDomain (d : ℕ) [NeZero d] (hd : 2 ≤ d) (v : ℝ) (_hv : 0 < v) :
    Set (Fin d → ℝ) :=
  {θ | θ ∈ sumZero d ∧ ∃ q : ℝ,
    -(1 + 1 / spectraK d hd v) / 2 ≤ q ∧ v / 2 * q ^ 2 < d ∧ θ = q • thetaE d}

end MatrixChaos
