module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Prelim.CountGeo.ShellSize

/-!
# The variables of the event of small errors (*Quenched intermittency*, Lemma 10.1)

`sections/08-separation.tex:8-20` (proof of Lemma `l.sep.background`).  With `s = 2^{-10}`, the Whitney
families `𝒲_{i,j}` of centre `0` without marked scales (AZ `whitneyCentres` with `T = ∅`, `x = 0`, the
constant `C_d = 3^N` with `3^N ≥ 100 d`), the annulus `R_i = {0.3·3^i < |z|_∞ < 1.1·3^i}` and the
shell sizes `M_k(V) = 3^{-γk} sup_V (|j_k| + 3^k|∇j_k| + 3^{2k}|∇²j_k|)` (AZ's `countShellSup`):
`Z_i = ∑_{j<i} 3^{-s(i-j)} max_{Q ∈ 𝒲_{i,j}} ℰ_s(Q; a_{j-2}, σ̄_{j-2})²` and
`Y_i = Z_i/γ + M_{i-D_*}(□_i)² + ∑_{k ≤ i-D_*} 3^{-s(i-k)} M_k(R_i)²`, with `D_* = N + 2`.
All are `[0,∞]`-valued.  `Z_i` is AZ's `countZS` at `s = 2^{-10}` (centre `0`, `T = ∅`) and `M_k(V)` is
AZ's `countShellSup`, so AZ's general-`s` lemmas apply.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

noncomputable section

variable {d : ℕ}

/-- `s = 2^{-10}`, the exponent of the weights of `Z_i`, `Y_i` (08:10). -/
@[expose] def qibS : ℝ := 1 / 1024

/-- `N`, with `3^N ≥ 100 d` (`≥ 100 √d`, `≥ 100`). -/
@[expose] def qibN (d : ℕ) : ℕ := Nat.clog 3 (100 * d)

/-- `C_d = 3^N ≥ 100 √d` (08:10, the constant of Step 1 of AZ Lemma 5.4(a)). -/
@[expose] def qibCd (d : ℕ) : ℝ := (3 : ℝ) ^ qibN d

/-- `100 d ≤ C_d`. -/
theorem qibCd_ge (d : ℕ) : 100 * (d : ℝ) ≤ qibCd d := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 3) (100 * d)
  rw [qibCd, qibN]
  exact_mod_cast h

/-- `D_* = N + 2`: `3^{D_*} = 9 C_d` (the paper's `⌊log₃(9 C_d)⌋`). -/
@[expose] def qibDs (d : ℕ) : ℤ := qibN d + 2

/-- The annulus `R_i = {0.3·3^i < |z|_∞ < 1.1·3^i}` (08:10). -/
@[expose] def qibAnn (d : ℕ) (i : ℤ) : Set (Vec d) :=
  {z | 9 / 10 * (3 : ℝ) ^ (i - 1) < ‖z‖ ∧ ‖z‖ < 11 / 10 * (3 : ℝ) ^ i}

/-- `Y_i = Z_i/γ + M_{i-D_*}(□_i)² + ∑_{k ≤ i-D_*} 3^{-s(i-k)} M_k(R_i)²` (08:11), with `γ = M.gamma`,
`s = 2^{-10}`, `Z_i = ` AZ's `countZS` at centre `0` without marked scales and `M_k(V) = ` AZ's `countShellSup`. -/
@[expose] def qibY [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d) (i : ℤ) : ℝ≥0∞ :=
  countZS qibS (qibCd d) M.nu (sigmaBar M) ∅ ω 0 i / ENNReal.ofReal M.gamma +
    countShellSup M.gamma (i - qibDs d) (cube 0 i) (ω (i - qibDs d)) ^ 2 +
    ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(qibS * ((qibDs d : ℝ) + n)))) *
      countShellSup M.gamma (i - qibDs d - n) (qibAnn d i) (ω (i - qibDs d - n)) ^ 2

end

end QuenchedIntermittency.Separation
