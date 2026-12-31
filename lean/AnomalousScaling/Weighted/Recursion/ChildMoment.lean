module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Weighted.Defs.ShellSums
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.Weighted.Affine.Decomposition

/-!
# Child bounds on the good and bad events

The coefficient of the maximal observable in Steps 2 and 3 of
AZ Lemma l.wt.recursion (08:325–331).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

open Classical in
/-- The coefficient of the child maximal observable in (e.wt.recursion). -/
@[expose] noncomputable def recursionWeight [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ)
    (γ cstar cT cb ε : ℝ) (h : ℕ) (top : ℤ) (w v : Window d) (ω : ℤ → ShellField d) : ℝ :=
  let θ := thetaOne cT cstar γ h
  ε + badConstant d h * ((if windowShellSum γ top w ω > θ then 1 else 0) +
    (if windowShellSum γ w.scale v ω > θ / 2 then 1 else 0) +
    (if ω ∈ badEvent ν σbar cb h v then 1 else 0))

/-- On the good event, the recursion coefficient equals the excess budget. -/
theorem recursionWeight_eq_of_good [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ)
    {γ cstar cT cb ε : ℝ} {h : ℕ} {top : ℤ} {w v : Window d} {ω : ℤ → ShellField d}
    (hx : windowShellSum γ top w ω ≤ thetaOne cT cstar γ h)
    (hz : windowShellSum γ w.scale v ω ≤ thetaOne cT cstar γ h / 2)
    (hb : ω ∉ badEvent ν σbar cb h v) :
    recursionWeight ν σbar γ cstar cT cb ε h top w v ω = ε := by
  simp only [recursionWeight, ite_eq_right (not_lt_of_ge hx), ite_eq_right (not_lt_of_ge hz), ite_eq_right hb,
    add_zero, mul_zero]

/-- Off the good event, a single indicator suffices to cover the cost of restriction. -/
theorem badConstant_le_recursionWeight [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ)
    {γ cstar cT cb ε : ℝ} {h : ℕ} {top : ℤ} {w v : Window d} {ω : ℤ → ShellField d}
    (hε : 0 ≤ ε)
    (hbad : ¬ (windowShellSum γ top w ω ≤ thetaOne cT cstar γ h ∧
      windowShellSum γ w.scale v ω ≤ thetaOne cT cstar γ h / 2 ∧
      ω ∉ badEvent ν σbar cb h v)) :
    badConstant d h ≤ recursionWeight ν σbar γ cstar cT cb ε h top w v ω := by
  classical
  have hc := (badConstant_pos d h).le
  unfold recursionWeight
  dsimp only
  by_cases hx : thetaOne cT cstar γ h < windowShellSum γ top w ω
  · rw [ite_eq_left hx]
    split_ifs <;> linarith only [hc, hε]
  rw [ite_eq_right hx]
  by_cases hz : thetaOne cT cstar γ h / 2 < windowShellSum γ w.scale v ω
  · rw [ite_eq_left hz]
    split_ifs <;> linarith only [hc, hε]
  have hb : ω ∈ badEvent ν σbar cb h v := by
    by_contra hb
    exact hbad ⟨le_of_not_gt hx, le_of_not_gt hz, hb⟩
  rw [ite_eq_right hz, ite_eq_left hb]
  linarith only [hε]

/-- Apply the affine decomposition with the good-child slope cap, using the
normalized forcing coefficient at the child scale. -/
theorem goodChild_cellMoment_root_le [NeZero d] (σbar : ℤ → ℝ) (Cδ : ℝ) {n : ℤ}
    {e' : Vec d} (he' : e' ≠ 0) {p : ℝ} (hp : 1 ≤ p) {v : Window d} (hn : n + 2 ≤ v.scale)
    {a : CoeffField d} (ha : IsUniformlyElliptic v.carrier a) {u : H1Function v.carrier}
    {g : Vec d → Vec d} (hu : IsAdmissiblePair v a u g) {c : ℝ} {ξ : Vec d}
    (hfit : IsAffineMinimizer v.carrier u.toFun c ξ) {Csl E D F : ℝ}
    (hCsl : 0 ≤ Csl) (hD : 0 ≤ D) (hF : 0 ≤ F) (hs : vecNorm ξ ≤ Csl)
    (hE : affineExcess v.carrier u.toFun ≤ E)
    (hχ : defectObservable v a ≤ ENNReal.ofReal D)
    (hforce : ENNReal.ofReal Cδ * sizeDelta σbar v.scale v.carrier g ≤ ENNReal.ofReal F) :
    ENNReal.ofReal (windowCellMoment n e' p v u.grad) ^ (1 / p) ≤
      ENNReal.ofReal Csl * affineObservable n e' p v a ^ (1 / p) +
        ENNReal.ofReal (E + Csl * D + F) * maximalObservable σbar Cδ n e' p v a ^ (1 / p) := by
  have hE0 : 0 ≤ E := (affineExcess_nonneg v.carrier u.toFun).trans hE
  have h := cellMoment_rpow_le_affine_add_maximal σbar Cδ he' hp hn ha hu hfit hCsl
  rw [min_eq_left hs, max_eq_right (sub_nonpos.2 hs), ENNReal.ofReal_zero, zero_mul, zero_add] at h
  refine h.trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs) _)
    (mul_le_mul_left ?_ _))
  rw [ENNReal.ofReal_add (by positivity) hF, ENNReal.ofReal_add hE0 (mul_nonneg hCsl hD),
    ENNReal.ofReal_mul hCsl]
  exact add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hE)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hs) hχ)) hforce

end AnomalousScaling.Weighted
