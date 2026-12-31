module

public import SpontaneousStochasticity.Fixed.ConcentricIteration
public import SpontaneousStochasticity.Fixed.CorrectorOscillation
public import SpontaneousStochasticity.Fixed.Depth
import SpontaneousStochasticity.Fixed.BaseEnergy
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts

/-! # Base energy and all-scale oscillation at any finite depth -/

public section

namespace SpontaneousStochasticity.Fixed

open Homogenization MeasureTheory Filter Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped Topology

/-- At every finite cutoff depth, a sublinear harmonic corrector satisfies
the deterministic energy and oscillation bounds in Section 4, lines 569–573. -/
theorem exists_fixed_deterministic_bounds (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ δ CE CO : ℝ, 0 < δ ∧ 0 < CE ∧ 0 < CO ∧
      ∀ (z : Vec d) (r : ℤ) (a : CoeffField d) (ν s : ℝ), 0 < ν → 0 < s →
        let Q := fun j : ℤ => openCube z ((3 : ℝ) ^ j)
        ∀ (l L : ℤ → ℝ) (hl : ∀ j, 0 < l j) (hL : ∀ j, l j ≤ L j)
          (ha : ∀ j, IsEllipticFieldOn (l j) (L j) (Q j) a),
          (∀ j x, x ∈ Q j → symmPart (a x) = ν • (1 : Mat d)) →
          ∀ X : ℕ, openCubeFixedCutoffDepth a r z s α δ l L hl hL ha ≤ (X : ℕ∞) →
          ∀ (v : ∀ j, H1Function (Q j)) (u : Vec d → ℝ) (e : Vec d) (G : Vec d → Vec d),
            slopeMagnitude e = 1 → (∀ j, (v j).toFun = u) → (∀ j, (v j).grad = G) →
            (∀ j, IsDivFormWeakSolutionOn a (Q j) (v j) 0) →
            let φ := fun x => u x - vecDot e x
            (∀ j, MemLp φ 2 (volumeMeasureOn (Q j))) →
            Tendsto (fun n : ℕ => oscillationScaled (r + (n : ℤ)) (Q (r + (n : ℤ))) φ)
              atTop (𝓝 0) →
            ν * volumeAverage (Q r) (fun x => vecNormSq (G x)) ≤
              CE * (3 : ℝ) ^ (d * X) * s ∧
            ∀ n : ℤ, r ≤ n →
              (3 : ℝ) ^ (-n) * Classical.normalizedCubeOscillation (Q n) φ ≤
                CO * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (X : ℝ)) *
                  (3 : ℝ) ^ (-α * ((n - r : ℤ) : ℝ)) := by
  obtain ⟨b, hb, δ, D, C, hδ, hD, hC, hiter⟩ := exists_fixed_concentric_excess_iteration d hα
  let K' := 2 * Real.sqrt 3 * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  let ρ := (3 : ℝ) ^ (-α * (b : ℝ))
  have hb₀ : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb₀
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hbR)
  let A := endpointConst d 1 * (D + 2 * K' * D / (1 - ρ))
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le (one_le_endpointConst zero_lt_one))
    (add_pos_of_pos_of_nonneg hD (div_nonneg (by dsimp only [K']; positivity) (sub_pos.mpr hρ).le))
  let CE := C * (D + 2) ^ 2 * (3 : ℝ) ^ (d * (b - 1))
  let CO := A * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  refine ⟨δ, CE, CO, hδ, by dsimp only [CE]; positivity, by dsimp only [CO]; positivity, ?_⟩
  intro z r a ν s hν hs Q l L hl hL ha hsym X hX v u e G he hv hg hh φ hφ hsub
  let j (k : ℕ) := r + ((X + b * k : ℕ) : ℤ)
  have hgood := (fixedCutoffDepth_le_natCast_iff r α δ _ X).mp hX
  have hη (k : ℕ) : Affine.openCubeAffineDefect (hl (j k)) (hL (j k)) (ha (j k)) s ≤
      δ * (3 : ℝ) ^ (-α * ((X + b * k : ℕ) : ℝ)) := by
    have hu := hgood (j k) (by dsimp only [j]; omega)
    have hj : j k - r = ((X + b * k : ℕ) : ℤ) := by dsimp only [j]; omega
    simpa only [hj, Int.cast_natCast] using hu
  have hmin (k : ℕ) : ∃ c g, IsAffineMinimizer (Q (j k)) u c g := by
    obtain ⟨c, g, hg, _⟩ := Affine.exists_affine_excess_minimizer z (j k) (v (j k))
    exact ⟨c, g, hv (j k) ▸ hg⟩
  choose c g hc using hmin
  have hseq : Tendsto (fun k : ℕ => X + b * k) atTop atTop := by
    apply tendsto_atTop_mono (g := fun k => X + b * k) (f := id) _ tendsto_id
    intro k
    exact (Nat.le_mul_of_pos_left k hb₀).trans (Nat.le_add_left _ _)
  have hsub' : Tendsto (fun k : ℕ => oscillationScaled (j k) (Q (j k)) φ) atTop (𝓝 0) :=
    hsub.comp hseq
  have hi := hiter z r X a ν s hν hs (l ∘ j) (L ∘ j)
    (fun k => hl (j k)) (fun k => hL (j k)) (fun k => ha (j k))
    (fun k => hsym (j k)) hη (fun k => v (j k)) u e he
    (fun k => hv (j k)) (fun k => hh (j k)) c g hc hsub'
  have hu (k : ℕ) : MemLp u 2 (volumeMeasureOn (Q (j k))) := hv (j k) ▸ (v (j k)).memL2
  have hglim := (fixed_affine_limits_of_sublinearity z j u e hu c g hc hsub').2
  have hoco := fixed_aligned_corrector_decay_of_excess z r X b hb₀ hα hD.le u e c g hu hc hglim
    (fun k => (hi k).2.1)
  have hCa (k : ℕ) : (3 : ℝ) ^ (-j k) * Classical.normalizedCubeOscillation (Q (j k)) φ ≤
      A * (3 : ℝ) ^ (-α * ((X + b * k : ℕ) : ℝ)) := hoco k
  refine ⟨?_, ?_⟩
  · have hJ : j 1 = r + (X : ℤ) + (b : ℤ) := by dsimp only [j]; push_cast; ring
    let j₁ := j 1
    let U := openCube z ((3 : ℝ) ^ (j₁ - 1))
    have hj₁ : 0 < (3 : ℝ) ^ j₁ := zpow_pos (by norm_num) _
    have hj₁' : 0 < (3 : ℝ) ^ (j₁ - 1) := zpow_pos (by norm_num) _
    have hU : IsOpen U := by
      change IsOpen (openCube z _)
      rw [Classical.openCube_eq_supBall z hj₁']
      exact Metric.isOpen_ball
    have hUU : U ⊆ Q j₁ := by
      change openCube z _ ⊆ openCube z _
      rw [Classical.openCube_eq_supBall z hj₁', Classical.openCube_eq_supBall z hj₁]
      exact Metric.ball_subset_ball
        (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
    let v₁ := (v j₁).restrict hU hUU
    let E := affineExcessScaled j₁ (Q j₁) u
    have hE : E ≤ D := ((hi 1).2.1).trans
      (mul_le_of_le_one_right hD.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))))
    have hE₀ : 0 ≤ E :=
      mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
    have henergy : (ν / s) * volumeAverage U (fun x => vecNormSq (v₁.grad x)) ≤ C * (D + 2) ^ 2 :=
      ((hi 1).2.2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg hE₀ (slopeMagnitude_nonneg _))
          (add_le_add hE (hi 1).1) 2) hC.le)
    have hg₁ : v₁.grad = G := hg j₁
    dsimp only [CE]
    change ν * volumeAverage (openCube z ((3 : ℝ) ^ r)) _ ≤ _
    have hb' : 1 ≤ b := by omega
    have hU' : U = openCube z ((3 : ℝ) ^ (r + (X : ℤ) + (b : ℤ) - 1)) := by
      dsimp only [U, j₁]
      rw [hJ]
    let v₂ := Book.Ch03.castH1Domain hU' v₁
    have hG₂ : v₂.grad = G := by
      exact (Book.Ch03.castH1Domain_grad hU' v₁).trans hg₁
    have he₂ : (ν / s) * volumeAverage (openCube z ((3 : ℝ) ^ (r + (X : ℤ) + (b : ℤ) - 1)))
        (fun x => vecNormSq (v₂.grad x)) ≤ C * (D + 2) ^ 2 := by
      rw [hG₂, ← hU', ← hg₁]
      exact henergy
    simpa only [hG₂] using fixed_base_energy_restrict z r X b hb' hν.le hs v₂ he₂
  · intro n hn
    let k := (n - r).toNat
    have hk : r + (k : ℤ) = n := by dsimp only [k]; omega
    have hk' : (k : ℝ) = ((n - r : ℤ) : ℝ) := by
      exact_mod_cast (show (k : ℤ) = n - r by omega)
    have h := fixed_oscillation_all_scales z r hb₀ X hα.le hA.le φ
      (fun i => hφ (r + (i : ℤ))) hCa k
    dsimp only at h
    change (3 : ℝ) ^ (-(r + (k : ℤ))) * Classical.normalizedCubeOscillation
      (Q (r + (k : ℤ))) φ ≤ CO * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (X : ℝ)) *
        (3 : ℝ) ^ (-α * (k : ℝ)) at h
    rwa [hk, hk'] at h

end SpontaneousStochasticity.Fixed
