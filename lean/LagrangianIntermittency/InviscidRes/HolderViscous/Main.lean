module

public import LagrangianIntermittency.InviscidRes.Viscous.Main
public import AnomalousScaling.Model.Core.Rotation
import LagrangianIntermittency.InviscidRes.HolderViscous.Oscillation
import SpontaneousStochasticity.ABKHomogenization.Size
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Viscous.Data.Freezing

/-! # Uniform Hölder bounds for the viscous resolvents (SS10:510–512)

At almost every sample `ω` (the event of `HolderEvent` intersected with that of the viscous
resolvents of `Viscous`), for every grid cube `y = 3^{m-2} n` there are a strictly increasing `φ`
and a constant `K`, both chosen before the domain and the forcing `f`, such that for every bounded
`f` the viscous resolvents `v_{2^{-φ k}}` have representatives on `y + □_{m-1}` that are
`(1 - Creg √γ)`-Hölder there with constant `K ‖f‖_∞`, uniformly in `k`. Here `K` is built from
`d, c*, γ, m` and the depth `N` with `X_m(y; 2^{-φ k}) ≤ N`. -/

public section

open SpontaneousStochasticity SpontaneousStochasticity.Holdercut Filter Homogenization MeasureTheory
  Set TopologicalSpace Algsuperdiff.Section4.Support Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3
open SpontaneousStochasticity.Interfaces.Closed SpontaneousStochasticity.Interfaces.Killedgraph
open SpontaneousStochasticity.Classical
open scoped Topology ENNReal

namespace LagrangianIntermittency.InviscidRes

/-- The datum of `cutoff_regularity` for a function bounded by `c` a.e. on `y + □_m`, whose load has
half-Hölder seminorm `≤ C 3^{m/2} c`, at effective diffusivity `s ≥ a > 0`. -/
private theorem lrcut_datum_le {d : ℕ} {m : ℤ} {y : Vec d} {s a C c : ℝ} (ha : 0 < a) (has : a ≤ s)
    (hC : 0 ≤ C) (hc : 0 ≤ c) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : ∀ᵐ x ∂volume.restrict (openCube y ((3 : ℝ) ^ m)), |u x| ≤ c)
    (hg : holdercutDataSeminorm (openCube y ((3 : ℝ) ^ m)) g ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) / 2) * c)) :
    holdercutEstimateDatum m y s u g ≤
      (2 + a⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * (C * (3 : ℝ) ^ ((m : ℝ) / 2))) * c := by
  have h1 := lrcut_osc_le hc hu
  have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hg
  have h3 : s⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) *
      (holdercutDataSeminorm (openCube y ((3 : ℝ) ^ m)) g).toReal ≤
      a⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * (C * (3 : ℝ) ^ ((m : ℝ) / 2) * c) := by
    gcongr
  unfold holdercutEstimateDatum
  linear_combination h1 + h3

/-- **`lrcut_uniform`** (SS10:510–512). Constants first: `Creg, gamma0` are those of
`cutoff_regularity` (via `lrevent_ae`), with `gamma0` cut at the threshold of
`effectiveDiffusivity_size`. Almost surely on the inviscid-limit locus `A` and the closed-cube event
`Acc`, for every grid cube `y = 3^{m-2} n` there are a strictly increasing `φ` and `K ≥ 0` such
that: for `G = ℝ^d` or a triadic cube containing `closure (y + □_m)`, `f ∈ L²(G) ∩ L^∞` and `u` with
`L_G u = u - f`, there are functions `v k` (the viscous unit resolvents at `ν = 2^{-φ k}`) with
`v k → u` in `L²(G)` and each `v k` a.e. equal on `y + □_{m-1}` to a function `w` with
`|w x - w z| ≤ K ‖f‖_∞ |x - z|^{1 - Creg √γ}` there. -/
theorem lrcut_uniform (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcs : 0 < cstar) :
    ∃ Creg gamma0 : ℝ, 1 ≤ Creg ∧ 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ Creg * Real.sqrt gamma0 ≤ 1 / 4 ∧
      ∀ {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ gamma0 →
      ∀ {P : ProbabilityMeasure (ShellSequence d)}, ShellLaw d γ cstar P →
      ∀ {A Acc : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d γ),
      IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hA
        (fun j ↦ inviscidDiffusion hd hγ j.1) →
      isClosedCubeEvent hd hγ P Acc → SignInvariant Acc →
      ∀ᵐ ω ∂P.toMeasure, ω ∈ A → ω ∈ Acc → ∀ (m : ℤ) (n : Fin d → ℤ),
        let y : Vec d := fun i ↦ (3 : ℝ) ^ (m - 2) * (n i : ℝ)
        ∃ (φ : ℕ → ℕ) (K : ℝ), StrictMono φ ∧ 0 ≤ K ∧
          ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
          ∀ f u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
            MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d))) →
            HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u ((1 : ℝ) • u - f) →
            closure (openCube y ((3 : ℝ) ^ m)) ⊆ (G : Set (Vec d)) →
            ∃ v : ℕ → Vec d → ℝ,
              Tendsto (fun k ↦ eLpNorm (v k - ⇑u) 2 (volume.restrict (G : Set (Vec d))))
                atTop (𝓝 0) ∧
              ∀ k, ∃ w : Vec d → ℝ,
                w =ᵐ[volume.restrict (openCube y ((3 : ℝ) ^ (m - 1)))] v k ∧
                ∀ x ∈ openCube y ((3 : ℝ) ^ (m - 1)), ∀ z ∈ openCube y ((3 : ℝ) ^ (m - 1)),
                  |w x - w z| ≤
                    K * (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal *
                      Book.Ch02.vecNorm (x - z) ^ (1 - Creg * Real.sqrt γ) := by
  obtain ⟨C, hC, hvis⟩ := lrvisc_local d hd
  obtain ⟨kC, C1, Creg, gamma0, -, -, hCreg, hg0, hg32, hcap, hmain⟩ := lrevent_ae d cstar hcs
  obtain ⟨g0, hg0', -, hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hcs
  have hC0 : 0 < Creg := zero_lt_one.trans_le hCreg
  refine ⟨Creg, min gamma0 g0, hCreg, lt_min hg0 hg0', (min_le_left _ _).trans hg32,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left _ _)) hC0.le).trans hcap, ?_⟩
  intro γ hγ hγle P hP A Acc hA hL hAcc hSign
  filter_upwards [hmain hP (hγle.trans (min_le_left _ _)) hγ] with ω hω hωA hωAcc m n
  intro y
  obtain ⟨_, hω⟩ := hω
  obtain ⟨N, φ, hφ, hk⟩ := hω m n
  set α : ℝ := 1 - Creg * Real.sqrt γ with hα
  -- the lower bound `a` of the effective diffusivity, uniform in the viscosity
  set a : ℝ := 1 / 2 * Real.sqrt (cstar / γ) * (3 : ℝ) ^ (γ * (m : ℝ)) with ha
  have ha0 : 0 < a := by
    have := Real.sqrt_pos.2 (div_pos hcs hγ.1)
    positivity
  set D : ℝ := 2 + a⁻¹ * (3 : ℝ) ^ (3 * (m : ℝ) / 2) * (C * (3 : ℝ) ^ ((m : ℝ) / 2)) with hD
  have hD0 : 0 ≤ D := by positivity
  set B : ℝ := Creg * (3 : ℝ) ^ ((1 - α) * (N : ℝ) / 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have h3α : (0 : ℝ) < (3 : ℝ) ^ (α * (m : ℝ)) := by positivity
  refine ⟨φ, B * D / (3 : ℝ) ^ (α * (m : ℝ)), hφ, by positivity, fun G hG f u hf hu hQ ↦ ?_⟩
  obtain ⟨v, hlim, hb, hsub⟩ := hvis hγ P hA hL hAcc hSign hωA hωAcc G hG f u hf hu
  set c : ℝ := (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨fun k ↦ v (lreventNu (φ k)), hlim.comp (lrcut_nu_tendsto hφ), fun k ↦ ?_⟩
  obtain ⟨U, g, hUv, hweak, hg⟩ := hsub (lreventNu (φ k)) y m hQ
  obtain ⟨hX, -, hreg⟩ := hk k
  obtain ⟨⟨w, hwU, -, hw⟩, -⟩ := hreg g (hg.trans_lt ENNReal.ofReal_lt_top) U hweak
  have hQQ : openCube y ((3 : ℝ) ^ (m - 1)) ⊆ openCube y ((3 : ℝ) ^ m) :=
    Dirmean.dirichlet_openCube_mono y (by omega)
  refine ⟨w, hwU.trans (ae_restrict_of_ae_restrict_of_subset hQQ hUv), fun x hx z hz ↦ ?_⟩
  have hU : ∀ᵐ x ∂volume.restrict (openCube y ((3 : ℝ) ^ m)), |U.toFun x| ≤ c := by
    filter_upwards [hUv, ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hQ)
      (hb (lreventNu (φ k)))] with x hx hx'
    rwa [hx]
  have has := (hsize γ hγ.1 (hγle.trans (min_le_right _ _)) P hP m
    (lreventNu (φ k))).2.2.1
  have hdat := lrcut_datum_le ha0 has hC.le hc hU hg
  have hdist : euclideanDist x z = Book.Ch02.vecNorm (x - z) :=
    (Viscous.viscous_vecNorm_eq_euclideanNorm _).symm
  have hr : 0 ≤ Book.Ch02.vecNorm (x - z) ^ α :=
    Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _
  have h := hw x hx z hz
  rw [hdist] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' h3α]
  refine h.trans ?_
  rw [mul_assoc B D c]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hdat ?_ hB0) hr
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hX)
        (by rw [hα, sub_sub_cancel]; positivity)) zero_le_two)) hC0.le
  · exact add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (inv_nonneg.2 (ha0.le.trans has)) (by positivity))
        ENNReal.toReal_nonneg)

end LagrangianIntermittency.InviscidRes
