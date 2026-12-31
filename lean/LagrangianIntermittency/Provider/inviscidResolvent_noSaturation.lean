module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import LagrangianIntermittency.Frozen.Defs.incrementExponent
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
import AnomalousScaling.Model.Core.Rotation
import IntermittentField.Inviscid.Balance.Flux.Pairing
import SpontaneousStochasticity.Frozen.GeneratorDomainRegularity
import LagrangianIntermittency.InviscidRes.Holder.Main
import LagrangianIntermittency.InviscidRes.HolderLimit.Basic
import LagrangianIntermittency.InviscidRes.Increment.Cutoff
import LagrangianIntermittency.InviscidRes.Increment.Order
import LagrangianIntermittency.InviscidRes.Exponent.Main

/-! Proof of `LagrangianIntermittency.inviscidResolvent_noSaturation` (Proposition 3.17,
`sections/01-statements.tex:344-354`; proof `sections/06-floor.tex:86-100`).

The event is the intersection of the event of `lrsemi_event`, of the event of SS Theorem 1.7
(`generatorDomainRegularity`) and of that of `lrhold_holder`. On it the resolvent solves
`L_G u = λu − f` and has a Hölder representative; Step 1 is Theorem 1.7 applied to a cut-off of `u`
(`lrinc_order_two`), Steps 2–3 are in `InviscidRes/Exponent/`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter TopologicalSpace
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Topology Distributions

namespace LagrangianIntermittency.Provider

open InviscidRes

noncomputable section

variable {d : ℕ}

/-- Multiplying by `ζ` with `supp ζ ⊆ G` turns a.e. equality on `G` into a.e. equality. -/
private theorem lrfloor_cutoff_congr {ζ u w : Vec d → ℝ} {G : Set (Vec d)}
    (hG : MeasurableSet G) (hζ : tsupport ζ ⊆ G) (h : w =ᵐ[volume.restrict G] u) :
    (fun x ↦ ζ x * u x) =ᵐ[volume] fun x ↦ ζ x * w x := by
  filter_upwards [(ae_restrict_iff' hG).1 h] with x hx
  by_cases hxG : x ∈ G
  · rw [hx hxG]
  · rw [image_eq_zero_of_notMem_tsupport fun hs ↦ hxG (hζ hs), zero_mul, zero_mul]

/-- Steps 1–3 of 06:91–99 for a function `w` which is locally Hölder in `G` and whose cut-offs
lie in `H^s` for every `s < 1 − γ/2`. -/
private theorem lrfloor_exponents (d : ℕ) {Creg γ : ℝ} (hC : 1 ≤ Creg) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1 / 32) (G : Opens (Vec d)) (w : Vec d → ℝ)
    (hsob : ∀ s : ℝ, 0 < s → s < 1 - γ / 2 → ∀ ζ : 𝓓((⊤ : Opens (Vec d)), ℝ),
      tsupport (⇑ζ) ⊆ (G : Set (Vec d)) → ∃ C : ℝ, HasSobolevNormLE s (fun x ↦ ζ x * w x) C)
    (hhold : ∀ K : Set (Vec d), IsCompact K → K ⊆ G → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, ∀ y ∈ K, |w x - w y| ≤ C * Book.Ch02.vecNorm (x - y) ^ (1 - Creg * Real.sqrt γ))
    (c : Vec d) (ρ : ℝ) (hρ : 0 < ρ)
    (hcl : closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ⊆ (G : Set (Vec d)))
    (v : Vec d) (hv : Book.Ch02.vecNorm v = 1) (p : ℝ) (hp : 0 < p) :
    (p ≤ 2 → (((1 - γ / 2) * p : ℝ) : EReal) ≤
      incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) ∧
    (2 ≤ p → (((2 - γ) + (1 - Creg * Real.sqrt γ) * (p - 2) : ℝ) : EReal) ≤
      incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) ∧
    (2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d - 2 < p →
      ((p - γ * growthExponent d p : ℝ) : EReal) <
        incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) := by
  obtain ⟨ρ', hρρ', hcl'⟩ := lrinc_exists_radius G.isOpen hρ hcl
  obtain ⟨ζ, hζG, hζ1⟩ := lrinc_cutoff G (hρ.trans hρρ') hcl'
  set B : Set (Vec d) := {x | Book.Ch02.vecNorm (x - c) < ρ} with hB
  set S : Set (Vec d) := closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ'} with hS
  have hcont : Continuous (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 _
  have hnorm : Continuous fun x : Vec d ↦ Book.Ch02.vecNorm (x - c) :=
    (hcont.comp (continuous_id.sub continuous_const)).norm
  have hBm : MeasurableSet B := (isOpen_lt hnorm continuous_const).measurableSet
  have hScpt : IsCompact S := by
    have hK : IsCompact ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) ⁻¹'
        Metric.closedBall (WithLp.toLp 2 c) ρ') :=
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.isCompact_preimage.2 (isCompact_closedBall _ _)
    refine hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx ↦ ?_) hK.isClosed)
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← WithLp.toLp_sub]
    exact le_of_lt (show Book.Ch02.vecNorm (x - c) < ρ' from hx)
  have hBS : B ⊆ S := fun x (hx : Book.Ch02.vecNorm (x - c) < ρ) ↦
    subset_closure (show Book.Ch02.vecNorm (x - c) < ρ' from hx.trans hρρ')
  have hBr : ∀ x ∈ B, ∀ r : ℝ, 0 < r → r < ρ' - ρ → x + r • v ∈ S := by
    intro x (hx : Book.Ch02.vecNorm (x - c) < ρ) r hr hrρ
    refine subset_closure (show Book.Ch02.vecNorm (x + r • v - c) < ρ' from ?_)
    have h : Book.Ch02.vecNorm (x - c + r • v) ≤
        Book.Ch02.vecNorm (x - c) + Book.Ch02.vecNorm (r • v) :=
      norm_add_le (WithLp.toLp 2 (x - c)) (WithLp.toLp 2 (r • v))
    have hrv : Book.Ch02.vecNorm (r • v) = r := by
      refine (norm_smul r (WithLp.toLp 2 v)).trans ?_
      rw [Real.norm_of_nonneg hr.le, show ‖WithLp.toLp 2 v‖ = 1 from hv, mul_one]
    rw [add_sub_right_comm]
    linarith
  -- Step 1: order two
  have h2 : (((2 : ℝ) - γ : ℝ) : EReal) ≤ incrementExponent 2 w B v := by
    rw [show (2 : ℝ) - γ = 2 * (1 - γ / 2) by ring]
    refine lrexp_exponent_two_ge w B v fun s hs ↦ ?_
    have hs' : max s (1 / 2) < 1 - γ / 2 := max_lt hs (by linarith)
    have hs0 : 0 < max s (1 / 2) := lt_max_of_lt_right (by norm_num)
    obtain ⟨C, hCζ⟩ := hsob _ hs0 hs' ζ hζG
    obtain ⟨K, hK, hKr⟩ := lrinc_order_two (max s (1 / 2)) hs0 (by linarith) hCζ hρ hρρ' hζ1 hv
    refine ⟨K, hK, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hρρ') one_pos)] with r hr
    refine (hKr r hr.1 (hr.2.trans_le (min_le_left _ _))).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr.1
      (hr.2.le.trans (min_le_right _ _)) (by linarith [le_max_left s (1 / 2)])) hK.le
  -- Step 2: the other orders
  have h3 : 2 ≤ p → (((2 - γ) + (1 - Creg * Real.sqrt γ) * (p - 2) : ℝ) : EReal) ≤
      incrementExponent p w B v := by
    intro hp2
    obtain ⟨C, hC0, hH⟩ := hhold S hScpt hcl'
    refine lrexp_exponent_holder_ge w (S := S) hBm hv (K := C + 1) (δ := ρ' - ρ) (by linarith)
      (sub_pos.2 hρρ') hp2 (fun x hx y hy ↦ (hH x hx y hy).trans ?_) hBS hBr h2
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨fun hp2 ↦ ?_, h3, fun hlarge ↦ ?_⟩
  · rw [show (1 - γ / 2) * p = p / 2 * (2 - γ) by ring]
    exact lrexp_exponent_pow_ge w B v hp hp2 h2
  -- Step 3: the quadratic law
  · obtain ⟨hp2, hlt⟩ := lrexp_quadratic d hC hγ0 (by linarith) hlarge
    exact (EReal.coe_lt_coe_iff.2 hlt).trans_le (h3 hp2)

theorem inviscidResolvent_noSaturation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ Creg γSS : ℝ, 1 ≤ Creg ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧ Creg * Real.sqrt γSS + γSS ≤ 1 / 4 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∀ᵐ ω ∂P.toMeasure, ∀ G : Opens (Vec d), (G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Lp ℝ 2 (volume.restrict (G : Set (Vec d))),
        MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d))) →
        HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G (inviscidResolvent hd hγ ω G lam f)
          (lam • inviscidResolvent hd hγ ω G lam f - f) ∧
        (∃ w : Vec d → ℝ, ContinuousOn w G ∧
          w =ᵐ[volume.restrict (G : Set (Vec d))] ⇑(inviscidResolvent hd hγ ω G lam f)) ∧
        ∀ w : Vec d → ℝ, ContinuousOn w G →
          w =ᵐ[volume.restrict (G : Set (Vec d))] ⇑(inviscidResolvent hd hγ ω G lam f) →
        ∀ (c : Vec d) (ρ : ℝ), 0 < ρ →
          closure {x : Vec d | Book.Ch02.vecNorm (x - c) < ρ} ⊆ (G : Set (Vec d)) →
        ∀ v : Vec d, Book.Ch02.vecNorm v = 1 → ∀ p : ℝ, 0 < p →
          (p ≤ 2 → (((1 - γ / 2) * p : ℝ) : EReal) ≤
            incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) ∧
          (2 ≤ p → (((2 - γ) + (1 - Creg * Real.sqrt γ) * (p - 2) : ℝ) : EReal) ≤
            incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) ∧
          (2 * (d + 2) * Creg * γ ^ (-(1 / 2 : ℝ)) - d - 2 < p →
            ((p - γ * growthExponent d p : ℝ) : EReal) <
              incrementExponent p w {x | Book.Ch02.vecNorm (x - c) < ρ} v) := by
  obtain ⟨Creg, ghold, hCreg, hhold0, hhold32, hholdsum, hhold⟩ := lrhold_holder d hd cstar hcstar
  obtain ⟨gsemi, hsemi0, -, hsemi⟩ := lrsemi_event d hd cstar hcstar
  obtain ⟨gdom, hdom⟩ := generatorDomainRegularity d hd cstar hcstar
  set γSS := min ghold (min gdom.1 gsemi) with hγSS
  have hle₀ : γSS ≤ ghold := min_le_left _ _
  have hsum : Creg * Real.sqrt γSS + γSS ≤ 1 / 4 :=
    (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle₀) (zero_le_one.trans hCreg))
      hle₀).trans hholdsum
  refine ⟨Creg, γSS, hCreg, lt_min hhold0 (lt_min gdom.2.1 hsemi0), hle₀.trans hhold32, hsum,
    fun γ hγ hle P hP ↦ ?_⟩
  have hledom : γ ≤ gdom.1 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨A, hA, hsign, -, -, hlim⟩ := hsemi γ hγ
    (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) P hP
  obtain ⟨B, hBA, -, hBm, hB1, hreg⟩ := hdom γ ⟨hγ.1, hledom⟩ P hP
    (Viscous.livePathLawFor hd hγ)
    (fun j ν ↦ Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν) A hA _ hlim
  have hlaw : ∀ ω (hω : ω ∈ A),
      IsInviscidLaw hd hγ ⟨ω, hA hω⟩ (inviscidDiffusion hd hγ ω) := fun ω hω ↦
    lrsemi_isInviscidLaw_of_viscous hd hγ
      (V := Viscous.livePathLawFor hd hγ ⟨ω, hA hω⟩)
      (Viscous.livePathLawFor_isViscousPathFamily hd hγ _) (hlim.2.2.2 ⟨ω, hω⟩)
  have hBae : ∀ᵐ ω ∂P.toMeasure, ω ∈ B := ae_iff.2 ((prob_compl_eq_zero_iff hBm).2 hB1)
  filter_upwards [hBae, hhold γ hγ (hle.trans hle₀) P hP] with ω hωB hω G hG lam hlam f hf
  have hωA := hBA hωB
  obtain ⟨S, hS⟩ := lrsemi_semigroup hd hγ hA hsign hlaw hωA G hG
  obtain ⟨hex, -⟩ := lrsemi_existsUnique hd hγ G S hS lam hlam f
  obtain ⟨w₀, hw₀c, hw₀u, hw₀H⟩ := hω G hG lam hlam f hf
  set u := inviscidResolvent hd hγ ω G lam f with hudef
  have hu : HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u (lam • u - f) := by
    obtain ⟨u₀, hu₀⟩ := hex.exists
    rwa [show u = u₀ from inviscidResolvent_eq hd hγ ω G lam f hex hu₀]
  refine ⟨hu, ⟨w₀, hw₀c, hw₀u⟩, fun w hwc hwu c ρ hρ hcl v hv p hp ↦ ?_⟩
  have heq : Set.EqOn w w₀ (G : Set (Vec d)) :=
    lrlim_eqOn G.isOpen hwc hw₀c (hwu.trans hw₀u.symm)
  refine lrfloor_exponents d hCreg hγ.1 hγ.2 G w (fun s hs0 hs ζ hζ ↦ ?_)
    (fun K hK hKG ↦ ?_) c ρ hρ hcl v hv p hp
  · -- SS Theorem 1.7 for the pair `(u, λu − f)`
    obtain ⟨C, -, hC⟩ := (hreg ω hωB ⟨ω, hωA⟩ (Or.inl rfl)).1 s hs ζ
    exact ⟨_, IntermittentField.ivflux_hasSobolevNormLE_congr (hC G hG hζ u _ hu)
      (lrfloor_cutoff_congr G.isOpen.measurableSet hζ hwu)⟩
  · obtain ⟨C, hC0, hC⟩ := hw₀H K hK hKG
    refine ⟨C, hC0, fun x hx y hy ↦ ?_⟩
    rw [heq (hKG hx), heq (hKG hy)]
    exact hC x hx y hy

end

end LagrangianIntermittency.Provider
