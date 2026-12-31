module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.sphereProb
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Lower.Cells.Index
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Inviscid.Cells.Structure
import QuenchedIntermittency.Common.Rates.PowerMean
import QuenchedIntermittency.Ext.UpdB.Extended.Range
import QuenchedIntermittency.Ext.UpdB.LocalDim.LargeCell
import QuenchedIntermittency.Zero.Dissipation.Main
import QuenchedIntermittency.Zero.Limits.Core
import QuenchedIntermittency.Zero.Limits.Interp
import QuenchedIntermittency.Zero.Limits.Matrix
import QuenchedIntermittency.Zero.Limits.Stages

/-! # Quenched and annealed exponents coincide, from the local lower rates

§11, Step 8.5. The almost sure upper bounds over the central cube pass to a cell `U` of it, since
the two numbers of cells have a fixed ratio. With the local lower rates at the rational orders they
give the limits at every real order, simultaneously for all cells and all slopes which charge them.
The comparison of the energy of a cell with its matrix gives the dissipation averages. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.Zero

namespace QuenchedIntermittency

variable {d : ℕ}

/-- An eventual bound with rate `a` for the averages over the central cube holds, with the same
rate, for the averages over a cell of it. -/
private theorem order_subcell_rate {m' : ℤ} {z : Fin d → ℤ}
    (hU : cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2)) {g : ℕ → (Fin d → ℤ) → ℝ}
    (hg : ∀ N y, 0 ≤ g N y) {a : ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ g N y) ≤ (3 : ℝ) ^ ((N : ℝ) * (a + ε))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      cellAvg (lowCellsOf (-(N : ℤ)) m' z) (fun y ↦ g N y) ≤ (3 : ℝ) ^ ((N : ℝ) * (a + ε)) := by
  intro ε hε
  let R : ℝ := (3 : ℝ) ^ (d * (-2 - m').toNat)
  have hR : ∀ᶠ N : ℕ in atTop, R ≤ (3 : ℝ) ^ ((N : ℝ) * (ε / 2)) :=
    ((tendsto_rpow_atTop_of_base_gt_one 3 (by norm_num)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < ε / 2))).eventually_ge_atTop R
  filter_upwards [hb (ε / 2) (by positivity), hR, eventually_ge_atTop (max 2 (-m').toNat)]
    with N h₁ h₂ hN
  have hNm : -(N : ℤ) ≤ m' := by omega
  have hcard : ((cellIndex d (-(N : ℤ)) (-2)).ncard : ℝ) ≤ R * (lowCellsOf (-(N : ℤ)) m' z).ncard := by
    rw [lowCellsOf_ncard hNm, TwoLevel.ncard_cellIndex_eq_pow (by omega),
      TwoLevel.ncard_cellIndex_eq_pow hNm]
    push_cast
    rw [← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left d (by omega)
  refine (order_cellAvg_subset_le (Weighted.finite_cellIndex_window (by omega))
    (fun y hy ↦ ivcells_mem_cellIndex.2 (hU hy)) (lowCellsOf_ncard_pos hNm z) hcard (hg N)).trans ?_
  have h₀ : 0 ≤ cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ g N y) :=
    div_nonneg (finsum_nonneg fun y ↦ hg N y) (Nat.cast_nonneg _)
  calc R * cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ g N y) ≤
      (3 : ℝ) ^ ((N : ℝ) * (ε / 2)) * (3 : ℝ) ^ ((N : ℝ) * (a + ε / 2)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring

/-- The energy of a cell controls its matrix at zero viscosity, almost surely for all fine cells of
the central cube. -/
private theorem order_inviscid_energy_ge (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c : ℝ, 0 < γ₀ ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, (∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
        ∀ᶠ N : ℕ in atTop, ∀ y ∈ cellIndex d (-(N : ℤ)) (-2), ∀ ξ : Vec d, vecNorm ξ = 1 →
          c * (((N : ℝ) + 3) ^ (-(12 : ℝ)) * (3 : ℝ) ^ (-(γ * N))) *
            vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ξ) ^ 2 ≤
          vecDot ξ (matVecMul ((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal⁻¹ •
            μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ξ) := by
  obtain ⟨_, γ₁, -, hγ₁, H₁⟩ := isEnergyMeasure_properties d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := qizero_core₃ d hd cstar hcstar
  obtain ⟨γ₃, c, C, hγ₃, hc, -, H₃⟩ := qidiss_zero_diss d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), c, lt_min hγ₁ (lt_min hγ₂ hγ₃), hc, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  refine (H₁ γ hγ hle.1 M hM hrot μ hμ).1.and
    (H₂ γ hγ hle.2.1 M hM hrot μ hμ C _ 2 fun N hN ↦ Eventually.of_forall fun ν ↦ ?_)
  obtain ⟨G, hG, HG⟩ := H₃ γ hγ hle.2.2 { M with nu := ν.1, nu_pos := ν.2 } hM hrot N
    (by exact_mod_cast hN)
  exact ⟨G, by simpa using hG, fun ω hω y hy ξ _ ↦ by simpa using HG ω hω y hy ξ⟩

/-- The lower rate at every real order of `[2, P]` from the rational orders, for the averages over a
family of cells and one slope. The exponent is continuous on a larger interval. -/
private theorem order_real_lower_rate {P P₁ : ℝ} (hP : P < P₁) {ξf : ℝ → ℝ}
    (hξ : ContinuousOn ξf (Set.Icc 2 P₁)) {I : ℕ → Set (Fin d → ℤ)} {f : ℕ → (Fin d → ℤ) → ℝ}
    (hf : ∀ k y, 0 ≤ f k y) (hQ : ∀ r : ℚ, (r : ℝ) ∈ Set.Icc 2 P → (ξf r : EReal) ≤
      lowerLogRate fun k ↦ ENNReal.ofReal (cellAvg (I k) fun y ↦ f k y ^ (r : ℝ)))
    {p : ℝ} (hp : p ∈ Set.Icc 2 P) :
    (ξf p : EReal) ≤ lowerLogRate fun k ↦ ENNReal.ofReal (cellAvg (I k) fun y ↦ f k y ^ p) := by
  refine qizero_liminf_real (pf := P)
    (x := fun r k ↦ ENNReal.ofReal (cellAvg (I k) fun y ↦ f k y ^ r)) (fun r h h' ↦ hQ r ⟨h, h'⟩)
    (fun r q hr hrq k ↦ ?_) (fun q hq hq' ↦ ?_) hp.1 hp.2
  · have h₀ : 0 ≤ cellAvg (I k) fun y ↦ f k y ^ r :=
      div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (hf k y) r) (Nat.cast_nonneg _)
    rw [ENNReal.ofReal_rpow_of_nonneg h₀ (div_pos (hr.trans_le hrq) hr).le]
    exact ENNReal.ofReal_le_ofReal
      (Common.qicommon_cellAvg_rpow_le (I k) (fun y ↦ f k y.1) (fun y ↦ hf k y.1) hr hrq)
  · have hc := hξ.continuousAt (Icc_mem_nhds hq (hq'.trans_lt hP))
    exact (continuousAt_const.div continuousAt_id (zero_lt_two.trans hq).ne').mul hc

/-- Step 8.5 of the proof of Theorem 3.19 from the local lower rates. For small `γ`, every law and
every `pmax` in `[2, γ ^ (-3/4))`: if at each order of `[2, pmax]` the averages of `|𝔹_Q ξ| ^ p` over
the cells of every charged cell have almost surely a lower rate at least the exponent, then the
exponents, the energy measures and the limits have all the properties of (e.ord7.coincide). The
exponent functions are chosen before the energy measure and the sample. -/
theorem order_coincide_of_lower_rates (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ pmax : ℝ, pmax < γ ^ (-1 + 1 / 4 : ℝ) →
      (∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
        ∀ p ∈ Set.Icc 2 pmax, ∀ x : ℝ, IsInviscidExponent M p x →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
          cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) → ∀ ξ : Vec d, vecNorm ξ = 1 →
            0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
            (x : EReal) ≤ lowerLogRate fun k ↦ ENNReal.ofReal
              (cellAvg (lowCellsOf (-((k : ℤ) + 2)) m' z) fun y ↦ vecNorm (matVecMul
                (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ) ^ p)) →
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ (N : ℤ), 2 ≤ N →
        ∀ e' : Vec d, vecNorm e' = 1 →
          Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
            vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p) M.P.toMeasure) ∧
      ∃ ξf μf : ℝ → ℝ,
      (∀ p ∈ Set.Icc (2 : ℝ) pmax, ∀ x : ℝ, IsInviscidExponent M p x ↔ x = ξf p) ∧
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ x : ℝ, IsDissipationExponent M q x ↔ x = μf q) ∧
      (∃ μ, IsEnergyMeasure M 0 μ) ∧
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2), ∀ (N : ℤ), 2 ≤ N →
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          ∫ ξ, vecDot (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))
            (matVecMul (((volume (cube (latticePt (-N) (y : Fin d → ℤ)) (-N))).toReal)⁻¹ •
              μ ω (cube (latticePt (-N) (y : Fin d → ℤ)) (-N)))
              (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ q ∂sphereProb d) M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' : ℤ) (z : Fin d → ℤ),
        cube (latticePt m' z) m' ⊆ cube (0 : Vec d) (-2) →
        let I : ℕ → Set (Fin d → ℤ) := fun k ↦
          {y | latticePt (-((k : ℤ) + 2)) y ∈ cube (latticePt m' z) m'}
        let Q : ℕ → (Fin d → ℤ) → Set (Vec d) := fun k y ↦
          cube (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2))
        ∀ ξ : Vec d, vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube (latticePt m' z) m')) ξ) →
          (∀ p ∈ Set.Icc (2 : ℝ) pmax,
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y)
                  (-((k : ℤ) + 2)) ω) ξ) ^ p)) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (ξf p : EReal))) ∧
          ∀ q ∈ Set.Icc (1 : ℝ) (pmax / 2),
            Tendsto (fun k : ℕ ↦ ENNReal.log (ENNReal.ofReal (cellAvg (I k) fun y ↦
                vecDot ξ (matVecMul (((volume (Q k y)).toReal)⁻¹ • μ ω (Q k y)) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ))
              atTop (𝓝 (μf q : EReal)) := by
  obtain ⟨_, -, H₁⟩ := inviscidExponent_extended_range d hd cstar hcstar
  obtain ⟨γ₁, hγ₁, H₁⟩ := H₁ (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨γ₂, c, hγ₂, hc, H₂⟩ := order_inviscid_energy_ge d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot pmax hmax hlow ↦ ?_⟩
  obtain ⟨hint, ξf, hξ, -, hcont, -, -, hdiss, hex, H₁⟩ :=
    (H₁ γ hγ (hle.trans (min_le_left ..))).2 M hM hrot
  have hp' {p : ℝ} (hp : p ∈ Set.Icc 2 pmax) : p ∈ Set.Icc 2 (γ ^ (-1 + 1 / 4 : ℝ)) :=
    ⟨hp.1, hp.2.trans hmax.le⟩
  have hq' {q : ℝ} (hq : q ∈ Set.Icc 1 (pmax / 2)) : q ∈ Set.Icc 1 (γ ^ (-1 + 1 / 4 : ℝ) / 2) :=
    ⟨hq.1, hq.2.trans (by linarith only [hmax])⟩
  refine ⟨fun p hp ↦ hint p hp.1, ξf, fun q ↦ ξf (2 * q) - γ * q, fun p hp ↦ hξ p (hp' hp),
    fun q hq ↦ hdiss q (hq' hq), hex, fun μ hμ ↦ ⟨fun q hq ↦ (H₁ μ hμ).1 q (hq' hq), ?_⟩⟩
  have hrat := ae_all_iff.2 fun r : {r : ℚ // (r : ℝ) ∈ Set.Icc 2 pmax} ↦
    hlow μ hμ r.1 r.2 _ ((hξ _ (hp' r.2) _).2 rfl)
  filter_upwards [(H₁ μ hμ).2, H₂ γ hγ (hle.trans (min_le_right ..)) M hM hrot μ hμ, hrat]
    with ω ⟨hup, hupd⟩ ⟨hpsd, hen⟩ hrat m' z hU I Q ξ hξ₁ hpos
  have hfin : ∀ᶠ k : ℕ in atTop, (lowCellsOf (-((k : ℤ) + 2)) m' z).Finite := by
    filter_upwards [eventually_ge_atTop (-m').toNat] with k hk
    exact lowCellsOf_finite (by omega) z
  have hlo {p : ℝ} (hp : p ∈ Set.Icc 2 pmax) := order_real_lower_rate hmax hcont
    (I := fun k ↦ lowCellsOf (-((k : ℤ) + 2)) m' z)
    (f := fun k y ↦ vecNorm (matVecMul
      (inviscidCellMatrix 0 (latticePt (-((k : ℤ) + 2)) y) (-((k : ℤ) + 2)) ω) ξ))
    (fun _ _ ↦ vecNorm_nonneg _) (fun r hr ↦ hrat ⟨r, hr⟩ m' z hU ξ hξ₁ hpos) hp
  refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · refine tendsto_of_le_liminf_of_limsup_le (hlo hp) ?_
    exact qizero_limsup_spatial_at (T := fun n ↦ lowCellsOf n m' z) hfin (zero_lt_two.trans_le hp.1)
      (order_subcell_rate hU (g := fun N y ↦
        matInner (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)
          (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) ^ (p / 2))
        (fun _ _ ↦ Real.rpow_nonneg (gndesc_matInner_self_nonneg _) _) (hup p (hp' hp))) hξ₁
  · have hq₀ : 0 < q := zero_lt_one.trans_le hq.1
    have h2q : 2 * q ∈ Set.Icc 2 pmax := ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · refine le_trans (le_of_eq ?_) (qizero_liminf_dissipation_at
        (T := fun n ↦ lowCellsOf n m' z) hfin hq₀ hc hξ₁
        (hen.mono fun N h y hy ↦ h y (ivcells_mem_cellIndex.2 (hU hy))) (hlo h2q))
      rw [sub_eq_add_neg]
    · exact qizero_limsup_dissipation_at (T := fun n ↦ lowCellsOf n m' z) hfin hq₀ hpsd
        (order_subcell_rate hU (g := fun N y ↦ Matrix.trace
          (((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal)⁻¹ •
            μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ q)
          (fun _ _ ↦ Real.rpow_nonneg ((hpsd _ (measurableSet_cube _ _)).smul
            (inv_nonneg.2 ENNReal.toReal_nonneg)).trace_nonneg _) (hupd q (hq' hq))) hξ₁

end QuenchedIntermittency
