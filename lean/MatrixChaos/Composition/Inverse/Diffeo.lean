module

public import MatrixChaos.Composition.Inverse.Cocycle
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Global diffeomorphisms from proper time horizons -/

public section

open Set Filter
open scoped NNReal Topology

namespace MatrixChaos

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Properness at natural-number horizons suffices for a differentiable cocycle to consist
of diffeomorphisms. The proper horizon maps have open and closed image. Surjectivity then
passes to every time band by the cocycle and injectivity. -/
theorem compFlow_cocycle_diffeo {d : ℕ}
    {F : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J : ℝ≥0 → ℝ≥0 → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => F p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hJ : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) => J p.1 p.2.1 p.2.2)
      {p | p.1 ≤ p.2.1})
    (hD : ∀ s t, s ≤ t → ∀ x, HasFDerivAt (F s t) (J s t x) x)
    (hId : ∀ s, F s s = id)
    (hcomp : ∀ r s t, r ≤ s → s ≤ t → F r t = F s t ∘ F r s)
    (hproper : ∀ n : ℕ, IsProperMap (F 0 n))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ContDiff ℝ 1 (F s t) ∧ Function.Bijective (F s t) ∧
      ContDiff ℝ 1 (Function.invFun (F s t)) := by
  classical
  have hi {a b : ℝ≥0} (hab : a ≤ b) :=
    compFlow_cocycle_injective hF hJ hD hId hcomp hab
  have hd {a b : ℝ≥0} (hab : a ≤ b) : ContDiff ℝ 1 (F a b) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨J a b,
      hJ.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => hab), hD a b hab⟩
  let L {a b : ℝ≥0} (hab : a ≤ b) (x : E d) : E d ≃L[ℝ] E d :=
    (LinearEquiv.ofBijective ((J a b x : E d →L[ℝ] E d) : E d →ₗ[ℝ] E d)
      ((hi hab).2 x)).toContinuousLinearEquiv
  have hL {a b : ℝ≥0} (hab : a ≤ b) (x : E d) :
      HasFDerivAt (F a b) (L hab x : E d →L[ℝ] E d) x := hD a b hab x
  have hstrict {a b : ℝ≥0} (hab : a ≤ b) (x : E d) :
      HasStrictFDerivAt (F a b) (L hab x : E d →L[ℝ] E d) x :=
    (hd hab).contDiffAt.hasStrictFDerivAt' (hL hab x) one_ne_zero
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have h0n : (0 : ℝ≥0) ≤ n := zero_le
  have hopen := isOpenMap_of_hasStrictFDerivAt_equiv (hstrict h0n)
  have hopen_range : IsOpen (range (F 0 n)) := by
    simpa only [image_univ] using hopen univ isOpen_univ
  have hfull : Function.Surjective (F 0 n) := range_eq_univ.mp <|
    (show IsClopen (range (F 0 n)) from ⟨(hproper n).isClosed_range, hopen_range⟩).eq_univ
      ⟨F 0 n 0, mem_range_self 0⟩
  have hsn := hst.trans hn
  have hfull_s : Function.Surjective (F s n) := by
    rw [hcomp 0 s n zero_le hsn] at hfull
    exact hfull.of_comp
  have hs : Function.Surjective (F s t) := by
    intro y
    obtain ⟨x, hx⟩ := hfull_s (F t n y)
    rw [hcomp s t n hst hn] at hx
    exact ⟨x, (hi hn).1 hx⟩
  refine ⟨hd hst, ⟨(hi hst).1, hs⟩, contDiff_iff_contDiffAt.mpr fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  have hLoc := (hd hst).contDiffAt.to_localInverse (hL hst x) one_ne_zero
  refine hLoc.congr_of_eventuallyEq ?_
  exact ((hstrict hst x).localInverse_unique
    (Eventually.of_forall (Function.leftInverse_invFun (hi hst).1)))

end MatrixChaos
