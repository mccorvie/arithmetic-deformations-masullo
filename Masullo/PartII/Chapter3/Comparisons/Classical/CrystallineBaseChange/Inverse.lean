module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.AdamsMap
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Fractions
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Masullo.PartII.Chapter3.PrimewiseComparison.Toric
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete II.3.8.2.5, p. 208. The completed PD envelope over a
crystalline target maps to every p-complete δ-ring which receives the Adams
diagonal and D. The PD condition is a calculation on the residue point. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison
namespace CrystallineTarget

open Crystalline CategoryTheory MvPolynomial TauCeti DeltaRing CrystallineChange
open Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G}
    {p : Nat.Primes} [Fact p.val.Prime]
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {D : Type u} [CommRing D] [DeltaRing p.val D] (S : CrystallineTarget N p D)
    (Z : MarkedDiagram N V p)

local notation "B" => CompletedBase G p

/-- The coordinate map to the Adams pullback is semilinear over the
coefficient map on residue rings. -/
theorem pullbackCoordinate_algebraMap (x : A ⧸ G.I) :
    pullbackCoordinate G R p (algebraMap _ R x) =
      algebraMap _ (adamsPullback G R p) (completedResidue G p x) := by
  let := (completedResidue G p).toAlgebra
  let C := B ⧸ Ideal.map (algebraMap A B) (G.J p)
  let U := C ⊗[A ⧸ G.I] R
  exact congrArg (algebraMap U (AdicCompletion (Ideal.span {(p.val : U)}) U))
    (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := C) («B» := R) (R := A ⧸ G.I) x).symm

/-- The unraised variables of the Adams diagonal have Frobenius equal to
their p-th power. -/
theorem polynomial_frobenius
    (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) (i) :
    letI := (Z.point a).delta
    DeltaRing.frobenius p.val (Z.algebras.obj a) (Z.polynomialMap hZ a (X i)) =
      Z.polynomialMap hZ a (X i) ^ p.val := by
  let := (Z.point a).delta
  have h := frob_adams (V.toric a.len) p (Z.polynomialMap hZ a)
    (fun x => (hZ.choose_spec.2.1 a x).symm) (X i)
  rw [← h, V.adams a.len p.val p.property.ne_zero i, map_pow]

variable {T : Type u} [CommRing T] [DeltaRing p.val T]

/-- The polynomial map on D and the unraised variables. -/
@[expose] def targetMap
    (hZ : Z.IsAdamsDiagonal) (c : D →+* T) (a : SimplexCategory) (g : Z.algebras.obj a →+* T) : MvPolynomial (Fin (a.len+1) × V.generators) D →+* T :=
  eval₂Hom c (fun i => g (Z.polynomialMap hZ a (X i)))

theorem targetMap_map
    (hZ : Z.IsAdamsDiagonal) (c : D →+* T) (a : SimplexCategory) (g : Z.algebras.obj a →+* T)
    (hb : ∀ x : B, g (algebraMap B _ x) = c (S.b x)) (x : MvPolynomial (Fin (a.len+1) × V.generators) A) :
    targetMap Z hZ c a g (MvPolynomial.map (S.b.comp (toCompletedBase G p)) x) =
      g (Z.polynomialMap hZ a x) := by
  have h : (targetMap Z hZ c a g).comp (MvPolynomial.map (S.b.comp (toCompletedBase G p))) =
      g.comp (Z.polynomialMap hZ a) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      have h1 : Z.polynomialMap hZ a (C x) = algebraMap B _ (toCompletedBase G p x) :=
        hZ.choose_spec.1 a x
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, h1, hb]
      exact eval₂Hom_C _ _ _
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X]
      exact eval₂Hom_X' _ _ _
  exact RingHom.congr_fun h x

/-- Modulo p, Frobenius of the polynomial map factors through the special
fibre. This is the compatibility of the marking with the p-th power map
D/H → D/p. -/
theorem targetMap_residue
    (hZ : Z.IsAdamsDiagonal) (c : D →+* T) (hc : IsDeltaMap p.val c) (a : SimplexCategory)
    (g : Z.algebras.obj a →+* T) (hg : ∀ x, g ((Z.point a).delta.delta x) = delta p.val (g x))
    (hb : ∀ x : B, g (algebraMap B _ x) = c (S.b x)) : ∃ κ : fibre S.u R →+* T ⧸ Ideal.span {(p.val : T)},
    ∀ x, Ideal.Quotient.mk _ (DeltaRing.frobenius p.val T (targetMap Z hZ c a g x)) =
      κ (tensorPowerPresentation (S.situation R) (S.presentation V) a.len x) := by
  let P := Ideal.span {(p.val : T)}
  let q := Ideal.Quotient.mk P
  let δ := (Z.point a).delta
  have hgd : IsDeltaMap p.val g := ⟨hg⟩
  have hqp : q (p.val : T) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hfrob (x : T) : q (DeltaRing.frobenius p.val T x) = q x ^ p.val := by
    rw [frobenius_apply, map_add, map_mul, hqp, zero_mul, add_zero, map_pow]
  -- the map on D/H
  let k₁ : D ⧸ S.H →+* T ⧸ P := Ideal.Quotient.lift S.H
    ((q.comp (DeltaRing.frobenius p.val T)).comp c) (fun x hx => by
      change q (DeltaRing.frobenius p.val T (c x)) = 0
      rw [hfrob, ← map_pow, ← map_pow]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      rw [← map_natCast c]
      apply map_dvd c
      rw [← S.powers.factorial_mul_dpow_eq_pow hx, ← Nat.mul_factorial_pred p.property.ne_zero,
        Nat.cast_mul, mul_assoc]
      exact dvd_mul_right _ _)
  -- the map on the residue ring of the diagonal
  let JZ := Ideal.map (algebraMap B (Z.algebras.obj a)) (Ideal.map (algebraMap A B) (G.J p))
  have hJ : JZ ≤ P.comap g := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map,
      show g.comp (algebraMap B _) = c.comp S.b from RingHom.ext hb, ← Ideal.map_map]
    refine (congrArg (Ideal.map c) S.ideal).trans_le ?_
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let m : Z.algebras.obj a ⧸ JZ →+* T ⧸ P := Ideal.quotientMap P g hJ
  let k₂ : R →+* T ⧸ P := (m.comp (Z.point a).mark).comp (pullbackCoordinate G R p)
  have hk (x : A ⧸ G.I) : k₂ (algebraMap _ R x) = k₁ (S.u x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change m ((Z.point a).mark _) = q (DeltaRing.frobenius p.val T (c (S.b (toCompletedBase G p x))))
    rw [pullbackCoordinate_algebraMap, completedResidue_mk, (Z.point a).over]
    change q (g (algebraMap B _ _)) = _
    rw [hb]
    exact congrArg q ((congrArg c (S.base_frobenius x)).trans (hc.map_frobenius _))
  let := S.u.toAlgebra
  let := (k₁.comp S.u).toAlgebra
  let l₁ : D ⧸ S.H →ₐ[A ⧸ G.I] T ⧸ P := { k₁ with commutes' := fun _ => rfl }
  let l₂ : R →ₐ[A ⧸ G.I] T ⧸ P := { k₂ with commutes' := hk }
  let κ : fibre S.u R →+* T ⧸ P := (Algebra.TensorProduct.productMap l₁ l₂).toRingHom
  refine ⟨κ, fun x => ?_⟩
  have h : (q.comp (DeltaRing.frobenius p.val T)).comp (targetMap Z hZ c a g) =
      κ.comp (tensorPowerPresentation (S.situation R) (S.presentation V) a.len).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro d
      have h1 : targetMap Z hZ c a g (C d) = c d := eval₂Hom_C _ _ _
      have h2 : tensorPowerPresentation (S.situation R) (S.presentation V) a.len (C d) =
          algebraMap (D ⧸ S.H) (fibre S.u R) (Ideal.Quotient.mk S.H d) :=
        (tensorPowerPresentation (S.situation R) (S.presentation V) a.len).commutes d
      refine (congrArg (q.comp (DeltaRing.frobenius p.val T)) h1).trans ?_
      refine Eq.trans ?_ (congrArg κ h2).symm
      exact (Algebra.TensorProduct.productMap_left_apply l₁ l₂ (Ideal.Quotient.mk S.H d)).symm
    · intro i
      have h1 : targetMap Z hZ c a g (X i) = g (Z.polynomialMap hZ a (X i)) := eval₂Hom_X' _ _ _
      have h2 : tensorPowerPresentation (S.situation R) (S.presentation V) a.len (X i) =
          S.coordinate R i.2.val :=
        (congrArg (S.presentation V) (rename_X Prod.snd i)).trans (aeval_X _ i.2)
      refine (congrArg (q.comp (DeltaRing.frobenius p.val T)) h1).trans ?_
      refine Eq.trans ?_ (congrArg κ h2).symm
      refine Eq.trans ?_ (Algebra.TensorProduct.productMap_right_apply l₁ l₂ i.2.val).symm
      change q (DeltaRing.frobenius p.val T (g _)) = m ((Z.point a).mark (pullbackCoordinate G R p i.2.val))
      rw [← hgd.map_frobenius, polynomial_frobenius, ← Z.residue a i, hZ.choose_spec.2.2.2.1 a i]
      change _ = q (g (Z.polynomialMap hZ a (X i ^ p.val)))
      rw [map_pow (Z.polynomialMap hZ a)]
  exact RingHom.congr_fun h x

variable [IsAdicComplete (Ideal.span {(p.val : T)}) T]

/-- The completed PD envelope maps to every p-torsion-free, p-complete
δ-ring over D which receives the Adams diagonal. -/
theorem envelope_lift
    (hZ : Z.IsAdamsDiagonal) (c : D →+* T) (hc : IsDeltaMap p.val c) (a : SimplexCategory)
    (g : Z.algebras.obj a →+* T) (hg : ∀ x, g ((Z.point a).delta.delta x) = delta p.val (g x))
    (hb : ∀ x : B, g (algebraMap B _ x) = c (S.b x)) (hr : IsLeftRegular (p.val : T)) : ∃ h : (S.diagram V).obj a →+* T,
    ∀ x, h (S.poly V a.len x) = targetMap Z hZ c a g x := by
  obtain ⟨κ, hκ⟩ := S.targetMap_residue Z hZ c hc a g hg hb
  obtain ⟨h, hh, _⟩ := (completedPD_lift_iff (p := p.val)
    (tensorPowerEnvelope (S.situation R) (S.presentation V) a.len)
    hr (targetMap Z hZ c a g)).mpr (fun z hz => by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (hκ z).trans ((congrArg κ (RingHom.mem_ker.mp hz)).trans (map_zero κ)))
  exact ⟨h, RingHom.congr_fun hh⟩

omit [DeltaRing p.val T] in
/-- Maps out of the completed PD envelope are determined on polynomials. -/
theorem envelope_hom_ext
    (a : SimplexCategory) (hr : IsLeftRegular (p.val : T)) {h k : (S.diagram V).obj a →+* T}
    (he : ∀ x, h (S.poly V a.len x) = k (S.poly V a.len x)) : h = k :=
  completedPD_ext (p := p.val)
    (tensorPowerEnvelope (S.situation R) (S.presentation V) a.len)
    hr (RingHom.ext he)

end CrystallineTarget
end Masullo.ADIV.PrimeComparison
