module

public import Masullo.Foundations.PrismaticSite.QCrystallineNerve
import TauCeti.RingTheory.AdicCompletion.Extended

/-!
# The completed polynomial augmentation of each Čech power

BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Remark 16.16.
The polynomial blocks are ordinary variables with the same augmentation in
every block. We describe the kernel by actual congruences in all degrees.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite
open scoped PowerSeries TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard


open TauCeti.QCrys AdicCompletion

section Kernel

variable {S T : Type} [CommRing S] [CommRing T] {I : Ideal S} {J : Ideal T}

/-- The completed kernel of a quotient map consists of the limits of
elements of the polynomial kernel, with respect to the source ideal. -/
theorem completed_kernel_iff (f : S →ₐ[ℤ] T) (hf : Function.Surjective f)
    (he : I.map f = J) (h : I ≤ J.comap f) (x : AdicCompletion I S) :
    mapₐ f h x = 0 ↔ ∀ n, ∃ z ∈ RingHom.ker f, Ideal.Quotient.mk (I ^ n) z = evalₐ I n x := by
  constructor
  · intro hx n
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    have hz' := congrArg (evalₐ J n) hx
    rw [evalₐ_mapₐ, ← hz, Ideal.quotientMap_mk, _root_.map_zero, Ideal.Quotient.eq_zero_iff_mem] at hz'
    have hm : f z ∈ (I ^ n).map f := by rwa [Ideal.map_pow, he]
    obtain ⟨a, ha, heq⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hm
    refine ⟨z - a, RingHom.mem_ker.mpr (by rw [map_sub, heq, sub_self]), ?_⟩
    rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr ha, sub_zero, hz]
  · intro hx
    apply ext_evalₐ
    intro n
    obtain ⟨z, hz, heq⟩ := hx n
    rw [evalₐ_mapₐ, ← heq, Ideal.quotientMap_mk, _root_.map_zero]
    exact (congrArg (Ideal.Quotient.mk (J ^ n)) (RingHom.mem_ker.mp hz)).trans (_root_.map_zero _)

end Kernel

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)

/-- Every smooth integral algebra supplies a finite presentation of the
required form after extending scalars to V. -/
theorem QPresentation.nonempty (R : SmoothZ) : Nonempty (QPresentation b R) := by
  have : Algebra.Smooth ℤ R.obj := R.property
  have : Algebra.FiniteType b.V (b.V ⊗[ℤ] R.obj) := inferInstance
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp this
  exact ⟨⟨n, f, hf⟩⟩

theorem QBase.reduce_q : b.reduce b.q = 1 := by
  have h := b.pair.sub_one
  rw [← b.kernel, RingHom.mem_ker, map_sub, map_one] at h
  exact sub_eq_zero.mp h

theorem QBase.reduce_d : b.reduce (qInteger b.q p.val) = p.val := by
  rw [map_qInteger, b.reduce_q, qInteger_one_left]

variable (R : SmoothZ) (t : QPresentation b R) (m : SimplexCategory)
local notation "Vars" => Fin (m.len + 1) × Fin t.n
local notation "P" => MvPolynomial Vars b.P.obj.carrier
local notation "S" => b.V ⊗[ℤ] R.obj
local notation "I" => Ideal.span {(p.val : P), MvPolynomial.C (qInteger b.q p.val)}
local notation "J" => Ideal.span {(p.val : S)}

namespace QPresentation

/-- Paper: BS Remark 16.16, pp. 112–113. The diagonal augmentation
before completion. All blocks are evaluated by the same π. -/
@[expose] def diagonal : P →ₐ[ℤ] S :=
  (t.π.toRingHom.comp ((MvPolynomial.rename (Prod.snd : Vars → Fin t.n)).toRingHom.comp
    (MvPolynomial.map b.reduce))).toIntAlgHom

theorem diagonal_onto : Function.Surjective (diagonal b R t m) :=
  t.onto.comp ((MvPolynomial.rename_surjective (R := b.V) (Prod.snd : Vars → Fin t.n)
    (fun j => ⟨(0, j), rfl⟩)).comp (MvPolynomial.map_surjective b.reduce b.onto))

theorem diagonal_C (z : b.P.obj.carrier) :
    diagonal b R t m (MvPolynomial.C z) = algebraMap b.V S (b.reduce z) := by
  change t.π (MvPolynomial.rename (Prod.snd : Vars → Fin t.n)
    (MvPolynomial.map b.reduce (MvPolynomial.C z))) = _
  rw [MvPolynomial.map_C, MvPolynomial.rename_C]
  exact t.π.commutes _

theorem diagonal_X (i : Vars) :
    diagonal b R t m (MvPolynomial.X i) = t.π (MvPolynomial.X i.2) := by
  change t.π (MvPolynomial.rename (Prod.snd : Vars → Fin t.n)
    (MvPolynomial.map b.reduce (MvPolynomial.X i))) = _
  rw [MvPolynomial.map_X, MvPolynomial.rename_X]

theorem diagonal_ideal : Ideal.map (diagonal b R t m) I = J := by
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_natCast, diagonal_C,
    QBase.reduce_d, map_natCast, Set.insert_eq_of_mem (Set.mem_singleton _)]

/-- Paper: BS Remark 16.16, p. 113. The degree m completed polynomial
augmentation into the same p-adic target as the points of the site. -/
@[expose] def augmentation : AdicCompletion I P →ₐ[ℤ] (qTarget b).obj R :=
  mapₐ (diagonal b R t m) (Ideal.map_le_iff_le_comap.mp (diagonal_ideal b R t m).le)

theorem augmentation_onto : Function.Surjective (augmentation b R t m) :=
  mapₐ_surjective (diagonal b R t m) _
    ((Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk J)).comp
      (diagonal_onto b R t m)) (diagonal_ideal b R t m).ge

theorem augmentation_X (i : Vars) :
    augmentation b R t m (AdicCompletion.of I P (MvPolynomial.X i)) = t.coord b R i.2 := by
  unfold augmentation
  erw [mapₐ_of, diagonal_X]
  rfl

theorem augmentation_kernel (x : AdicCompletion I P) :
    augmentation b R t m x = 0 ↔
      ∀ n, ∃ z ∈ RingHom.ker (diagonal b R t m), Ideal.Quotient.mk (I ^ n) z = evalₐ I n x :=
  completed_kernel_iff (diagonal b R t m) (diagonal_onto b R t m) (diagonal_ideal b R t m) _ x

end QPresentation

namespace QLifts

open MvPolynomial
variable {E : ((qPoints b).obj (op R)).Elements} (y : QLifts b R t m E)

/-- Evaluate all the polynomial blocks at a system of lifts. -/
@[expose] def polynomial : P →+* E.obj.U.right.obj.carrier :=
  eval₂Hom E.obj.U.hom.hom.toRingHom (fun i => y.x i.1 i.2)

/-- The coordinate conditions imply compatibility with the full polynomial
augmentation after reduction, including the action on every coefficient. -/
theorem polynomial_reduce (z : P) :
    Ideal.Quotient.mk E.obj.J (y.polynomial b R t m z) =
      qPointHom b (R := R) (E := E.obj) E.val
        (t.augmentation b R m (AdicCompletion.of I P z)) := by
  let g := qPointHom b (R := R) (E := E.obj) E.val
  let f := (t.augmentation b R m).toRingHom.comp (algebraMap P (AdicCompletion I P))
  suffices h : (Ideal.Quotient.mk E.obj.J).comp (y.polynomial b R t m) =
      g.toRingHom.comp f from DFunLike.congr_fun h z
  apply MvPolynomial.ringHom_ext
  · intro a
    have h : f (C a) = algebraMap b.V ((qTarget b).obj R) (b.reduce a) := by
      change t.augmentation b R m (AdicCompletion.of I P (C a)) = _
      unfold QPresentation.augmentation
      erw [mapₐ_of, QPresentation.diagonal_C]
      rfl
    erw [RingHom.comp_apply, RingHom.comp_apply, h, polynomial, eval₂Hom_C]
    exact (E.obj.scalar_reduce a).symm.trans (g.commutes (b.reduce a)).symm
  · intro i
    have h : f (X i) = t.coord b R i.2 := t.augmentation_X b R m i
    erw [RingHom.comp_apply, RingHom.comp_apply, h, polynomial, eval₂Hom_X']
    exact y.reduce i.1 i.2

end QLifts

end Masullo.Foundations.PrismaticSite
