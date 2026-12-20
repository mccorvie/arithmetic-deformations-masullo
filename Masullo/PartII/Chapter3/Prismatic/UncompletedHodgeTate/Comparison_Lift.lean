module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Divisor
import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Comparison_Lift_Imports

/-! Complete, Lemma II.3.1.2.1, pp. 173–174. Smooth lifts used to evaluate
the chart of a single divisor at a tuple of infinitesimally displaced labels. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
open Masullo.ADIV.AllOrders

section
variable {V W D : Type} [CommRing V] [CommRing W] [CommRing D] [Algebra V W]
  (B : Type) [CommRing B] [Algebra D B]

private theorem regular_image {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {x : R} (hx : IsLeftRegular x) :
    IsLeftRegular (algebraMap R S x) :=
  ((isSMulRegular_algebraMap_iff _).mpr
    (Module.Flat.isSMulRegular_of_isRegular (M := S) (isLeftRegular_iff_isRegular.mp hx))).isLeftRegular

/-- A formally smooth lift of a localized fibre, with a regular parameter. -/
structure ChartLift (g : V →+* D) (t : V) where
  U : Type
  [commRing : CommRing U]
  [alg : Algebra V U]
  [smooth : Algebra.FormallySmooth V U]
  reduce : U →+* B
  onto : Function.Surjective reduce
  scalar : ∀ a, reduce (algebraMap V U a) = algebraMap D B (g a)
  kernel : ∀ x, reduce x = 0 ↔ algebraMap V U t ∣ x
  regular : IsLeftRegular (algebraMap V U t)

attribute [instance] ChartLift.commRing ChartLift.alg ChartLift.smooth

private theorem lift_aux (t : V) (ht : IsLeftRegular t)
    (g : V →+* D) (q : W →+* D) (hs : Function.Surjective q)
    (hc : ∀ v, q (algebraMap V W v) = g v) (hk : RingHom.ker q = Ideal.span {algebraMap V W t})
    [Algebra.Smooth D B] [Module.Flat V W] [Algebra.FormallySmooth V W] :
    Nonempty (ChartLift B g t) := by
  let := q.toAlgebra
  obtain ⟨U, _, _, hu, e, he⟩ :=
    Stacks.Smoothing.exists_smooth_lift_of_surjective W D B hs inferInstance
  let : Algebra V U := ((algebraMap W U).comp (algebraMap V W)).toAlgebra
  have : IsScalarTower V W U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth V U := Algebra.FormallySmooth.comp V W U
  let J := (RingHom.ker q).map (algebraMap W U)
  let b := e.symm.toRingHom.comp (Ideal.Quotient.mk J)
  have hJ : J = Ideal.span {algebraMap V U t} := by
    unfold J
    rw [hk, Ideal.map_span, Set.image_singleton]
    rfl
  refine ⟨⟨U, b, e.symm.surjective.comp Ideal.Quotient.mk_surjective, ?_, ?_, ?_⟩⟩
  · intro a
    rw [← hc]
    exact e.symm_apply_eq.mpr (he (algebraMap V W a)).symm
  · intro x
    change e.symm (Ideal.Quotient.mk J x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem, hJ,
      Ideal.mem_span_singleton]
  · rw [IsScalarTower.algebraMap_apply V W U]
    exact regular_image (regular_image ht)

end

section
variable {A V : Type} [CommRing A] [CommRing V] [Algebra A V] {G : Prism A}
  (N : Normalized G) (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))
local notation "D" => Coeff n M
local notation "𝒮" => Submonoid.comap (RingHom.toMonoidHom (toCoeff n M)) (IsUnit.submonoid D)
local notation "W" => Localization 𝒮
local notation "π" => Ideal.Quotient.mk (Prism.J G (Subtype.val n))

private def quotientMap : W →+* D :=
  IsLocalization.lift (M := 𝒮) (g := toCoeff n M) fun s => s.property

private theorem quotientMap_comp (a : A) :
    quotientMap n M (algebraMap A W a) = toCoeff n M a :=
  IsLocalization.lift_eq (M := 𝒮) _ a

private theorem denominator (s : M) :
    ∃ b : 𝒮, π b.val = s.val := by
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective s.val
  refine ⟨⟨b, ?_⟩,hb⟩
  change IsUnit (toCoeff n M b)
  rw [toCoeff_apply, hb]
  exact IsLocalization.map_units _ s

private theorem quotientMap_onto : Function.Surjective (quotientMap n M) := by
  intro x
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj M x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c,hc⟩ := denominator n M s
  refine ⟨IsLocalization.mk' W b c, ?_⟩
  apply (IsLocalization.map_units D s).mul_left_inj.mp
  have he : algebraMap _ D s.val = quotientMap n M (algebraMap A W c.val) := by
    rw [quotientMap_comp, toCoeff_apply, hc]
  rw [he, ← map_mul, IsLocalization.mk'_spec, quotientMap_comp, ← he]
  exact h.symm

private theorem quotientMap_ker :
    RingHom.ker (quotientMap n M) = Ideal.span {algebraMap A W (N.d n.val)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj 𝒮 x
    have ha : algebraMap _ D (π a) = algebraMap (A ⧸ G.J n.val) D 0 := by
      rw [map_zero]
      change toCoeff n M a = 0
      rw [← quotientMap_comp]
      change x * algebraMap A W b.val = algebraMap A W a at h
      rw [← h, map_mul, RingHom.mem_ker.mp hx, zero_mul]
    obtain ⟨s,hs⟩ := (IsLocalization.eq_iff_exists M D).mp ha
    obtain ⟨c,hc⟩ := denominator n M s
    have hd : c.val * a ∈ G.J n.val := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_mul, hc, hs, mul_zero]
    rw [← N.generates _ n.property, Ideal.mem_span_singleton] at hd
    apply Ideal.mem_span_singleton.mpr
    have hu := (IsLocalization.map_units W c).mul (IsLocalization.map_units W b)
    apply hu.dvd_mul_left.mp
    rw [mul_assoc, mul_comm (algebraMap A W b.val) x, h, ← map_mul]
    exact map_dvd _ hd
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, quotientMap_comp]
    exact toCoeff_eq_zero n M (by rw [← N.generates _ n.property]; exact Ideal.mem_span_singleton_self _)

include N in
/-- Smooth lifting over the localized ambient ring. Further localization on
the divisor is absorbed before lifting, so the map to the fibre is surjective. -/
theorem exists_chartLift (g : V →+* D) (hg : g.comp (algebraMap A V) = toCoeff n M)
    (L : Submonoid A) [IsLocalization L V]
    (B : Type) [CommRing B] [Algebra D B] [Algebra.Smooth D B] :
    Nonempty (ChartLift B g (algebraMap A V (N.d n.val))) := by
  have hL : L ≤ 𝒮 := by
    intro a ha
    change IsUnit (toCoeff n M a)
    rw [← hg]
    exact (IsLocalization.map_units V (⟨a,ha⟩ : L)).map g
  let f := IsLocalization.lift (M := L) (S := V) (g := algebraMap A W)
    fun s => IsLocalization.map_units W (⟨_,hL s.property⟩ : 𝒮)
  let := f.toAlgebra
  have : IsScalarTower A V W := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.lift_eq (M := L) (S := V) (g := algebraMap A W)
      (fun s => IsLocalization.map_units W (⟨_,hL s.property⟩ : 𝒮)) a).symm
  let T := (𝒮).map (algebraMap A V)
  have : IsLocalization T W := IsLocalization.isLocalization_of_submonoid_le V W L 𝒮 hL
  have : Algebra.FormallySmooth V W := Algebra.FormallySmooth.of_isLocalization T
  have := IsLocalization.flat W T
  have := IsLocalization.flat V L
  refine lift_aux B _ (regular_image (N.regular _ n.property)) g (quotientMap n M)
    (quotientMap_onto n M) ?_ ?_
  · suffices (quotientMap n M).comp (algebraMap V W) = g from RingHom.congr_fun this
    apply IsLocalization.ringHom_ext L
    rw [hg, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    exact RingHom.ext (quotientMap_comp n M)
  · rw [← IsScalarTower.algebraMap_apply, quotientMap_ker]

end

end Masullo.PartII.Chapter3.UncompletedHodgeTate.FractionComparison
