module

public import Masullo.PartIV.Chapter1.LargeGenericCovers
import Masullo.PartIV.Chapter1.LargeGenericLocus_Imports

/-! Complete IV.1.5.2 (2026-12-13), p. 390. The two arithmetic generic loci. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory
open scoped PreGaloisCategory

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete Corollary IV.1.5.2.1 (iv:largecor), p. 390. Restricting
from the larger generic locus to the arithmetic generic fibre induces an
equivalence on finite étale covers. -/
theorem restrictLargeToGeneric_isEquivalence :
    (restrictLargeToGeneric M).IsEquivalence :=
  (restrictLargeToGeneric_isEquivalence_iff_horizontal M).2
    (restrictLargeToHorizontal_isEquivalence M)

variable (Ω : Type u) [Field Ω] [IsSepClosed Ω]
  [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. The geometric fibre on 𝒳_η
at the same point over the order in h as in IV.1.2.5. Its automorphisms
give π₁^ét(𝒳_η) with the topology of pointwise convergence on finite fibres. -/
@[expose] def largeGenericFiberFunctor : LargeGenericCover M ⥤ FintypeCat.{u} :=
  restrictLargeToGeneric M ⋙ genericFiberFunctor F H H Ω

section Automorphisms

open PreGaloisCategory Functor

/-- Restriction and transport along a fibre isomorphism are continuous on automorphisms. -/
theorem continuous_restrictAut {C D : Type*} [Category* C] [Category* D]
    (R : C ⥤ D) (P : C ⥤ FintypeCat.{u}) (Q : D ⥤ FintypeCat.{u}) (e : P ≅ R ⋙ Q) :
    Continuous (fun γ : Aut Q ↦
      Aut.of (e ≪≫ isoWhiskerLeft R γ.asIso ≪≫ e.symm)) := by
  rw [(autEmbedding_isClosedEmbedding P).isInducing.continuous_iff, continuous_pi_iff]
  intro X
  have h : Continuous (fun γ : Aut Q ↦ autEmbedding Q γ (R.obj X)) :=
    (continuous_apply _).comp (autEmbedding_isClosedEmbedding Q).continuous
  exact (continuous_of_discreteTopology
    (f := fun σ : Aut (Q.obj (R.obj X)) ↦
      Aut.of (e.app X ≪≫ σ.asIso ≪≫ (e.app X).symm))).comp h

end Automorphisms

/-- Paper: Complete Corollary IV.1.5.2.1 (iv:largecor), p. 390. The first
arrow Π_H → π₁^ét(𝒳_η) is the topological isomorphism induced by restriction. -/
@[expose] def genericToLargePi :
    Aut (genericFiberFunctor F H H Ω) ≃ₜ* Aut (largeGenericFiberFunctor M Ω) :=
  letI := restrictLargeToGeneric_isEquivalence M
  let R := restrictLargeToGeneric M
  let Q := genericFiberFunctor F H H Ω
  let e := (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringLeft _ _ FintypeCat.{u}).obj R)).autMulEquivOfFullyFaithful Q
  have hc : Continuous e := continuous_restrictAut R (R ⋙ Q) Q (Iso.refl _)
  { e with
    continuous_toFun := hc
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := e.toEquiv) hc }

/-- The first arrow evaluates a fibre automorphism on the restricted cover. -/
theorem genericToLargePi_app (γ : Aut (genericFiberFunctor F H H Ω)) (Y : LargeGenericCover M) :
    (genericToLargePi M Ω γ).asIso.hom.app Y =
      γ.asIso.hom.app ((restrictLargeToGeneric M).obj Y) := by rfl

/-- Compatibility with the integral order point. The comparison uses the
logarithm substitution and the same base change isomorphism as IV.1.2.5. -/
@[expose] def integralToLargeFiberIso :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    horizontalFiberFunctor M Ω ≅ restrictIntegralToLarge M ⋙ largeGenericFiberFunctor M Ω :=
  horizontalToGenericFiberIso M Ω ≪≫
    Functor.isoWhiskerLeft (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c)
      (genericFiberBaseChangeIso F H H H Ω)

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. For coefficient covers
with scalar action the fibre after restriction to 𝒳_η is the coefficient
fibre of the gluing comparison of IV.1.5.1. -/
theorem largeGeneric_gluing_fibre :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    Nonempty ((pullbackToQuotient M ⋙ restrictIntegralToLarge M) ⋙
      largeGenericFiberFunctor M Ω ≅ Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω) := by
  let : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  obtain ⟨e, _⟩ := gluing_fibre_comparison M Ω
  exact ⟨Functor.isoWhiskerLeft (pullbackToQuotient M) (integralToLargeFiberIso M Ω).symm ≪≫ e⟩

/-- Paper: Complete Corollary IV.1.5.2.1 (iv:largecor), p. 390. The second
arrow π₁^ét(𝒳_η) → π₁^ét(𝒳) is induced by restricting integral covers. -/
@[expose] def largeToIntegralPi :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    Aut (largeGenericFiberFunctor M Ω) →ₜ* Aut (horizontalFiberFunctor M Ω) :=
  letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let R := restrictIntegralToLarge M
  let Q := largeGenericFiberFunctor M Ω
  let e := integralToLargeFiberIso M Ω
  { (Aut.autMulEquivOfIso e.symm).toMonoidHom.comp
      (((Functor.whiskeringLeft _ _ FintypeCat.{u}).obj R).mapAut Q) with
    continuous_toFun := continuous_restrictAut R (horizontalFiberFunctor M Ω) Q e }

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. The composite is the
map of (IV.1.2.5.1) for H′ = H, on the given fibre functors. -/
theorem largeToIntegralPi_comp (γ : Aut (genericFiberFunctor F H H Ω)) :
    largeToIntegralPi M Ω (genericToLargePi M Ω γ) = genericToIntegralPi M H Ω γ := by
  ext Y x
  rfl

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. The second arrow is surjective. -/
theorem largeToIntegralPi_surjective : Function.Surjective (largeToIntegralPi M Ω) := by
  intro δ
  obtain ⟨γ, rfl⟩ := arithToIntegralPi_H_surjective M Ω δ
  exact ⟨genericToLargePi M Ω γ, largeToIntegralPi_comp M Ω γ⟩

/-- Paper: Complete Corollary IV.1.5.2.1 (iv:largecor), p. 390. In the
coordinates of IV.1.2.2 and the integral quotient, the second arrow
restricts σ to Hᵘʳ and leaves d in the completion of Fˣ unchanged. -/
theorem largeToIntegralPi_formula (γ : Aut (genericFiberFunctor F H H Ω)) :
    letI := maximalUnramifiedExtension_normal (H := H)
    integralPiToProd M Ω (largeToIntegralPi M Ω (genericToLargePi M Ω γ)) =
      (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) (arithPiToGal F H H Ω γ),
        genericPiToScalar F H H Ω γ) := by
  rw [largeToIntegralPi_comp]
  exact (integralPiToProd_spec M Ω).2.2 γ

/-- A mixed test that separates the two loci. At this torsion point over 2
the first coordinate vanishes, the second is a unit, and 2 is both a unit
and topologically nilpotent in a nonzero field. The same model has a
horizontal test, an integral cover and its restriction to the larger locus. -/
theorem largeGenericTests_nonvacuous :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (w : HeightOneSpectrum (𝓞 ℚ)) (Z : LocalTestOverX M w)
      (Y : EquivariantFiniteEtaleCover M) (U : LargeGenericTest M),
      let W := LargeGenericTest.ofLocal Z
      IsField W.test.carrier ∧ W.pt.coord 1 = 0 ∧ IsUnit (W.pt.coord 2) ∧
      IsUnit (2 : W.test.carrier) ∧ IsTopologicallyNilpotent (2 : W.test.carrier) ∧
      Nontrivial (((restrictIntegralToLarge M).obj Y).alg U).obj ∧
      (LargeGenericTest.horizontal M).toTestOverX = horizontalTestObj M := by
  obtain ⟨g, c, M, v, T, C, _, _, Z, S, _, _, _, hp, _, _, _, _, _, _, _, hZ,
    hzero, _, hu, _, _, _, _, _, hn, _⟩ := jointLocalCharts
  refine ⟨g, c, M, v.w, Z, C.Y, LargeGenericTest.ofLocal (S.band ⟨3, by decide⟩),
    hZ.1, hzero, hu, ?_, ?_, hn, rfl⟩
  · simpa only [Nat.cast_ofNat] using (LargeGenericTest.ofLocal Z).prime_isUnit 2 Nat.prime_two
  · have h : Valued.v (algebraMap (𝓞 ℚ) (v.w.adicCompletion ℚ) v.p) < 1 := by
      refine lt_of_eq_of_lt (v.w.valuedAdicCompletion_eq_valuation (K := ℚ) (v.p : 𝓞 ℚ)) ?_
      exact (v.w.valuation_lt_one_iff_mem (K := ℚ) _).mpr v.above
    have ht : IsTopologicallyNilpotent (algebraMap (𝓞 ℚ) (v.w.adicCompletion ℚ) v.p) :=
      Valued.tendsto_zero_pow_of_v_lt_one h
    change IsTopologicallyNilpotent (2 : Z.test.carrier)
    simpa only [hp, Nat.cast_ofNat, map_ofNat] using ht.map Z.continuous_toK

/-- The maps on automorphisms detect a nonidentity scalar on a single rational
model. The chosen compatible roots and the order point are those of IV.1.2.2. -/
theorem largeGenericPi_nonvacuous :
    let k := AlgebraicClosure ℚ
    let Ω := AlgebraicClosure (HorizontalField k)
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (_ : CompatibleZRoots k Ω) (γ : Aut (genericFiberFunctor ℚ ℚ ℚ Ω)),
      genericPiToScalar ℚ ℚ ℚ Ω γ ≠ 1 ∧ genericToLargePi M Ω γ ≠ 1 ∧
      largeToIntegralPi M Ω (genericToLargePi M Ω γ) ≠ 1 := by
  intro k Ω
  obtain ⟨g, c, M, _, _, r, _, _, _, _, _, _, _, _, _, _, _, _, _, δ, hδ, _⟩ := jointGeneric
  obtain ⟨γ, hγ⟩ := (arithGenericPi_H_isHomeomorph_and_bijective ℚ ℚ Ω).1.surjective
    (1, genericPiToScalar ℚ ℚ k Ω δ)
  have h : genericPiToScalar ℚ ℚ ℚ Ω γ ≠ 1 :=
    fun he ↦ hδ ((congrArg Prod.snd hγ).symm.trans he)
  have hi : largeToIntegralPi M Ω (genericToLargePi M Ω γ) ≠ 1 := by
    intro he
    have hprod := largeToIntegralPi_formula M Ω γ
    rw [he, map_one] at hprod
    exact h (congrArg Prod.snd hprod.symm)
  refine ⟨g, c, M, r, γ, h, ?_, hi⟩
  intro he
  exact hi (by rw [he, map_one])

end Masullo.PartIV.Chapter1
