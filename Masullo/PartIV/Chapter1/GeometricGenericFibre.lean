module

public import Masullo.PartIV.Chapter1.GenericCoefficientChange
import Masullo.PartIV.Chapter1.GeometricGenericFibre_Imports

/-! Complete, Part IV, Chapter 1, Sections IV.1.2.3–IV.1.2.5 (pp. 381–383):
"Ramification in the parameter", "Change of coefficients", and "Restriction of integral covers".

This module and its public imports formalize:
1. Section IV.1.2.3 (`iv:geomgen`, pp. 381–382):
   - The `F = ℚ` cube-root counterexample `z = y^3` showing a `ℚˣ`-equivariant cover of `T_k`
     defined over `ℚ` cannot descend to any number field.
   - The topological group of lifts `\widetilde{D}` (eq. (IV.1.2.3.1) / `iv:genlifts`), the open
     profinite parameter inertia subgroup `I_z = \varprojlim_n \mu_n(k) = \widehat{ℤ}(1)`
     (eq. (IV.1.2.3.2) / `iv:geninertia`), and the Puiseux separable closure
     `L = ⋃_{n ≥ 1} k((z^{1/n}))`.
   - Theorem IV.1.2.3.1 (`iv:geompi`, pp. 381–382): equivalence of `FEt(𝒳_k)` with finite
     continuous `\widetilde{D}`-sets, the exact sequence of abelian profinite groups
     `1 → I_z → Π_{\overline H} →[ρ] \widehat{D} → 1` (eq. (IV.1.2.3.3) / `iv:geomseq`), and the
     noncanonical splitting `Π_{\overline H} ≃ \widehat{ℤ}(1) × \widehat{D / μ(F)}`
     (eq. (IV.1.2.3.4) / `iv:geomsplit`) identifying `I_z` with `m \widehat{ℤ}(1)` (`m = |μ(F)|`).
2. Section IV.1.2.4 (`iv:genchange`, p. 382):
   - Corollary IV.1.2.4.1 (`iv:genimage`, eq. (IV.1.2.4.1) / `iv:genmap`): the map
     `Π_{\overline H} → Π_{H'} = Gal(k / H') × \widehat{D}` sends `γ ↦ (1, ρ(γ))` with kernel
     `I_z` and image `ker(Π_{H'} → Gal(k / H'))`, the descent criterion (a cover of `𝒳_k` descends
     to some finite `H'/H` iff `I_z` acts trivially, in which case it descends to `H`), and the
     intersection `⋂_{H'} im(Π_{H'} → Π_H) = {1} × \widehat{D}`.
3. Section IV.1.2.5 (`iv:genintegral`, pp. 382–383):
   - Corollary IV.1.2.5.1 (`iv:genintimage`, eq. (IV.1.2.5.1) / `iv:genintmap`): the map
     `Π_{H'} → π₁^ét(𝒳)` sends `(σ, d) ↦ (σ|_{H^ur}, d)` with image
     `Gal(H^ur / (H^ur ∩ H')) × \widehat{D}` and kernel `Gal(k / H' H^ur) × {1}`, surjectivity of
     `Π_H → π₁^ét(𝒳)`, and image `{1} × \widehat{D}` with kernel `I_z` for `Π_{\overline H}`.
4. Sanity checks for inertia and scalar lifts, and a joint witness statement involving
   the cubic cover, the refined plus structure and the integral group. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite FintypeCatDiscrete
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.5: Restriction of integral covers and Corollary IV.1.2.5.1 (pp. 382–383) -/

section RestrictionOfIntegralCovers

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- The maximal unramified extension `H^ur` of `H` inside `AlgebraicClosure H` is normal over `H`. -/
theorem maximalUnramifiedExtension_normal : Normal H (maximalUnramifiedExtension H) := by
  refine IntermediateField.normal_iff_forall_map_le.mpr fun σ ↦ ?_
  rw [IntermediateField.map_le_iff_le_comap]
  conv_lhs => rw [maximalUnramifiedExtension_def]
  refine iSup₂_le fun L hL ↦ ?_
  rw [← IntermediateField.map_le_iff_le_comap, maximalUnramifiedExtension_def]
  refine le_iSup₂_of_le (L.map σ) ?_ le_rfl
  obtain ⟨hfin, hu⟩ := hL
  let e := L.equivMap σ
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  have h : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hu ⟨q.asIdeal, q.2, hq⟩
  have h' := Algebra.FormallyUnramified.of_equiv (RingOfIntegers.mapAlgEquiv e)
  exact fun w ↦ Algebra.formallyUnramified_iff_forall.mp h' ⟨w.asIdeal, w.isPrime⟩

/-- Transporting the `H((z))`-algebra structure on `Ω` (coming from `k((z)) → Ω`) to an
`H((h))`-algebra structure along the inverse of the logarithm change of parameter
`horizontalLogEquiv c : H((z)) ≃ₐ[H] H((h))`. -/
@[expose] def horizontalRingHomFromGeneric {g : Ground F H} (c : CoherentGenerators g)
    (Ω : Type u) [Field Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    HorizontalField H →+* Ω :=
  ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
    (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).comp
    (horizontalLogEquiv c).symm.toRingHom

/-- Wrapper carrying the `H((z))`-algebra structure on a horizontal cover `E` via the change
of parameter `horizontalLogEquiv c : H((z)) ≃ₐ[H] H((h))` (as a dedicated 1-field structure so it
never collides with the original `H((h))`-algebra instance on `E.alg.obj`). -/
@[ext]
structure LogCoordAlg {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : Type u where
  val : E.alg.obj

/-- Equivalence between `LogCoordAlg c E` and `E.alg.obj`. -/
@[expose] def LogCoordAlg.equiv {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : LogCoordAlg c E ≃ E.alg.obj where
  toFun := LogCoordAlg.val
  invFun := LogCoordAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingLogCoordAlg {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : CommRing (LogCoordAlg c E) :=
  (LogCoordAlg.equiv c E).commRing

/-- Ring isomorphism between `LogCoordAlg c E` and `E.alg.obj`. -/
@[expose] def LogCoordAlg.ringEquiv {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : LogCoordAlg c E ≃+* E.alg.obj :=
  (LogCoordAlg.equiv c E).ringEquiv

instance instAlgebraLogCoordAlg {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) : Algebra (HorizontalField H) (LogCoordAlg c E) :=
  (((LogCoordAlg.ringEquiv c E).symm.toRingHom.comp
    (algebraMap (HorizontalField H) E.alg.obj)).comp (horizontalLogEquiv c).toRingHom).toAlgebra

section TransportFiniteEtale

private theorem finiteEtale_transport {A B S T : Type*}
    [CommRing A] [CommRing B] [CommRing S] [CommRing T] [Algebra A S]
    [Module.Finite A S] [Algebra.Etale A S] (e : B ≃+* A) (j : S ≃+* T) :
    letI : Algebra B T := (j.toRingHom.comp ((algebraMap A S).comp e.toRingHom)).toAlgebra
    Module.Finite B T ∧ Algebra.Etale B T := by
  let _ : Algebra B A := e.toRingHom.toAlgebra
  let _ : Algebra B S := ((algebraMap A S).comp e.toRingHom).toAlgebra
  let _ : Algebra B T := (j.toRingHom.comp ((algebraMap A S).comp e.toRingHom)).toAlgebra
  have : IsScalarTower B A S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e' : B ≃ₐ[B] A := AlgEquiv.ofCommutes e fun _ ↦ rfl
  have : Module.Finite B A := Module.Finite.equiv e'.toLinearEquiv
  have : Algebra.Etale B A := Algebra.Etale.of_equiv e'
  have : Module.Finite B S := Module.Finite.trans A S
  have : Algebra.Etale B S := Algebra.Etale.comp B A S
  let j' : S ≃ₐ[B] T := AlgEquiv.ofCommutes j fun _ ↦ rfl
  exact ⟨Module.Finite.equiv j'.toLinearEquiv, Algebra.Etale.of_equiv j'⟩

end TransportFiniteEtale

theorem horizontalToArithmeticGeneric_finiteEtale {g : Ground F H} (c : CoherentGenerators g)
    (E : EquivariantHorizontalCover c) :
    Module.Finite (HorizontalField H) (LogCoordAlg c E) ∧
    Algebra.Etale (HorizontalField H) (LogCoordAlg c E) :=
  finiteEtale_transport (horizontalLogEquiv c).toRingEquiv (LogCoordAlg.ringEquiv c E).symm

theorem horizontalLogEquiv_intertwines_zScale {g : Ground F H} (c : CoherentGenerators g)
    (a : Fˣ) (f : HorizontalField H) :
    horizontalLogEquiv c (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f) =
      horizontalActionEquiv c a (horizontalLogEquiv c f) := by
  obtain ⟨M⟩ := globalRelativeFormalModule c
  exact (horizontalLogEquiv_spec M).2.1 a f

/-- Paper: Complete IV.1.2.1 & IV.1.2.5, pp. 379, 382. The functor `FEt([T / D]) ⥤ FEt(𝒳_H)`
induced by the change-of-parameter isomorphism `horizontalLogEquiv c : H((z)) ≃ₐ[H] H((h))`. -/
@[expose] def horizontalToArithmeticGeneric {g : Ground F H} (c : CoherentGenerators g) :
    EquivariantHorizontalCover c ⥤ EquivariantGenericCover F H where
  obj E :=
    haveI : Module.Finite (HorizontalField H) (LogCoordAlg c E) :=
      (horizontalToArithmeticGeneric_finiteEtale c E).1
    haveI : Algebra.Etale (HorizontalField H) (LogCoordAlg c E) :=
      (horizontalToArithmeticGeneric_finiteEtale c E).2
    { alg := CommAlgCat.FiniteEtale.of (HorizontalField H) (LogCoordAlg c E)
      act := fun a ↦ ((LogCoordAlg.ringEquiv c E).trans (E.act a)).trans
        (LogCoordAlg.ringEquiv c E).symm
      act_algebraMap := fun a f ↦ by
        apply LogCoordAlg.ext
        change E.act a (algebraMap (HorizontalField H) E.alg.obj (horizontalLogEquiv c f)) =
          algebraMap (HorizontalField H) E.alg.obj
            (horizontalLogEquiv c (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) f))
        rw [E.act_algebraMap, horizontalLogEquiv_intertwines_zScale c a f]
      act_one := fun e ↦ LogCoordAlg.ext (E.act_one e.val)
      act_mul := fun a b e ↦ LogCoordAlg.ext (E.act_mul a b e.val) }
  map {E₁ E₂} u :=
    { toAlgHom :=
        { toRingHom :=
            ((LogCoordAlg.ringEquiv c E₁).symm.toRingHom.comp u.toAlgHom.toRingHom).comp
              (LogCoordAlg.ringEquiv c E₂).toRingHom
          commutes' := fun f ↦ LogCoordAlg.ext (u.toAlgHom.commutes (horizontalLogEquiv c f)) }
      comm := fun a e ↦ LogCoordAlg.ext (u.comm a e.val) }
  map_id _ := EquivariantGenericCover.Hom.ext (AlgHom.ext fun _ ↦ LogCoordAlg.ext rfl)
  map_comp _ _ := EquivariantGenericCover.Hom.ext (AlgHom.ext fun _ ↦ LogCoordAlg.ext rfl)

section CompareLogCovers

private def horizontalToArithmeticGeneric_fullyFaithful {g : Ground F H}
    (c : CoherentGenerators g) : (horizontalToArithmeticGeneric c).FullyFaithful where
  preimage {E₁ E₂} u :=
    { toAlgHom :=
        { toRingHom := ((LogCoordAlg.ringEquiv c E₁).toRingHom.comp u.toAlgHom.toRingHom).comp
            (LogCoordAlg.ringEquiv c E₂).symm.toRingHom
          commutes' := fun f ↦ by
            let e := horizontalLogEquiv c
            have hf := congrArg LogCoordAlg.val (u.toAlgHom.commutes (e.symm f))
            change
              (u.toAlgHom (LogCoordAlg.mk (algebraMap (HorizontalField H) E₂.alg.obj
                (e (e.symm f))))).val = algebraMap (HorizontalField H) E₁.alg.obj (e (e.symm f)) at hf
            rw [e.apply_symm_apply] at hf
            exact hf }
      comm := fun a x ↦ congrArg LogCoordAlg.val (u.comm a (LogCoordAlg.mk x)) }
  map_preimage _ := EquivariantGenericCover.Hom.ext (AlgHom.ext fun _ ↦ LogCoordAlg.ext rfl)
  preimage_map _ := EquivariantHorizontalCover.Hom.ext (AlgHom.ext fun _ ↦ rfl)

private theorem horizontalToArithmeticGeneric_essSurj {g : Ground F H}
    (c : CoherentGenerators g) : (horizontalToArithmeticGeneric c).EssSurj := by
  constructor
  intro E
  let e := horizontalLogEquiv c
  let S : CommAlgCat.FiniteEtale (HorizontalField H) :=
    have h := finiteEtale_transport (A := HorizontalField H) (B := HorizontalField H)
      (S := E.alg.obj) e.symm.toRingEquiv (RingEquiv.refl E.alg.obj)
    let _ : Algebra (HorizontalField H) E.alg.obj :=
      ((algebraMap (HorizontalField H) E.alg.obj).comp e.symm.toRingHom).toAlgebra
    have : Module.Finite (HorizontalField H) E.alg.obj := h.1
    have : Algebra.Etale (HorizontalField H) E.alg.obj := h.2
    CommAlgCat.FiniteEtale.of (HorizontalField H) E.alg.obj
  let D : EquivariantHorizontalCover c :=
    { alg := S
      act := E.act
      act_algebraMap := fun a f ↦ by
        change E.act a (algebraMap (HorizontalField H) E.alg.obj (e.symm f)) =
          algebraMap (HorizontalField H) E.alg.obj (e.symm (horizontalActionEquiv c a f))
        rw [E.act_algebraMap]
        apply congrArg (algebraMap (HorizontalField H) E.alg.obj)
        apply e.injective
        rw [horizontalLogEquiv_intertwines_zScale c, e.apply_symm_apply, e.apply_symm_apply]
      act_one := E.act_one
      act_mul := E.act_mul }
  let j : ((horizontalToArithmeticGeneric c).obj D).alg.obj ≃ₐ[HorizontalField H] E.alg.obj :=
    AlgEquiv.ofCommutes (LogCoordAlg.ringEquiv c D) fun f ↦
      congrArg (algebraMap (HorizontalField H) E.alg.obj) (e.symm_apply_apply f)
  refine ⟨D, ⟨⟨⟨j.symm.toAlgHom, fun _ _ ↦ rfl⟩, ⟨j.toAlgHom, fun _ _ ↦ rfl⟩, ?_, ?_⟩⟩⟩
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext j.symm_apply_apply)
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext j.apply_symm_apply)

end CompareLogCovers

/-- Paper: Complete IV.1.2.1, eq. (IV.1.2.1.1), p. 379. The actual logarithmic
change-of-parameter functor identifies equivariant horizontal covers with
equivariant arithmetic generic covers. -/
theorem horizontalToArithmeticGeneric_isEquivalence {g : Ground F H} (c : CoherentGenerators g) :
    (horizontalToArithmeticGeneric c).IsEquivalence := by
  let h := horizontalToArithmeticGeneric_fullyFaithful c
  exact ⟨h.faithful, h.full, horizontalToArithmeticGeneric_essSurj c⟩

/-- Paper: Complete IV.1.2.5, p. 382. Restriction functor `FEt(𝒳) ⥤ FEt(𝒳_K)` along
`T_K → T_H ≃ T → X`. -/
@[expose] def restrictIntegralToGeneric {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K : Type u) [Field K] [Algebra F K] [Algebra H K]
    [IsScalarTower F H K] :
    EquivariantFiniteEtaleCover M ⥤ EquivariantGenericCover F K :=
  restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c ⋙ genericCoverBaseChange F H K

/-- Canonical natural isomorphism identifying the horizontal geometric fibre functor on `FEt(𝒳)`
with the pullback of the generic fibre functor on `FEt(𝒳_H)` along `z = ℓ(h)`. -/
@[expose] def horizontalToGenericFiberIso {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    horizontalFiberFunctor M Ω ≅
      (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) ⋙
        genericFiberFunctor F H H Ω :=
  NatIso.ofComponents
    (fun Y ↦ FintypeCat.equivEquivIso
      { toFun := fun f ↦
          let f' : @AlgHom (HorizontalField H) (((restrictToHorizontal M).obj Y).alg.obj) Ω
              _ _ _ _ ((horizontalRingHomFromGeneric c Ω).toAlgebra) := f
          mkAlgHomWith
            (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
              (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra)
            ((algHomWith_toRingHom _ f').comp
              (LogCoordAlg.ringEquiv c ((restrictToHorizontal M).obj Y)).toRingHom)
            (fun x ↦ by
              change algHomWith_toRingHom _ f'
                  (algebraMap (HorizontalField H) (((restrictToHorizontal M).obj Y).alg.obj)
                    (horizontalLogEquiv c x)) =
                algebraMap (HorizontalField (AlgebraicClosure H)) Ω
                  (HorizontalField.map (algebraMap H (AlgebraicClosure H)) x)
              rw [algHomWith_commutes _ f']
              change algebraMap (HorizontalField (AlgebraicClosure H)) Ω
                  (HorizontalField.map (algebraMap H (AlgebraicClosure H))
                    ((horizontalLogEquiv c).symm (horizontalLogEquiv c x))) = _
              rw [(horizontalLogEquiv c).symm_apply_apply])
        invFun := fun f ↦
          let f' : @AlgHom (HorizontalField H) (LogCoordAlg c ((restrictToHorizontal M).obj Y)) Ω
              _ _ _ _ (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
                (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra) := f
          mkAlgHomWith
            ((horizontalRingHomFromGeneric c Ω).toAlgebra)
            ((algHomWith_toRingHom _ f').comp
              (LogCoordAlg.ringEquiv c ((restrictToHorizontal M).obj Y)).symm.toRingHom)
            (fun x ↦ by
              have hc := algHomWith_commutes _ f' ((horizontalLogEquiv c).symm x)
              change algHomWith_toRingHom _ f' (LogCoordAlg.mk
                  (algebraMap (HorizontalField H) (((restrictToHorizontal M).obj Y).alg.obj)
                    (horizontalLogEquiv c ((horizontalLogEquiv c).symm x)))) =
                algebraMap (HorizontalField (AlgebraicClosure H)) Ω
                  (HorizontalField.map (algebraMap H (AlgebraicClosure H))
                    ((horizontalLogEquiv c).symm x)) at hc
              rw [(horizontalLogEquiv c).apply_symm_apply] at hc
              exact hc)
        left_inv := fun _ ↦
          algHomWith_ext ((horizontalRingHomFromGeneric c Ω).toAlgebra) fun _ ↦ rfl
        right_inv := fun _ ↦
          algHomWith_ext
            (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
              (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra)
            fun _ ↦ rfl })
    (fun _ ↦ by
      ext f
      exact algHomWith_ext
        (((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
          (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra)
        fun _ ↦ rfl)

section FiberAutTopology

open scoped PreGaloisCategory

private theorem continuous_aut_of_whisker {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {P : C ⥤ FintypeCat.{u}} {Q : D ⥤ FintypeCat.{u}} (α : P ≅ L ⋙ Q) :
    Continuous (fun γ : Aut Q ↦ Aut.of (α ≪≫ Functor.isoWhiskerLeft L γ.asIso ≪≫ α.symm)) := by
  rw [Topology.IsInducing.continuous_iff (PreGaloisCategory.autEmbedding_isClosedEmbedding P).isInducing,
    continuous_pi_iff]
  intro Y
  let k : Aut (Q.obj (L.obj Y)) → Aut (P.obj Y) :=
    fun σ ↦ Aut.of (α.app Y ≪≫ σ.asIso ≪≫ (α.app Y).symm)
  exact (continuous_of_discreteTopology (f := k)).comp
    ((continuous_apply (L.obj Y)).comp
      (continuous_induced_dom : Continuous (PreGaloisCategory.autEmbedding Q)))

end FiberAutTopology

theorem genericToIntegralPi_continuous {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K Ω : Type u) [Field K] [Algebra F K] [Algebra H K]
    [IsScalarTower F H K] [Algebra K (AlgebraicClosure H)]
    [IsScalarTower H K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    let α := horizontalToGenericFiberIso M Ω
    Continuous (fun γ : Aut (genericFiberFunctor F H K Ω) ↦
      let γH : Aut (genericFiberFunctor F H H Ω) := genericPiMap F H H K Ω γ
      Aut.of (α ≪≫
        Functor.isoWhiskerLeft (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) γH.asIso ≪≫
        α.symm)) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  exact (continuous_aut_of_whisker _ (horizontalToGenericFiberIso M Ω)).comp
    (genericPiMap F H H K Ω).continuous_toFun

/-- Paper: Complete IV.1.2.5, eq. (IV.1.2.5.1), p. 382. The natural continuous homomorphism
`Π_K → π₁^ét(𝒳)` induced by restricting integral covers of `𝒳` to `𝒳_K` along `T_K → T_H ≃ T → X`. -/
@[expose] def genericToIntegralPi {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (K Ω : Type u) [Field K] [Algebra F K] [Algebra H K]
    [IsScalarTower F H K] [Algebra K (AlgebraicClosure H)]
    [IsScalarTower H K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    Aut (genericFiberFunctor F H K Ω) →ₜ* Aut (horizontalFiberFunctor M Ω) where
  toFun γ :=
    let α := horizontalToGenericFiberIso M Ω
    let γH : Aut (genericFiberFunctor F H H Ω) := genericPiMap F H H K Ω γ
    Aut.of (α ≪≫
      Functor.isoWhiskerLeft (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) γH.asIso ≪≫
      α.symm)
  map_one' := by
    let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    ext Y x
    change ((horizontalToGenericFiberIso M Ω).hom.app Y ≫
      ((genericPiMap F H H K Ω 1).asIso.hom.app _ ≫
        (horizontalToGenericFiberIso M Ω).inv.app Y)) x = x
    rw [map_one]
    simp
  map_mul' γ₁ γ₂ := by
    let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    ext Y x
    change ((horizontalToGenericFiberIso M Ω).hom.app Y ≫
      ((genericPiMap F H H K Ω (γ₁ * γ₂)).asIso.hom.app _ ≫
        (horizontalToGenericFiberIso M Ω).inv.app Y)) x = _
    rw [map_mul]
    simp
  continuous_toFun := genericToIntegralPi_continuous M K Ω

section IntegralCoefficientAction

-- Keep the evaluation formula in the proof of the unramified comparison.
-- The abstract isomorphism in PerfectedDisc forgets the chosen embedding into Ω.
local notation "Hb" => AlgebraicClosure H

private theorem ggf329_etale_of_unramified (L : IntermediateField H Hb)
    (hL : IsFiniteUnramifiedSubextension H L) :
    Module.Finite (𝓞 H) (𝓞 L) ∧ Algebra.Etale (𝓞 H) (𝓞 L) := by
  obtain ⟨hfin, hu⟩ := hL
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  have hf : Module.Finite (𝓞 H) (𝓞 L) := inferInstance
  have hun : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.formallyUnramified_iff_forall.mpr fun q ↦ by
      by_cases hq : q.asIdeal = ⊥
      · rw [show q = ⟨⊥, hq ▸ q.2⟩ from PrimeSpectrum.ext hq]
        exact Algebra.isUnramifiedAt_bot
      · exact hu ⟨q.asIdeal, q.2, hq⟩
  have hfp : Algebra.FinitePresentation (𝓞 H) (𝓞 L) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨hf, Algebra.Etale.of_formallyUnramified_of_flat⟩

private theorem ggf329_mem_adjoin (C : Subalgebra (𝓞 H) Hb) (x : Hb)
    (hx : x ∈ Algebra.adjoin H (C : Set Hb)) :
    ∃ b : 𝓞 H, b ≠ 0 ∧ algebraMap (𝓞 H) Hb b * x ∈ C := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rwa [map_one, one_mul]⟩
  | algebraMap r =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) r
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb1 : algebraMap (𝓞 H) H b ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr hb0
    refine ⟨b, hb0, ?_⟩
    rw [IsScalarTower.algebraMap_apply (𝓞 H) H Hb b, ← map_mul, mul_div_cancel₀ _ hb1,
      ← IsScalarTower.algebraMap_apply]
    exact C.algebraMap_mem a
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hx⟩ := hx
    obtain ⟨c, hc, hy⟩ := hy
    refine ⟨b * c, mul_ne_zero hb hc, ?_⟩
    have h : algebraMap (𝓞 H) Hb (b * c) * (x + y) =
        algebraMap (𝓞 H) Hb c * (algebraMap (𝓞 H) Hb b * x) +
          algebraMap (𝓞 H) Hb b * (algebraMap (𝓞 H) Hb c * y) := by rw [map_mul]; ring
    rw [h]
    exact C.add_mem (C.mul_mem (C.algebraMap_mem c) hx) (C.mul_mem (C.algebraMap_mem b) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, hx⟩ := hx
    obtain ⟨c, hc, hy⟩ := hy
    refine ⟨b * c, mul_ne_zero hb hc, ?_⟩
    rw [map_mul, mul_mul_mul_comm]
    exact C.mul_mem hx hy

private theorem ggf329_integer_mem (C : Subalgebra (𝓞 H) Hb) [IsDedekindDomain C]
    (L : IntermediateField H Hb) (hadj : ∀ x ∈ L, x ∈ Algebra.adjoin H (C : Set Hb))
    (x : 𝓞 L) : x.1.1 ∈ C := by
  obtain ⟨b, hb, hbx⟩ := ggf329_mem_adjoin C (x.1.1) (hadj _ x.1.2)
  have hinj : Function.Injective (algebraMap C Hb) := Subtype.val_injective
  let m : FractionRing C →+* Hb := IsFractionRing.lift (A := C) (g := algebraMap C Hb) hinj
  have hm : ∀ c : C, m (algebraMap C (FractionRing C) c) = c.1 := fun c ↦
    IsFractionRing.lift_algebraMap hinj c
  let y : FractionRing C := algebraMap C _ ⟨_, hbx⟩ / algebraMap C _ (algebraMap (𝓞 H) C b)
  have hbH : algebraMap (𝓞 H) Hb b ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 H) H Hb]
    exact (map_ne_zero _).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mpr hb)
  have hy : m y = x.1.1 := by
    rw [map_div₀, hm, hm]
    exact mul_div_cancel_left₀ _ hbH
  have hyi : IsIntegral C y := by
    obtain ⟨p, hp, hpx⟩ := (x.2 : IsIntegral ℤ x.1)
    refine ⟨p.map (Int.castRingHom C), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    refine m.injective ?_
    rw [map_zero, Polynomial.hom_eval₂, hy]
    have h := congrArg (algebraMap L Hb) hpx
    rw [map_zero, Polynomial.hom_eval₂] at h
    rw [← h]
    congr 1
    exact RingHom.ext_int _ _
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hyi
  have h : c.1 = x.1.1 := by rw [← hm, hc, hy]
  rw [← h]
  exact c.2

private theorem ggf329_adjoin_finite {E : Type*} [CommRing E] [Algebra (𝓞 H) E]
    [Module.Finite (𝓞 H) E] (φ : E →ₐ[𝓞 H] Hb)
    (hintB : ∀ e, IsIntegral (𝓞 H) (φ e)) :
    FiniteDimensional H (IntermediateField.adjoin H (Set.range φ)) := by
  let L := IntermediateField.adjoin H (Set.range φ)
  have hint : ∀ x ∈ Set.range φ, IsIntegral H x := by
    rintro _ ⟨e, rfl⟩
    exact (hintB e).tower_top
  have hLf : FiniteDimensional H L := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := 𝓞 H) (M := E))
    have hL2 : L = IntermediateField.adjoin H (φ '' (s : Set E)) := by
      refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
        (IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _))
      rintro _ ⟨e, rfl⟩
      have he : e ∈ Submodule.span (𝓞 H) (s : Set E) := hs ▸ Submodule.mem_top
      induction he using Submodule.span_induction with
      | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [Algebra.smul_def, map_mul, φ.commutes, IsScalarTower.algebraMap_apply (𝓞 H) H Hb]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) hx
    rw [hL2]
    have : Finite (φ '' (s : Set E)) := (s.finite_toSet.image φ).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x hx ↦
      hint x (Set.image_subset_range _ _ hx)
  exact hLf

private theorem ggf329_unramified_adjoin {E : Type*} [CommRing E] [Algebra (𝓞 H) E]
    [Module.Finite (𝓞 H) E] [Algebra.FormallyUnramified (𝓞 H) E] (φ : E →ₐ[𝓞 H] Hb) :
    IsFiniteUnramifiedSubextension H (IntermediateField.adjoin H (Set.range φ)) := by
  set L := IntermediateField.adjoin H (Set.range φ) with hLdef
  let C : Subalgebra (𝓞 H) Hb := φ.range
  have hCf : Module.Finite (𝓞 H) C :=
    Module.Finite.of_surjective φ.rangeRestrict.toLinearMap φ.rangeRestrict_surjective
  have hCu : Algebra.FormallyUnramified (𝓞 H) C :=
    Algebra.FormallyUnramified.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hCd : IsDedekindDomain C := IsDedekindDomain.of_formallyUnramified (𝓞 H) C
  have hintB : ∀ e, IsIntegral (𝓞 H) (φ e) := fun e ↦
    (Algebra.IsIntegral.isIntegral (R := 𝓞 H) e).map φ
  have hLf : FiniteDimensional H L := ggf329_adjoin_finite φ hintB
  have hadj : ∀ x ∈ L, x ∈ Algebra.adjoin H (C : Set Hb) := fun x hx ↦ by
    have h := IntermediateField.adjoin_toSubalgebra (F := H) (Set.range φ)
    have hx' : x ∈ L.toSubalgebra := hx
    rw [hLdef, h] at hx'
    exact hx'
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  refine ⟨hLf, ?_⟩
  have hCint : ∀ c : C, IsIntegral ℤ c.1 := by
    rintro ⟨_, ⟨e, rfl⟩⟩
    exact isIntegral_trans (R := ℤ) (A := 𝓞 H) _ (hintB e)
  let j : C →ₐ[𝓞 H] 𝓞 L :=
    { toFun := fun c ↦ ⟨⟨c.1, IntermediateField.subset_adjoin _ _ c.2⟩,
        (isIntegral_algHom_iff (L.val.restrictScalars ℤ) L.val.injective).mp (hCint c)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hj : Function.Surjective j := by
    intro x
    exact ⟨⟨x.1.1, ggf329_integer_mem C L hadj x⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hfu : Algebra.FormallyUnramified (𝓞 H) (𝓞 L) :=
    Algebra.FormallyUnramified.of_surjective j hj
  exact fun w ↦ Algebra.formallyUnramified_iff_forall.mp hfu ⟨w.asIdeal, w.isPrime⟩

/-- inclusion of the integers of a subextension -/
private def ggf329_incl (L : IntermediateField H Hb) : 𝓞 L →ₐ[𝓞 H] Hb :=
  { (algebraMap L Hb).comp (algebraMap (𝓞 L) L) with commutes' := fun _ ↦ rfl }

private theorem ggf329_adjoin_incl (L : IntermediateField H Hb) [FiniteDimensional H L] :
    IntermediateField.adjoin H (Set.range (ggf329_incl L)) = L := by
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨e, rfl⟩
    exact e.1.2
  · obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (⟨x, hx⟩ : L)
    have h : x = ggf329_incl L a / ggf329_incl L b := by
      have := congrArg (algebraMap L Hb) hab
      rw [map_div₀] at this
      exact this.symm
    rw [h]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)

private theorem ggf329_unramified_sup (L₁ L₂ : IntermediateField H Hb)
    (h₁ : IsFiniteUnramifiedSubextension H L₁) (h₂ : IsFiniteUnramifiedSubextension H L₂) :
    IsFiniteUnramifiedSubextension H (L₁ ⊔ L₂) := by
  obtain ⟨_, _⟩ := ggf329_etale_of_unramified L₁ h₁
  obtain ⟨_, _⟩ := ggf329_etale_of_unramified L₂ h₂
  have := h₁.1
  have := h₂.1
  let φ : 𝓞 L₁ ⊗[𝓞 H] 𝓞 L₂ →ₐ[𝓞 H] Hb :=
    Algebra.TensorProduct.lift (ggf329_incl L₁) (ggf329_incl L₂) fun _ _ ↦ Commute.all _ _
  have : Algebra.Etale (𝓞 H) (𝓞 L₁ ⊗[𝓞 H] 𝓞 L₂) := Algebra.Etale.comp _ (𝓞 L₁) _
  have h := ggf329_unramified_adjoin φ
  have hφ : IntermediateField.adjoin H (Set.range φ) = L₁ ⊔ L₂ := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) (sup_le ?_ ?_)
    · rintro _ ⟨e, rfl⟩
      induction e using TensorProduct.inductionOn with
      | tmul x y =>
        rw [Algebra.TensorProduct.lift_tmul]
        exact mul_mem (le_sup_left (a := L₁) x.1.2) (le_sup_right (b := L₂) y.1.2)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · refine (ggf329_adjoin_incl L₁).ge.trans (IntermediateField.adjoin.mono _ _ _ ?_)
      rintro _ ⟨x, rfl⟩
      exact ⟨x ⊗ₜ 1, by rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]⟩
    · refine (ggf329_adjoin_incl L₂).ge.trans (IntermediateField.adjoin.mono _ _ _ ?_)
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ x, by rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]⟩
  rwa [hφ] at h

private theorem ggf329_unramified_bot :
    IsFiniteUnramifiedSubextension H (⊥ : IntermediateField H Hb) := by
  have h := ggf329_unramified_adjoin (Algebra.ofId (𝓞 H) Hb)
  have hb : IntermediateField.adjoin H (Set.range (Algebra.ofId (𝓞 H) Hb)) = ⊥ := by
    refine le_bot_iff.mp (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro _ ⟨e, rfl⟩
    change algebraMap (𝓞 H) Hb e ∈ _
    rw [IsScalarTower.algebraMap_apply (𝓞 H) H Hb]
    exact IntermediateField.algebraMap_mem _ _
  rwa [hb] at h

private theorem ggf329_le_maximalUnramified (L : IntermediateField H Hb)
    (hL : IsFiniteUnramifiedSubextension H L) : L ≤ maximalUnramifiedExtension H := by
  rw [maximalUnramifiedExtension_def]
  exact le_iSup₂_of_le L hL le_rfl

open scoped PreGaloisCategory

private theorem ggf329_exists_factor (L : IntermediateField H Hb) {A : Type*} [CommRing A]
    [Algebra (𝓞 H) A] [Algebra.IsIntegral (𝓞 H) A] (χ : A →ₐ[𝓞 H] Hb) (h : ∀ a, χ a ∈ L) :
    ∃ χ' : A →ₐ[𝓞 H] 𝓞 L, (ggf329_incl L).comp χ' = χ := by
  have hint : ∀ a, IsIntegral ℤ (χ a) := fun a ↦
    isIntegral_trans (R := ℤ) (A := 𝓞 H) _ ((Algebra.IsIntegral.isIntegral (R := 𝓞 H) a).map χ)
  refine ⟨{ toFun := fun a ↦ ⟨⟨χ a, h a⟩,
              (isIntegral_algHom_iff (L.val.restrictScalars ℤ) L.val.injective).mp (hint a)⟩
            map_one' := Subtype.ext (Subtype.ext (map_one χ))
            map_mul' := fun a b ↦ Subtype.ext (Subtype.ext (map_mul χ a b))
            map_zero' := Subtype.ext (Subtype.ext (map_zero χ))
            map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add χ a b))
            commutes' := fun b ↦ Subtype.ext (Subtype.ext (χ.commutes b)) }, ?_⟩
  exact AlgHom.ext fun a ↦ rfl

private theorem ggf329_exists_extend (L : IntermediateField H Hb) [FiniteDimensional H L]
    (ψ : 𝓞 L →ₐ[𝓞 H] Hb) : ∃ γ : Gal(Hb/H), ∀ x, γ (ggf329_incl L x) = ψ x := by
  let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hk : RingHom.ker ψ.toRingHom = ⊥ := by
      refine Ideal.eq_bot_of_under_eq_bot (R := 𝓞 H) ((Submodule.eq_bot_iff _).mpr fun b hb ↦ ?_)
      have hb' : ψ (algebraMap (𝓞 H) (𝓞 L) b) = 0 := hb
      rw [ψ.commutes, IsScalarTower.algebraMap_apply (𝓞 H) H Hb] at hb'
      exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 H) H)).mp
        ((map_eq_zero _).mp hb')
    have : x ∈ RingHom.ker ψ.toRingHom := hx
    rwa [hk] at this
  let ψ₀ : L →+* Hb := IsFractionRing.lift (A := 𝓞 L) (g := ψ.toRingHom) hinj
  have hψ₀ : ∀ x : 𝓞 L, ψ₀ (algebraMap (𝓞 L) L x) = ψ x := fun x ↦
    IsFractionRing.lift_algebraMap hinj x
  have hcomm : ψ₀.comp (algebraMap H L) = algebraMap H Hb := by
    refine IsLocalization.ringHom_ext (𝓞 H)⁰ (RingHom.ext fun b ↦ ?_)
    change ψ₀ (algebraMap H L (algebraMap (𝓞 H) H b)) = algebraMap H Hb (algebraMap (𝓞 H) H b)
    rw [← IsScalarTower.algebraMap_apply (𝓞 H) H Hb, ← ψ.commutes b, ← hψ₀]
    rfl
  let ψ₁ : L →ₐ[H] Hb := { ψ₀ with commutes' := fun h ↦ RingHom.congr_fun hcomm h }
  obtain ⟨γ, hγ⟩ := IntermediateField.exists_algHom_of_splits (F := H) (E := Hb) (K := Hb)
    (fun s ↦ ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) ψ₁
  refine ⟨AlgEquiv.ofBijective γ (Algebra.IsAlgebraic.algHom_bijective γ), fun x ↦ ?_⟩
  exact (AlgHom.congr_fun hγ (algebraMap (𝓞 L) L x)).trans (hψ₀ x)

private theorem ggf329_exists_bound (A : CommAlgCat.FiniteEtale.{u} (𝓞 H)) :
    ∃ L : IntermediateField H Hb, IsFiniteUnramifiedSubextension H L ∧
      ∀ (ψ : A.obj →ₐ[𝓞 H] Hb) (a : A.obj), ψ a ∈ L := by
  classical
  have : Finite (A.obj →ₐ[𝓞 H] Hb) := inferInstance
  have key : ∀ s : Finset (A.obj →ₐ[𝓞 H] Hb), ∃ L : IntermediateField H Hb,
      IsFiniteUnramifiedSubextension H L ∧ ∀ ψ ∈ s, ∀ a : A.obj, ψ a ∈ L := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, ggf329_unramified_bot, fun ψ hψ ↦ absurd hψ (Finset.notMem_empty ψ)⟩
    | insert ψ s _ ih =>
      obtain ⟨L, hL, h⟩ := ih
      refine ⟨_, ggf329_unramified_sup _ L (ggf329_unramified_adjoin ψ) hL, fun ψ' hψ' a ↦ ?_⟩
      rcases Finset.mem_insert.mp hψ' with rfl | h'
      · exact le_sup_left (a := IntermediateField.adjoin H (Set.range ψ'))
          (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      · exact le_sup_right (b := L) (h ψ' h' a)
  obtain ⟨L, hL, h⟩ := key (Set.toFinite Set.univ).toFinset
  exact ⟨L, hL, fun ψ a ↦ h ψ ((Set.toFinite Set.univ).mem_toFinset.mpr trivial) a⟩

private theorem ggf329_exists_bound_finset (s : Finset (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ) :
    ∃ L : IntermediateField H Hb, IsFiniteUnramifiedSubextension H L ∧
      ∀ A ∈ s, ∀ (ψ : A.unop.obj →ₐ[𝓞 H] Hb) (a : A.unop.obj), ψ a ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, ggf329_unramified_bot, fun A hA ↦ absurd hA (Finset.notMem_empty A)⟩
  | insert A s _ ih =>
    obtain ⟨L, hL, h⟩ := ih
    obtain ⟨L', hL', h'⟩ := ggf329_exists_bound A.unop
    refine ⟨_, ggf329_unramified_sup L' L hL' hL, fun A' hA' ψ a ↦ ?_⟩
    rcases Finset.mem_insert.mp hA' with rfl | hm
    · exact le_sup_left (a := L') (h' ψ a)
    · exact le_sup_right (b := L) (h A' hm ψ a)

variable (Ω : Type u) [Field Ω] [Algebra (𝓞 H) Ω]

private def ggf329_ev (α : Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω))
    (A : CommAlgCat.FiniteEtale.{u} (𝓞 H)) (φ : A.obj →ₐ[𝓞 H] Ω) : A.obj →ₐ[𝓞 H] Ω :=
  (α.asIso.hom.app (op A)) φ

private theorem ggf329_ev_ext {α β : Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω)}
    (h : ∀ A φ, ggf329_ev Ω α A φ = ggf329_ev Ω β A φ) : α = β := by
  refine Aut.ext (Iso.ext (NatTrans.ext (funext fun A ↦ FintypeCat.hom_ext _ _ fun φ ↦ ?_)))
  exact h A.unop φ

private theorem ggf329_ev_comp (α : Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω))
    {A C : CommAlgCat.FiniteEtale.{u} (𝓞 H)} (f : A.obj →ₐ[𝓞 H] C.obj)
    (φ : C.obj →ₐ[𝓞 H] Ω) :
    ggf329_ev Ω α A (φ.comp f) = (ggf329_ev Ω α C φ).comp f := by
  let f' : A ⟶ C := ObjectProperty.homMk (CommAlgCat.ofHom f)
  exact ConcreteCategory.congr_hom (α.asIso.hom.naturality f'.op) φ

variable [Algebra H Ω] [IsScalarTower (𝓞 H) H Ω] (ι : AlgebraicClosure H →ₐ[H] Ω)

private theorem ggf329_lift_bijective (A : CommAlgCat.FiniteEtale.{u} (𝓞 H)) :
    Function.Bijective fun ψ : A.obj →ₐ[𝓞 H] Hb ↦ (ι.restrictScalars (𝓞 H)).comp ψ := by
  constructor
  · intro ψ₁ ψ₂ h
    exact AlgHom.ext fun a ↦ ι.injective (AlgHom.congr_fun h a)
  · intro φ
    have hmem : ∀ a, φ a ∈ (ι.restrictScalars (𝓞 H)).range := by
      intro a
      have hi : IsIntegral H (φ a) :=
        ((Algebra.IsIntegral.isIntegral (R := 𝓞 H) a).map φ).tower_top
      have h := Polynomial.Splits.image_rootSet
        (IsAlgClosed.splits ((minpoly H (φ a)).map (algebraMap H Hb))) ι
      have hr : φ a ∈ (minpoly H (φ a)).rootSet Ω :=
        (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hi)).mpr (minpoly.aeval _ _)
      rw [← h] at hr
      obtain ⟨y, _, hy⟩ := hr
      exact ⟨y, hy⟩
    let e := AlgEquiv.ofInjective (ι.restrictScalars (𝓞 H)) ι.injective
    refine ⟨e.symm.toAlgHom.comp (φ.codRestrict _ hmem), AlgHom.ext fun a ↦ ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨φ a, hmem a⟩)

private def ggf329_act (γ : Gal(Hb/H)) (A : CommAlgCat.FiniteEtale.{u} (𝓞 H)) :
    (A.obj →ₐ[𝓞 H] Ω) ≃ (A.obj →ₐ[𝓞 H] Ω) :=
  (Equiv.ofBijective _ (ggf329_lift_bijective Ω ι A)).symm.trans <|
    (Equiv.mk (fun ψ : A.obj →ₐ[𝓞 H] Hb ↦ (γ.toAlgHom.restrictScalars (𝓞 H)).comp ψ)
      (fun ψ ↦ (γ.symm.toAlgHom.restrictScalars (𝓞 H)).comp ψ)
      (fun ψ ↦ AlgHom.ext fun a ↦ γ.symm_apply_apply (ψ a))
      (fun ψ ↦ AlgHom.ext fun a ↦ γ.apply_symm_apply (ψ a))).trans <|
    Equiv.ofBijective _ (ggf329_lift_bijective Ω ι A)

private theorem ggf329_act_comp (γ : Gal(Hb/H)) (A : CommAlgCat.FiniteEtale.{u} (𝓞 H))
    (ψ : A.obj →ₐ[𝓞 H] Hb) :
    ggf329_act Ω ι γ A ((ι.restrictScalars (𝓞 H)).comp ψ) =
      (ι.restrictScalars (𝓞 H)).comp ((γ.toAlgHom.restrictScalars (𝓞 H)).comp ψ) := by
  have h : (Equiv.ofBijective _ (ggf329_lift_bijective Ω ι A)).symm
      ((ι.restrictScalars (𝓞 H)).comp ψ) = ψ :=
    (Equiv.ofBijective _ (ggf329_lift_bijective Ω ι A)).symm_apply_apply ψ
  exact congrArg (fun χ : A.obj →ₐ[𝓞 H] Hb ↦
    (ι.restrictScalars (𝓞 H)).comp ((γ.toAlgHom.restrictScalars (𝓞 H)).comp χ)) h

private def ggf329_toAut : Gal(Hb/H) →* Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω) :=
  MonoidHom.mk' (fun γ ↦ Aut.of (NatIso.ofComponents
    (fun A ↦ FintypeCat.equivEquivIso (ggf329_act Ω ι γ A.unop))
    (fun {A C} f ↦ FintypeCat.hom_ext _ _ fun φ ↦ by
      obtain ⟨ψ, rfl⟩ := (ggf329_lift_bijective Ω ι A.unop).2 φ
      exact (ggf329_act_comp Ω ι γ C.unop (ψ.comp f.unop.hom.hom)).trans
        (congrArg (fun χ : A.unop.obj →ₐ[𝓞 H] Ω ↦ χ.comp f.unop.hom.hom)
          (ggf329_act_comp Ω ι γ A.unop ψ).symm))))
    fun γ δ ↦ ggf329_ev_ext Ω fun A φ ↦ by
      obtain ⟨ψ, rfl⟩ := (ggf329_lift_bijective Ω ι A).2 φ
      refine (ggf329_act_comp Ω ι (γ * δ) A ψ).trans ?_
      exact ((congrArg (ggf329_act Ω ι γ A) (ggf329_act_comp Ω ι δ A ψ)).trans
        (ggf329_act_comp Ω ι γ A _)).symm

private theorem ggf329_ev_toAut (γ : Gal(Hb/H)) (A : CommAlgCat.FiniteEtale.{u} (𝓞 H))
    (ψ : A.obj →ₐ[𝓞 H] Hb) :
    ggf329_ev Ω (ggf329_toAut Ω ι γ) A ((ι.restrictScalars (𝓞 H)).comp ψ) =
      (ι.restrictScalars (𝓞 H)).comp ((γ.toAlgHom.restrictScalars (𝓞 H)).comp ψ) :=
  ggf329_act_comp Ω ι γ A ψ

private theorem ggf329_embedding_eq_iff (α β : Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω))
    (A : CommAlgCat.FiniteEtale.{u} (𝓞 H)) :
    PreGaloisCategory.autEmbedding _ α (op A) = PreGaloisCategory.autEmbedding _ β (op A) ↔
      ∀ φ, ggf329_ev Ω α A φ = ggf329_ev Ω β A φ := by
  constructor
  · intro h φ
    exact ConcreteCategory.congr_hom (congrArg
      (fun σ : Aut ((CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω).obj (op A)) ↦ σ.asIso.hom) h) φ
  · intro h
    exact Aut.ext (Iso.ext (FintypeCat.hom_ext _ _ h))

private theorem ggf329_continuous_toAut : Continuous (ggf329_toAut Ω ι) := by
  refine continuous_induced_rng.mpr (continuous_pi fun A ↦ ?_)
  let g : Gal(Hb/H) →* Aut ((CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω).obj A) :=
    (Pi.evalMonoidHom _ A).comp ((PreGaloisCategory.autEmbedding _).comp (ggf329_toAut Ω ι))
  obtain ⟨L, hL, h⟩ := ggf329_exists_bound A.unop
  have := hL.1
  have hg : ∀ γ ∈ L.fixingSubgroup, g γ = 1 := by
    intro γ hγ
    rw [← map_one g]
    refine (ggf329_embedding_eq_iff Ω (ggf329_toAut Ω ι γ) (ggf329_toAut Ω ι 1) A.unop).mpr fun φ ↦ ?_
    obtain ⟨ψ, rfl⟩ := (ggf329_lift_bijective Ω ι A.unop).2 φ
    refine (ggf329_ev_toAut Ω ι γ A.unop ψ).trans (Eq.trans ?_ (ggf329_ev_toAut Ω ι 1 A.unop ψ).symm)
    refine congrArg _ (AlgHom.ext fun a ↦ ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff L γ).mp hγ (ψ a) (h ψ a)
  have hc : ContinuousAt g 1 := by
    refine (continuousAt_const (y := (1 : Aut _))).congr ?_
    filter_upwards [(IntermediateField.fixingSubgroup_isOpen L).mem_nhds
      (one_mem L.fixingSubgroup)] with γ hγ
    exact (hg γ hγ).symm
  exact continuous_of_continuousAt_one g hc

private theorem ggf329_toAut_surjective : Function.Surjective (ggf329_toAut Ω ι) := by
  intro α
  let t : (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ → Set Gal(Hb/H) := fun A ↦
    {γ | PreGaloisCategory.autEmbedding _ (ggf329_toAut Ω ι γ) A =
      PreGaloisCategory.autEmbedding _ α A}
  have hclosed : ∀ A, IsClosed (t A) := fun A ↦
    (isClosed_discrete {PreGaloisCategory.autEmbedding _ α A}).preimage
      ((continuous_apply A).comp (continuous_induced_dom.comp (ggf329_continuous_toAut Ω ι)))
  have hne : ∀ s : Finset (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ, (⋂ A ∈ s, t A).Nonempty := by
    intro s
    obtain ⟨L, hL, hs⟩ := ggf329_exists_bound_finset s
    obtain ⟨_, _⟩ := ggf329_etale_of_unramified L hL
    have := hL.1
    let C := CommAlgCat.FiniteEtale.of (𝓞 H) (𝓞 L)
    obtain ⟨ψ, hψ⟩ := (ggf329_lift_bijective Ω ι C).2
      (ggf329_ev Ω α C ((ι.restrictScalars (𝓞 H)).comp (ggf329_incl L)))
    obtain ⟨γ, hγ⟩ := ggf329_exists_extend L ψ
    refine ⟨γ, Set.mem_iInter₂.mpr fun A hA ↦ ?_⟩
    refine (ggf329_embedding_eq_iff Ω (ggf329_toAut Ω ι γ) α A.unop).mpr fun φ ↦ ?_
    obtain ⟨χ, rfl⟩ := (ggf329_lift_bijective Ω ι A.unop).2 φ
    obtain ⟨χ', rfl⟩ := ggf329_exists_factor L χ (hs A hA χ)
    refine (ggf329_ev_toAut Ω ι γ A.unop _).trans ?_
    refine Eq.trans ?_ (ggf329_ev_comp Ω α (A := A.unop) (C := C) χ'
      ((ι.restrictScalars (𝓞 H)).comp (ggf329_incl L))).symm
    rw [← hψ]
    exact AlgHom.ext fun a ↦ congrArg ι (hγ (χ' a))
  obtain ⟨γ, hγ⟩ := CompactSpace.iInter_nonempty hclosed hne
  refine ⟨γ, ggf329_ev_ext Ω fun A ↦ ?_⟩
  exact (ggf329_embedding_eq_iff Ω _ α A).mp (Set.mem_iInter.mp hγ (op A))

private theorem ggf329_ker_toAut :
    (ggf329_toAut Ω ι).ker = (maximalUnramifiedExtension H).fixingSubgroup := by
  ext γ
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have hL : ∀ L : IntermediateField H Hb, IsFiniteUnramifiedSubextension H L →
        L ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
      intro L hL
      obtain ⟨_, _⟩ := ggf329_etale_of_unramified L hL
      have := hL.1
      rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le,
        IntermediateField.mem_fixingSubgroup_iff]
      let C := CommAlgCat.FiniteEtale.of (𝓞 H) (𝓞 L)
      have hC := (ggf329_ev_toAut Ω ι γ C (ggf329_incl L)).symm.trans
        ((congrArg (fun α ↦ ggf329_ev Ω α C ((ι.restrictScalars (𝓞 H)).comp (ggf329_incl L)))
          (h.trans (map_one (ggf329_toAut Ω ι)).symm)).trans (ggf329_ev_toAut Ω ι 1 C (ggf329_incl L)))
      have hfix : ∀ x : 𝓞 L, γ (ggf329_incl L x) = ggf329_incl L x := fun x ↦
        ι.injective (AlgHom.congr_fun hC x)
      let _ : NumberField L := { to_finiteDimensional := Module.Finite.trans H L }
      intro x hx
      obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (⟨x, hx⟩ : L)
      have hx' : x = ggf329_incl L a / ggf329_incl L b := by
        have := congrArg (algebraMap L Hb) hab
        rw [map_div₀] at this
        exact this.symm
      rw [hx', map_div₀, hfix, hfix]
    have hU : maximalUnramifiedExtension H ≤
        IntermediateField.fixedField (Subgroup.zpowers γ) := by
      rw [maximalUnramifiedExtension_def]
      exact iSup₂_le hL
    rwa [IntermediateField.le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le] at hU
  · intro h
    rw [IntermediateField.mem_fixingSubgroup_iff] at h
    rw [← map_one (ggf329_toAut Ω ι)]
    refine ggf329_ev_ext Ω fun A φ ↦ ?_
    obtain ⟨ψ, rfl⟩ := (ggf329_lift_bijective Ω ι A).2 φ
    refine (ggf329_ev_toAut Ω ι γ A ψ).trans (Eq.trans ?_ (ggf329_ev_toAut Ω ι 1 A ψ).symm)
    obtain ⟨L, hL, hb⟩ := ggf329_exists_bound A
    exact congrArg _ (AlgHom.ext fun a ↦
      h (ψ a) (ggf329_le_maximalUnramified L hL (hb ψ a)))

private theorem ggf329_aut_fiber_iso :
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    ∃ e : Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω) ≃ₜ*
      Gal((maximalUnramifiedExtension H) / H), ∀ σ : Gal(Hb/H),
        e (ggf329_toAut Ω ι σ) = AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) σ := by
  have := maximalUnramifiedExtension_normal (H := H)
  let U := maximalUnramifiedExtension H
  let r : Gal(Hb/H) →* Gal(U/H) := AlgEquiv.restrictNormalHom U
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Hb
  have hrc : Continuous r := InfiniteGalois.restrictNormalHom_continuous U
  have hΦ := ggf329_toAut_surjective Ω ι
  have hΦc := ggf329_continuous_toAut Ω ι
  have hker : (ggf329_toAut Ω ι).ker = r.ker := by
    rw [ggf329_ker_toAut]
    ext γ
    rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    constructor
    · intro h
      refine AlgEquiv.ext fun x ↦ (algebraMap U Hb).injective ?_
      exact (AlgEquiv.restrictNormal_commutes γ U x).trans (h _ x.2)
    · intro h x hx
      have h1 := AlgEquiv.restrictNormal_commutes γ U ⟨x, hx⟩
      have h2 : γ.restrictNormal U = 1 := h
      rw [h2] at h1
      exact h1.symm
  let e : Aut (CommAlgCat.FiniteEtale.fiber.{u} (𝓞 H) Ω) ≃* Gal(U/H) :=
    (QuotientGroup.quotientKerEquivOfSurjective _ hΦ).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ hr))
  have he : ∀ γ, e (ggf329_toAut Ω ι γ) = r γ := by
    intro γ
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective _ hΦ).symm (ggf329_toAut Ω ι γ) =
        QuotientGroup.mk γ := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    change (QuotientGroup.quotientKerEquivOfSurjective _ hr)
      (QuotientGroup.quotientMulEquivOfEq hker
        ((QuotientGroup.quotientKerEquivOfSurjective _ hΦ).symm (ggf329_toAut Ω ι γ))) = _
    rw [h1]
    rfl
  have hq₁ : Topology.IsQuotientMap (ggf329_toAut Ω ι) := hΦc.isClosedMap.isQuotientMap hΦc hΦ
  have hq₂ : Topology.IsQuotientMap r := hrc.isClosedMap.isQuotientMap hrc hr
  refine ⟨{ e with continuous_toFun := ?_, continuous_invFun := ?_ }, he⟩
  · refine hq₁.continuous_iff.mpr ?_
    rw [show e.toFun ∘ ggf329_toAut Ω ι = r from funext he]
    exact hrc
  · refine hq₂.continuous_iff.mpr ?_
    rw [show e.invFun ∘ r = ggf329_toAut Ω ι from funext fun γ ↦ e.symm_apply_eq.mpr (he γ).symm]
    exact hΦc

end IntegralCoefficientAction

section GenericLifts

variable (F H)

private theorem ggf329_coeff {K k : Type u} [Field K] [Field k] (i : K →+* k) (x : K) :
    algebraMap k (HorizontalField k) (i x) = HorizontalField.map i (algebraMap K (HorizontalField K) x) := by
  apply (HorizontalField.toLaurentSeries k).injective
  change HahnSeries.ofPowerSeries ℤ k (PowerSeries.C (i x)) =
    (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C x)).map i
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C]
  ext n
  by_cases h : n = 0
  · subst n; simp [HahnSeries.C_apply]
  · simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

private def ggf329_emb {K k Ω : Type u} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] [IsAlgClosed k]
    [Algebra (HorizontalField K) Ω] [IsScalarTower K (HorizontalField K) Ω]
    (L : FiniteGaloisIntermediateField K k) :
    Gal(L/K) ≃ (HorizontalField K ⊗[K] L →ₐ[HorizontalField K] Ω) :=
  (Normal.algHomEquivAut K k L).symm.trans
    ((Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits Ω k (fun _ ↦ IsAlgClosed.splits _)).trans
      (Algebra.TensorProduct.liftEquivRight _ _ _ _))

private theorem ggf329_emb_apply {K k Ω : Type u} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] [IsAlgClosed k]
    [Algebra (HorizontalField K) Ω] [IsScalarTower K (HorizontalField K) Ω]
    (L : FiniteGaloisIntermediateField K k) (σ : Gal(L/K)) (x : L) :
    ggf329_emb (Ω := Ω) L σ (1 ⊗ₜ[K] x) = algebraMap k Ω (σ x).val := by
  rw [ggf329_emb, Equiv.trans_apply, Equiv.trans_apply, Algebra.TensorProduct.liftEquivRight_apply,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

private theorem ggf329_sheet_injective (A B I : Type*) [Field A] [Field B] [Algebra A B] :
    Function.Injective (fun i : I ↦ (Algebra.ofId A B).comp (Pi.evalAlgHom A _ i)) := by
  classical
  intro i j h
  by_contra hij
  have he := DFunLike.congr_fun h (Function.update (0 : I → A) i 1)
  apply one_ne_zero (α := B)
  simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Function.update_self,
    Function.update_of_ne (Ne.symm hij), Pi.zero_apply, map_zero, map_one] using he

/-- Extend a substitution on the base to the algebraic elements of the geometric field.
This also works when the geometric field is transcendental over the base. -/
private theorem ggf329_extend {B Ω : Type u} [Field B] [Field Ω] [IsAlgClosed Ω]
    [Algebra B Ω] (s : B →+* B) :
    ∃ g : algebraicClosure B Ω →+* Ω, ∀ b,
      g (algebraMap B (algebraicClosure B Ω) b) = algebraMap B Ω (s b) := by
  suffices ∀ (L : Type u) [Field L] [Algebra B L] [Algebra.IsAlgebraic B L],
      ∃ g : L →+* Ω, ∀ b, g (algebraMap B L b) = algebraMap B Ω (s b) from
    this (algebraicClosure B Ω)
  intro L _ _ _
  let i := (algebraMap B Ω).comp s
  let _ := i.toAlgebra
  let g : L →ₐ[B] Ω := IsAlgClosed.lift
  exact ⟨g.toRingHom, g.commutes⟩

variable (K Ω : Type u) [Field K] [Algebra F K] [Algebra K (AlgebraicClosure H)]
  [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

local notation "B" => HorizontalField (AlgebraicClosure H)

/-- Compose on the right with the action on the cover, and on the left with a lift of
a substitution that cancels the induced action on the base. -/
private theorem ggf329_transport (a : Fˣ) (s : B →+* B)
    (hs : ∀ x, s (HorizontalField.map (algebraMap K (AlgebraicClosure H))
      (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) x)) =
        HorizontalField.map (algebraMap K (AlgebraicClosure H)) x) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∃ γ : Aut (genericFiberFunctor F H K Ω),
      ∀ (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω)
        (x : E.alg.obj) (b : B), φ (E.act a x) = algebraMap B Ω b →
        (show E.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app E φ) x =
          algebraMap B Ω (s b) := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap B Ω).comp (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let _ := (HorizontalField.map (algebraMap K (AlgebraicClosure H))).toAlgebra
  have : IsScalarTower (HorizontalField K) B Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure H) B).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap B Ω).injective
  obtain ⟨g, hg⟩ := ggf329_extend (Ω := Ω) s
  let T := genericFiberFunctor F H K Ω
  let t (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω) :
      E.alg.obj →+* algebraicClosure B Ω :=
    (φ.toRingHom.comp (E.act a).toRingHom).codRestrict _ fun x ↦
      mem_algebraicClosure_iff.mpr
        (((Algebra.IsIntegral.isIntegral (R := HorizontalField K) (E.act a x)).map φ).tower_top
          (A := B)).isAlgebraic
  have ht (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω)
      (x : E.alg.obj) (b : B) (h : φ (E.act a x) = algebraMap B Ω b) :
      g (t E φ x) = algebraMap B Ω (s b) :=
    (congrArg g (show t E φ x = algebraMap B _ b from Subtype.ext h)).trans (hg b)
  let u (E : EquivariantGenericCover F K) (φ : E.alg.obj →ₐ[HorizontalField K] Ω) :
      E.alg.obj →ₐ[HorizontalField K] Ω :=
    { g.comp (t E φ) with
      commutes' := fun x ↦ (ht E φ _ _ (by
        rw [E.act_algebraMap, φ.commutes]
        rfl)).trans (congrArg (algebraMap B Ω) (hs x)) }
  have hi (E) : Function.Injective (u E) := by
    intro φ ψ h
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (E.act a).surjective x
    exact congrArg Subtype.val (g.injective (show g (t E φ y) = g (t E ψ y) from
      AlgHom.congr_fun h y))
  let e (E) : T.obj E ≃ T.obj E :=
    Equiv.ofBijective (u E) ⟨hi E, Finite.surjective_of_injective (hi E)⟩
  refine ⟨Aut.of (NatIso.ofComponents (fun E ↦ FintypeCat.equivEquivIso (e E)) ?_), ht⟩
  intro E C f
  refine FintypeCat.hom_ext _ _ fun φ ↦ AlgHom.ext fun x ↦ ?_
  exact congrArg g (Subtype.ext (congrArg (show E.alg.obj →ₐ[HorizontalField K] Ω from φ)
    (f.comm a x).symm))

private theorem ggf329_scale_map {K L : Type u} [Field K] [Field L]
    (i : K →+* L) (a : Kˣ) (f : HorizontalField K) :
    zScaleEquiv (Units.map i.toMonoidHom a) (HorizontalField.map i f) =
      HorizontalField.map i (zScaleEquiv a f) := by
  apply (HorizontalField.toLaurentSeries L).injective
  ext n
  rw [zScaleEquiv_coeff]
  change ((Units.map i.toMonoidHom a ^ n : Lˣ) : L) *
      i ((HorizontalField.toLaurentSeries K f).coeff n) =
    i ((HorizontalField.toLaurentSeries K (zScaleEquiv a f)).coeff n)
  rw [zScaleEquiv_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

open ProfiniteGrp.ProfiniteCompletion

private theorem ggf329_coeff_act {J : Type u} [Field J] [Algebra F J] [Algebra J (AlgebraicClosure H)]
    (L : FiniteGaloisIntermediateField J (AlgebraicClosure H)) (a : Fˣ) (x : HorizontalField J)
    (y : L) :
    (coeffGaloisCover F H J L).act a (x ⊗ₜ[J] y) =
      zScaleEquiv (Units.map (algebraMap F J).toMonoidHom a) x ⊗ₜ[J] y := by
  have : Algebra.Etale J L := (coeffGaloisCover_finiteEtale H J L).2
  exact genericTensorAct_tmul F J ⟨op (CommAlgCat.FiniteEtale.of J L), 1⟩ a x y

local notation "k" => AlgebraicClosure H

-- Evaluating the base change of a point on a pure coefficient recovers the point.
private theorem ggf329_base_eval (E : EquivariantGenericCover F H)
    (a : Fˣ) :
    letI : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
    letI : Algebra (HorizontalField H) (HorizontalField H) :=
      (HorizontalField.map (algebraMap H H)).toAlgebra
    let D := (genericCoverBaseChange F H H).obj E
    ∀ (φ : E.alg.obj →ₐ[HorizontalField H] Ω) (x : E.alg.obj),
      (show D.alg.obj →ₐ[HorizontalField H] Ω from
        (genericFiberBaseChangeIso F H H H Ω).hom.app E φ)
        (D.act a (1 ⊗ₜ[HorizontalField H] x)) = φ (E.act a x) := by
  let _ : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  let _ := (HorizontalField.map (algebraMap H H)).toAlgebra
  intro D φ x
  let ψ : D.alg.obj →ₐ[HorizontalField H] Ω :=
    (genericFiberBaseChangeIso F H H H Ω).hom.app E φ
  change ψ (genericBaseChangeAct F E a (1 ⊗ₜ[HorizontalField H] x)) = _
  rw [genericBaseChangeAct_tmul, map_one]
  exact AlgHom.congr_fun ((FintypeCat.equivEquivIso.symm
    ((genericFiberBaseChangeIso F H H H Ω).app E)).symm_apply_apply φ) (E.act a x)

private theorem ggf329_substitution (σ : Gal(k/H)) (u : Hˣ) :
    let i := algebraMap H k
    ∃ s : B →+* B, (∀ x, s (HorizontalField.map i (zScaleEquiv u x)) = HorizontalField.map i x) ∧
      ∀ x, s (algebraMap k B x) = algebraMap k B (σ x) := by
  let i := algebraMap H k
  let e := zScaleEquiv (Units.map i.toMonoidHom u)
  let s := (HorizontalField.map σ.toRingEquiv.toRingHom).comp e.symm.toRingEquiv.toRingHom
  have hs (x) : s (HorizontalField.map i (zScaleEquiv u x)) = HorizontalField.map i x := by
    change HorizontalField.map σ.toRingEquiv.toRingHom (e.symm (HorizontalField.map i (zScaleEquiv u x))) = _
    rw [e.symm_apply_eq.mpr (ggf329_scale_map i u x).symm]
    apply (HorizontalField.toLaurentSeries k).injective
    ext n
    exact σ.commutes _
  have hc (x : k) : s (algebraMap k B x) = algebraMap k B (σ x) := by
    change HorizontalField.map σ.toRingEquiv.toRingHom (e.symm (algebraMap k B x)) = _
    rw [e.symm.commutes]
    exact (ggf329_coeff σ.toRingEquiv.toRingHom x).symm
  exact ⟨s, hs, hc⟩

-- Retain the action on coefficients when constructing the dense lifts of GenericFibres.
private theorem ggf329_lift (σ : Gal(k/H)) (a : Fˣ) :
    letI : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
    ∃ γ : Aut (genericFiberFunctor F H H Ω),
      arithPiToProd F H H Ω γ = (σ, etaFn (GrpCat.of Fˣ) a) ∧
      ∀ (E : EquivariantGenericCover F H) (φ : E.alg.obj →ₐ[HorizontalField H] Ω)
        (x : E.alg.obj) (b : k), φ (E.act a x) = ((algebraMap B Ω).comp (algebraMap k B)) b →
        (show E.alg.obj →ₐ[HorizontalField H] Ω from
          (genericPiMap F H H H Ω γ).asIso.hom.app E φ) x = ((algebraMap B Ω).comp (algebraMap k B)) (σ b) := by
  let _ : Algebra (HorizontalField H) Ω :=
      ((algebraMap B Ω).comp (HorizontalField.map (algebraMap H k))).toAlgebra
  let _ : Algebra k Ω := ((algebraMap B Ω).comp (algebraMap k B)).toAlgebra
  let _ : Algebra H Ω := ((algebraMap k Ω).comp (algebraMap H k)).toAlgebra
  have : IsScalarTower H k Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower H (HorizontalField H) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap B Ω) (ggf329_coeff _ x)
  let i := algebraMap H k
  let u := Units.map (algebraMap F H).toMonoidHom a
  obtain ⟨s, hs, hc⟩ := ggf329_substitution H σ u
  obtain ⟨γ, hγ⟩ := ggf329_transport F H H Ω a s hs
  refine ⟨γ, Prod.ext ?_ ?_, ?_⟩
  · change arithPiToGal F H H Ω γ = σ
    refine AlgEquiv.ext fun x ↦ ?_
    have : IsGalois H k := ⟨⟩
    let L := FiniteGaloisIntermediateField.adjoin H {x}
    let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩
    let E := coeffGaloisCover F H H L
    let φ : E.alg.obj →ₐ[HorizontalField H] Ω := ggf329_emb L 1
    apply (algebraMap k Ω).injective
    refine (arithPiToGal_spec F H H Ω γ L y).symm.trans ?_
    refine (hγ E φ (1 ⊗ₜ[H] y) (algebraMap k B x) ?_).trans (congrArg (algebraMap B Ω) (hc x))
    refine (congrArg φ (ggf329_coeff_act F H L a 1 y)).trans ?_
    exact (congrArg (fun t : HorizontalField H ↦ φ (t ⊗ₜ[H] y))
      (map_one (zScaleEquiv u))).trans (ggf329_emb_apply L 1 y)
  · change genericPiToScalar F H H Ω γ = etaFn (GrpCat.of Fˣ) a
    refine Subtype.ext (funext fun N ↦ ?_)
    let Q := (GrpCat.of Fˣ) ⧸ N.toSubgroup
    let ev (q : Q) : (Q → HorizontalField H) →ₐ[HorizontalField H] Ω :=
      (Algebra.ofId (HorizontalField H) Ω).comp (Pi.evalAlgHom _ _ q)
    apply ggf329_sheet_injective (HorizontalField H) Ω Q
    refine (genericPiToScalar_spec F H H Ω γ N).symm.trans (AlgHom.ext fun x ↦ ?_)
    let y := x (QuotientGroup.mk a * (1 : Q))
    refine (hγ (scalarQuotientCover F H N) (ev 1) x
      (HorizontalField.map i (zScaleEquiv u y)) rfl).trans ?_
    refine (congrArg (algebraMap B Ω) (hs y)).trans ?_
    change algebraMap (HorizontalField H) Ω (x (QuotientGroup.mk a * (1 : Q))) =
      algebraMap (HorizontalField H) Ω (x (QuotientGroup.mk a))
    rw [mul_one]
  · intro E φ x b h
    let _ := (HorizontalField.map (algebraMap H H)).toAlgebra
    let D := (genericCoverBaseChange F H H).obj E
    let ψ : D.alg.obj →ₐ[HorizontalField H] Ω :=
      (genericFiberBaseChangeIso F H H H Ω).hom.app E φ
    exact (hγ D ψ (1 ⊗ₜ[HorizontalField H] x) (algebraMap k B b)
      ((ggf329_base_eval F H Ω E a φ x).trans h)).trans (congrArg (algebraMap B Ω) (hc b))

end GenericLifts

section IntegralComparison

variable {g : Ground F H} {c : CoherentGenerators g}

private theorem ggf329_pullback_act (M : IntegralModel c)
    (P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ) (a : Fˣ) (r : P.V.unop.obj) :
    let T := horizontalTestObj M
    letI := T.test.algebraMapB.toAlgebra
    ((restrictToHorizontal M).obj ((pullbackToQuotient M).obj P)).act a
        ((1 : T.test.carrier) ⊗ₜ[𝓞 H] r) =
      (1 : T.test.carrier) ⊗ₜ[𝓞 H] ((P.ρ a).asHom.unop).hom.hom r := by
  let T := horizontalTestObj M
  let := T.test.algebraMapB.toAlgebra
  let D := (pullbackToQuotient M).obj P
  let φ := horizontalActionTestHom M a
  let ψ : T.test.carrier →ₐ[𝓞 H] T.test.carrier :=
    { φ.hom.toRingHom with commutes' := fun b ↦ RingHom.congr_fun φ.hom.commutes b }
  have hp : D.cover.pullbackMap φ ((1 : T.test.carrier) ⊗ₜ[𝓞 H] r) =
      (1 : T.test.carrier) ⊗ₜ[𝓞 H] r :=
    (Algebra.TensorProduct.map_tmul ψ (AlgHom.id (𝓞 H) P.V.unop.obj) 1 r).trans
      (congrArg₂ (fun b s ↦ b ⊗ₜ[𝓞 H] s) (map_one ψ) (AlgHom.id_apply r))
  exact (restrictToHorizontal_obj_act M D a _).trans ((congrArg (D.act a T) hp).trans rfl)

variable (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
  [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

open ProfiniteGrp.ProfiniteCompletion
local notation "k" => AlgebraicClosure H
local notation "B" => HorizontalField (AlgebraicClosure H)
local notation "Dhat" => completion (GrpCat.of Fˣ)

-- On a pulled-back cover, the logarithmic change of variable leaves 1 ⊗ s unchanged.
private theorem ggf329_integral_lift (σ : Gal(k/H)) (a : Fˣ) :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    letI := (horizontalTestObj M).test.algebraMapB.toAlgebra
    let j := (algebraMap B Ω).comp (algebraMap k B)
    ∃ γ : Aut (genericFiberFunctor F H H Ω),
      arithPiToProd F H H Ω γ = (σ, etaFn (GrpCat.of Fˣ) a) ∧
      ∀ (P : Action (CommAlgCat.FiniteEtale.{u} (𝓞 H))ᵒᵖ Fˣ)
        (x : (horizontalFiberFunctor M Ω).obj ((pullbackToQuotient M).obj P))
        (s : P.V.unop.obj) (b : k),
        let y := (genericToIntegralPi M H Ω γ).asIso.hom.app ((pullbackToQuotient M).obj P) x
        let x' : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := x
        let y' : (HorizontalField H ⊗[𝓞 H] P.V.unop.obj) →ₐ[HorizontalField H] Ω := y
        x' (1 ⊗ₜ[𝓞 H] ((P.ρ a).asHom.unop).hom.hom s) = j b →
          y' (1 ⊗ₜ[𝓞 H] s) = j (σ b) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ := (horizontalTestObj M).test.algebraMapB.toAlgebra
  obtain ⟨γ, hγ, hh⟩ := ggf329_lift F H Ω σ a
  refine ⟨γ, hγ, ?_⟩
  intro P x s b y x' y' h
  let Y := (pullbackToQuotient M).obj P
  let E := (restrictToHorizontal M).obj Y
  let A := (horizontalToArithmeticGeneric c).obj E
  let w : LogCoordAlg c E := ⟨(1 : HorizontalField H) ⊗ₜ[𝓞 H] s⟩
  refine hh A ((horizontalToGenericFiberIso M Ω).hom.app Y x) w b ?_
  exact (congrArg x' (ggf329_pullback_act M P a s)).trans h

-- The embedding used on coefficients is the constant series embedding at the given point.
private theorem ggf329_dense_coords :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    ∃ Φ : Aut (horizontalFiberFunctor M Ω) ≃ₜ* Gal((maximalUnramifiedExtension H) / H) × Dhat,
      ∀ (σ : Gal(k/H)) (a : Fˣ), ∃ γ : Aut (genericFiberFunctor F H H Ω),
        arithPiToProd F H H Ω γ = (σ, etaFn (GrpCat.of Fˣ) a) ∧
        Φ (genericToIntegralPi M H Ω γ) =
          (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) σ, etaFn (GrpCat.of Fˣ) a) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  have : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
  let _ : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp
      ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  let _ : Algebra H Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap H (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ι : k →ₐ[H] Ω :=
    { (algebraMap B Ω).comp (algebraMap k B) with
      commutes' := fun x ↦ by
        change algebraMap B Ω (algebraMap k B (algebraMap H k x)) =
          algebraMap B Ω (HorizontalField.map (algebraMap H k)
            ((horizontalLogEquiv c).symm (algebraMap H (HorizontalField H) x)))
        rw [(horizontalLogEquiv c).symm.commutes, ggf329_coeff] }
  obtain ⟨e, he⟩ := gluing_fibre_comparison M Ω
  obtain ⟨f, hf⟩ := gluing_transport_aut M Ω e
  obtain ⟨p, hp⟩ := gluing_coefficient_product F H Ω
  obtain ⟨q, hq⟩ := ggf329_aut_fiber_iso Ω ι
  let Φ := (f.trans p.symm).trans (q.prodCongr (ContinuousMulEquiv.refl Dhat))
  refine ⟨Φ, fun σ a ↦ ?_⟩
  obtain ⟨γ, hγ, hh⟩ := ggf329_integral_lift M Ω σ a
  refine ⟨γ, hγ, ?_⟩
  let δ := genericToIntegralPi M H Ω γ
  let β : Aut (baseFiberFunctor H Ω) := ggf329_toAut Ω ι σ
  have hδ : f δ = p (β, etaFn (GrpCat.of Fˣ) a) := by
    refine Aut.ext (Iso.ext (NatTrans.ext (funext fun P ↦ ?_)))
    refine (hf δ P).trans (Eq.trans ?_ (hp β a P).symm)
    refine FintypeCat.hom_ext _ _ fun x ↦ ?_
    obtain ⟨χ, rfl⟩ := (ggf329_lift_bijective Ω ι P.V.unop).2 x
    let ξ := (ι.restrictScalars (𝓞 H)).comp χ
    let y := e.inv.app P ξ
    let z := δ.asIso.hom.app ((pullbackToQuotient M).obj P) y
    let t : P.V.unop.obj →ₐ[𝓞 H] P.V.unop.obj := (P.ρ a).asHom.unop.hom.hom
    change (e.hom.app P z : P.V.unop.obj →ₐ[𝓞 H] Ω) = (ggf329_ev Ω β P.V.unop ξ).comp t
    refine Eq.trans ?_ (congrArg (fun w : P.V.unop.obj →ₐ[𝓞 H] Ω ↦ w.comp t)
      (ggf329_ev_toAut Ω ι σ P.V.unop χ).symm)
    refine AlgHom.ext fun s ↦ (he P z s).trans ?_
    refine hh P y s (χ (t s)) ((he P y (t s)).symm.trans ?_)
    exact AlgHom.congr_fun ((FintypeCat.equivEquivIso.symm (e.app P)).apply_symm_apply ξ) (t s)
  change q.prodCongr (ContinuousMulEquiv.refl Dhat) (p.symm (f δ)) = _
  rw [hδ, p.symm_apply_apply]
  exact (ContinuousMulEquiv.prodCongr_apply _ _ _).trans
    (Prod.ext (hq σ) (ContinuousMulEquiv.refl_apply _ _))

end IntegralComparison

section

-- Compactness extends the calculation on discrete scalars to the whole completion.
private theorem ggf329_dense_extension {X Y Z D A : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    [TopologicalSpace D] [T2Space D] {P : X → Y × D} {Q : X → Z × D}
    (hp : Continuous P) (hq : Continuous Q) (hi : Function.Injective P)
    (r : Y → Z) {η : A → D} (hd : DenseRange η)
    (h : ∀ σ a, ∃ δ, P δ = (σ, η a) ∧ Q δ = (r σ, η a)) (γ : X) :
    Q γ = (r (P γ).1, (P γ).2) := by
  let T := fun δ ↦ (P δ, Q δ)
  have hc : IsClosed {d | (((P γ).1, d), (r (P γ).1, d)) ∈ Set.range T} :=
    (isCompact_range (hp.prodMk hq)).isClosed.preimage
      ((continuous_const.prodMk continuous_id).prodMk (continuous_const.prodMk continuous_id))
  have ht : (P γ, (r (P γ).1, (P γ).2)) ∈ Set.range T := by
    refine closure_minimal ?_ hc (hd (P γ).2)
    rintro _ ⟨a, rfl⟩
    obtain ⟨δ, hδ, h'⟩ := h (P γ).1 a
    exact ⟨δ, Prod.ext hδ h'⟩
  obtain ⟨δ, hδ⟩ := ht
  have he : δ = γ := hi (congrArg Prod.fst hδ)
  subst δ
  exact congrArg Prod.snd hδ

end

/-- Paper: Complete IV.1.2.5, Corollary IV.1.2.5.1, pp. 382–383. Existence and uniqueness of the
canonical continuous coordinate isomorphism `π₁^ét(𝒳) → Gal(H^ur / H) × \widehat{D}` (from
Theorem IV.1.1.1.1), uniquely determined by compatibility with the surjection `Π_H → π₁^ét(𝒳)`
sending `(σ, d) ↦ (σ|_{H^ur}, d)`.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem existsUnique_integralPiCoords {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    ∃! Φ : Aut (horizontalFiberFunctor M Ω) →ₜ*
        Gal((maximalUnramifiedExtension H) / H) ×
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ),
      Function.Bijective Φ ∧ IsHomeomorph Φ ∧
      ∀ γ : Aut (genericFiberFunctor F H H Ω),
        Φ (genericToIntegralPi M H Ω γ) =
          (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) (arithPiToGal F H H Ω γ),
            genericPiToScalar F H H Ω γ) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  have : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
  obtain ⟨Φ, hΦ⟩ := ggf329_dense_coords M Ω
  let P := arithPiToProd F H H Ω
  let Q := genericToIntegralPi M H Ω
  let r : Gal(AlgebraicClosure H/H) →* Gal((maximalUnramifiedExtension H)/H) :=
    AlgEquiv.restrictNormalHom _
  have hp := (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1
  have : T2Space Gal(AlgebraicClosure H/H) := krullTopology_t2
  have : T2Space Gal((maximalUnramifiedExtension H)/H) := krullTopology_t2
  have compat (γ) : Φ (Q γ) = (r (P γ).1, (P γ).2) :=
    ggf329_dense_extension P.continuous (Φ.continuous_toFun.comp Q.continuous)
      hp.1 r (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Fˣ)) hΦ γ
  refine ⟨Φ.toContinuousMonoidHom, ⟨Φ.bijective, Φ.toHomeomorph.isHomeomorph, compat⟩, ?_⟩
  intro Ψ hΨ
  apply DFunLike.ext
  intro x
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure H)
  obtain ⟨σ, hσ⟩ := hr (Φ x).1
  obtain ⟨γ, hγ⟩ := hp.2 (σ, (Φ x).2)
  have hx : Q γ = x := Φ.injective ((compat γ).trans (by
    rw [show P γ = _ from hγ]
    exact Prod.ext hσ rfl))
  rw [← hx]
  exact (hΨ.2.2 γ).trans (compat γ).symm

/-- Paper: Complete IV.1.2.5, eq. (IV.1.2.5.1), pp. 382–383. The canonical continuous coordinate
isomorphism `π₁^ét(𝒳) → Gal(H^ur / H) × \widehat{D}` of Theorem IV.1.1.1.1.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
def integralPiToProd {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    Aut (horizontalFiberFunctor M Ω) →ₜ*
      Gal((maximalUnramifiedExtension H) / H) ×
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ) :=
  (existsUnique_integralPiCoords M Ω).exists.choose

/-- Characterization of `integralPiToProd`: it is a topological group isomorphism
`π₁^ét(𝒳) ≃ₜ* Gal(H^ur / H) × \widehat{D}` satisfying `(σ, d) ↦ (σ|_{H^ur}, d)` on `Π_H`. -/
theorem integralPiToProd_spec {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    Function.Bijective (integralPiToProd M Ω) ∧
    IsHomeomorph (integralPiToProd M Ω) ∧
    ∀ γ : Aut (genericFiberFunctor F H H Ω),
      integralPiToProd M Ω (genericToIntegralPi M H Ω γ) =
        (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) (arithPiToGal F H H Ω γ),
          genericPiToScalar F H H Ω γ) :=
  (existsUnique_integralPiCoords M Ω).exists.choose_spec

section

open ProfiniteGrp.ProfiniteCompletion

local notation "k" => AlgebraicClosure H
local notation "B" => HorizontalField (AlgebraicClosure H)
local notation "Dhat" => completion (GrpCat.of Fˣ)

/-- Paper: Complete (IV.1.2.5.1), p. 383. The integral product coordinates agree
with the coefficient-action presentation, transporting along its fibre path. -/
theorem integralPiToProd_gluing {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    ∃ (e : pullbackToQuotient M ⋙ horizontalFiberFunctor M Ω ≅
          Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω)
      (f : Aut (horizontalFiberFunctor M Ω) ≃ₜ* Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω))
      (p : Aut (baseFiberFunctor H Ω) × Dhat ≃ₜ* Aut (Action.forget _ Fˣ ⋙ baseFiberFunctor H Ω))
      (q : Aut (baseFiberFunctor H Ω) ≃ₜ* Gal((maximalUnramifiedExtension H) / H)),
      (∀ γ P, (f γ).asIso.hom.app P = e.inv.app P ≫
        γ.asIso.hom.app ((pullbackToQuotient M).obj P) ≫ e.hom.app P) ∧
      (∀ β a P, (p (β, etaFn (GrpCat.of Fˣ) a)).asIso.hom.app P =
        β.asIso.hom.app P.V ≫ (baseFiberFunctor H Ω).map (P.ρ a).asHom) ∧
      ∀ γ, integralPiToProd M Ω γ =
        q.prodCongr (ContinuousMulEquiv.refl Dhat) (p.symm (f γ)) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  have : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
  let _ : Algebra (𝓞 H) Ω :=
    ((algebraMap (HorizontalField H) Ω).comp
      ((algebraMap H (HorizontalField H)).comp (algebraMap (𝓞 H) H))).toAlgebra
  let _ : Algebra H Ω :=
    ((algebraMap (HorizontalField H) Ω).comp (algebraMap H (HorizontalField H))).toAlgebra
  have : IsScalarTower (𝓞 H) H Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ι : k →ₐ[H] Ω :=
    { (algebraMap B Ω).comp (algebraMap k B) with
      commutes' := fun x ↦ by
        change algebraMap B Ω (algebraMap k B (algebraMap H k x)) =
          algebraMap B Ω (HorizontalField.map (algebraMap H k)
            ((horizontalLogEquiv c).symm (algebraMap H (HorizontalField H) x)))
        rw [(horizontalLogEquiv c).symm.commutes, ggf329_coeff] }
  obtain ⟨e, he⟩ := gluing_fibre_comparison M Ω
  obtain ⟨f, hf⟩ := gluing_transport_aut M Ω e
  obtain ⟨p, hp⟩ := gluing_coefficient_product F H Ω
  obtain ⟨q, hq⟩ := ggf329_aut_fiber_iso Ω ι
  let Φ := (f.trans p.symm).trans (q.prodCongr (ContinuousMulEquiv.refl Dhat))
  have hdense (σ : Gal(k/H)) (a : Fˣ) :
      ∃ γ : Aut (genericFiberFunctor F H H Ω),
        arithPiToProd F H H Ω γ = (σ, etaFn (GrpCat.of Fˣ) a) ∧
        Φ (genericToIntegralPi M H Ω γ) =
          (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H) σ, etaFn (GrpCat.of Fˣ) a) := by
    obtain ⟨γ, hγ, hh⟩ := ggf329_integral_lift M Ω σ a
    refine ⟨γ, hγ, ?_⟩
    let δ := genericToIntegralPi M H Ω γ
    let β : Aut (baseFiberFunctor H Ω) := ggf329_toAut Ω ι σ
    have hδ : f δ = p (β, etaFn (GrpCat.of Fˣ) a) := by
      refine Aut.ext (Iso.ext (NatTrans.ext (funext fun P ↦ ?_)))
      refine (hf δ P).trans (Eq.trans ?_ (hp β a P).symm)
      refine FintypeCat.hom_ext _ _ fun x ↦ ?_
      obtain ⟨χ, rfl⟩ := (ggf329_lift_bijective Ω ι P.V.unop).2 x
      let ξ := (ι.restrictScalars (𝓞 H)).comp χ
      let y := e.inv.app P ξ
      let z := δ.asIso.hom.app ((pullbackToQuotient M).obj P) y
      let t : P.V.unop.obj →ₐ[𝓞 H] P.V.unop.obj := (P.ρ a).asHom.unop.hom.hom
      change (e.hom.app P z : P.V.unop.obj →ₐ[𝓞 H] Ω) = (ggf329_ev Ω β P.V.unop ξ).comp t
      refine Eq.trans ?_ (congrArg (fun w : P.V.unop.obj →ₐ[𝓞 H] Ω ↦ w.comp t)
        (ggf329_ev_toAut Ω ι σ P.V.unop χ).symm)
      refine AlgHom.ext fun s ↦ (he P z s).trans ?_
      refine hh P y s (χ (t s)) ((he P y (t s)).symm.trans ?_)
      exact AlgHom.congr_fun ((FintypeCat.equivEquivIso.symm (e.app P)).apply_symm_apply ξ) (t s)
    change q.prodCongr (ContinuousMulEquiv.refl Dhat) (p.symm (f δ)) = _
    rw [hδ, p.symm_apply_apply]
    exact (ContinuousMulEquiv.prodCongr_apply _ _ _).trans
      (Prod.ext (hq σ) (ContinuousMulEquiv.refl_apply _ _))
  let P := arithPiToProd F H H Ω
  let Q := genericToIntegralPi M H Ω
  let r : Gal(AlgebraicClosure H/H) →* Gal((maximalUnramifiedExtension H)/H) :=
    AlgEquiv.restrictNormalHom _
  have hp' := (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1
  have : T2Space Gal(AlgebraicClosure H/H) := krullTopology_t2
  have : T2Space Gal((maximalUnramifiedExtension H)/H) := krullTopology_t2
  have compat (γ) : Φ (Q γ) = (r (P γ).1, (P γ).2) :=
    ggf329_dense_extension P.continuous (Φ.continuous_toFun.comp Q.continuous)
      hp'.1 r (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of Fˣ)) hdense γ
  have heq : integralPiToProd M Ω = Φ.toContinuousMonoidHom :=
    (existsUnique_integralPiCoords M Ω).unique (integralPiToProd_spec M Ω)
      ⟨Φ.bijective, Φ.toHomeomorph.isHomeomorph, compat⟩
  refine ⟨e, f, p, q, hf, hp, fun γ ↦ ?_⟩
  exact DFunLike.congr_fun heq γ

end

section

variable (F H) (K Ω : Type u) [Field K] [Algebra F K] [Algebra H K]
  [IsScalarTower F H K] [Algebra K (AlgebraicClosure H)]
  [IsScalarTower H K (AlgebraicClosure H)] [Field Ω] [IsSepClosed Ω]
  [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

-- Evaluate the transported automorphism using a compatible map into a cover over K.
private theorem rel343_06_baseChange_eval
    (γ : Aut (genericFiberFunctor F H K Ω))
    (E : EquivariantGenericCover F H) (C : EquivariantGenericCover F K)
    (w : E.alg.obj →+* C.alg.obj)
    (hw : ∀ x, w (algebraMap (HorizontalField H) _ x) =
      algebraMap (HorizontalField K) _ (HorizontalField.map (algebraMap H K) x))
    (ha : ∀ a x, C.act a (w x) = w (E.act a x)) :
    letI : Algebra (HorizontalField H) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
        (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
    ∀ (φ : E.alg.obj →ₐ[HorizontalField H] Ω) (ψ : C.alg.obj →ₐ[HorizontalField K] Ω),
      (∀ x, ψ (w x) = φ x) → ∀ x,
        (show E.alg.obj →ₐ[HorizontalField H] Ω from
          (genericPiMap F H H K Ω γ).asIso.hom.app E φ) x =
        (show C.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app C ψ) (w x) := by
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  let i := HorizontalField.map (algebraMap H K)
  let _ := i.toAlgebra
  let _ := ((algebraMap (HorizontalField K) C.alg.obj).comp i).toAlgebra
  have : IsScalarTower (HorizontalField H) (HorizontalField K) C.alg.obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := Algebra.TensorProduct.liftEquivRight (HorizontalField H) (HorizontalField K)
    E.alg.obj C.alg.obj ({ w with commutes' := hw } : E.alg.obj →ₐ[HorizontalField H] C.alg.obj)
  have hf (r x) : f (r ⊗ₜ[HorizontalField H] x) = algebraMap (HorizontalField K) _ r * w x :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  have hf1 (x) : f (1 ⊗ₜ[HorizontalField H] x) = w x := by rw [hf, map_one, one_mul]
  have hact (a x) : C.act a (f x) = f (genericBaseChangeAct F E a x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r x => rw [genericBaseChangeAct_tmul, hf, hf, map_mul, C.act_algebraMap, ha]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  let v : C ⟶ (genericCoverBaseChange F H K).obj E := ⟨f, hact⟩
  let T := genericFiberFunctor F H K Ω
  let α := genericFiberBaseChangeIso F H H K Ω
  intro φ ψ h x
  have hφ : α.hom.app E φ = T.map v ψ :=
    (FintypeCat.equivEquivIso.symm (α.app E)).eq_symm_apply.mp
      (AlgHom.ext fun y ↦ ((congrArg ψ (hf1 y)).trans (h y)).symm)
  change (show ((genericCoverBaseChange F H K).obj E).alg.obj →ₐ[HorizontalField K] Ω from
    γ.asIso.hom.app _ (α.hom.app E φ)) (1 ⊗ₜ[HorizontalField H] x) = _
  rw [hφ]
  have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality v) ψ
  exact (AlgHom.congr_fun hn (1 ⊗ₜ[HorizontalField H] x)).trans
    (congrArg (show C.alg.obj →ₐ[HorizontalField K] Ω from γ.asIso.hom.app C ψ) (hf1 x))

-- Coefficient extension preserves evaluation on the same sheet of a scalar quotient cover.
private theorem rel343_06_baseChange_scalar (γ : Aut (genericFiberFunctor F H K Ω)) :
    genericPiToScalar F H H Ω (genericPiMap F H H K Ω γ) = genericPiToScalar F H K Ω γ := by
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap K (AlgebraicClosure H)))).toAlgebra
  apply Subtype.ext
  funext N
  let I := (GrpCat.of Fˣ) ⧸ N.toSubgroup
  let E := scalarQuotientCover F H N
  let C := scalarQuotientCover F K N
  let i := HorizontalField.map (algebraMap H K)
  let w : E.alg.obj →+* C.alg.obj := RingHom.pi fun q : I ↦ i.comp (Pi.evalRingHom _ q)
  let φ : E.alg.obj →ₐ[HorizontalField H] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (1 : I))
  let ψ : C.alg.obj →ₐ[HorizontalField K] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (1 : I))
  have hi (x) : algebraMap (HorizontalField K) Ω (i x) = algebraMap (HorizontalField H) Ω x := by
    apply congrArg (algebraMap (HorizontalField (AlgebraicClosure H)) Ω)
    apply (HorizontalField.toLaurentSeries _).injective
    ext n
    exact (IsScalarTower.algebraMap_apply H K (AlgebraicClosure H) _).symm
  have ha (a x) : C.act a (w x) = w (E.act a x) := by
    have hu : Units.map (algebraMap F K).toMonoidHom a =
        Units.map (algebraMap H K).toMonoidHom (Units.map (algebraMap F H).toMonoidHom a) :=
      Units.ext (IsScalarTower.algebraMap_apply F H K _)
    refine funext fun q ↦ ?_
    let y := x (QuotientGroup.mk a * q)
    change zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) (i y) =
      i (zScaleEquiv (Units.map (algebraMap F H).toMonoidHom a) y)
    rw [hu, ggf329_scale_map]
  have h := rel343_06_baseChange_eval F H K Ω γ E C w (fun _ ↦ rfl) ha φ ψ (fun x ↦ hi (x 1))
  apply ggf329_sheet_injective (HorizontalField H) Ω I
  refine (genericPiToScalar_spec F H H Ω _ N).symm.trans (AlgHom.ext fun x ↦ ?_)
  exact (h x).trans ((AlgHom.congr_fun (genericPiToScalar_spec F H K Ω γ N) (w x)).trans
    (hi (x ((genericPiToScalar F H K Ω γ).val N))))

private theorem rel343_06_genericPiMap_self
    (γ : Aut (genericFiberFunctor F H H Ω)) :
    genericPiMap F H H H Ω γ = γ := by
  let _ : Algebra (HorizontalField H) Ω :=
    ((algebraMap (HorizontalField (AlgebraicClosure H)) Ω).comp
      (HorizontalField.map (algebraMap H (AlgebraicClosure H)))).toAlgebra
  have hself (x : HorizontalField H) : HorizontalField.map (algebraMap H H) x = x := by
    apply (HorizontalField.toLaurentSeries H).injective
    ext n
    exact Algebra.algebraMap_self_apply ((HorizontalField.toLaurentSeries H x).coeff n)
  ext E φ
  exact AlgHom.ext fun x ↦ rel343_06_baseChange_eval F H H Ω γ E E (RingHom.id _)
    (fun t ↦ congrArg (algebraMap (HorizontalField H) E.alg.obj) (hself t).symm)
    (fun _ _ ↦ rfl) φ φ (fun _ ↦ rfl) x

private theorem rel343_06_integral_factor {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (γ : Aut (genericFiberFunctor F H K Ω)) :
    letI : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
    genericToIntegralPi M K Ω γ =
      genericToIntegralPi M H Ω (genericPiMap F H H K Ω γ) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let α := horizontalToGenericFiberIso M Ω
  let f (δ : Aut (genericFiberFunctor F H H Ω)) : Aut (horizontalFiberFunctor M Ω) :=
    Aut.of (α ≪≫ Functor.isoWhiskerLeft
      (restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c) δ.asIso ≪≫ α.symm)
  exact congrArg f (rel343_06_genericPiMap_self F H Ω (genericPiMap F H H K Ω γ)).symm

end

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), eq. (IV.1.2.5.1) (`iv:genintmap`),
p. 382 ("Images in the integral fundamental group"). For every finite extension `H'/H` in `k`,
the natural homomorphism `Π_{H'} → π₁^ét(𝒳)` sends `(σ, d) ↦ (σ|_{H^ur}, d)` in the coordinates
of (IV.1.2.2.2) and Theorem IV.1.1.1.1.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem arithToIntegralPi_formula {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (H' : IntermediateField H (AlgebraicClosure H))
    [FiniteDimensional H H'] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
      Aut (genericFiberFunctor F H H' Ω)) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : Normal H (maximalUnramifiedExtension H) := maximalUnramifiedExtension_normal
    integralPiToProd M Ω (genericToIntegralPi M H' Ω γ) =
      (AlgEquiv.restrictNormalHom (maximalUnramifiedExtension H)
          ((IntermediateField.fixingSubgroupEquiv H').symm (arithPiToGal F H H' Ω γ) :
            Gal(AlgebraicClosure H / H)),
        genericPiToScalar F H H' Ω γ) := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let U := maximalUnramifiedExtension H
  have : Normal H U := maximalUnramifiedExtension_normal
  let r : Gal(AlgebraicClosure H / H) →* Gal(U / H) := AlgEquiv.restrictNormalHom U
  let e := H'.fixingSubgroupEquiv
  let P := arithPiToProd F H H' Ω
  let Φ := integralPiToProd M Ω
  let γH := genericPiMap F H H H' Ω γ
  let PH := arithPiToProd F H H Ω
  let res (p : Gal(AlgebraicClosure H / H) ×
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)) := (r p.1, p.2)
  have hbase : Φ (genericToIntegralPi M H Ω γH) = res (PH γH) :=
    (integralPiToProd_spec M Ω).2.2 γH
  have hmap : PH γH = ((e.symm (P γ).1).val, (P γ).2) :=
    arithGenericPi_map_to_H F H H' Ω γ
  calc
    Φ (genericToIntegralPi M H' Ω γ) = Φ (genericToIntegralPi M H Ω γH) :=
      congrArg Φ (rel343_06_integral_factor F H H' Ω M γ)
    _ = res (PH γH) := hbase
    _ = res ((e.symm (P γ).1).val, (P γ).2) := congrArg res hmap
    _ = _ := rfl

section

-- The image is closed, and its fixed field is the intersection with L.
private theorem rel343_06_restrict_image {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (L E : IntermediateField k K) [IsGalois k E] (τ : Gal(E / k)) :
    (∃ σ : L.fixingSubgroup, AlgEquiv.restrictNormalHom E σ.val = τ) ↔
      ∀ x : E, (x : K) ∈ L → τ x = x := by
  let r : Gal(K / k) →* Gal(E / k) := AlgEquiv.restrictNormalHom E
  let S := L.fixingSubgroup.map r
  have : T2Space Gal(E / k) := krullTopology_t2
  have hc : IsClosed (S : Set Gal(E / k)) :=
    (InfiniteGalois.restrictNormalHom_continuous E).isClosedMap _
      (InfiniteGalois.fixingSubgroup_isClosed L)
  have hfixed : L ⊓ E = IntermediateField.lift (IntermediateField.fixedField S) :=
    (congrArg (· ⊓ E) (InfiniteGalois.fixedField_fixingSubgroup L).symm).trans
      (InfiniteGalois.restrict_fixedField L.fixingSubgroup E)
  have hmem (x : E) : x ∈ IntermediateField.fixedField S ↔ (x : K) ∈ L := by
    rw [← IntermediateField.mem_lift, ← hfixed, IntermediateField.mem_inf]
    exact and_iff_left x.property
  have hp : (∃ σ : L.fixingSubgroup, r σ.val = τ) ↔ τ ∈ S := by
    exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.val, σ.property, hσ⟩, fun ⟨σ, hσ, he⟩ ↦ ⟨⟨σ, hσ⟩, he⟩⟩
  have he := InfiniteGalois.fixingSubgroup_fixedField (⟨S, hc⟩ : ClosedSubgroup Gal(E / k))
  change (IntermediateField.fixedField S).fixingSubgroup = S at he
  rw [hp, ← he, IntermediateField.mem_fixingSubgroup_iff]
  simp only [hmem]

end

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), pp. 382–383. The image of
`Π_{H'} → π₁^ét(𝒳)` in `Gal(H^ur / H) × \widehat{D}` is `Gal(H^ur / (H^ur ∩ H')) × \widehat{D}`,
and its kernel in `Gal(k / H') × \widehat{D}` is `Gal(k / H' H^ur) × {1}`.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem arithToIntegralPi_range_and_ker {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (H' : IntermediateField H (AlgebraicClosure H))
    [FiniteDimensional H H'] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (Set.range (fun γ ↦ integralPiToProd M Ω (genericToIntegralPi M H' Ω γ)) =
      { p | ∀ x : maximalUnramifiedExtension H, (x : AlgebraicClosure H) ∈ H' → p.1 x = x }) ∧
    (arithPiToProd F H H' Ω ''
      ((genericToIntegralPi M H' Ω).toMonoidHom.ker :
        Set (Aut (genericFiberFunctor F H H' Ω))) =
      { p | (∀ x : AlgebraicClosure H, x ∈ H' ⊔ maximalUnramifiedExtension H → p.1 x = x) ∧
            p.2 = 1 }) := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let U := maximalUnramifiedExtension H
  have : Normal H U := maximalUnramifiedExtension_normal
  have : IsGalois H U := ⟨⟩
  let r : Gal(AlgebraicClosure H / H) →* Gal(U / H) := AlgEquiv.restrictNormalHom U
  let e := H'.fixingSubgroupEquiv
  let P := arithPiToProd F H H' Ω
  let Q := genericToIntegralPi M H' Ω
  let Φ := integralPiToProd M Ω
  have hP : Function.Surjective P := (arithGenericPi_isHomeomorph_and_bijective F H H' Ω).1.2
  have hΦ : Function.Injective Φ := (integralPiToProd_spec M Ω).1.1
  have hformula (γ) : Φ (Q γ) = (r (e.symm (P γ).1).val, (P γ).2) :=
    arithToIntegralPi_formula M H' Ω γ
  constructor
  · ext p
    change (∃ γ, Φ (Q γ) = p) ↔ ∀ x : U, (x : AlgebraicClosure H) ∈ H' → p.1 x = x
    constructor
    · rintro ⟨γ, rfl⟩
      rw [hformula]
      exact (rel343_06_restrict_image H' U _).1 ⟨_, rfl⟩
    · intro hp
      obtain ⟨σ, hσ⟩ := (rel343_06_restrict_image H' U p.1).2 hp
      obtain ⟨γ, hγ⟩ := hP (e σ, p.2)
      refine ⟨γ, ?_⟩
      rw [hformula, hγ, MulEquiv.symm_apply_apply]
      exact Prod.ext hσ rfl
  · have hrestrict (σ : H'.fixingSubgroup) : r σ.val = 1 ↔
        ∀ x ∈ H' ⊔ U, σ.val x = x := by
      rw [← MonoidHom.mem_ker]
      change σ.val ∈ (AlgEquiv.restrictNormalHom U).ker ↔ _
      rw [U.restrictNormalHom_ker, ← IntermediateField.mem_fixingSubgroup_iff,
        IntermediateField.fixingSubgroup_sup]
      exact ⟨fun h ↦ ⟨σ.property, h⟩, fun h ↦ h.2⟩
    have hker (γ) : Q γ = 1 ↔
        (∀ x ∈ H' ⊔ U, (P γ).1 x = x) ∧ (P γ).2 = 1 := by
      rw [← hΦ.eq_iff, map_one, hformula, Prod.ext_iff]
      exact and_congr (hrestrict (e.symm (P γ).1)) Iff.rfl
    ext p
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact (hker γ).1 hγ
    · intro hp
      obtain ⟨γ, rfl⟩ := hP p
      exact ⟨γ, (hker γ).2 hp, rfl⟩

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), p. 383. In particular,
`Π_H → π₁^ét(𝒳)` is surjective.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem arithToIntegralPi_H_surjective {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    Function.Surjective (genericToIntegralPi M H Ω) := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let U := maximalUnramifiedExtension H
  have : Normal H U := maximalUnramifiedExtension_normal
  let Φ := integralPiToProd M Ω
  obtain ⟨hΦ, _, hcoords⟩ := integralPiToProd_spec M Ω
  let r : Gal(AlgebraicClosure H / H) →* Gal(U / H) := AlgEquiv.restrictNormalHom U
  have hr : Function.Surjective r :=
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure H)
  intro δ
  obtain ⟨σ, hσ⟩ := hr (Φ δ).1
  let P := arithPiToProd F H H Ω
  obtain ⟨γ, hγ⟩ := (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1.2 (σ, (Φ δ).2)
  refine ⟨γ, hΦ.1 ?_⟩
  have h : Φ (genericToIntegralPi M H Ω γ) =
      (r (P γ).1, (P γ).2) := hcoords γ
  rw [h, show P γ = _ from hγ]
  exact Prod.ext hσ rfl

/-- Paper: Complete Corollary IV.1.2.5.1 (`iv:genintimage`), p. 383. The image of
`Π_{\overline H}` in `π₁^ét(𝒳)` is `{1} × \widehat{D}` and its kernel is `I_z`.
Forward proof: Masullo.PartIV.Chapter1.Gluing. -/
theorem geomToIntegralPi_range_and_ker {g : Ground F H} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    (Set.range (fun γ ↦ integralPiToProd M Ω (genericToIntegralPi M (AlgebraicClosure H) Ω γ)) =
      { p | p.1 = 1 }) ∧
    (genericToIntegralPi M (AlgebraicClosure H) Ω).toMonoidHom.ker =
      (inertiaToGeomPi F H Ω r).toMonoidHom.range := by
  let _ : Algebra (HorizontalField H) Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let U := maximalUnramifiedExtension H
  have : Normal H U := maximalUnramifiedExtension_normal
  let res : Gal(AlgebraicClosure H / H) →* Gal(U / H) := AlgEquiv.restrictNormalHom U
  let Φ := integralPiToProd M Ω
  let f := genericPiMap F H H (AlgebraicClosure H) Ω
  let Q := genericToIntegralPi M (AlgebraicClosure H) Ω
  let ρ := genericPiToScalar F H (AlgebraicClosure H) Ω
  obtain ⟨hΦ, _, hbase⟩ := integralPiToProd_spec M Ω
  obtain ⟨_, _, hρ, hinertia⟩ := geomGenericPi_exact_seq F H Ω r
  have hgal (γ) : arithPiToGal F H H Ω (f γ) = 1 := by
    apply (MonoidHom.mem_ker (f := (arithPiToGal F H H Ω).toMonoidHom)).mp
    rw [← (iInf_arithPi_range_eq F H Ω).2]
    exact ⟨γ, rfl⟩
  have hcoords (γ) : Φ (Q γ) = (1, ρ γ) := by
    calc
      Φ (Q γ) = Φ (genericToIntegralPi M H Ω (f γ)) :=
        congrArg Φ (rel343_06_integral_factor F H (AlgebraicClosure H) Ω M γ)
      _ = (res (arithPiToGal F H H Ω (f γ)), genericPiToScalar F H H Ω (f γ)) := hbase (f γ)
      _ = (1, ρ γ) := Prod.ext (by rw [hgal, map_one])
        (rel343_06_baseChange_scalar F H (AlgebraicClosure H) Ω γ)
  constructor
  · ext p
    change (∃ γ, Φ (Q γ) = p) ↔ p.1 = 1
    constructor
    · rintro ⟨γ, rfl⟩
      exact congrArg Prod.fst (hcoords γ)
    · intro hp
      obtain ⟨γ, hγ⟩ := hρ p.2
      exact ⟨γ, (hcoords γ).trans (Prod.ext hp.symm hγ)⟩
  · rw [hinertia]
    ext γ
    change Q γ = 1 ↔ ρ γ = 1
    rw [← hΦ.1.eq_iff, map_one, hcoords]
    exact ⟨congrArg Prod.snd, fun h ↦ Prod.ext rfl h⟩

end RestrictionOfIntegralCovers

/-! ### Sanity checks and joint witness statements -/

section NonVacuityWitness

private def factorialRootSeq (base : (AlgebraicClosure ℚ)ˣ) : ℕ → (AlgebraicClosure ℚ)ˣ
  | 0 => base
  | k + 1 =>
    let prev := factorialRootSeq base k
    have hpow : ∃ y : AlgebraicClosure ℚ, y ^ (k + 2) = (prev : AlgebraicClosure ℚ) :=
      IsAlgClosed.exists_pow_nat_eq (prev : AlgebraicClosure ℚ) (Nat.succ_pos (k + 1))
    let y := hpow.choose
    have hy : y ^ (k + 2) = (prev : AlgebraicClosure ℚ) := hpow.choose_spec
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero (k + 1))] at hy
      exact prev.ne_zero hy.symm
    Units.mk0 y hy0

private lemma factorialRootSeq_pow_step (base : (AlgebraicClosure ℚ)ˣ) (k : ℕ) :
    factorialRootSeq base (k + 1) ^ (k + 2) = factorialRootSeq base k := by
  apply Units.ext
  change (factorialRootSeq base (k + 1) : AlgebraicClosure ℚ) ^ (k + 2) =
    (factorialRootSeq base k : AlgebraicClosure ℚ)
  dsimp only [factorialRootSeq]
  exact (IsAlgClosed.exists_pow_nat_eq (factorialRootSeq base k : AlgebraicClosure ℚ)
    (Nat.succ_pos (k + 1))).choose_spec

private lemma factorialRootSeq_pow_div (base : (AlgebraicClosure ℚ)ˣ) :
    ∀ a b : ℕ, a ≤ b →
      factorialRootSeq base b ^ ((b + 1).factorial / (a + 1).factorial) =
        factorialRootSeq base a := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Nat.div_self (Nat.factorial_pos _), pow_one]
  | succ k hak ih =>
    have hdvd : (a + 1).factorial ∣ (k + 1).factorial := Nat.factorial_dvd_factorial (Nat.add_le_add_right hak 1)
    have hfac : (k + 2).factorial / (a + 1).factorial =
        (k + 2) * ((k + 1).factorial / (a + 1).factorial) := by
      rw [Nat.factorial_succ, Nat.mul_div_assoc _ hdvd]
    rw [hfac, pow_mul, factorialRootSeq_pow_step, ih]

private lemma factorialRootSeq_compat (base : (AlgebraicClosure ℚ)ˣ) (n r : ℕ+) :
    (factorialRootSeq base ((n * r : ℕ) - 1) ^ (((n * r : ℕ).factorial / (n * r : ℕ)))) ^ (r : ℕ) =
      factorialRootSeq base ((n : ℕ) - 1) ^ ((n : ℕ).factorial / (n : ℕ)) := by
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hnr1 : 1 ≤ (n * r : ℕ) := (n * r).pos
  have hle : (n : ℕ) - 1 ≤ (n * r : ℕ) - 1 := by
    exact Nat.sub_le_sub_right (Nat.le_mul_of_pos_right n r.pos) 1
  have hsub1 : (n : ℕ) - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel hn1
  have hsub2 : (n * r : ℕ) - 1 + 1 = (n * r : ℕ) := Nat.sub_add_cancel hnr1
  have hdvd_nr : (n * r : ℕ) ∣ (n * r : ℕ).factorial := Nat.dvd_factorial (n * r).pos le_rfl
  have hdvd_n : (n : ℕ) ∣ (n : ℕ).factorial := Nat.dvd_factorial n.pos le_rfl
  have hdvd_fac : (n : ℕ).factorial ∣ (n * r : ℕ).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_right n r.pos)
  have hexp :
      ((n * r : ℕ).factorial / (n * r : ℕ)) * (r : ℕ) =
        ((n * r : ℕ).factorial / (n : ℕ).factorial) * ((n : ℕ).factorial / (n : ℕ)) := by
    have h1 : ((n * r : ℕ).factorial / (n * r : ℕ)) * (r : ℕ) * (n : ℕ) =
        (n * r : ℕ).factorial := by
      calc ((n * r : ℕ).factorial / (n * r : ℕ)) * (r : ℕ) * (n : ℕ)
          = ((n * r : ℕ).factorial / (n * r : ℕ)) * ((n : ℕ) * (r : ℕ)) := by ring
        _ = (n * r : ℕ).factorial := Nat.div_mul_cancel hdvd_nr
    have h2 : ((n * r : ℕ).factorial / (n : ℕ).factorial) * ((n : ℕ).factorial / (n : ℕ)) * (n : ℕ) =
        (n * r : ℕ).factorial := by
      rw [mul_assoc, Nat.div_mul_cancel hdvd_n, Nat.div_mul_cancel hdvd_fac]
    exact Nat.eq_of_mul_eq_mul_right n.pos (h1.trans h2.symm)
  rw [← pow_mul, hexp, pow_mul]
  have hdiv := factorialRootSeq_pow_div base ((n : ℕ) - 1) ((n * r : ℕ) - 1) hle
  rw [hsub1, hsub2] at hdiv
  rw [hdiv]

/-- Joint-hypothesis non-vacuity and sanity witness for §§IV.1.2.3–IV.1.2.5 over `F = H = ℚ`:
1. `ParameterInertia ℚ` (`I_z`) contains a nontrivial element `ζ ≠ 1` (with `ζ_2 = -1`);
2. `toScalarLift ℚ ℚ ζ ≠ 1` yet projects to `1 ∈ ℚˣ` under `ScalarLift.proj ℚ ℚ`;
3. `ScalarLift ℚ ℚ` (`\widetilde{D}`) contains a lift `γ` of the nontrivial scalar `-1 ∈ ℚˣ`;
4. `CommGroup.torsion ℚˣ` (`μ(ℚ)`) contains `-1 ≠ 1` (so `|μ(ℚ)| ≥ 2`). -/
theorem geometricGenericFibre_nonvacuous :
    (∃ ζ : ParameterInertia ℚ,
      ζ ≠ 1 ∧
      ParameterInertia.toScalarLift ℚ ℚ ζ ≠ 1 ∧
      ScalarLift.proj ℚ ℚ (ParameterInertia.toScalarLift ℚ ℚ ζ) = 1) ∧
    (∃ γ : ScalarLift ℚ ℚ, ScalarLift.proj ℚ ℚ γ = -1 ∧ γ ≠ 1) ∧
    ((-1 : ℚˣ) ∈ CommGroup.torsion ℚˣ ∧ (-1 : ℚˣ) ≠ 1) := by
  have hneg1_ne_one : (-1 : (AlgebraicClosure ℚ)ˣ) ≠ 1 := by
    intro h
    have hv : (-1 : AlgebraicClosure ℚ) = 1 := congrArg Units.val h
    have h2 : (2 : AlgebraicClosure ℚ) = 0 := by linear_combination -hv
    exact two_ne_zero h2
  -- Construct `γ` lifting `-1 ∈ ℚˣ` via `factorialRootSeq (-1)`
  let γ : ScalarLift ℚ ℚ :=
    { scalar := -1
      coord n := factorialRootSeq (-1) ((n : ℕ) - 1) ^ ((n : ℕ).factorial / (n : ℕ))
      coord_one := by
        change factorialRootSeq (-1) 0 ^ (Nat.factorial 1 / 1) =
          Units.map (groundToAlgClosure ℚ ℚ).toMonoidHom (-1)
        simp [factorialRootSeq]
      coord_pow n r := factorialRootSeq_compat (-1) n r }
  -- Construct `ζ ∈ I_z` with `ζ_n = γ.coord (2 * n) ^ 2`? Even cleaner: take `ζ_n = γ.coord n ^ 2`?
  -- No, `γ.coord 1 = -1` so `γ.coord 2 ^ 2 = -1`, hence `γ.coord n ^ 2` has `(γ.coord 1)^2 = 1`
  -- and `(γ.coord 2)^2 = -1 ≠ 1`!
  have hmap_neg1 : Units.map (groundToAlgClosure ℚ ℚ).toMonoidHom (-1 : ℚˣ) = -1 := by
    apply Units.ext
    change groundToAlgClosure ℚ ℚ (-1 : ℚ) = (-1 : AlgebraicClosure ℚ)
    rw [map_neg, map_one]
  let ζ : ParameterInertia ℚ :=
    { coord n :=
        ⟨γ.coord n ^ 2, by
          rw [mem_rootsOfUnity]
          have h1 := γ.coord_pow 1 n
          rw [one_mul] at h1
          calc (γ.coord n ^ 2) ^ (n : ℕ)
              = (γ.coord n ^ (n : ℕ)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
            _ = (γ.coord 1) ^ 2 := by rw [h1]
            _ = (-1 : (AlgebraicClosure ℚ)ˣ) ^ 2 := by
                rw [γ.coord_one]
                change (Units.map (groundToAlgClosure ℚ ℚ).toMonoidHom (-1 : ℚˣ)) ^ 2 = _
                rw [hmap_neg1]
            _ = 1 := by simp⟩
      compat n r := by
        change (γ.coord (n * r) ^ 2) ^ (r : ℕ) = γ.coord n ^ 2
        rw [← pow_mul, mul_comm 2 (r : ℕ), pow_mul, γ.coord_pow n r] }
  have hζ2 : (ζ.coord ⟨2, by omega⟩ : (AlgebraicClosure ℚ)ˣ) = -1 := by
    change γ.coord ⟨2, by omega⟩ ^ 2 = -1
    have h := γ.coord_pow 1 ⟨2, by omega⟩
    change γ.coord ⟨2, by omega⟩ ^ 2 = γ.coord 1 at h
    rw [h, γ.coord_one]
    exact hmap_neg1
  have hζ_ne : ζ ≠ 1 := by
    intro h
    have h2 : (ζ.coord ⟨2, by omega⟩ : (AlgebraicClosure ℚ)ˣ) = 1 := by rw [h]; rfl
    rw [hζ2] at h2
    exact hneg1_ne_one h2
  have hto_ne : ParameterInertia.toScalarLift ℚ ℚ ζ ≠ 1 := by
    intro h
    have h2 := congrArg (fun c : ScalarLift ℚ ℚ ↦ c.coord ⟨2, by omega⟩) h
    change (ζ.coord ⟨2, by omega⟩ : (AlgebraicClosure ℚ)ˣ) = 1 at h2
    rw [hζ2] at h2
    exact hneg1_ne_one h2
  have hγ_ne : γ ≠ 1 := by
    intro h
    have hs : (-1 : ℚˣ) = 1 := congrArg ScalarLift.scalar h
    have hv : (-1 : ℚ) = 1 := congrArg Units.val hs
    norm_num at hv
  refine ⟨⟨ζ, hζ_ne, hto_ne, rfl⟩, ⟨γ, rfl, hγ_ne⟩, ?_, ?_⟩
  · rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by omega, by simp⟩
  · intro h
    have hv : (-1 : ℚ) = 1 := congrArg Units.val h
    norm_num at hv

section JointArithmetic

private theorem rat_torsion_card : Nat.card (CommGroup.torsion ℚˣ) = 2 := by
  let a : CommGroup.torsion ℚˣ := ⟨-1, by
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by decide, neg_one_sq⟩⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨1, a, ?_, Set.eq_univ_of_forall fun x ↦ ?_⟩
  · intro h
    have hv : (1 : ℚ) = -1 := congrArg (fun x : CommGroup.torsion ℚˣ ↦ (x.val : ℚ)) h
    norm_num at hv
  · have hx : IsOfFinOrder (x.val : ℚ) :=
      (Units.coeHom ℚ).isOfFinOrder ((CommGroup.mem_torsion _).mp x.property)
    rcases le_total (0 : ℚ) (x.val : ℚ) with h | h
    · exact Or.inl (Subtype.ext (Units.ext (hx.eq_one h)))
    · exact Or.inr (Subtype.ext (Units.ext (hx.eq_neg_one h)))

open Polynomial in
private theorem exists_primitive_cube_root_adjoin_finrank :
    ∃ ω : AlgebraicClosure ℚ, IsPrimitiveRoot ω 3 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ {ω}) = 2 := by
  let p : ℚ[X] := X ^ 2 + X + 1
  have hdegree : p.degree = 2 := by
    simpa only [C_1, one_mul] using
      (degree_quadratic (b := (1 : ℚ)) (c := 1) (one_ne_zero : (1 : ℚ) ≠ 0))
  have hdeg : p.natDegree = 2 := natDegree_eq_of_degree_eq_some hdegree
  have hmonic : p.Monic := by
    simpa only [Monic, C_1, one_mul] using
      (leadingCoeff_quadratic (b := (1 : ℚ)) (c := 1) (one_ne_zero : (1 : ℚ) ≠ 0))
  have hirr : Irreducible p := by
    have hpone : p ≠ 1 := fun h ↦ by
      rw [h, natDegree_one] at hdeg
      omega
    refine (hmonic.irreducible_iff_lt_natDegree_lt hpone).mpr fun q _ hq hdvd ↦ ?_
    rw [hdeg, show Finset.Ioc 0 (2 / 2 : ℕ) = {1} from rfl, Finset.mem_singleton] at hq
    obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one hq
    have hp := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans hdvd)
    have he : x ^ 2 + x + 1 = 0 := by
      simpa only [p, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] using hp
    nlinarith only [he, sq_nonneg (2 * x + 1)]
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℚ (AlgebraicClosure ℚ))) (by
    rw [degree_map, hdegree]
    decide)
  have heval : aeval ω p = 0 := by
    simpa only [IsRoot.def, eval_map, aeval_def] using hω
  have hquad : ω ^ 2 + ω + 1 = 0 := by
    simpa only [p, map_add, map_pow, aeval_X, map_one] using heval
  have hcube : ω ^ 3 = 1 := by
    linear_combination (ω - 1) * hquad
  have hne : ω ≠ 1 := by
    intro h
    rw [h] at hquad
    norm_num at hquad
  have hprim : IsPrimitiveRoot ω 3 := IsPrimitiveRoot.iff_orderOf.mpr <|
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hcube)).resolve_left
      (fun h ↦ hne (orderOf_eq_one_iff.mp h))
  refine ⟨ω, hprim, ?_⟩
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ω),
    ← minpoly.eq_of_irreducible_of_monic hirr heval hmonic, hdeg]

-- Integrality of a base element descends along the injective map to the cover.
-- For the refined ring the constant coefficient would then be integral over ℤ.
private theorem cubic_half_plus {k : Type*} [Field k] [CharZero k]
    (E : CommAlgCat.FiniteEtale (HorizontalField k)) [Nontrivial E.obj] :
    let half := algebraMap (HorizontalField k) E.obj
        (algebraMap k (HorizontalField k) (2 : k)⁻¹)
    half ∈ modelPlus k (HorizontalField.powerSeriesSubring k) (op E) ∧
    half ∉ modelPlus k (refinedPlusSubring k) (op E) := by
  let half := algebraMap k (HorizontalField k) (2 : k)⁻¹
  let f := algebraMap (HorizontalField k) E.obj
  have hh : half ∈ HorizontalField.powerSeriesSubring k :=
    (HorizontalField.mem_powerSeriesSubring_iff k half).mpr ⟨_, rfl⟩
  constructor
  · exact isIntegral_algebraMap (x := (⟨f half, ⟨half, hh, rfl⟩⟩ :
      (HorizontalField.powerSeriesSubring k).map f))
  · intro hi
    let A := refinedPlusSubring k
    let B := A.map f
    let e := A.equivMapOfInjective f f.injective
    have he : B.subtype = (f.comp A.subtype).comp e.symm.toRingHom := by
      ext x
      exact (congrArg Subtype.val (e.apply_symm_apply x)).symm
    have hi' : B.subtype.IsIntegralElem (f half) := hi
    rw [he] at hi'
    have hA : IsIntegral A half := (hi'.of_comp).of_map f.injective
    have hmem := (mem_refinedPlusSubring_iff k half).mp
      (refinedPlusSubring_isIntegrallyClosed k half hA)
    have h₀ : IsIntegral ℤ ((2 : k)⁻¹) := by
      have hc := hmem.2
      change (HorizontalField.toLaurentSeries k
        (HorizontalField.ofPowerSeries k (PowerSeries.C ((2 : k)⁻¹)))).coeff 0 ∈ _ at hc
      rwa [ofPowerSeries_coeff_zero, PowerSeries.coeff_zero_C] at hc
    have hq : IsIntegral ℤ ((2 : ℚ)⁻¹) := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (B := k)).mp
      simpa only [map_inv₀, map_ofNat] using h₀
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
      have hn' : (n : ℚ) = (2 : ℚ)⁻¹ := hn
      rw [hn']
      norm_num
    have hz : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega

end JointArithmetic

section JointMovement

local notation "k" => AlgebraicClosure ℚ
local notation "A" => HorizontalField ℚ
local notation "K" => HorizontalField k

@[instance_reducible] private def geomFiberAlgebra (Ω : Type) [Field Ω] [Algebra K Ω] : Algebra K Ω :=
  ((algebraMap K Ω).comp (HorizontalField.map (algebraMap k k))).toAlgebra

-- A fixed point intertwines the action on its source with the Puiseux automorphism.
private theorem geomLift_fixed_eval {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (E : EquivariantGenericCover ℚ k)
    (x : (genericFiberFunctor ℚ ℚ k Ω).obj E) (d : E.alg.obj) (v : puiseuxField r)
    (hv : algHomWith_toRingHom (geomFiberAlgebra Ω) x d = (v : Ω))
    (h : (scalarLiftToGeomPi ℚ ℚ Ω r δ).asIso.hom.app E x = x) :
    algHomWith_toRingHom (geomFiberAlgebra Ω) x (E.act δ.scalar d) =
      (puiseuxAut ℚ ℚ r δ v : Ω) := by
  have he := congrArg (fun y : (genericFiberFunctor ℚ ℚ k Ω).obj E ↦
    algHomWith_toRingHom (geomFiberAlgebra Ω) y d) h
  let w : puiseuxField r := ⟨algHomWith_toRingHom (geomFiberAlgebra Ω) x (E.act δ.scalar d),
    finiteEtale_algHom_mem_puiseuxField ℚ r E.alg x _⟩
  have hw : (puiseuxAut ℚ ℚ r δ).symm w = v := Subtype.ext (he.trans hv)
  exact congrArg (fun t : puiseuxField r ↦ (t : Ω)) ((puiseuxAut ℚ ℚ r δ).symm_apply_eq.mp hw)

-- Starting the factorial tower at a primitive cube root and cubing each coordinate
-- gives an inertia element whose third coordinate is the original root.
private theorem cubic_inertia (ω : k) (hω : IsPrimitiveRoot ω 3) :
    ∃ ζ : ParameterInertia ℚ, ((ζ.coord 3 : kˣ) : k) = ω := by
  let a : kˣ := Units.mk0 ω (hω.ne_zero (by decide))
  let b (n : ℕ+) := factorialRootSeq a ((n : ℕ) - 1) ^ ((n : ℕ).factorial / (n : ℕ))
  have hb (n r : ℕ+) : b (n * r) ^ (r : ℕ) = b n := factorialRootSeq_compat a n r
  have hp (n : ℕ+) : b n ^ (n : ℕ) = a := by
    have h := hb 1 n
    rw [one_mul] at h
    exact h.trans (pow_one a)
  refine ⟨{ coord := fun n ↦ ⟨b n ^ 3, ?_⟩, compat := ?_ }, ?_⟩
  · rw [mem_rootsOfUnity, ← pow_mul, mul_comm, pow_mul, hp]
    exact Units.ext hω.pow_eq_one
  · intro n r
    change (b (n * r) ^ 3) ^ (r : ℕ) = b n ^ 3
    rw [← pow_mul, mul_comm 3, pow_mul, hb]
  · exact congrArg Units.val (hp 3)

private theorem cubic_inertia_moves {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (E : EquivariantGenericCover ℚ k)
    (e : E.alg.obj ≃ₐ[K] AdjoinRoot
      (Polynomial.X ^ 3 - Polynomial.C (HorizontalField.ofPowerSeries k PowerSeries.X)))
    (ζ : ParameterInertia ℚ) (hζ : ((ζ.coord 3 : kˣ) : k) ≠ 1) :
    ∃ x : (genericFiberFunctor ℚ ℚ k Ω).obj E, (inertiaToGeomPi ℚ ℚ Ω r ζ).asIso.hom.app E x ≠ x := by
  let z := HorizontalField.ofPowerSeries k PowerSeries.X
  let f := Polynomial.X ^ 3 - Polynomial.C z
  have hr : r.root 3 ^ 3 = algebraMap K Ω z := by
    have h := r.root_pow 1 3
    rw [one_mul, r.root_one] at h
    exact h
  have hne : r.root 3 ≠ 0 := by
    have hi : Function.Injective (HorizontalField.ofPowerSeries k) :=
      fun _ _ h ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k) h
    intro h
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hr
    have hz : z ≠ 0 := (map_ne_zero_iff _ hi).mpr PowerSeries.X_ne_zero
    exact ((map_ne_zero (algebraMap K Ω)).mpr hz) hr.symm
  let i := (geomFiberAlgebra Ω).algebraMap
  have hf : f.eval₂ i (r.root 3) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hr]
    refine sub_eq_zero.mpr (congrArg (algebraMap K Ω)
      (show z = HorizontalField.map (algebraMap k k) z from ?_))
    apply (HorizontalField.toLaurentSeries k).injective
    ext n
    rfl
  let φ := AdjoinRoot.lift i (r.root 3) hf
  let x : (genericFiberFunctor ℚ ℚ k Ω).obj E := mkAlgHomWith (geomFiberAlgebra Ω)
    (φ.comp e.toRingEquiv.toRingHom) fun t ↦ by
      change φ (e (algebraMap K E.alg.obj t)) = i t
      rw [e.commutes]
      exact AdjoinRoot.lift_of hf
  let d := e.symm (AdjoinRoot.root f)
  let v : puiseuxField r := ⟨r.root 3, le_iSup (fun m : ℕ+ ↦
    IntermediateField.adjoin K {r.root m}) 3 (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))⟩
  have hx : algHomWith_toRingHom (geomFiberAlgebra Ω) x d = r.root 3 :=
    (congrArg φ (e.apply_symm_apply (AdjoinRoot.root f))).trans (AdjoinRoot.lift_root hf)
  refine ⟨x, fun h ↦ ?_⟩
  let δ := ParameterInertia.toScalarLift ℚ ℚ ζ
  have hδ := (geomLift_fixed_eval r δ E x d v hx h).trans ((puiseuxAut_spec ℚ ℚ r δ).2 3)
  rw [show δ.scalar = 1 from rfl, E.act_one, hx] at hδ
  apply hζ
  apply (algebraMap k K).injective
  apply (algebraMap K Ω).injective
  rw [map_one, map_one]
  exact mul_right_cancel₀ hne (hδ.symm.trans (one_mul _).symm)

private def finiteSignKernel : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ) :=
  .ofSubgroup (Units.map (signHom : ℚ →*₀ SignType).toMonoidHom).ker

private theorem neg_one_not_mem_signKernel :
    QuotientGroup.mk (s := finiteSignKernel.toSubgroup) (-1 : ℚˣ) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff, finiteSignKernel, FiniteIndexNormalSubgroup.toSubgroup_ofSubgroup,
    MonoidHom.mem_ker]
  intro h
  have hv := congrArg Units.val h
  change SignType.sign (-1 : ℚ) = 1 at hv
  rw [sign_eq_neg_one_iff.mpr (show (-1 : ℚ) < 0 by norm_num)] at hv
  exact (by decide : (-1 : SignType) ≠ 1) hv

-- The regular action on the sheets of the constant integral cover.
private def scalarQuotientIntegralAction (N : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ)) :
    Action (CommAlgCat.FiniteEtale (𝓞 ℚ))ᵒᵖ ℚˣ := by
  let Q := (GrpCat.of ℚˣ) ⧸ N.toSubgroup
  let R := 𝓞 ℚ
  let B := CommAlgCat.FiniteEtale.of R (Q → R)
  let mapSheet (a : ℚˣ) : B.obj →ₐ[R] B.obj :=
    { toFun := fun f q ↦ f (QuotientGroup.mk a * q)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let μ (f : B.obj →ₐ[R] B.obj) := End.of
    (CommAlgCat.FiniteEtale.ofHom (R := R) (S := Q → R) (T := Q → R) f).op
  refine ⟨op B, { toFun := fun a ↦ μ (mapSheet a), map_one' := ?_, map_mul' := ?_ }⟩
  · have h : mapSheet 1 = AlgHom.id R B.obj := by
      refine AlgHom.ext fun f ↦ funext fun q ↦ ?_
      change f (QuotientGroup.mk (1 : ℚˣ) * q) = f q
      rw [QuotientGroup.mk_one, one_mul]
    exact congrArg μ h
  · intro a b
    have h : mapSheet (a * b) = (mapSheet b).comp (mapSheet a) := by
      refine AlgHom.ext fun f ↦ funext fun q ↦ ?_
      change f (QuotientGroup.mk (a * b) * q) = f (QuotientGroup.mk a * (QuotientGroup.mk b * q))
      rw [QuotientGroup.mk_mul, mul_assoc]
    exact congrArg μ h

private theorem geomLift_moves_sheet {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (E : EquivariantGenericCover ℚ k)
    (y : (genericFiberFunctor ℚ ℚ k Ω).obj E) (d : E.alg.obj)
    (h0 : algHomWith_toRingHom (geomFiberAlgebra Ω) y d = 0)
    (h1 : algHomWith_toRingHom (geomFiberAlgebra Ω) y (E.act δ.scalar d) = 1) :
    (scalarLiftToGeomPi ℚ ℚ Ω r δ).asIso.hom.app E y ≠ y := by
  intro h
  have he := geomLift_fixed_eval r δ E y d 0 h0 h
  rw [h1, map_zero] at he
  exact one_ne_zero he

private theorem scalarProj_ne_of_move {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (N : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ))
    (hδ : QuotientGroup.mk (s := N.toSubgroup) δ.scalar ≠ 1) :
    genericPiToScalar ℚ ℚ k Ω (scalarLiftToGeomPi ℚ ℚ Ω r δ) ≠ 1 := by
  classical
  let E := scalarQuotientCover ℚ k N
  let γ := scalarLiftToGeomPi ℚ ℚ Ω r δ
  let y : (genericFiberFunctor ℚ ℚ k Ω).obj E :=
    let _ := geomFiberAlgebra Ω
    (Algebra.ofId K Ω).comp (Pi.evalAlgHom K _ 1)
  let d : E.alg.obj := fun q ↦ if q = QuotientGroup.mk δ.scalar then 1 else 0
  have h0 : algHomWith_toRingHom (geomFiberAlgebra Ω) y d = 0 := by
    change (geomFiberAlgebra Ω).algebraMap (if 1 = QuotientGroup.mk δ.scalar then 1 else 0) = 0
    rw [ite_eq_right hδ.symm, map_zero]
  have h1 : algHomWith_toRingHom (geomFiberAlgebra Ω) y (E.act δ.scalar d) = 1 := by
    change (geomFiberAlgebra Ω).algebraMap (zScaleEquiv _ (d (QuotientGroup.mk δ.scalar * 1))) = 1
    rw [mul_one]
    simp only [d, ↓reduceIte, map_one]
  intro h
  apply geomLift_moves_sheet r δ E y d h0 h1
  have hs := genericPiToScalar_spec ℚ ℚ k Ω γ N
  rw [h] at hs
  exact hs

private theorem genericToIntegralPi_ne_of_move {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (Y : EquivariantFiniteEtaleCover M)
    (y : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y))
    (γ : Aut (genericFiberFunctor ℚ ℚ k Ω))
    (hmove : γ.asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) y ≠ y) :
    genericToIntegralPi M k Ω γ ≠ 1 := by
  let _ : Algebra A Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let T := restrictToHorizontal M ⋙ horizontalToArithmeticGeneric c
  let a := (horizontalToGenericFiberIso M Ω).app Y
  let b := (genericFiberBaseChangeIso ℚ ℚ ℚ k Ω).app (T.obj Y)
  let i := a ≪≫ b
  intro h
  have hh := congrArg (fun σ : Aut (horizontalFiberFunctor M Ω) ↦
    σ.asIso.hom.app Y (i.inv y)) h
  apply hmove
  have hi (z : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y)) :
      i.hom (i.inv z) = z :=
    congrArg (fun f ↦ f z) i.inv_hom_id
  change i.inv (γ.asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) (i.hom (i.inv y))) =
    i.inv y at hh
  rw [hi] at hh
  exact (hi _).symm.trans ((congrArg i.hom hh).trans (hi y))

private theorem lifted_scalar_moves_integral {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (r : CompatibleZRoots k Ω) (δ : ScalarLift ℚ ℚ) (N : FiniteIndexNormalSubgroup (GrpCat.of ℚˣ))
    (hδ : QuotientGroup.mk (s := N.toSubgroup) δ.scalar ≠ 1) :
    ∃ (Y : EquivariantFiniteEtaleCover M)
      (y : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y)),
      (scalarLiftToGeomPi ℚ ℚ Ω r δ).asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) y ≠ y := by
  classical
  let Q := (GrpCat.of ℚˣ) ⧸ N.toSubgroup
  let B := 𝓞 ℚ
  let P := scalarQuotientIntegralAction N
  let Y := pullbackToQuotientObj M P
  let HE := (restrictToHorizontal M).obj Y
  let GE := (horizontalToArithmeticGeneric c).obj HE
  let E := (restrictIntegralToGeneric M k).obj Y
  let _ : Algebra B A := (horizontalTestObj M).test.algebraMapB.toAlgebra
  let _ : Algebra A K := (HorizontalField.map (algebraMap ℚ k)).toAlgebra
  let _ : Algebra A Ω := (horizontalRingHomFromGeneric c Ω).toAlgebra
  let _ : Algebra B Ω := ((algebraMap A Ω).comp (algebraMap B A)).toAlgebra
  have : IsScalarTower B A Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let x : HE.alg.obj →ₐ[A] Ω := Algebra.TensorProduct.liftEquivRight B A (Q → B) Ω
    ((Algebra.ofId B Ω).comp (Pi.evalAlgHom B _ 1))
  let a := (horizontalToGenericFiberIso M Ω).app Y
  let b := (genericFiberBaseChangeIso ℚ ℚ ℚ k Ω).app GE
  let y : (genericFiberFunctor ℚ ℚ k Ω).obj E := (a ≪≫ b).hom x
  refine ⟨Y, y, ?_⟩
  -- Evaluate at the identity sheet. The characteristic function of the translated
  -- sheet changes from zero to one, even after both changes of scalars.
  let d (q : Q) : B := if q = QuotientGroup.mk δ.scalar then 1 else 0
  let v (p : Q → B) := (1 : A) ⊗ₜ[B] p
  let w (p : Q → B) : E.alg.obj := (1 : K) ⊗ₜ[A] (LogCoordAlg.mk (v p) : LogCoordAlg c HE)
  have hy (p : Q → B) : algHomWith_toRingHom (geomFiberAlgebra Ω) y (w p) = algebraMap B Ω (p 1) := by
    change (geomFiberAlgebra Ω).algebraMap 1 * x (v p) = _
    rw [map_one, one_mul]
    change algebraMap A Ω 1 * algebraMap B Ω (p 1) = _
    rw [map_one, one_mul]
  have hact : E.act δ.scalar (w d) =
      w (fun q ↦ d (QuotientGroup.mk δ.scalar * q)) := by
    have hHE : HE.act δ.scalar (v d) = v (fun q ↦ d (QuotientGroup.mk δ.scalar * q)) := by
      refine (restrictToHorizontal_obj_act M Y δ.scalar (v d)).trans ?_
      exact congrArg (fun t : A ↦ t ⊗ₜ[B] (fun q : Q ↦ d (QuotientGroup.mk δ.scalar * q)))
        (map_one (horizontalActionTestHom M δ.scalar).hom.toRingHom)
    refine (genericBaseChangeAct_tmul ℚ GE δ.scalar (1 : K) (LogCoordAlg.mk (v d))).trans ?_
    rw [map_one]
    exact congrArg (fun t : HE.alg.obj ↦ (1 : K) ⊗ₜ[A] (LogCoordAlg.mk t : LogCoordAlg c HE)) hHE
  apply geomLift_moves_sheet r δ E y (w d)
  · rw [hy d, show d 1 = 0 from ite_eq_right hδ.symm, map_zero]
  · rw [hact]
    refine (hy (fun q ↦ d (QuotientGroup.mk δ.scalar * q))).trans ?_
    rw [mul_one, show d (QuotientGroup.mk δ.scalar) = 1 from ite_eq_left rfl, map_one]

end JointMovement

/-- Paper: Complete IV.1.2.1–5, pp. 379–383. A single rational ground model supports the
generic point, the cubic cover with a fibre moved by parameter inertia, and an integral
cover with a geometric fibre on which a scalar quotient can be detected. -/
theorem jointGeneric :
    let k := AlgebraicClosure ℚ
    let Ω := AlgebraicClosure (HorizontalField k)
    let z := HorizontalField.ofPowerSeries k PowerSeries.X
    let polynomial := Polynomial.X ^ 3 - Polynomial.C z
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (H' : IntermediateField ℚ k) (_ : FiniteDimensional ℚ H')
      (r : CompatibleZRoots k Ω) (E : EquivariantGenericCover ℚ k)
      (_ : E.alg.obj ≃ₐ[HorizontalField k] AdjoinRoot polynomial)
      (ζ : ParameterInertia ℚ) (x : (genericFiberFunctor ℚ ℚ k Ω).obj E)
      (Y : EquivariantFiniteEtaleCover M),
      Module.finrank ℚ H' = 2 ∧ Nat.card (CommGroup.torsion ℚˣ) = 2 ∧
      (genericPoint M ℚ).coord 1 ≠ 0 ∧
      equivariantAnalyticModel ℚ k (refinedPlusSubring k) E ∧
      equivariantAnalyticModel ℚ k (HorizontalField.powerSeriesSubring k) E ∧
      (let half := algebraMap (HorizontalField k) E.alg.obj
          (algebraMap k (HorizontalField k) (2 : k)⁻¹)
       half ∈ modelPlus k (HorizontalField.powerSeriesSubring k) (op E.alg) ∧
       half ∉ modelPlus k (refinedPlusSubring k) (op E.alg)) ∧
      (inertiaToGeomPi ℚ ℚ Ω r ζ).asIso.hom.app E x ≠ x ∧
      ∃ (y : (genericFiberFunctor ℚ ℚ k Ω).obj ((restrictIntegralToGeneric M k).obj Y))
        (γ : Aut (genericFiberFunctor ℚ ℚ k Ω)),
        genericPiToScalar ℚ ℚ k Ω γ ≠ 1 ∧ genericToIntegralPi M k Ω γ ≠ 1 ∧
        γ.asIso.hom.app ((restrictIntegralToGeneric M k).obj Y) y ≠ y := by
  let k := AlgebraicClosure ℚ
  let Ω := AlgebraicClosure (HorizontalField k)
  obtain ⟨g, c, M, -, -, hpt, -⟩ := rational_perfectedDisc_nonvacuous
  have hgpt : (genericPoint M ℚ).coord 1 ≠ 0 := by
    intro h
    have hz : ((genericPoint M ℚ).coord 1 : HorizontalField ℚ) = 0 := h
    apply hpt
    exact ((horizontalLogEquiv_spec M).2.2 1).symm.trans
      ((congrArg (horizontalLogEquiv c) hz).trans (map_zero _))
  obtain ⟨ω, hω, hH'⟩ := exists_primitive_cube_root_adjoin_finrank
  let H' := IntermediateField.adjoin ℚ {ω}
  have hfin : FiniteDimensional ℚ H' :=
    Module.finite_of_finrank_pos (hH'.symm ▸ (by decide : 0 < 2))
  obtain ⟨r⟩ := exists_compatibleZRoots k Ω
  obtain ⟨b, hb⟩ := exists_rat_cubeRoot_hom
  obtain ⟨E, e, -, -⟩ := ratCubeRootCover_no_numberField_descent b hb
  obtain ⟨ζ, hζ⟩ := cubic_inertia ω hω
  obtain ⟨x, hx⟩ := cubic_inertia_moves r E e ζ (hζ.trans_ne (hω.ne_one (by decide)))
  have : Nontrivial E.alg.obj := (algHomWith_toRingHom (geomFiberAlgebra Ω) x).domain_nontrivial
  obtain ⟨hR, hO⟩ := (equivariant_refined_restriction ℚ k).1 E
  obtain ⟨δ, hδ, -⟩ := geometricGenericFibre_nonvacuous.2.1
  have hq : QuotientGroup.mk (s := finiteSignKernel.toSubgroup) δ.scalar ≠ 1 := by
    rw [show δ.scalar = -1 from hδ]
    exact neg_one_not_mem_signKernel
  obtain ⟨Y, y, hy⟩ := lifted_scalar_moves_integral M Ω r δ finiteSignKernel hq
  let γ := scalarLiftToGeomPi ℚ ℚ Ω r δ
  exact ⟨g, c, M, H', hfin, r, E, e, ζ, x, Y, hH', rat_torsion_card, hgpt, hR, hO,
    cubic_half_plus E.alg, hx, y, γ, scalarProj_ne_of_move r δ finiteSignKernel hq,
    genericToIntegralPi_ne_of_move M Ω Y y γ hy, hy⟩

end NonVacuityWitness

end Masullo.PartIV.Chapter1
