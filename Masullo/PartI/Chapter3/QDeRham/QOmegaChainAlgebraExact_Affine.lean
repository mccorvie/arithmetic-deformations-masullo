module

public import Masullo.PartI.Chapter3.QDeRham.HabiroAlgebraFunctor
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeScalars.Algebra
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Affine_Imports

/-!
# Taylor expansion before algebra totalization

The finite calculations adapt TaylorComparison.Coefficients and
TaylorComparison.TaylorNatural. We keep the maps of commutative algebras
at each stage so that the filtered colimit and the algebra totalization
carry the same comparison. The underlying module map alone does not
specify the unit and product identities for the algebra functor.
-/

noncomputable section
namespace Masullo.ADII.Hab.AlgebraExpansion
open Masullo.ADII.Scholze Masullo.ADII.Higher

section Coefficients
open CategoryTheory _root_.Masullo.ADII.Affine ToricPresentation
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  (U : ToricPresentation e R) (V : ToricPresentation k R')

private theorem map_level (n : ℕ) :
    U.fractional.H n ≤ ((OrderRing.localD U.toPresentation poly).H n).comap
      (toCompletion (U.Bf U.J)).toRingHom := by
  apply OrderRing.map_H U.fractional (OrderRing.localD U.toPresentation poly)
    (PresentationMap.id U.toAmbient U.J)
  · apply RingHom.ext
    intro x
    refine ((toCompletion (U.Bf U.J)).commutes x).trans (congrArg (algebraMap _ _) ?_)
    change x = TauCeti.PreLambdaHom.id _ x
    rw [TauCeti.PreLambdaHom.coe_id, id_eq]
  · rw [completedMap_id]
    rfl

private def comparison : U.habiroEnvelope →+* coefficient U :=
  U.fractional.HSystem.map (OrderRing.localD U.toPresentation poly).HSystem
    (toCompletion (U.Bf U.J)).toRingHom id monotone_id (map_level U)

private theorem polynomial (s : S) :
    comparison U (algebraMap Habiro U.habiroEnvelope (algebraMap S Habiro s)) =
      algebraMap Sh (coefficient U) (algebraMap S Sh s) := by
  rw [← U.toHabiroEnvelope_algebraMap]
  let Y := OrderRing.localD U.toPresentation poly
  refine (U.fractional.HSystem.map_of Y.HSystem _ id monotone_id (map_level U) _).trans ?_
  let f := ((algebraMap P[e] (U.Bf U.J)).comp (algebraMap S P[e])).toIntAlgHom
  exact congrArg Y.HSystem.of (AdicCompletion.mapₐ_of (I := Ideal.span {h})
    (I' := Ideal.span {parameter (U.Bf U.J)}) f
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _)))) s).symm

private theorem decomp (x : Habiro) :
    ∃ (y : Habiro) (s : S), x = algebraMap S Habiro s + algebraMap S Habiro h * y := by
  obtain ⟨u, hu⟩ := (quotient_bijective isTaylorOrCyclotomic_h (le_refl 1)).surjective
    (Ideal.Quotient.mk _ x)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [Ideal.quotientMap_mk] at hu
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hu.symm)
  rw [pow_one] at hy
  exact ⟨y, s, (sub_eq_iff_eq_add'.mp hy)⟩

/-- Agreement on polynomials forces agreement on the Habiro ring. Successive
expansions modulo h give a homogeneous recurrence for the differences, which
has only the zero solution in the derived complete coefficient module. -/
private theorem scalars (x : Habiro) :
    comparison U (algebraMap Habiro U.habiroEnvelope x) =
      algebraMap Sh (coefficient U) (taylor x) := by
  let M := Comparison.underlying.obj (coefficient U)
  have hd := (CompletionPair.localPolynomial U.toPresentation poly).derivedComplete
  have hi := ((DerivedCompleteRecurrence.isDerivedCompleteModule_iff_forall_bijective_recurrence
    _ M).mp hd _ (Ideal.mem_span_singleton_self _)).injective
  choose y s hs using decomp
  let φ := (comparison U).comp (algebraMap Habiro U.habiroEnvelope)
  let ψ := (algebraMap Sh (coefficient U)).comp taylor
  let a : ℕ → Habiro := fun n => y^[n] x
  let b : ℕ → M := fun n => φ (a n) - ψ (a n)
  have hpoly (t : S) : φ (algebraMap S Habiro t) = ψ (algebraMap S Habiro t) := by
    exact (polynomial U t).trans (congrArg (algebraMap Sh (coefficient U)) (taylor_algebraMap t).symm)
  have hb : b = 0 := by
    apply hi
    rw [map_zero]
    funext n
    rw [DerivedCompleteRecurrence.recurrence_apply]
    apply sub_eq_zero.mpr
    change φ (a n) - ψ (a n) = algebraMap S Sh h • (φ (a (n+1)) - ψ (a (n+1)))
    have ha : a n = algebraMap S Habiro (s (a n)) + algebraMap S Habiro h * a (n+1) := by
      rw [show a (n+1) = y (a n) from Function.iterate_succ_apply' y n x]
      exact hs _
    conv_lhs => rw [ha, map_add, map_add, map_mul, map_mul, hpoly, add_sub_add_left_eq_sub,
      ← hpoly, show φ (algebraMap S Habiro h) = _ from polynomial U h]
    rw [Algebra.smul_def, mul_sub]
  exact sub_eq_zero.mp (congrFun hb 0)

local notation "U₀" => Taylor.underlying
local notation "U₁" => Taylor.restricted
local notation "alg" => RelativeTotal.restrictAlgebras taylor

private def expansion : U.habiroEnvelope ⟶ (alg).obj (coefficient U) :=
  ConcreteCategory.ofHom (C := CommAlgCat Habiro)
    (show U.habiroEnvelope →ₐ[Habiro] (alg).obj (coefficient U) from
      { comparison U with commutes' := scalars U })

private def linear : (U₀).obj U.habiroEnvelope ⟶ (U₁).obj (coefficient U) :=
  (U₀).map (expansion U)

local notation "Y(" U ")" => (OrderRing.localD (ToricPresentation.toPresentation U) poly)
local notation "H" => algebraMap S Habiro h

private theorem smul_left (x : (U₀).obj U.habiroEnvelope) :
    H • x = parameter U.fractional.HLimit * (show U.fractional.HLimit from x) := by
  change H • (show U.habiroEnvelope from x) = _
  rw [Algebra.smul_def, ← U.toHabiroEnvelope_algebraMap]
  rfl

private theorem smul_right (x : (U₁).obj (coefficient U)) :
    H • x = parameter Y(U).HLimit * (show Y(U).HLimit from x) := by
  change taylor H • (show coefficient U from x) = _
  rw [taylor_algebraMap, Algebra.smul_def]
  have he : algebraMap Sh (coefficient U) (algebraMap S Sh h) = parameter Y(U).HLimit := by
    change (OrderRing.localD _ _).completedBaseMap (AdicCompletion.of _ S h) = _
    exact congrArg (OrderRing.localD _ _).HSystem.of
      ((AdicCompletion.mapₐ_of _ _ h).trans
        ((toCompletion (U.Bf U.J)).commutes (algebraMap S _ h)))
  rw [he]
  rfl

private def fibre {A : CommAlgCat.{0} P[e]} (X : OrderRing U.toPresentation A) :
    (X.HLimit ⧸ Ideal.span {parameter X.HLimit}) ≃+*
      (pdSystem U.specialEnvelope.object.dividedPowers).limit :=
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  letI := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  X.specialFiberEquiv.toRingEquiv

private theorem special (x : U.fractional.HLimit) :
    (fibre U Y(U)) (Ideal.Quotient.mk _ (comparison U x)) =
      (fibre U U.fractional) (Ideal.Quotient.mk _ x) := by
  apply Subtype.ext
  funext n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hy : (show Y(U).HLimit from comparison U x).val n =
      Ideal.Quotient.mk _ (toCompletion (U.Bf U.J) a) := by
    change Ideal.quotientMap _ _ (map_level U n) (x.val n) = _
    rw [← ha]
    rfl
  let F := pdSystem (R := U.C) U.specialEnvelope.object.dividedPowers
  let := (F.of.comp (algebraMap P[e] U.C)).toAlgebra
  exact (Y(U).exists_specialFiberEquiv.choose_spec (comparison U x) n _ hy).trans
    (U.fractional.exists_specialFiberEquiv.choose_spec x n _ ha.symm).symm

/-- The two special-fibre maps agree on every factorial residue. -/
private theorem reduction : Reduction H (linear U) := by
  refine ⟨fun x y hxy => U.fractional.H_limit_regular
    ((smul_left U x).symm.trans (hxy.trans (smul_left U y))),
    fun x y hxy => Y(U).H_limit_regular
      ((smul_right U x).symm.trans (hxy.trans (smul_right U y))), ?_, ?_⟩
  · intro y
    obtain ⟨a, ha⟩ := (fibre U U.fractional).surjective
      ((fibre U Y(U)) (Ideal.Quotient.mk _ y))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have he := (fibre U Y(U)).injective ((special U x).trans ha).symm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
    exact ⟨x, z, hz.trans (smul_right U z).symm⟩
  · intro x y he
    have hy : Ideal.Quotient.mk (Ideal.span {parameter Y(U).HLimit}) (comparison U x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ⟨y, he.trans (smul_right U y)⟩)
    have hx : Ideal.Quotient.mk (Ideal.span {parameter U.fractional.HLimit})
        (show U.fractional.HLimit from x) = 0 := by
      apply (fibre U U.fractional).injective
      rw [← special, hy, map_zero, map_zero]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    exact ⟨z, hz.trans (smul_left U z).symm⟩

private theorem fractions (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : U.Bf U.J) :
    g.completedMap (toCompletion _ x) = toCompletion (V.Bf V.J) (fractionalMap g x) := by
  have hp : fractionalMap g (parameter (U.Bf U.J)) = parameter (V.Bf V.J) := by
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [parameter, ← (U.includeFraction U.J p).commutes, fractionalMap_includeFraction,
      parameter, ← (V.includeFraction V.J p).commutes, ← g.over h]
    exact congrArg (V.includeFraction V.J p)
      (Subtype.ext (IsLocalization.map_eq (M := U.denoms p) (T := V.denoms p)
        (g.maps_denoms p) _))
  let f := (fractionalMap g).toIntAlgHom
  have hf : Ideal.span {parameter (U.Bf U.J)} ≤
      (Ideal.span {parameter (V.Bf V.J)}).comap f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_comap.mpr
      (show fractionalMap g _ ∈ _ from hp.symm ▸ Ideal.mem_span_singleton_self _)))
  let G : completed (U.Bf U.J) →+* completed (V.Bf V.J) := (AdicCompletion.mapₐ f hf).toRingHom
  have hG (a : U.Bf U.J) : G (toCompletion _ a) = toCompletion _ (fractionalMap g a) :=
    AdicCompletion.mapₐ_of f hf a
  have he : g.completedMap = G := by
    refine g.exists_completedMap.unique g.completedMap_apply (fun p y => ?_)
    rw [hG, fractionalMap_includeFraction]
  rw [he, hG]

/-- Naturality on the maps of presentations, evaluated on compatible residues. -/
private theorem natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (x : (U₀).obj U.habiroEnvelope) :
    linear V (habiroEnvelopeMap g x) =
      U.localCompletedMap V.toPresentation poly poly g (linear U x) := by
  apply Subtype.ext
  funext n
  let b : U.fractional.HLimit := x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (b.val n)
  change Ideal.quotientMap _ _ (map_level V n)
      (Ideal.quotientMap _ _ (fractionalMap_H g n) (b.val n)) =
    Ideal.quotientMap _ _ (U.local_map_H V.toPresentation poly poly g n)
      (Ideal.quotientMap _ _ (map_level U n) (b.val n))
  erw [← ha]
  exact congrArg (Ideal.Quotient.mk (Y(V).H n)) (fractions U V g a).symm

end Coefficients

open CategoryTheory Limits SimplexCategory AlgebraicTopology
  _root_.Masullo.ADII.Affine
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H" => algebraMap S Habiro h
local notation "U₀" => Taylor.underlying
local notation "U₁" => RelativeTotal.restrictAlgebras taylor ⋙ Taylor.underlying
local notation "W₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₀
local notation "W₁" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₁

local notation "alg" => RelativeTotal.restrictAlgebras taylor
local notation "WA" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) (alg)

section Stages

private theorem presentation_ext {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {D : ToricPresentation n T} {E : ToricPresentation m T'}
    {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Taylor expansion on the nerve
of a finite presentation commutes with every relabelling of blocks. -/
private def finiteTaylor {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) : cech habiroData U ⟶ finiteCech U ⋙ alg where
  app a := expansion (U.blocks a.len)
  naturality a b f := by
    let g := (U.blocks a.len).exists_rename (U.blocks b.len)
      (ToricPresentation.blockIndex f.toOrderHom) (U.blockIndex_eval f.toOrderHom)
    have he : blockPresentationMap U f.toOrderHom = g.choose :=
      presentation_ext ((blockPresentationMap_toRingHom U _).trans g.choose_spec.symm)
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    refine (natural _ _ (blockPresentationMap U f.toOrderHom) x).trans ?_
    rw [he]
    rfl

/-- Paper: Complete (I.1.6.1.2), p. 42. Both substitutions for an arbitrary
algebra map use the same polynomial map, even for repeated image labels. -/
private theorem finiteTaylor_natural {A B : Sm} (f : A ⟶ B) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (Hab.stageMap habiroData f V W hw) ≫ finiteTaylor (stage B W) =
      finiteTaylor (stage A V) ≫ (WA).map (Affine.stageMap f V W hw) := by
  apply NatTrans.ext
  funext a
  let v := labelMap f V W hw
  obtain ⟨g, _, hg, eg⟩ := Hab.substitution_app habiroData (stage A V) (stage B W) _ v
    (stage_eval_labelMap f V W hw) a
  obtain ⟨g', hg', eg'⟩ := Affine.substitution_spec (stage A V) (stage B W) _ v
    (labelMap_eval f V W hw) a
  have e : g' = g := presentation_ext (hg'.trans hg.symm)
  subst g'
  change ((Hab.stageMap habiroData f V W hw).app a) ≫ _ =
    _ ≫ (alg).map ((Affine.stageMap f V W hw).app a)
  unfold Hab.stageMap
  rw [eg]
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact (natural _ _ g x).trans (RingHom.congr_fun eg' _).symm

end Stages

section Colimit
variable (A : Sm)

private def stagesTaylor :
    Hab.stages habiroData A ⟶ Affine.stages A ⋙ WA where
  app V := finiteTaylor (stage A V)
  naturality V W i := finiteTaylor_natural (𝟙 A) V W (fun _ hx => leOfHom i hx)

private def nerve : Hab.common habiroData A ⟶ Affine.common A ⋙ alg :=
  (colimit.isColimit (Hab.stages habiroData A)).map
    ((WA).mapCocone (colimit.cocone (Affine.stages A))) (stagesTaylor A)

private theorem ι_nerve (V : generatingSets A.obj) :
    colimit.ι (Hab.stages habiroData A) V ≫ nerve A =
      finiteTaylor (stage A V) ≫ (WA).map (colimit.ι (Affine.stages A) V) :=
  (colimit.isColimit (Hab.stages habiroData A)).ι_map
    ((WA).mapCocone (colimit.cocone (Affine.stages A))) (stagesTaylor A) V

private def sourceCocone :=
  (W₀).mapCocone (colimit.cocone (Hab.stages habiroData A))

private def targetCocone :=
  (W₁).mapCocone (colimit.cocone (Affine.stages A))

local notation "ev" => evaluation SimplexCategory (ModuleCat Habiro)

private def sourceColimitAt (a : SimplexCategory) :
    IsColimit ((forget (ModuleCat.{0} Habiro)).mapCocone
      (((ev).obj a).mapCocone (sourceCocone A))) := by
  let := generatingSets_filtered A
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a)
      (colimit.isColimit (Hab.stages habiroData A)))

private def targetColimitAt (a : SimplexCategory) :
    IsColimit ((forget (ModuleCat.{0} Habiro)).mapCocone
      (((ev).obj a).mapCocone (targetCocone A))) := by
  let := generatingSets_filtered A
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Sh))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj a)
      (colimit.isColimit (Affine.stages A)))

private theorem nerve_reduction (a : SimplexCategory) :
    Reduction H ((U₀).map ((nerve A).app a)) := by
  let := generatingSets_filtered A
  exact Reduction.filtered (sourceColimitAt A a) (targetColimitAt A a)
    (Functor.whiskerRight (Functor.whiskerRight (stagesTaylor A) (W₀)) ((ev).obj a))
    (fun V => reduction ((stage A V).blocks a.len)) ((U₀).map ((nerve A).app a))
    (fun V => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι_nerve A V) a) x)

end Colimit

private def transformation : Hab.commonFunctor habiroData ⟶ Affine.commonFunctor ⋙ WA where
  app := nerve
  naturality A B f := by
    apply (colimit.isColimit (Hab.stages habiroData A)).hom_ext
    intro V
    obtain ⟨W, hw⟩ := exists_targetStage f V
    change colimit.ι (Hab.stages habiroData A) V ≫ Hab.commonMap habiroData f ≫ nerve B =
      colimit.ι (Hab.stages habiroData A) V ≫ nerve A ≫ (WA).map (Affine.commonMap f)
    erw [← Category.assoc, Hab.ι_commonMap habiroData f V W hw, Category.assoc, ι_nerve,
      ← Category.assoc, finiteTaylor_natural, Category.assoc, ← Functor.map_comp,
      ← Affine.ι_commonMap f V W hw, Functor.map_comp, ← Category.assoc, ← ι_nerve, Category.assoc]

open Pretriangulated CochainComplex.DerivedTensor
attribute [local instance] HasDerivedCategory.standard

local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "Q" => DerivedCategory.Q (C := (ModuleCat Habiro : Type 1))
local notation "red" => derivedReduction (H)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)
local notation "Ext" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Habiro)

private theorem reduce_alternating (A : Sm) :
    let f := (Alt).map ((W₀).map (nerve A))
    IsIso ((red).map ((Q).map ((Ext).map f))) := by
  intro f
  let u := (Ext).map f
  let Z := (Q).obj (CochainComplex.mappingCone u)
  have hi : IsIso ((H) • 𝟙 Z) :=
    Reduction.cone (g := f) (fun n => nerve_reduction A ⦋n⦌)
  let M := (DerivedCategory.singleFunctor (ModuleCat Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))
  let T := canonicalDerivedTensorProduct Habiro
  let := T.commShift_left M
  have := T.exact_left M
  apply (Triangle.isZero₃_iff_isIso₁ _ ((T.tensor.flip.obj M).map_distinguished _
    (DerivedCategory.mappingCone_triangle_distinguished u))).mp
  change IsZero ((red).obj Z)
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((red).map ((H) • 𝟙 Z)),
    derivedReduction_map_scalar, comp_zero, comp_zero]

private theorem reduce_algebra (A : Sm) :
    IsIso ((red).map ((Q).map ((Ev).map ((RelativeAlgebra.functor Habiro).map (nerve A))))) := by
  let K := RelativeAlgebra.functor Habiro ⋙ Ev
  let L := RelativeAlgebra.modules Habiro ⋙ Alt ⋙ Ext
  let v := RelativeAlgebra.toAlternating Habiro
  have hl (D) : IsIso ((Q).map (v.app D)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (RelativeAlgebra.quasiIso_toAlternating_app _ D)
  have he : K.map (nerve A) ≫ v.app _ = v.app _ ≫ L.map (nerve A) := v.naturality _
  have hi : IsIso ((red).map ((Q).map (L.map (nerve A)))) := reduce_alternating A
  change IsIso ((red).map ((Q).map (K.map (nerve A))))
  rw [← isIso_comp_right_iff _ ((red).map ((Q).map (v.app (Affine.common A ⋙ alg)))),
    ← Functor.map_comp, ← Functor.map_comp, he, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Taylor expansion gives
a strict map on the two algebra totalizations taken over the Habiro ring.
It is invertible after derived reduction modulo h. -/
public theorem exists_comparison :
    ∃ u : habiroAlgebraFunctor ⟶ (Affine.commonFunctor ⋙ WA) ⋙ RelativeAlgebra.functor Habiro,
      ∀ A, IsIso ((red).map ((Ev ⋙ DerivedCategory.Q).map (u.app A))) :=
  ⟨Functor.whiskerRight transformation (RelativeAlgebra.functor Habiro), reduce_algebra⟩

end Masullo.ADII.Hab.AlgebraExpansion
