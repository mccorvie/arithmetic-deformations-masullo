module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSections
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeTranspose
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalScalars

/-!
# Reading the formal augmentation on a strict presheaf complex

Paper: Complete I.3.5.3.2, pp. 103–104. Evaluate a single presheaf
complex on both systems of opens and retain the actual arrows of the
presheaf. The scalar comparison respects the restriction of diagrams.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta

open CategoryTheory Limits DerivedCategory Opposite HomologicalComplex
open FormalLeg.PushComposition Stacks.DerivedFunctor
attribute [local instance] HasDerivedCategory.standard

variable {C : Type 1} [Category.{0} C] {I J : Type} [SmallCategory I] [SmallCategory J]
  {A : Type 1} [CommRing A] {R : Type} [CommRing R] (ψ : R ≃+* A)
  (x : I ⥤ Cᵒᵖ) (k : J ⥤ I) (y : J ⥤ Cᵒᵖ) (s : k ⋙ x ⟶ y)
local notation "M" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "D" L:max => Functor.mapDerivedCategory L
local notation "H" L:max => Functor.mapHomologicalComplex L (ComplexShape.up ℤ)
local notation "P" t:max => Functor.obj (Functor.whiskeringLeft _ _ M) t
local notation "W" t:max => Functor.obj (Functor.whiskeringLeft _ _ N) t
local notation "E" i:max => Equivalence.functor (coverScalars (I := i) A ψ)
local notation "φ" L:max => Functor.mapDerivedCategoryFactors L
local notation "low" => H (ModuleCat.restrictScalars (RingEquiv.toRingHom ψ) : M ⥤ N)

section

variable {T : DerivedCategory (I ⥤ ModuleCat.{1} A)}
  {U : DerivedCategory (J ⥤ ModuleCat.{1} A)}
  {T₁ : DerivedCategory (I ⥤ ModuleCat.{1} A)}
  {U₁ : DerivedCategory (J ⥤ ModuleCat.{1} A)}
  {f : ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj k).mapDerivedCategory.obj T ⟶ U}
  {g : ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj k).mapDerivedCategory.obj T₁ ⟶ U₁}

theorem lower_transport (a : T ≅ T₁) (b : U ≅ U₁)
    (h : (D (P k)).map a.hom ≫ g = f ≫ b.hom)
    (hf : Effective (D (W k)) (lowerArrow ψ k f)) :
    Effective (D (W k)) (lowerArrow ψ k g) := by
  refine Effective.transport ((D (E I)).mapIso a) ((D (E J)).mapIso b) ?_ hf
  have hn := (scalarExchange ψ k).hom.naturality a.hom
  dsimp only [Functor.comp_map] at hn
  unfold lowerArrow
  erw [reassoc_of% hn, ← Functor.map_comp, h, Functor.map_comp, Category.assoc ((scalarExchange ψ k).hom.app T)]
  rfl

end

variable (Z : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} A) ℤ)
local notation "z" => HomologicalComplex.asFunctor Z
local notation "a" => Functor.whiskerRight s z

/-- The restriction of sections on strict complexes, with scalars lowered. -/
@[expose] def strictSelection :
    (H (W k)).obj ((H (E I)).obj ((H (P x)).obj Z)) ⟶
      (H (E J)).obj ((H (P y)).obj Z) :=
  collectQ.map (Functor.whiskerRight (a) (low))

theorem moveIndex_strict :
    (D (P k)).map ((φ (P x)).hom.app Z) ≫ strictArrow k (T := x ⋙ z) (X := y ⋙ z) (a) =
      (moveIndex A x k y s).app (Q.obj Z) ≫ (φ (P y)).hom.app Z := by
  have h := forward_represents (P x) (P k) (P y)
    ((Functor.whiskeringLeft _ _ M).map s) Z
  rw [compFac_hom_app, Category.assoc] at h
  refine Eq.symm (h.trans ?_)
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg Q.map (Category.id_comp _)))

theorem effective_move
    (h : Effective (D (W k)) ((φ (W k)).hom.app ((H (E I)).obj ((H (P x)).obj Z)) ≫
      Q.map (strictSelection ψ x k y s Z))) :
    Effective (D (W k)) (lowerArrow ψ k ((moveIndex A x k y s).app (Q.obj Z))) := by
  have e : Effective (D (W k)) (lowerArrow ψ k
      (strictArrow k (T := x ⋙ z) (X := y ⋙ z) (a))) :=
    Effective.transport ((φ (E I)).app ((H (P x)).obj Z)).symm
      ((φ (E J)).app ((H (P y)).obj Z)).symm (strictArrow_lower k ψ
        (T := x ⋙ z) (U := y ⋙ z) (a)).symm h
  apply lower_transport ψ k ((φ (P x)).app Z).symm ((φ (P y)).app Z).symm _ e
  have t := moveIndex_strict x k y s Z
  erw [← cancel_epi ((D (P k)).map ((φ (P x)).hom.app Z)), ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc, t, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

section

open PullbackClosure PullbackFinal ProperPullback FormalLeg
attribute [local instance 10000] directSheafify
attribute [local instance] pushModuleGrothendieck

variable (U : GrothendieckTopology C)

private theorem resolvePresheaf (L : DerivedCategory (Sheaf U M)) :
    ∃ K : CochainComplex (Sheaf U M) ℤ, K.IsKInjective ∧
      Nonempty (Q.obj ((H (sheafToPresheaf U M)).obj K) ≅
        (totalRightDerived (sheafToPresheaf U M)).obj L) := by
  let X := Q.objPreimage L
  obtain ⟨K, j, hj, hq⟩ := Stacks.Cohomology.Localization.enoughKInjectives X
  let F := sheafToPresheaf U M
  let e : Q.obj K ≅ L := (asIso (Q.map j)).symm ≪≫ Q.objObjPreimageIso L
  have := isIso_totalRightDerivedUnit_app_of_isKInjective F K
  exact ⟨K, hj, ⟨(quotientCompQhIso _).symm.app _ ≪≫
    Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).symm.app K) ≪≫
    asIso (((homotopyMap F).totalRightDerivedUnit Qh
      (HomotopyCategory.quasiIso _ (.up ℤ))).app ((HomotopyCategory.quotient _ (.up ℤ)).obj K)) ≪≫
    (totalRightDerived F).mapIso ((quotientCompQhIso _).app K ≪≫ e)⟩⟩

/-- Transfer the strict diagram criterion to the given unbounded
derived sheaf, without a boundedness assumption. -/
theorem effective_subopens (L : DerivedCategory (Sheaf U M))
    (h : ∀ K : CochainComplex (Sheaf U M) ℤ, K.IsKInjective →
      Effective (D (W k)) ((φ (W k)).hom.app ((H (coverSiteSections U A x ψ)).obj K) ≫
        Q.map (strictSelection ψ x k y s ((H (sheafToPresheaf U M)).obj K)))) :
    Effective (D (W k)) (onSubopens ψ U k x y s L) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := resolvePresheaf U L
  have he := effective_move ψ x k y s ((H (sheafToPresheaf U M)).obj K) (h K hK)
  have h₁ : Effective (D (W k)) (lowerArrow ψ k (refineRows A U k x y s L)) :=
    lower_transport ψ k ((D (P x)).mapIso e) ((D (P y)).mapIso e)
      ((moveIndex A x k y s).naturality e.hom) he
  refine Effective.transport ((coverSectionsIso U A x ψ).app L).symm (Iso.refl _) ?_ h₁
  unfold onSubopens
  erw [Iso.symm_hom, Iso.app_inv, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.refl_hom, Category.comp_id]
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.PointwiseEta
