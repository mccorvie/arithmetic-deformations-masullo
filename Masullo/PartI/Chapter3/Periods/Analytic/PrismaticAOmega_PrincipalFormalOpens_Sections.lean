module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameCechMap_Completion
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Augmentation
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Diagrams
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Sections_Imports

/-!
# Principal sections on the affine generic fibre

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(vi) and Proposition 9.14. The
complex of presheaves `principalSections c (smoothModel c E)` is computed on the pro-étale site of
`affineGeneric c E`, with sections taken over the opens `|f| = 1`.

* `periodModuleIso`, `periodComplexIso`: transport of the period sheaves along `smoothModelRigidIso`.
* `diagramSections`: derived sections over a diagram of pro-étale objects of `affineGeneric c E`.
* `principalSectionsIso`: `principalSections` is computed on the opens `|e b| = 1` for a choice of
  presenting elements `e`. By `principalSectionsIso_change` the choice does not matter.
* `sectionsAugmentation`: the map from `principalSections` to sections over an augmented diagram.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TauCeti TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly
open Analytification AnalyticSite AnalyticEtale ProEtale
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

section Transport

private theorem transported_heq {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒟 ⥤ 𝒞) {X X' : 𝒞}
    {Y Y' : 𝒟} (h : X = X') (h' : Y = Y') (g : X' ⟶ F.obj Y') (hg : IsIso g) :
    (eqToIso h ≪≫ @asIso _ _ _ _ g hg ≪≫ F.mapIso (eqToIso h').symm).hom ≍ g := by
  subst h
  subst h'
  simp

end Transport

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "A" => LargeRing (Ainf c)
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hD" => rigid_analytic (smoothModel c E)
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "𝓑" => principalOpens ψ
local notation "JX" => ProEtale.analyticTopology (affineGeneric c E) hX
local notation "JD" => ProEtale.analyticTopology (ModelCover.rigid (smoothModel c E)) hD
local notation "P" => AnalyticProEtale (affineGeneric c E) hX
local notation "𝒢" => proChange m hX hD
section Coefficients

/-- The map of Witt vector sheaves along the comparison of generic fibres is invertible. -/
theorem wittModuleChange_isIso : IsIso (FixedCech.wittModuleChange c m hX hD
    (affineGenericScalars c E) (Specialization.scalars (smoothModel c E))
      (smoothModelRigidIso_scalars c E)) := by
  have hw : IsIso (wittChange m hX hD p.val) := FixedCech.Rigid.wittChange_iso m hX hD p.val
  suffices h : IsIso ((sheafToPresheaf JX (ModuleCat.{1} (ULift.{1} (Ainf c)))).map
      (FixedCech.wittModuleChange c m hX hD (affineGenericScalars c E)
        (Specialization.scalars (smoothModel c E)) (smoothModelRigidIso_scalars c E))) from
    isIso_of_fully_faithful (sheafToPresheaf JX (ModuleCat.{1} (ULift.{1} (Ainf c)))) _
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun V => ?_
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have hb : Function.Bijective ((wittChange m hX hD p.val).hom.app V).hom := by
    have : IsIso ((sheafToPresheaf JX CommRingCat.{1}).map (wittChange m hX hD p.val)) :=
      inferInstance
    have : IsIso (((sheafToPresheaf JX CommRingCat.{1}).map (wittChange m hX hD p.val)).app V) :=
      inferInstance
    exact (ConcreteCategory.isIso_iff_bijective _).mp this
  have h := FixedCech.wittModuleChange_apply c m hX hD (affineGenericScalars c E)
    (Specialization.scalars (smoothModel c E)) (smoothModelRigidIso_scalars c E) V
  exact ⟨fun x y e => hb.1 ((h x).symm.trans (Eq.trans e (h y))),
    fun y => (hb.2 y).imp fun x hx => (h x).trans hx⟩

/-- Paper: BMS Definition 5.4(vi), p. 46. The completed period complex of the affine generic fibre is
the derived direct image of the completed period complex of the generic fibre of the smooth affine
model. The map is the completion of the pullback of Witt vectors along `smoothModelRigidIso`. -/
def periodComplexIso : analyticPeriodComplex c (affineGenericScalars c E) hX ≅
    (derivedPush JX JD (ULift.{1} (Ainf c)) 𝒢).obj (formalPeriodComplex c (smoothModel c E)) := by
  have := completeTowerInjectives JX (ULift.{1} (Ainf c))
  have := completeTowerInjectives JD (ULift.{1} (Ainf c))
  have := towerLimitAdditive (M := Sheaf JX (ModuleCat.{1} (ULift.{1} (Ainf c))))
  have := towerLimitAdditive (M := Sheaf JD (ModuleCat.{1} (ULift.{1} (Ainf c))))
  have := FixedCech.Rigid.proPushEquivalence m hX hD (ModuleCat.{1} (ULift.{1} (Ainf c)))
  have := wittModuleChange_isIso c E
  have step := FixedCech.Rigid.koszulCompletionPush_isIso JX JD (ULift.{1} (Ainf c)) 𝒢 p.val
    (FixedCech.wittModuleChange c m hX hD (affineGenericScalars c E)
      (Specialization.scalars (smoothModel c E)) (smoothModelRigidIso_scalars c E))
  exact eqToIso ((analyticPeriodComplex_eq c _ hX).trans (completeDerived_eq JX _ p.val _)) ≪≫
    @asIso _ _ _ _ (koszulCompletionPush JX JD (ULift.{1} (Ainf c)) 𝒢 p.val
      (FixedCech.wittModuleChange c m hX hD (affineGenericScalars c E)
        (Specialization.scalars (smoothModel c E)) (smoothModelRigidIso_scalars c E))) step ≪≫
    (derivedPush JX JD (ULift.{1} (Ainf c)) 𝒢).mapIso (eqToIso ((formalPeriodComplex_eq c
      (smoothModel c E)).trans (completeDerived_eq JD _ p.val _)).symm)

/-- The existing transport of derived global sections is induced by `periodComplexIso`. -/
theorem rigidPeriodTransport_eq : FixedCech.rigidPeriodTransport c E =
    PullbackFinal.sectionsMap JX JD (ULift.{1} (Ainf c)) 𝒢 (periodComplexIso c E).hom := by
  obtain ⟨f, hf, h⟩ := FixedCech.rigidPeriodTransport_completion c E
  rw [hf]
  refine congrArg (PullbackFinal.sectionsMap JX JD (ULift.{1} (Ainf c)) 𝒢) (eq_of_heq (h.trans ?_))
  have := completeTowerInjectives JD (ULift.{1} (Ainf c))
  have := towerLimitAdditive (M := Sheaf JD (ModuleCat.{1} (ULift.{1} (Ainf c))))
  unfold periodComplexIso
  exact (transported_heq _ _ ((formalPeriodComplex_eq c (smoothModel c E)).trans
    (completeDerived_eq JD _ p.val _)) _ _).symm

end Coefficients

section Diagrams

/-- The complex `principalSections` consists of derived sections over the diagram of the principal
formal opens. -/
theorem principalSections_over : principalSections c (smoothModel c E) =
    sectionsOver JD A (basisInclusion 𝓑 ⋙ ν_formal (smoothModel c E))
      (formalPeriodComplex c (smoothModel c E)) := rfl

variable {E}

/-- Derived sections of the completed period complex of the affine generic fibre over a diagram of
pro-étale objects indexed by the principal formal opens. -/
@[expose] def diagramSections (T : BasisOpens 𝓑 ⥤ P) :
    DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) :=
  sectionsOver JX A T (analyticPeriodComplex c (affineGenericScalars c E) hX)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Derived sections of the
completed period complex over the opens `|e b| = 1` of the affine generic fibre are the complex
`principalSections` of the smooth affine model. -/
@[expose] def principalSectionsIso (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) :
    diagramSections c (equationDiagram c e he ⋙ ν_X _ hX) ≅ principalSections c (smoothModel c E) :=
  sectionsTransport JX JD A 𝒢 (equationDiagram c e he ⋙ ν_X _ hX) (periodComplexIso c E) ≪≫
    sectionsChange JD A (basisProIso c e he).symm (formalPeriodComplex c (smoothModel c E))

/-- The identification with `principalSections` does not depend on the presenting elements. -/
theorem principalSectionsIso_change (e e' : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (he' : ∀ b, principalOpen ψ (e' b) = b.open) :
    sectionsRestrict JX A (Functor.whiskerRight (equationChange c e e' he he').hom (ν_X _ hX)) _ ≫
      (principalSectionsIso c e he).hom = (principalSectionsIso c e' he').hom := by
  let a := Functor.whiskerRight (equationChange c e e' he he').hom (ν_X _ hX)
  have h₁ := sectionsTransport_natural JX JD A 𝒢 a (periodComplexIso c E)
  have h₂ : (basisProIso c e he).inv ≫ Functor.whiskerRight a 𝒢 = (basisProIso c e' he').inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
    exact congrArg Iso.hom (basisProIso_change c e e' he he')
  have h₃ := sectionsRestrict_comp JD A (Functor.whiskerRight a 𝒢) (basisProIso c e he).inv
    (formalPeriodComplex c (smoothModel c E))
  rw [h₂] at h₃
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₃.symm)))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The augmentation from
`principalSections` to the derived sections over a functor on the principal formal opens which maps to
the opens `|e b| = 1`. -/
@[expose] def sectionsAugmentation (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (T : BasisOpens 𝓑 ⥤ P)
    (a : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (e b))) :
    principalSections c (smoothModel c E) ⟶ diagramSections c T :=
  (principalSectionsIso c e he).inv ≫ sectionsRestrict JX A (basisAugmentation c e he T a) _

/-- After transport to the model the augmentation is the restriction along `modelAugmentation`. -/
theorem sectionsAugmentation_transport (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open) (T : BasisOpens 𝓑 ⥤ P)
    (a : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (e b))) :
    sectionsAugmentation c e he T a ≫ (sectionsTransport JX JD A 𝒢 T (periodComplexIso c E)).hom =
      sectionsRestrict JD A (modelAugmentation c e he T a)
        (formalPeriodComplex c (smoothModel c E)) := by
  have h₁ := sectionsTransport_natural JX JD A 𝒢 (basisAugmentation c e he T a) (periodComplexIso c E)
  have h₂ := sectionsRestrict_comp JD A (basisProIso c e he).hom
    (Functor.whiskerRight (basisAugmentation c e he T a) 𝒢)
      (formalPeriodComplex c (smoothModel c E))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (Iso.inv_comp_eq _).mpr ?_
  refine Eq.trans ?_ (congrArg ((principalSectionsIso c e he).hom ≫ ·) h₂).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine ((congrArg (· ≫ _) ?_).trans (Category.id_comp _)).symm
  exact (sectionsChange JD A (basisProIso c e he).symm
    (formalPeriodComplex c (smoothModel c E))).hom_inv_id

end Diagrams

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
