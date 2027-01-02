module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorRowsUnit_Completion
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Cone
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Square

/-!
# Derived completion on an open chart

Paper: Complete I.3.5.3.1, pp. 102–103. The comparison uses the finite Koszul
reductions and their derived limit. An exact left adjoint to restriction makes
the comparison invertible on the chart. Full faithfulness of direct image
allows us to recover this comparison from the completed map into direct image.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProperPullback

attribute [local instance] HasDerivedCategory.standard towerLimitAdditive
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Towers

open DerivedCategory.Plus ConstantsArrow ConstantsAssembly FixedCech.Rigid
open FormalLeg.PushComposition

attribute [local instance] levelLex levelRex

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
  [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
  [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
  (F : M ⥤ N) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : N ⥤ M} [PreservesFiniteLimits G]

private theorem towerSquare_isIso (adj : G ⊣ F) :
    IsIso (boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)) := by
  have := adj.isRightAdjoint
  have : IsIso (towerComparisonModel F) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro T
    exact inferInstanceAs (IsIso (limit.post T F))
  -- Finite limits of towers are pointwise, so the left adjoint still preserves monos.
  let towers : levelwise G ⊣ levelwise F := adj.whiskerRight ℕᵒᵖ
  refine boundedSquare_isIso _ _ _ _ _ fun I hI => ?_
  have := towers.map_injective I hI
  exact Functor.rightAcyclic_of_injective _ _

/-- Paper: Complete I.3.5.3.1, p. 102. For an exact functor with an exact left adjoint,
an isomorphism on coefficients induces an isomorphism on Koszul completions.
The adjunction already gives preservation of colimits by the left adjoint. -/
theorem koszulCompletionChange_isIso_of_exactLeftAdjoint (adj : G ⊣ F)
    (p : ℕ) {X : M} {Y : N} (a : F.obj X ⟶ Y) [IsIso a] :
    IsIso (koszulCompletionChange F p a) := by
  let T := pKoszulTower p X
  let b := boundedSquareModel lim lim (levelwise F) F (towerComparisonModel F)
  have : IsIso b := towerSquare_isIso F adj
  have := mapPKoszulTower_isIso F p a
  have h : IsIso (plusFactor (levelwise F) T) := by
    apply (isIso_iff_of_reflects_iso _ ι).mp
    exact inferInstanceAs (IsIso ((levelwise F).mapDerivedCategoryFactors.hom.app T.obj))
  rw [koszulCompletionChange_eq]
  change IsIso (ι.map (b.app (Q.obj T) ≫
    lim.rightDerivedFunctorPlus.map (plusFactor (levelwise F) T ≫ Q.map (mapPKoszulTower F p a))))
  refine @Functor.map_isIso _ _ _ _ _ _ _ _
    (IsIso.comp_isIso' (NatIso.isIso_app_of_isIso b _) ?_)
  refine @Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.comp_isIso' h ?_)
  exact Functor.map_isIso Q (mapPKoszulTower F p a)

end Towers

section Adjunction

private theorem map_transpose_isIso {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [IsIso adj.counit]
    {X : C} {Y : D} (f : L.obj X ⟶ Y) (hf : IsIso f) :
    IsIso (L.map (adj.homEquiv X Y f)) := by
  erw [← isIso_comp_right_iff _ (adj.counit.app Y),
    ← adj.homEquiv_symm_apply X Y (adj.homEquiv X Y f), Equiv.symm_apply_apply]
  exact hf

variable {M N : Type 2} [Category.{1} M] [Category.{1} N] [Abelian M] [Abelian N]
  [IsGrothendieckAbelian.{1} N] [HasLimitsOfShape ℕᵒᵖ M] [HasLimitsOfShape ℕᵒᵖ N]
  [EnoughInjectives (ℕᵒᵖ ⥤ M)] [EnoughInjectives (ℕᵒᵖ ⥤ N)]
  {F : M ⥤ N} {G R : N ⥤ M} [F.Additive] [R.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]

private theorem pull_completed_transpose (left : G ⊣ F) (adj : F ⊣ R) [R.Full] [R.Faithful]
    (p : ℕ) {X : M} {Y : N} (a : X ⟶ R.obj Y) (ha : IsIso ((adj.homEquiv X Y).symm a)) :
    IsIso (F.mapDerivedCategory.map ((exactLeftAdjunctionModel F R adj).homEquiv _ _
      (koszulCompletionChange F p ((adj.homEquiv X Y).symm a)))) := by
  have : IsIso (exactLeftAdjunctionModel F R adj).counit := by
    rw [← retractionModel_eq_counit F R adj]
    infer_instance
  exact map_transpose_isIso _ _ (koszulCompletionChange_isIso_of_exactLeftAdjoint F left p _)

end Adjunction

section Sites

attribute [local instance 10000] directSheafify
attribute [local instance] FormalLeg.legSheafGrothendieck completeTowerInjectives inverseImageLex

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
  (J : GrothendieckTopology C) (K : GrothendieckTopology B)
  (A : Type 1) [CommRing A] (u : C ⥤ B) [u.IsContinuous J K] [RepresentablyFlat u]

variable [(u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).Full]
  [(u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).Faithful]
  {G : Sheaf K (ModuleCat.{1} A) ⥤ Sheaf J (ModuleCat.{1} A)} [PreservesFiniteLimits G]
  {M : Sheaf J (ModuleCat.{1} A)} {N : Sheaf K (ModuleCat.{1} A)}

/-- Paper: Complete I.3.5.3.1, pp. 102–103. If the ordinary adjoint of the coefficient
map is invertible, the completed direct image map becomes invertible on the chart. -/
theorem derivedPull_map_koszulCompletionPush_isIso
    (left : G ⊣ u.sheafPullback (ModuleCat.{1} A) J K) (p : ℕ)
    (a : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj N)
    (ha : IsIso (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).homEquiv M N).symm a)) :
    IsIso ((derivedPull J K A u).map (koszulCompletionPush J K A u p a)) := by
  let adj := u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  rw [derivedPull_eq, koszulCompletionPush_eq]
  exact pull_completed_transpose left adj p a ha

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The same inversion holds for the
map between the original completed coefficients of the two cover rows. -/
theorem IntegralQPeriod.CoverRows.derivedPull_map_completionAcross_isIso
    (left : G ⊣ u.sheafPullback (ModuleCat.{1} A) J K) (p : ℕ)
    (a : M ⟶ (u.sheafPushforwardContinuous (ModuleCat.{1} A) J K).obj N)
    (ha : IsIso (((u.sheafAdjunctionContinuous (ModuleCat.{1} A) J K).homEquiv M N).symm a)) :
    IsIso ((derivedPull J K A u).map (IntegralQPeriod.CoverRows.completionAcross u a p)) := by
  have h := derivedPull_map_koszulCompletionPush_isIso J K A u left p a ha
  have hN := Functor.map_isIso (derivedPull J K A u)
    ((derivedPush J K A u).map (eqToHom (completeDerived_eq K A p N).symm))
  unfold IntegralQPeriod.CoverRows.completionAcross
  erw [Functor.map_comp, Functor.map_comp]
  exact IsIso.comp_isIso' (by infer_instance) (IsIso.comp_isIso' h hN)

end Sites

end Masullo.Foundations.PrismaticSite.AOmega
