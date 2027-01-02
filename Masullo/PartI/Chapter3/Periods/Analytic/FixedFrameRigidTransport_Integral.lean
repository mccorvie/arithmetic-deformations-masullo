module
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Stages

/-!
# Integral sections under rigid isomorphisms

Test the given pullback of integral sections on constant towers. The two
functors take presentations by constants to limits in the opposite category
of rings, so this detects isomorphisms on the whole pro-étale site.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale


section

variable {C : Type 1} [Category.{0} C] (S : Data C) {D : Type*} [Category* D]

private def presentationCone {I : Type} [SmallCategory I] [IsCofiltered I]
    (U : I ⥤ C) (P : (objects S).FullSubcategory) (e : P.obj ≅ Pro.ofDiagram U) :
    Cone (U ⋙ ν S) where
  pt := P
  π :=
    { app := fun i => ObjectProperty.homMk (e.hom ≫ Pro.π U i)
      naturality := by
        intro i j f
        apply InducedCategory.hom_ext
        change 𝟙 _ ≫ (e.hom ≫ Pro.π U j) =
          (e.hom ≫ Pro.π U i) ≫ (constPro C).map (U.map f)
        rw [Category.id_comp, Category.assoc, (show Pro.π U i ≫
          (constPro C).map (U.map f) = Pro.π U j from (constantsCone U).w f)] }

/-- Detect an isomorphism on the site by its restriction to constants,
provided both functors preserve the presentation limits. -/
theorem detectConstants (L M : Pro C ⥤ D)
    (hL : ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (W : K ⥤ C),
      PreservesLimit (W ⋙ constPro C) L)
    (hM : ∀ {K : Type} [SmallCategory K] [IsCofiltered K] (W : K ⥤ C),
      PreservesLimit (W ⋙ constPro C) M)
    (α : (objects S).ι ⋙ L ⟶ (objects S).ι ⋙ M)
    (a : ∀ T : C, IsIso (α.app ((ν S).obj T))) :
    IsIso α := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro P
  obtain ⟨I, _, _, U, _, ⟨e⟩⟩ := P.property
  let T := presentationCone S U P e
  have h : IsLimit ((objects S).ι.mapCone T) := by
    refine IsLimit.ofIsoLimit (constantsLimit U) (Cone.ext e.symm ?_)
    intro i
    exact (Iso.inv_hom_id_assoc e (Pro.π U i)).symm
  have : PreservesLimit ((U ⋙ ν S) ⋙ (objects S).ι) L := hL U
  have : PreservesLimit ((U ⋙ ν S) ⋙ (objects S).ι) M := hM U
  let p : IsLimit (((objects S).ι ⋙ L).mapCone T) := isLimitOfPreserves L h
  let q : IsLimit (((objects S).ι ⋙ M).mapCone T) := isLimitOfPreserves M h
  let b := Functor.whiskerLeft (U ⋙ ν S) α
  have : IsIso b := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ b (fun i => a (U.obj i))
  let p' := (IsLimit.postcomposeHomEquiv (asIso b) _).symm p
  let t : ((objects S).ι ⋙ L).obj P ≅ ((objects S).ι ⋙ M).obj P :=
    p'.conePointUniqueUpToIso q
  have w : α.app P = t.hom := by
    apply q.hom_ext
    intro i
    exact ((α.naturality (T.π.app i)).symm.trans
      (p'.conePointUniqueUpToIso_hom_comp q i).symm)
  rw [w]
  infer_instance

end

section

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X) [IsIso m]

local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)

private theorem constantSections (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X) :
    IsIso ((integralChange m hX hY).app (op ((ν (ProEtale.analyticData X hX)).obj V))) := by
  have := (changeSquare m hY V).isIso_snd_of_isIso
  have : IsIso ((chartSectionsChange m hY).app (op V)) := by
    change IsIso (adicPlus.map (proj m hY V).op)
    infer_instance
  apply (isIso_comp_left_iff (Pro.atConstant (Γ X).rightOp V).unop _).mp
  erw [integralChange_constant]
  let W := (baseChange m hY).obj V
  let f := (Pro.atConstant (Γ Y).rightOp W).unop
  let g := ((Pro.extend (Γ Y).rightOp).map
    (Pro.atConstant (baseChange m hY ⋙ constPro _) V)).unop
  change IsIso ((chartSectionsChange m hY).app (op V) ≫ f ≫ g)
  have : IsIso f := by unfold f; infer_instance
  have : IsIso g := by unfold g; infer_instance
  infer_instance

/-- The actual morphism on integral presheaves is an isomorphism. -/
theorem integralChange_iso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) : IsIso (integralChange m hX hY) := by
  let SX := ProEtale.analyticData X hX
  let L := Pro.map (baseChange m hY) ⋙ Pro.extend (Γ Y).rightOp
  let M := Pro.extend (Γ X).rightOp
  let α : (objects SX).ι ⋙ L ⟶ (objects SX).ι ⋙ M :=
    NatTrans.rightOp (integralChange m hX hY)
  have a (V : AnalyticEtale X) : IsIso (α.app ((ν SX).obj V)) := by
    have := constantSections m hX hY V
    exact inferInstanceAs (IsIso ((integralChange m hX hY).app (op ((ν SX).obj V))).op)
  have := detectConstants SX L M (fun U => change_preserves U _ _) (fun U =>
    extend_preserves U _) α a
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro P
  exact inferInstanceAs (IsIso (α.app P.unop).unop)

end

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid
