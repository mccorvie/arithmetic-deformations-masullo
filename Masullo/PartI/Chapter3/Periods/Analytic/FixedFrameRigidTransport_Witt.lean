module
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Site
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Integral
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullback
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# The Witt map for rigid transport

Sheafification sends the comparison of the two integral presheaves to
an isomorphism, by transport of local equivalences across the equivalence
of sites. The Frobenius tower and the Witt functor retain the same map.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid

open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AnalyticSite AnalyticEtale ProEtale


section

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (u : C ⥤ B) [u.IsContinuous J K] [u.IsEquivalence]
    [(u.sheafPushforwardContinuous CommRingCat.{1} J K).IsEquivalence]
    {P : Cᵒᵖ ⥤ CommRingCat.{0}} {Q : Bᵒᵖ ⥤ CommRingCat.{0}}
    (α : P ⟶ u.op ⋙ Q) [IsIso α]

/-- The unit formula for sheafification identifies the actual map on
the sheafification of any ring operation. -/
theorem sectionsChange_iso (T : CommRingCat.{0} ⥤ CommRingCat.{0}) :
    IsIso ((sectionsChange J K u α).app T) := by
  let X := (P ⋙ T) ⋙ liftRing
  let Y := (Q ⋙ T) ⋙ liftRing
  let f := (sectionsChange J K u α).app T
  let v := presheafToSheaf J CommRingCat.{1}
  let a := Functor.whiskerRight (Functor.whiskerRight α T) liftRing
  let b := Functor.whiskerLeft u.op (toSheafify K Y)
  have ha : IsIso a := by unfold a; infer_instance
  have hb : J.W b :=
    (GrothendieckTopology.W_whiskerLeft_iff K J u _).mpr (K.W_toSheafify Y)
  have hi := (J.W_iff _).mp (J.W_toSheafify X)
  have hj := (J.W_iff _).mp hb
  rw [← J.W_sheafToPresheaf_map_iff_isIso, J.W_iff]
  apply (isIso_comp_left_iff (v.map (toSheafify J X)) _).mp
  change IsIso (v.map (toSheafify J X) ≫ v.map f.hom)
  erw [← v.map_comp, show toSheafify J X ≫ f.hom = a ≫ b from
    sectionsChange_unit J K u α T, v.map_comp]
  exact inferInstanceAs (IsIso (v.map a ≫ v.map b))

end

section

variable {C B : Type*} [Category* C] [Category* B] (F : ℕᵒᵖ ⥤ C) (G : ℕᵒᵖ ⥤ B)
    (H : B ⥤ C) [HasLimit F] [HasLimit G] [H.IsEquivalence]

private theorem isIso_of_projections (δ : F ⟶ G ⋙ H) [IsIso δ]
    (f : limit F ⟶ H.obj (limit G))
    (w : ∀ n, f ≫ H.map (limit.π G n) = limit.π F n ≫ δ.app n) : IsIso f := by
  let p := (IsLimit.postcomposeHomEquiv (asIso δ) _).symm (limit.isLimit F)
  let q := isLimitOfPreserves H (limit.isLimit G)
  let i : limit F ≅ H.obj (limit G) := p.conePointUniqueUpToIso q
  have hi : f = i.hom := by
    apply q.hom_ext
    intro n
    exact (w n).trans (p.conePointUniqueUpToIso_hom_comp q n).symm
  rw [hi]
  infer_instance

end

section

variable {X Y : AdicSpace.{0}} (m : Y ⟶ X) [IsIso m]

local notation "Γ" Z:max => (Functor.op (toAdic Z) ⋙ adicPlus)

/-- The comparison on the inverse limit along Frobenius is invertible. -/
theorem tiltedChange_iso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (p : ℕ) [Fact p.Prime] :
    IsIso (tiltedChange m hX hY p) := by
  let SX := ProEtale.analyticData X hX
  let SY := ProEtale.analyticData Y hY
  let JX := ProEtale.analyticTopology X hX
  let JY := ProEtale.analyticTopology Y hY
  let F := tiltTower SX (Γ X) p
  let G := tiltTower SY (Γ Y) p
  let u := proChange m hX hY
  let H := u.sheafPushforwardContinuous CommRingCat.{1} JX JY
  have := proEquivalence m hX hY
  have iH : H.IsEquivalence := proPushEquivalence m hX hY CommRingCat.{1}
  have ai := integralChange_iso m hX hY
  have hs := @sectionsChange_iso _ _ _ _ JX JY (proChange m hX hY) _ _ iH
    _ _ (integralChange m hX hY) ai (reduction p)
  let d : onSections SX (Γ X) ⟶ onSections SY (Γ Y) ⋙ H :=
    sectionsChange JX JY u (integralChange m hX hY)
  let δ : F ⟶ G ⋙ H := NatTrans.ofOpSequence (fun _ => d.app (reduction p)) (by
    intro n
    erw [CategoryTheory.Functor.comp_map G]
    simp only [G, F, tiltTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact d.naturality (specialFrob p))
  have : IsIso δ := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
    rintro ⟨n⟩
    exact hs
  exact @isIso_of_projections _ _ _ _ F G H _ _ iH δ _ (tiltedChange m hX hY p)
    (fun n => tiltedChange_proj m hX hY p n.unop)

/-- Witt vectors preserve the actual pullback isomorphism. -/
theorem wittChange_iso (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) (p : ℕ) [Fact p.Prime] :
    IsIso (wittChange m hX hY p) := by
  let JX := ProEtale.analyticTopology X hX
  have := tiltedChange_iso m hX hY p
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf JX CommRingCat.{1}) ?_ _
  change IsIso (wittChange m hX hY p).hom
  erw [wittChange_hom]
  have : IsIso (tiltedChange m hX hY p).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf JX CommRingCat.{1}).map
      (tiltedChange m hX hY p)))
  exact (Functor.isoWhiskerRight (asIso (tiltedChange m hX hY p).hom) (witt p)).isIso_hom

end

/-- Linearization of an isomorphism respecting scalars is an isomorphism. -/
theorem scalarModuleMap_iso {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A : Type 1} [CommRing A] {F G : Sheaf J CommRingCat.{1}}
    (a : (Functor.const Cᵒᵖ).obj (CommRingCat.of A) ⟶ F.obj)
    (b : (Functor.const Cᵒᵖ).obj (CommRingCat.of A) ⟶ G.obj)
    (t : F ⟶ G) [IsIso t] (h : a ≫ t.hom = b) :
    IsIso (scalarModuleMap a b t h) := by
  have k : b ≫ (inv t).hom = a := by
    rw [← h, Category.assoc]
    change a ≫ (t ≫ inv t).hom = a
    rw [IsIso.hom_inv_id]
    exact Category.comp_id _
  refine ⟨scalarModuleMap b a (inv t) k, ?_, ?_⟩
  · rw [← scalarModuleMap_comp]
    exact (show ∀ (s : F ⟶ F) (e : s = 𝟙 F) (w : a ≫ s.hom = a),
        scalarModuleMap a a s w = 𝟙 _ from by
      rintro _ rfl _
      exact scalarModuleMap_id a) _ (IsIso.hom_inv_id t) _
  · rw [← scalarModuleMap_comp]
    exact (show ∀ (s : G ⟶ G) (e : s = 𝟙 G) (w : b ≫ s.hom = b),
        scalarModuleMap b b s w = 𝟙 _ from by
      rintro _ rfl _
      exact scalarModuleMap_id b) _ (IsIso.inv_hom_id t) _

end Masullo.Foundations.PrismaticSite.AOmega.FixedCech.Rigid
