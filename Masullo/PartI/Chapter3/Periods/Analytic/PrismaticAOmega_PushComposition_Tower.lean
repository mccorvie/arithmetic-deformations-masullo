module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Plus
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameRigidTransport_Cone

/-!
# Composition of the comparisons of Koszul towers

Paper: Complete, Theorem I.3.5.3.1, p. 102. The comparison of two-term towers under an additive
functor is compatible with a transformation from a composite of functors.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition

open CategoryTheory CategoryTheory.Limits CochainComplex

section Cone

variable {A₁ A₂ A₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
    [Abelian A₁] [Abelian A₂] [Abelian A₃]

private theorem cone_hom_ext (L : A₁ ⥤ A₂) [L.Additive] {X Y : CochainComplex A₁ ℤ} (φ : X ⟶ Y)
    (n : ℤ) {Z : A₂} {f g : L.obj ((mappingCone φ).X n) ⟶ Z}
    (h₁ : L.map ((mappingCone.inl φ).v (n + 1) n (by lia)) ≫ f =
      L.map ((mappingCone.inl φ).v (n + 1) n (by lia)) ≫ g)
    (h₂ : L.map ((mappingCone.inr φ).f n) ≫ f = L.map ((mappingCone.inr φ).f n) ≫ g) : f = g := by
  have hi : 𝟙 (L.obj ((mappingCone φ).X n)) =
      L.map ((mappingCone.fst φ).val.v n (n + 1) rfl) ≫
        L.map ((mappingCone.inl φ).v (n + 1) n (by lia)) +
      L.map ((mappingCone.snd φ).v n n (add_zero n)) ≫ L.map ((mappingCone.inr φ).f n) := by
    rw [← L.map_comp, ← L.map_comp, ← L.map_add, mappingCone.id_X φ n (n + 1) rfl,
      CategoryTheory.Functor.map_id]
  rw [← Category.id_comp f, ← Category.id_comp g, hi, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₁, h₂]

/-- The comparison of mapping cones under an additive functor. -/
private def coneMap (L : A₁ ⥤ A₂) [L.Additive] {X Y : CochainComplex A₁ ℤ} (φ : X ⟶ Y)
    {X' Y' : CochainComplex A₂ ℤ} (φ' : X' ⟶ Y')
    (a : (L.mapHomologicalComplex (.up ℤ)).obj X ⟶ X')
    (b : (L.mapHomologicalComplex (.up ℤ)).obj Y ⟶ Y')
    (h : (L.mapHomologicalComplex (.up ℤ)).map φ ≫ b = a ≫ φ') :
    (L.mapHomologicalComplex (.up ℤ)).obj (mappingCone φ) ⟶ mappingCone φ' :=
  (mappingCone.mapHomologicalComplexIso φ L).hom ≫ mappingCone.map _ _ a b h

private theorem inl_coneMap (L : A₁ ⥤ A₂) [L.Additive] {X Y : CochainComplex A₁ ℤ} (φ : X ⟶ Y)
    {X' Y' : CochainComplex A₂ ℤ} (φ' : X' ⟶ Y')
    (a : (L.mapHomologicalComplex (.up ℤ)).obj X ⟶ X')
    (b : (L.mapHomologicalComplex (.up ℤ)).obj Y ⟶ Y')
    (h : (L.mapHomologicalComplex (.up ℤ)).map φ ≫ b = a ≫ φ') (n : ℤ) :
    L.map ((mappingCone.inl φ).v (n + 1) n (by lia)) ≫ (coneMap L φ φ' a b h).f n =
      a.f (n + 1) ≫ (mappingCone.inl φ').v (n + 1) n (by lia) := by
  simp only [coneMap, HomologicalComplex.comp_f, mappingCone.mapHomologicalComplexIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f,
    mappingCone.mapHomologicalComplexXIso_eq _ L n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom, mappingCone.map,
    Preadditive.comp_add, Preadditive.add_comp, Category.assoc, ← L.map_comp_assoc,
    mappingCone.inl_v_fst_v, mappingCone.inl_v_snd_v, L.map_zero, Limits.zero_comp, add_zero,
    CategoryTheory.Functor.map_id, Category.id_comp, mappingCone.inl_v_desc_f]
  rw [HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v]

private theorem inr_coneMap (L : A₁ ⥤ A₂) [L.Additive] {X Y : CochainComplex A₁ ℤ} (φ : X ⟶ Y)
    {X' Y' : CochainComplex A₂ ℤ} (φ' : X' ⟶ Y')
    (a : (L.mapHomologicalComplex (.up ℤ)).obj X ⟶ X')
    (b : (L.mapHomologicalComplex (.up ℤ)).obj Y ⟶ Y')
    (h : (L.mapHomologicalComplex (.up ℤ)).map φ ≫ b = a ≫ φ') (n : ℤ) :
    L.map ((mappingCone.inr φ).f n) ≫ (coneMap L φ φ' a b h).f n =
      b.f n ≫ (mappingCone.inr φ').f n := by
  have hc := HomologicalComplex.congr_hom (mappingCone.map_inr φ L) n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hc
  simp only [coneMap, HomologicalComplex.comp_f]
  rw [reassoc_of% hc]
  simp [mappingCone.map]

private theorem coneMap_comp (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (H : A₁ ⥤ A₃)
    [F.Additive] [G.Additive] [H.Additive] (t : F ⋙ G ⟶ H)
    {X₁ Y₁ : CochainComplex A₁ ℤ} (φ₁ : X₁ ⟶ Y₁) {X₂ Y₂ : CochainComplex A₂ ℤ} (φ₂ : X₂ ⟶ Y₂)
    {X₃ Y₃ : CochainComplex A₃ ℤ} (φ₃ : X₃ ⟶ Y₃)
    (a₁ : (F.mapHomologicalComplex (.up ℤ)).obj X₁ ⟶ X₂)
    (b₁ : (F.mapHomologicalComplex (.up ℤ)).obj Y₁ ⟶ Y₂)
    (h₁ : (F.mapHomologicalComplex (.up ℤ)).map φ₁ ≫ b₁ = a₁ ≫ φ₂)
    (a₂ : (G.mapHomologicalComplex (.up ℤ)).obj X₂ ⟶ X₃)
    (b₂ : (G.mapHomologicalComplex (.up ℤ)).obj Y₂ ⟶ Y₃)
    (h₂ : (G.mapHomologicalComplex (.up ℤ)).map φ₂ ≫ b₂ = a₂ ≫ φ₃)
    (a₃ : (H.mapHomologicalComplex (.up ℤ)).obj X₁ ⟶ X₃)
    (b₃ : (H.mapHomologicalComplex (.up ℤ)).obj Y₁ ⟶ Y₃)
    (h₃ : (H.mapHomologicalComplex (.up ℤ)).map φ₁ ≫ b₃ = a₃ ≫ φ₃)
    (ha : ∀ i, t.app (X₁.X i) ≫ a₃.f i = G.map (a₁.f i) ≫ a₂.f i)
    (hb : ∀ i, t.app (Y₁.X i) ≫ b₃.f i = G.map (b₁.f i) ≫ b₂.f i) (n : ℤ) :
    t.app ((mappingCone φ₁).X n) ≫ (coneMap H φ₁ φ₃ a₃ b₃ h₃).f n =
      G.map ((coneMap F φ₁ φ₂ a₁ b₁ h₁).f n) ≫ (coneMap G φ₂ φ₃ a₂ b₂ h₂).f n := by
  refine cone_hom_ext (F ⋙ G) φ₁ n ?_ ?_
  · have e := inl_coneMap F φ₁ φ₂ a₁ b₁ h₁ n
    have e' := inl_coneMap G φ₂ φ₃ a₂ b₂ h₂ n
    have nt := t.naturality ((mappingCone.inl φ₁).v (n + 1) n (by lia))
    calc _ = t.app (X₁.X (n + 1)) ≫ H.map ((mappingCone.inl φ₁).v (n + 1) n (by lia)) ≫
          (coneMap H φ₁ φ₃ a₃ b₃ h₃).f n := by rw [← Category.assoc, nt, Category.assoc]
      _ = G.map (F.map ((mappingCone.inl φ₁).v (n + 1) n (by lia)) ≫
          (coneMap F φ₁ φ₂ a₁ b₁ h₁).f n) ≫ (coneMap G φ₂ φ₃ a₂ b₂ h₂).f n := by
        rw [inl_coneMap, ← Category.assoc, ha, e, G.map_comp, Category.assoc, Category.assoc, e']
      _ = _ := by rw [G.map_comp, Category.assoc]; rfl
  · have e := inr_coneMap F φ₁ φ₂ a₁ b₁ h₁ n
    have e' := inr_coneMap G φ₂ φ₃ a₂ b₂ h₂ n
    have nt := t.naturality ((mappingCone.inr φ₁).f n)
    calc _ = t.app (Y₁.X n) ≫ H.map ((mappingCone.inr φ₁).f n) ≫
          (coneMap H φ₁ φ₃ a₃ b₃ h₃).f n := by rw [← Category.assoc, nt, Category.assoc]
      _ = G.map (F.map ((mappingCone.inr φ₁).f n) ≫
          (coneMap F φ₁ φ₂ a₁ b₁ h₁).f n) ≫ (coneMap G φ₂ φ₃ a₂ b₂ h₂).f n := by
        rw [inr_coneMap, ← Category.assoc, hb, e, G.map_comp, Category.assoc, Category.assoc, e']
      _ = _ := by rw [G.map_comp, Category.assoc]; rfl

private theorem single_map_zero {U V : A₁} (f : U ⟶ V) :
    ((singleFunctor A₁ 0).map f).f 0 = (HomologicalComplex.singleObjXSelf (.up ℤ) 0 U).hom ≫
      f ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 V).inv :=
  HomologicalComplex.single_map_f_self (.up ℤ) 0 f

/-- The comparison of complexes in degree zero is compatible with composition. -/
private theorem single_comp (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (H : A₁ ⥤ A₃)
    [F.Additive] [G.Additive] [H.Additive] (t : F ⋙ G ⟶ H)
    {X : A₁} {Y : A₂} {Z : A₃} (a : F.obj X ⟶ Y) (b : G.obj Y ⟶ Z) (c : H.obj X ⟶ Z)
    (h : t.app X ≫ c = G.map a ≫ b) (i : ℤ) :
    t.app (((singleFunctor A₁ 0).obj X).X i) ≫
      ((HomologicalComplex.singleMapHomologicalComplex H (.up ℤ) 0).hom.app X ≫
        (singleFunctor A₃ 0).map c).f i =
    G.map (((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X ≫
        (singleFunctor A₂ 0).map a).f i) ≫
      ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app Y ≫
        (singleFunctor A₃ 0).map b).f i := by
  by_cases hi : i = 0
  · subst hi
    have nt := t.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom
    simp only [HomologicalComplex.comp_f,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self, single_map_zero,
      Category.assoc, Iso.inv_hom_id_assoc, G.map_comp]
    rw [← G.map_comp_assoc (HomologicalComplex.singleObjXSelf (.up ℤ) 0 Y).inv, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← reassoc_of% h]
    exact (reassoc_of% nt) _ |>.symm
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Z i hi).eq_of_tgt _ _

end Cone

section Tower

variable {A₁ A₂ A₃ : Type 2} [Category.{1} A₁] [Category.{1} A₂] [Category.{1} A₃]
    [Abelian A₁] [Abelian A₂] [Abelian A₃] (F : A₁ ⥤ A₂) (G : A₂ ⥤ A₃) (H : A₁ ⥤ A₃)
    [F.Additive] [G.Additive] [H.Additive] (t : F ⋙ G ⟶ H)

/-- A transformation from a composite, applied levelwise to towers. -/
@[expose] def levelCompose :
    (Functor.whiskeringRight ℕᵒᵖ A₁ A₂).obj F ⋙ (Functor.whiskeringRight ℕᵒᵖ A₂ A₃).obj G ⟶
      (Functor.whiskeringRight ℕᵒᵖ A₁ A₃).obj H where
  app T := { app i := t.app (T.obj i)
             naturality i j f := t.naturality (T.map f) }
  naturality S T f := by
    apply NatTrans.ext
    funext i
    exact t.naturality (f.app i)

/-- The comparison of Koszul towers is compatible with composition of functors. -/
theorem mapPKoszulTower_comp (p : ℕ) {X : A₁} {Y : A₂} {Z : A₃}
    (a : F.obj X ⟶ Y) (b : G.obj Y ⟶ Z) (c : H.obj X ⟶ Z) (h : t.app X ≫ c = G.map a ≫ b) :
    composeComplex _ _ _ (levelCompose F G H t) (pKoszulTower p X) ≫ mapPKoszulTower H p c =
      ((Functor.whiskeringRight ℕᵒᵖ A₂ A₃).obj G).mapCochainComplexPlus.map
        (mapPKoszulTower F p a) ≫ mapPKoszulTower G p b := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext n
  rw [mapPKoszulTower_eq, mapPKoszulTower_eq, mapPKoszulTower_eq]
  refine coneMap_comp _ _ _ (levelCompose F G H t) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ n
  · refine single_comp _ _ _ (levelCompose F G H t) _ _ _ ?_
    apply NatTrans.ext
    funext i
    exact h
  · refine single_comp _ _ _ (levelCompose F G H t) _ _ _ ?_
    apply NatTrans.ext
    funext i
    exact h

end Tower

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg.PushComposition
