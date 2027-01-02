module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Projection
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Completion
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_DegreeZero

/-!
# Cohomology of a sheaf after an equivalence of the coefficients

Complete, §II.3.8.1, p. 206. For a sheaf `F` of `S`-modules on an essentially small site and an
`S`-linear equivalence `T` of the coefficients, we obtain `T(RΓ(J, F)) ≅ RΓ(J, T(F))` and the same
statement after derived completion at a scalar. Both are natural in `F`. Both are compatible with
composition of equivalences.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {S : Type u} [CommRing S] {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
  (J : GrothendieckTopology C)

/-- Sheafification for modules on the site, pinned for instance search. -/
local instance (priority := 20000) tateTwist_hasSheafifyCohomology :
    HasSheafify J (ModuleCat.{u} S) := instHasSheafifyModule S J

attribute [local instance] coefficient_additive

/-- The derived global sections of a sheaf of modules. -/
@[expose] def sheafCohomology (F : Sheaf J (ModuleCat.{u} S)) :
    DerivedCategory.Plus (ModuleCat.{u} S) :=
  (derivedGlobalSections S J).obj (DerivedCategory.Plus.Q.obj (inDegreeZero F))

/-- The map on derived global sections induced by a map of sheaves. -/
@[expose] def sheafCohomologyMap {F F' : Sheaf J (ModuleCat.{u} S)} (g : F ⟶ F') :
    sheafCohomology J F ⟶ sheafCohomology J F' :=
  (derivedGlobalSections S J).map (DerivedCategory.Plus.Q.map (degreeZeroHom g))

section One

variable (T : ModuleCat.{u} S ⥤ ModuleCat.{u} S) [T.IsEquivalence] [T.Additive]

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula `T(RΓ(J, F)) ≅ RΓ(J, T(F))`. -/
def coefficientCohomology (F : Sheaf J (ModuleCat.{u} S)) :
    T.mapDerivedCategoryPlus.obj (sheafCohomology J F) ≅
      sheafCohomology J ((sheafCompose J T).obj F) :=
  (projectionIso J T).app _ ≪≫
    (derivedGlobalSections S J).mapIso (degreeZeroPlus (sheafCompose J T) F)

theorem coefficientCohomology_hom (F : Sheaf J (ModuleCat.{u} S)) :
    (coefficientCohomology J T F).hom =
      (projection J T).app (DerivedCategory.Plus.Q.obj (inDegreeZero F)) ≫
        (derivedGlobalSections S J).map (degreeZeroPlus (sheafCompose J T) F).hom := by
  rw [← projectionIso_hom]
  rfl

theorem coefficientCohomology_natural {F F' : Sheaf J (ModuleCat.{u} S)} (g : F ⟶ F') :
    T.mapDerivedCategoryPlus.map (sheafCohomologyMap J g) ≫ (coefficientCohomology J T F').hom =
      (coefficientCohomology J T F).hom ≫ sheafCohomologyMap J ((sheafCompose J T).map g) := by
  rw [coefficientCohomology_hom, coefficientCohomology_hom]
  have h₁ := (projection J T).naturality (DerivedCategory.Plus.Q.map (degreeZeroHom g))
  have h₂ := congrArg (derivedGlobalSections S J).map (degreeZeroPlus_natural (sheafCompose J T) g)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans (h₂.trans (Functor.map_comp _ _ _)))

variable [T.Linear S] (a : S)

/-- The derived completion at a scalar of the derived global sections. -/
@[expose] def completedCohomology (F : Sheaf J (ModuleCat.{u} S)) :
    DerivedCategory (ModuleCat.{u} S) :=
  (completionAt a).obj (DerivedCategory.Plus.ι.obj (sheafCohomology J F))

@[expose] def completedCohomologyMap {F F' : Sheaf J (ModuleCat.{u} S)} (g : F ⟶ F') :
    completedCohomology J a F ⟶ completedCohomology J a F' :=
  (completionAt a).map (DerivedCategory.Plus.ι.map (sheafCohomologyMap J g))

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula after derived completion. -/
def coefficientCompleted (F : Sheaf J (ModuleCat.{u} S)) :
    T.mapDerivedCategory.obj (completedCohomology J a F) ≅
      completedCohomology J a ((sheafCompose J T).obj F) :=
  ((completionCoefficient T a).app _).symm ≪≫
    (completionAt a).mapIso (DerivedCategory.Plus.ι.mapIso (coefficientCohomology J T F))

theorem coefficientCompleted_hom (F : Sheaf J (ModuleCat.{u} S)) :
    (coefficientCompleted J T a F).hom =
      (completionCoefficient T a).inv.app (DerivedCategory.Plus.ι.obj (sheafCohomology J F)) ≫
        (completionAt a).map (DerivedCategory.Plus.ι.map (coefficientCohomology J T F).hom) := by
  rfl

/-- The projection formula before and after completion agree along the completion maps. -/
theorem coefficientCompleted_unit (F : Sheaf J (ModuleCat.{u} S)) :
    T.mapDerivedCategory.map ((completionAtUnit a).app
        (DerivedCategory.Plus.ι.obj (sheafCohomology J F))) ≫ (coefficientCompleted J T a F).hom =
      DerivedCategory.Plus.ι.map (coefficientCohomology J T F).hom ≫
        (completionAtUnit a).app (DerivedCategory.Plus.ι.obj
          (sheafCohomology J ((sheafCompose J T).obj F))) := by
  have h₁ := completionCoefficient_unit T a (DerivedCategory.Plus.ι.obj (sheafCohomology J F))
  have h₂ := (completionAtUnit a).naturality
    (DerivedCategory.Plus.ι.map (coefficientCohomology J T F).hom)
  rw [coefficientCompleted_hom, ← h₁]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Iso.hom_inv_id_app_assoc (completionCoefficient T a) _ _)).trans ?_)
  exact h₂.symm

theorem coefficientCompleted_natural {F F' : Sheaf J (ModuleCat.{u} S)} (g : F ⟶ F') :
    T.mapDerivedCategory.map (completedCohomologyMap J a g) ≫ (coefficientCompleted J T a F').hom =
      (coefficientCompleted J T a F).hom ≫
        completedCohomologyMap J a ((sheafCompose J T).map g) := by
  rw [coefficientCompleted_hom, coefficientCompleted_hom]
  have h₁ := (completionCoefficient T a).inv.naturality
    (DerivedCategory.Plus.ι.map (sheafCohomologyMap J g))
  have h₂ := congrArg (fun q => (completionAt a).map (DerivedCategory.Plus.ι.map q))
    (coefficientCohomology_natural J T g)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (h₂.trans ?_))
  · exact ((DerivedCategory.Plus.ι ⋙ completionAt a).map_comp
      (T.mapDerivedCategoryPlus.map (sheafCohomologyMap J g)) (coefficientCohomology J T F').hom).symm
  · exact (DerivedCategory.Plus.ι ⋙ completionAt a).map_comp (coefficientCohomology J T F).hom
      (sheafCohomologyMap J ((sheafCompose J T).map g))

end One

section Two

variable {T T' T'' : ModuleCat.{u} S ⥤ ModuleCat.{u} S} [T.IsEquivalence] [T'.IsEquivalence]
  [T''.IsEquivalence] [T.Additive] [T'.Additive] [T''.Additive] (e : T ⋙ T' ≅ T'')


private theorem map_square {X Y : Type*} [Category* X] [Category* Y] (P : X ⥤ Y) {a b c d e : X}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {i : a ⟶ e} {j : e ⟶ d} (w : f ≫ g ≫ h = i ≫ j) :
    P.map f ≫ P.map g ≫ P.map h = P.map i ≫ P.map j := by
  rw [← P.map_comp, ← P.map_comp, w, P.map_comp]

private theorem assemble {X : Type*} [Category* X] {x a b c d f g h i : X}
    {t : x ⟶ b} {t₁ : x ⟶ a} {t₂ : a ⟶ b} {p : b ⟶ c} {s : c ⟶ d} {m : d ⟶ f}
    {p' : a ⟶ g} {s' : g ⟶ c} {w : x ⟶ h} {q : h ⟶ i} {v : g ⟶ i} {r : i ⟶ f}
    (h₁ : t = t₁ ≫ t₂) (h₂ : t₂ ≫ p = p' ≫ s') (h₃ : w ≫ q = t₁ ≫ p' ≫ v)
    (h₄ : s' ≫ s ≫ m = v ≫ r) : t ≫ (p ≫ s) ≫ m = w ≫ q ≫ r := by
  rw [h₁, Category.assoc, Category.assoc, reassoc_of% h₂, h₄, reassoc_of% h₃]

/-- Paper: Complete, §II.3.8.1, p. 206. The projection formula for a composition of equivalences. -/
theorem coefficientCohomology_comp (F : Sheaf J (ModuleCat.{u} S)) :
    T'.mapDerivedCategoryPlus.map (coefficientCohomology J T F).hom ≫
        (coefficientCohomology J T' ((sheafCompose J T).obj F)).hom ≫
          sheafCohomologyMap J ((sheafComp J e).hom.app F) =
      (Functor.mapDerivedCategoryPlusCompIsoh e).hom.app (sheafCohomology J F) ≫
        (coefficientCohomology J T'' F).hom := by
  rw [coefficientCohomology_hom, coefficientCohomology_hom, coefficientCohomology_hom]
  let K := DerivedCategory.Plus.Q.obj (inDegreeZero F)
  let φ := Functor.mapDerivedCategoryPlusCompIsoh e
  have h₂ := (projection J T').naturality (degreeZeroPlus (sheafCompose J T) F).hom
  have h₃ : φ.hom.app ((derivedGlobalSections S J).obj K) ≫ (projection J T'').app K =
      T'.mapDerivedCategoryPlus.map ((projection J T).app K) ≫
        (projection J T').app ((sheafCompose J T).mapDerivedCategoryPlus.obj K) ≫
          (derivedGlobalSections S J).map
            ((Functor.mapDerivedCategoryPlusCompIsoh (sheafComp J e)).hom.app K) := by
    have h := congrArg (φ.hom.app ((derivedGlobalSections S J).obj K) ≫ ·)
      (NatTrans.congr_app (projection_comp J e) K)
    refine h.trans ((Iso.hom_inv_id_app_assoc φ _ _).trans ?_)
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
    refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ((Category.id_comp _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _))))
  exact assemble (T'.mapDerivedCategoryPlus.map_comp _ _) h₂ h₃
    (map_square (derivedGlobalSections S J) (compIsoh_degreeZero (sheafComp J e) F))

variable [T.Linear S] [T'.Linear S] [T''.Linear S] (a : S)

private theorem cancelInverse {X : Type*} [Category* X] {x y z w v : X} {i : y ⟶ x} {j : x ⟶ y}
    {i' : z ⟶ y} {j' : y ⟶ z} {k : w ⟶ v} {k' : v ⟶ w} {m : z ⟶ w} {φ : x ⟶ v}
    (hi : j ≫ i = 𝟙 _) (hi' : j' ≫ i' = 𝟙 _) (hk : k ≫ k' = 𝟙 _)
    (h : m ≫ k = i' ≫ i ≫ φ) : j ≫ j' ≫ m = φ ≫ k' := by
  rw [← Category.comp_id m, ← hk, reassoc_of% h, reassoc_of% hi', reassoc_of% hi]

/-- Paper: Complete, §II.3.8.1, p. 206. The completed projection formula for a composition of
equivalences. -/
theorem coefficientCompleted_comp (F : Sheaf J (ModuleCat.{u} S)) :
    T'.mapDerivedCategory.map (coefficientCompleted J T a F).hom ≫
        (coefficientCompleted J T' a ((sheafCompose J T).obj F)).hom ≫
          completedCohomologyMap J a ((sheafComp J e).hom.app F) =
      (Functor.mapDerivedCategoryCompIsoh e).hom.app (completedCohomology J a F) ≫
        (coefficientCompleted J T'' a F).hom := by
  rw [coefficientCompleted_hom, coefficientCompleted_hom, coefficientCompleted_hom]
  let X := DerivedCategory.Plus.ι.obj (sheafCohomology J F)
  let φ := Functor.mapDerivedCategoryCompIsoh e
  have h₂ := (completionCoefficient T' a).inv.naturality
    (DerivedCategory.Plus.ι.map (coefficientCohomology J T F).hom)
  have h₃ := cancelInverse
    ((T'.mapDerivedCategory.map_comp _ _).symm.trans
      ((congrArg _ (Iso.inv_hom_id_app (completionCoefficient T a) X)).trans
        (CategoryTheory.Functor.map_id _ _)))
    (Iso.inv_hom_id_app (completionCoefficient T' a) (T.mapDerivedCategory.obj X))
    (Iso.hom_inv_id_app (completionCoefficient T'' a) X) (completionCoefficient_comp e a X)
  let P := DerivedCategory.Plus.ι ⋙ completionAt a
  have h₅ : P.map ((Functor.mapDerivedCategoryPlusCompIsoh e).hom.app (sheafCohomology J F)) =
      (completionAt a).map (φ.hom.app X) :=
    congrArg (completionAt a).map (Functor.ι_map_mapDerivedCategoryPlusCompIsoh_hom_app e _)
  exact assemble (T'.mapDerivedCategory.map_comp _ _) h₂ h₃.symm
    ((map_square P (coefficientCohomology_comp J e F)).trans (congrArg (· ≫ _) h₅))


end Two

end Masullo.ADIV.TateTwist
