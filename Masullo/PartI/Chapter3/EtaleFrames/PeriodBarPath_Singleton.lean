module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Presentation
public import Masullo.PartI.Chapter3.EtaleFrames.PeriodBarPath_Homotopy

/-!
# From ordinary cochains to the injection bar

Paper: Complete I.3.5.3.1, pp. 102–103. A natural quasi-isomorphism in the forward direction lets us compare strict maps before localizing.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

open Masullo.ADII.Higher Masullo.ADII.Higher.Weighted Masullo.ADII.Scholze
open AlgebraicTopology

local notation "bR" => CommRingCat.of R
local notation "F" => RelativeAlgebra.functor R
local notation "U" => RelativeAlgebra.modules R
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
local notation "pt" => FintypeCat.of (Fin 1)
local notation "ev" => ChainAlgebra.evaluation (CommRingCat.of R)
local notation "Tot" => InjectionBar.realization (CommRingCat.of R)


local notation "S₀" => single (ModuleCat R) (ComplexShape.up ℤ) 0
local notation "X₀" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _)
  (RelativeAlgebra.underlying R ⋙ S₀)
attribute [local instance] FintypeCat.fintype

private theorem through_transport {C : Type*} [Category* C] {A B D E : C}
    (i : A ≅ B) (u : B ⟶ D) (v : D ⟶ B) (t : D ⟶ E) (s : E ⟶ D) (e : t ≫ s = 𝟙 _) :
    (i.hom ≫ u ≫ t) ≫ s ≫ v ≫ i.inv = i.hom ≫ u ≫ v ≫ i.inv := by
  rw [Category.assoc, Category.assoc, ← Category.assoc t, e, Category.id_comp]

variable (R) in
/-- The strict path works simultaneously on all cosimplicial coefficient
diagrams. Its components are inverse to the prescribed map after localization. -/
theorem alternating_path :
    ∃ a : ((U) ⋙ (Alt) ⋙ extZ) ⟶ ((F) ⋙ ev), ∀ X, QuasiIso (a.app X) ∧
      ∀ (C : Type 1) [Category.{1} C] (T : CochainComplex (ModuleCat.{0} R) ℤ ⥤ C),
        (∀ ⦃A B⦄ (f : A ⟶ B), QuasiIso f → IsIso (T.map f)) →
        T.map (a.app X) ≫ T.map ((RelativeAlgebra.toAlternating R).app X) = 𝟙 _ := by
  obtain ⟨o,e,h⟩ := alternating_display R
  let D := Cell.diagram bR o
  let f := Functor.whiskerLeft (U) (singletonDiscreteIso R).hom
  let g := Functor.whiskerLeft (X₀) (D.fromSimplexTotal pt ⟨0⟩)
  let t := eqToHom e.symm
  refine ⟨f ≫ g ≫ t,fun X => ⟨?_,?_⟩⟩
  · have hg : QuasiIso (g.app X) := D.quasiIso_fromSimplexTotal_app pt ⟨0⟩ ((X₀).obj X)
    exact quasiIso_comp (f.app X) (g.app X ≫ t.app X)
      (hφ' := quasiIso_comp (g.app X) (t.app X))
  · intro C _ T ht
    let i := (singletonDiscreteIso R).app ((U).obj X)
    let u := Functor.whiskerLeft (X₀) (D.toSimplexTotal pt ⟨0⟩)
    have hi : T.map (g.app X) ≫ T.map (u.app X) = 𝟙 _ :=
      precomp_inverse T ht ((X₀).obj X) (D.simplexEquiv pt ⟨0⟩)
    rw [h]
    change T.map ((f ≫ g ≫ t).app X) ≫ T.map ((eqToHom e ≫ u ≫
      Functor.whiskerLeft (U) (singletonDiscreteIso R).inv).app X) = 𝟙 _
    change T.map (i.hom ≫ g.app X ≫ t.app X) ≫ T.map ((eqToHom e).app X ≫ u.app X ≫ i.inv) = 𝟙 _
    have ht' : t.app X ≫ (eqToHom e).app X = 𝟙 _ := by
      rw [← NatTrans.comp_app, show t ≫ eqToHom e = 𝟙 _ by
        unfold t
        rw [eqToHom_trans, eqToHom_refl], NatTrans.id_app]
    rw [← T.map_comp]
    refine (congrArg T.map (through_transport i (g.app X) (u.app X) _ _ ht')).trans ?_
    erw [T.map_comp, T.map_comp, T.map_comp, ← Category.assoc (T.map (g.app X)), hi,
      Category.id_comp, ← T.map_comp, i.hom_inv_id, T.map_id]

variable (R) in
/-- A natural choice of strict comparison from the alternating complex. -/
def alternatingToBar : ((U) ⋙ (Alt) ⋙ extZ) ⟶ ((F) ⋙ Tot) :=
  (alternating_path R).choose ≫ toRealizedBar R

theorem alternatingToBar_quasiIso (X : SimplexCategory ⥤ CommAlgCat.{0} R) :
    QuasiIso ((alternatingToBar R).app X) := by
  have := (alternating_path R).choose_spec X |>.1
  have hr : QuasiIso ((toRealizedBar R).app X) :=
    RealizationBE.singleton_quasiIso ((F).obj X)
  exact quasiIso_comp ((alternating_path R).choose.app X) ((toRealizedBar R).app X)
/-- The path to the injection bar uses the chosen inverse at the singleton. -/
theorem alternatingToBar_factor :
    alternatingToBar R = (alternating_path R).choose ≫ toRealizedBar R := by rfl

end Masullo.Complete.EInfinity.BEDecalage.Residue
