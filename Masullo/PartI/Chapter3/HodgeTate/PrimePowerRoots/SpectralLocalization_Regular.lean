module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.IsSupported
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Regular.SMul
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization_Regular_Imports

/-! # A functorial replacement for a principal Cartier quotient

Complete Proposition I.3.1.4.2, p. 81. For a strict comparison on the whole
smooth site, replace a complex by the cone of a presentation. The reduced
free module preserves zero maps, so it acts on complexes and preserves
strict lower bounds. The kernel and the reduced free module both embed
in free modules. This works without a finite generation assumption.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction.RegularModel

open CategoryTheory Limits HomologicalComplex CochainComplex

variable (R : Type) [CommRing R]
local notation "M" => (ModuleCat R : Type 1)
local notation "Cx" => CochainComplex M ℤ
local notation "F" => (forget M ⋙ ModuleCat.free R)
local notation "ε" => Adjunction.counit (ModuleCat.adj R)

section Presentation

private def reduced : M ⥤ M where
  obj X := kernel ((F).map (0 : X ⟶ X))
  map f := kernel.map _ _ ((F).map f) ((F).map f) (by
    rw [← Functor.map_comp, ← Functor.map_comp, zero_comp, comp_zero])
  map_id X := by
    apply equalizer.hom_ext
    erw [kernel.lift_ι, (F).map_id X, Category.comp_id]
  map_comp f g := by
    apply equalizer.hom_ext
    simp only [kernel.map, kernel.lift_ι, Category.assoc, kernel.lift_ι_assoc, Functor.map_comp]

private instance reducedZero : (reduced R).PreservesZeroMorphisms where
  map_zero X Y := by
    apply (cancel_mono (kernel.ι ((F).map (0 : Y ⟶ Y)))).mp
    erw [kernel.lift_ι, zero_comp]
    rw [show (F).map (0 : X ⟶ Y) = (F).map ((0 : X ⟶ X) ≫ (0 : X ⟶ Y)) by rw [zero_comp], Functor.map_comp, ← Category.assoc,
      kernel.condition, zero_comp]
    rfl

private def aug : reduced R ⟶ 𝟭 M where
  app X := kernel.ι ((F).map (0 : X ⟶ X)) ≫ (ε).app X
  naturality X Y f := by
    erw [← Category.assoc, kernel.lift_ι, Category.assoc, (ε).naturality]
    exact (Category.assoc _ _ _).symm

private theorem aug_epi (X : M) : Epi ((aug R).app X) := by
  let z := (F).map (0 : X ⟶ X)
  let a := kernel.lift z (𝟙 _ - z) (by
    dsimp only [z]
    rw [Preadditive.sub_comp, Category.id_comp, ← Functor.map_comp, zero_comp, sub_self])
  have : Epi ((ε).app X) := (ModuleCat.adj R).counit_epi_of_R_faithful X
  have h : a ≫ (aug R).app X = (ε).app X := by
    dsimp only [a, aug, z]
    erw [← Category.assoc, kernel.lift_ι, Preadditive.sub_comp, Category.id_comp,
      (ε).naturality, Functor.id_map, comp_zero, sub_zero]
  exact epi_of_epi_fac h

private def presentation : (reduced R).mapHomologicalComplex (.up ℤ) ⟶ 𝟭 Cx :=
  (aug R).mapHomologicalComplex _

local notation "π" => presentation R
local notation "A" => Functor.mapHomologicalComplex (reduced R) (ComplexShape.up ℤ)

private def relations : Cx ⥤ Cx where
  obj X := kernel ((π).app X)
  map {X Y} f := kernel.map _ _ ((A).map f) f ((π).naturality f).symm
  map_id X := by
    apply equalizer.hom_ext
    erw [kernel.lift_ι, (A).map_id X, Category.comp_id]
  map_comp f g := by
    apply equalizer.hom_ext
    simp only [kernel.map, kernel.lift_ι, Category.assoc, kernel.lift_ι_assoc, Functor.map_comp]

private def inclusion : relations R ⟶ A where
  app X := kernel.ι ((π).app X)
  naturality _ _ _ := kernel.lift_ι _ _ _

local notation "k" => inclusion R

private def coneFunctor {G H : Cx ⥤ Cx} (v : G ⟶ H) : Cx ⥤ Cx where
  obj X := mappingCone (v.app X)
  map f := mappingCone.map _ _ (G.map f) (H.map f) (v.naturality f).symm
  map_id X := by
    have aux (a : G.obj X ⟶ G.obj X) (b : H.obj X ⟶ H.obj X)
        (w : v.app X ≫ b = a ≫ v.app X) (ha : a = 𝟙 _) (hb : b = 𝟙 _) :
        mappingCone.map _ _ a b w = 𝟙 _ := by
      subst a b
      exact mappingCone.map_id _
    exact aux _ _ _ (G.map_id X) (H.map_id X)
  map_comp f g := by
    simp only [Functor.map_comp]
    exact mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- A strict resolution whose terms are regular for every regular scalar. -/
public def resolve : Cx ⥤ Cx := coneFunctor R (inclusion R)

private def row (X : Cx) : ShortComplex Cx :=
  ShortComplex.mk ((k).app X) ((π).app X) (kernel.condition _)

/-- The augmentation is induced by the presentation in each degree. -/
public def projection : resolve R ⟶ 𝟭 Cx where
  app X := mappingCone.descShortComplex (row R X)
  naturality X Y f := mappingCone.map_descShortComplex _ _
    (show row R X ⟶ row R Y from
      { τ₁ := (relations R).map f
        τ₂ := (A).map f
        τ₃ := f
        comm₁₂ := (k).naturality f
        comm₂₃ := (π).naturality f })

/-- The augmentation is a quasi-isomorphism by the short exact sequence. -/
public theorem quasiIso_projection (X : Cx) : QuasiIso ((projection R).app X) := by
  have : Epi ((π).app X) := epi_of_epi_f _ (fun i => aug_epi R (X.X i))
  have hs : (row R X).ShortExact := { exact := ShortComplex.exact_kernel ((π).app X),
                                      mono_f := inferInstanceAs (Mono (kernel.ι ((π).app X))),
                                      epi_g := this }
  exact mappingCone.quasiIso_descShortComplex hs

private theorem rel_mono (X : Cx) (i : ℤ) : Mono (((k).app X).f i) :=
  inferInstanceAs (Mono ((HomologicalComplex.eval _ _ i).map (kernel.ι ((π).app X))))

/-- The cone lowers the strict lower bound by at most one. -/
public theorem bounded (X : Cx) (b : ℤ) (h : ∀ n < b, IsZero (X.X n)) :
    ∀ n < b - 1, IsZero (((resolve R).obj X).X n) := by
  intro n hn
  have := rel_mono R X (n + 1)
  exact (mappingCone.isZero_X_iff ((k).app X) n).mpr
    ⟨IsZero.of_mono (((k).app X).f _) ((reduced R).map_isZero (h _ (by omega))),
      (reduced R).map_isZero (h _ (by omega))⟩

private theorem regular_sub {X Y : M} (f : X ⟶ Y) [Mono f] {r : R}
    (hr : IsSMulRegular Y r) : IsSMulRegular X r := by
  intro x y h
  apply (ModuleCat.mono_iff_injective f).mp inferInstance
  exact hr (by change r • f.hom x = r • f.hom y; rw [← map_smul, ← map_smul]; exact congrArg f.hom h)

private theorem regular_free (X : M) {r : R} (hr : IsRegular r) :
    IsSMulRegular ((reduced R).obj X) r := by
  apply regular_sub R (kernel.ι ((F).map (0 : X ⟶ X)))
  change IsSMulRegular (X →₀ R) r
  exact Module.Flat.isSMulRegular_of_isRegular hr

/-- Every regular scalar acts injectively in every degree of the resolution. -/
public theorem regular (X : Cx) {r : R} (hr : IsRegular r) (i : ℤ) :
    IsSMulRegular (((resolve R).obj X).X i) r := by
  have := rel_mono R X (i + 1)
  have h := regular_sub R (((k).app X).f (i + 1)) (regular_free R (X.X _) hr)
  let e := homotopyCofiber.XIsoBiprod ((k).app X) i (i + 1) rfl ≪≫ ModuleCat.biprodIsoProd _ _
  apply regular_sub R e.hom
  intro x y he
  exact Prod.ext (h (congrArg Prod.fst he)) (regular_free R (X.X i) hr (congrArg Prod.snd he))

end Presentation

end Masullo.ADII.Hab.PrimePower.SpectralConstruction.RegularModel
