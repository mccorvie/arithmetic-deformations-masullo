module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Semilinear
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Masullo.PartII.Chapter2.Globalisation.CupProducts
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Iso
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso

/-!
# Normalization before taking limits over fibre charts

Complete II.3.5.2.2, p. 189. We compare the normalized diagram with the
alternating cochains in the same module category. The comparison respects
simultaneous reindexing of charts and restriction of scalars.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.NormalizedChange

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Masullo.Foundations.ChartSite
open scoped Simplicial

universe u

local notation "upN" => ComplexShape.embeddingUpNat

section Cochains

variable {R S : Type u} [CommRing R] [CommRing S]
variable {K L : Type (u+1)} [Category.{u} K] [Category.{u} L]
variable (F : K ⥤ CosimplicialObject (ModuleCat.{u} R))

/-- All cochains of the cosimplicial modules, as one complex of diagrams. -/
@[expose] def alternating : CochainComplex (K ⥤ ModuleCat.{u} R) ℕ where
  X n := F ⋙ (evaluation _ _).obj ⦋n⦌
  d i j :=
    { app := fun c => ((alternatingCofaceMapComplex _).obj (F.obj c)).d i j
      naturality := fun _ _ s => ((alternatingCofaceMapComplex _).map (F.map s)).comm i j }
  shape i j h := NatTrans.ext (funext fun c =>
    ((alternatingCofaceMapComplex _).obj (F.obj c)).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun c =>
    ((alternatingCofaceMapComplex _).obj (F.obj c)).d_comp_d i j k)

private theorem coface_eq (X : CosimplicialObject (ModuleCat.{u} R)) (n : ℕ) :
    cosimplicialCofaceSum X n = (((alternatingCofaceMapComplex _).obj X).d n (n+1)).hom := by
  simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, CosimplicialObject.δ]

/-- Include the joint kernels of codegeneracies into the full alternating complex. -/
@[expose] def inclusion : normalizedCochains F ⟶ alternating F where
  f n :=
    { app := fun c => ModuleCat.ofHom (cosimplicialNormSubmodule (F.obj c) n).subtype
      naturality := fun _ _ _ => rfl }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact ((Masullo.PartII.Chapter2.normalizedCochains_d F c n x).trans
      (LinearMap.congr_fun (coface_eq (F.obj c) n) x.val)).symm

section Reflection

open Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

-- Only the proof uses the universe of the existing normalization theorem.
private def evaluationIso (c : K) :
    (((evaluation K (ModuleCat.{u+1} R)).obj c).mapHomologicalComplex (.up ℕ)).obj
      ((alternatingCofaceMapComplex _).obj (Functor.curry.obj (flatten F)).flip) ≅
    ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (.up ℕ)).obj
      ((((evaluation K _).obj c).mapHomologicalComplex (.up ℕ)).obj (alternating F)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => Iso.refl ((ModuleCat.uliftFunctor.{u+1,u} R).obj ((F.obj c).obj ⦋n⦌))) (by
      rintro n _ rfl
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      exact ModuleCat.hom_ext (LinearMap.ext fun x => (flatten_d F n c x).symm))

/-- Normalization is a quasi-isomorphism in the small category of diagrams. -/
theorem inclusion_quasiIso : QuasiIso (inclusion F) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c => ?_
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.uliftFunctor.{u+1,u} R)).mp ?_
  have h := (HomologicalComplex.quasiIso_iff_evaluation _).mp
    (normalizedInclusion_quasiIso F) c
  have e : (((evaluation K (ModuleCat.{u+1} R)).obj c).mapHomologicalComplex (.up ℕ)).map
      (normalizedInclusion F) ≫ (evaluationIso F c).hom =
      ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (.up ℕ)).map
        ((((evaluation K _).obj c).mapHomologicalComplex (.up ℕ)).map (inclusion F)) :=
    HomologicalComplex.hom_ext _ _ fun _ => Category.comp_id _
  rw [← e]
  exact quasiIso_comp _ (evaluationIso F c).hom (hφ := h)

end Reflection

variable {F} {E : L ⥤ CosimplicialObject (ModuleCat.{u} S)} {w : L ⥤ K} {σ : R →+* S}

private theorem alt_comm {B D : Type*} [Category* B] [Category* D] [Preadditive B] [Preadditive D]
    (P : B ⥤ D) [P.Additive] {X : CosimplicialObject D} {Y : CosimplicialObject B}
    (φ : X ⟶ Y ⋙ P) (n : ℕ) :
    φ.app ⦋n⦌ ≫ P.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) =
      (AlternatingCofaceMapComplex.obj X).d n (n+1) ≫ φ.app ⦋n+1⦌ := by
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (φ.naturality _).symm

/-- The semilinear map on unnormalized cochains acts by the given map in each degree. -/
@[expose] def alternatingMap (t : w ⋙ F ⟶ E ⋙ restrictCosimplicial σ) :
    ((pullDiagram w R).mapHomologicalComplex (.up ℕ)).obj (alternating F) ⟶
      ((restrictDiagram σ L).mapHomologicalComplex (.up ℕ)).obj (alternating E) where
  f n :=
    { app := fun c => (t.app c).app ⦋n⦌
      naturality := fun _ _ s => NatTrans.congr_app (t.naturality s) ⦋n⦌ }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine NatTrans.ext (funext fun c => ?_)
    exact alt_comm (ModuleCat.restrictScalars.{u} σ) (X := F.obj (w.obj c))
      (Y := E.obj c) (t.app c) n

/-- Naturality on the whole category of charts before extension by zero. -/
theorem inclusion_natural (t : w ⋙ F ⟶ E ⋙ restrictCosimplicial σ) :
    ((pullDiagram w R).mapHomologicalComplex (.up ℕ)).map (inclusion F) ≫ alternatingMap t =
    semilinearCochains t ≫ ((restrictDiagram σ L).mapHomologicalComplex (.up ℕ)).map
      (inclusion E) :=
  HomologicalComplex.hom_ext _ _ fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

end Cochains

section Extension

open HomologicalComplex

private theorem extend_square {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [Abelian B] [Abelian C] [Abelian D] (P : B ⥤ D) (Q : C ⥤ D) [P.Additive] [Q.Additive]
    {X Y : CochainComplex B ℕ} {U V : CochainComplex C ℕ} (i : X ⟶ Y) (j : U ⟶ V)
    (t : (P.mapHomologicalComplex (.up ℕ)).obj X ⟶ (Q.mapHomologicalComplex (.up ℕ)).obj U)
    (s : (P.mapHomologicalComplex (.up ℕ)).obj Y ⟶ (Q.mapHomologicalComplex (.up ℕ)).obj V)
    (h : (P.mapHomologicalComplex (.up ℕ)).map i ≫ s =
      t ≫ (Q.mapHomologicalComplex (.up ℕ)).map j) :
    (P.mapHomologicalComplex (.up ℤ)).map (extendMap i upN) ≫
        ((mapHomologicalComplexExtendIso P Y upN).inv ≫ extendMap s upN ≫
          (mapHomologicalComplexExtendIso Q V upN).hom) =
      ((mapHomologicalComplexExtendIso P X upN).inv ≫ extendMap t upN ≫
          (mapHomologicalComplexExtendIso Q U upN).hom) ≫
        (Q.mapHomologicalComplex (.up ℤ)).map (extendMap j upN) := by
  rw [← cancel_mono (mapHomologicalComplexExtendIso Q V upN).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    mapHomologicalComplexExtendIso_inv_naturality Q U j, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, mapHomologicalComplexExtendIso_inv_naturality, Category.assoc,
    ← extendMap_comp, h, extendMap_comp]

end Extension

section Diagrams

variable {K L : Type (u+1)} [Category.{u} K] [Category.{u} L]
variable {R : Type u} [CommRing R] (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)

/-- Take ordinary limits in the order, then all alternating cochains, extended by zero. -/
@[expose] def alternatingPlus : CochainComplex.Plus (K ⥤ ModuleCat.{u} R) :=
  ⟨(alternating (completedLevels D)).extend upN, 0, inferInstance⟩

/-- The comparison from the given normalized Čech diagram. -/
@[expose] def inclusionPlus : cechDiagram D ⟶ alternatingPlus D :=
  ObjectProperty.homMk (HomologicalComplex.extendMap (inclusion (completedLevels D)) upN)

theorem inclusionPlus_quasiIso : QuasiIso (inclusionPlus D).hom :=
  (HomologicalComplex.quasiIso_extendMap_iff _ upN).mpr (inclusion_quasiIso (completedLevels D))

variable {A : Type u} [CommRing A] {B T : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {E : (L × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {c : BaseCone B F} {d : BaseCone T E} (s : CechChange c d)

/-- Transport of full cochains along a change of Čech data. -/
@[expose] def change :
    (pullDiagram s.index B).mapCochainComplexPlus.obj (alternatingPlus (algebraOver c)) ⟶
      (restrictDiagram s.ringHom L).mapCochainComplexPlus.obj (alternatingPlus (algebraOver d)) :=
  ObjectProperty.homMk
    ((HomologicalComplex.mapHomologicalComplexExtendIso (pullDiagram s.index B)
        (alternating (completedLevels (algebraOver c))) upN).inv ≫
      HomologicalComplex.extendMap (alternatingMap s.completed) upN ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso (restrictDiagram s.ringHom L)
        (alternating (completedLevels (algebraOver d))) upN).hom)

/-- The inclusion intertwines the given maps on Čech diagrams with the alternating maps. -/
theorem inclusionPlus_natural :
    (pullDiagram s.index B).mapCochainComplexPlus.map (inclusionPlus (algebraOver c)) ≫ change s =
      s.cochains ≫ (restrictDiagram s.ringHom L).mapCochainComplexPlus.map
        (inclusionPlus (algebraOver d)) :=
  ObjectProperty.hom_ext _ (extend_square (pullDiagram s.index B) (restrictDiagram s.ringHom L)
    (inclusion _) (inclusion _) (semilinearCochains s.completed) (alternatingMap s.completed)
    (inclusion_natural s.completed))

end Diagrams

end Masullo.PartII.Chapter3.EtaleMixed.NormalizedChange
