module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_LineCone
public import Masullo.PartI.Chapter2.Globalisation.Topologies_Normal
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Scalar extension of the finite chart complex

Complete Proposition I.2.3.3.2, pp. 66–67. The ordinary fibre is the
alternating complex of the twice extended cosimplicial modules. -/

public section

noncomputable section
namespace Masullo.Complete.Globalisation.LineDescent
open CategoryTheory AlgebraicTopology HomologicalComplex
open Masullo.ADII.Hab
open Masullo.ADII.Hab.PowerDescent Masullo.ADII.Hab.PowerDescent.NormalCone
open Masullo.ADII.Hab.PowerDescent.NormalCone.LineCone
open Masullo.ADII Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial

variable (prime m : ℕ) [Fact prime.Prime] [NeZero m]
local notation "U" => (completeBase prime m)
variable (k : Type) [CommRing k] [Algebra (ResidueRing prime m) k]
local notation "L" => (ResidueRing prime m)
local notation "g" => algebraMap L k
local notation "π" => projection prime m
local notation "S" => Polynomial ℤ
local notation "s" => algebraMap S (FractionRing S) (cycl m)

section Double
variable {B C : Type} [CommRing B] [CommRing C] [Algebra (completeBase prime m) B] [Algebra (completeBase prime m) C]

private def extendScalarsObjIso' {R T : Type} [CommRing R] [CommRing T] [a : Algebra R T]
    (f : R →+* T) (h : f.toAlgebra = a) (M : ModuleCat.{0} R) :
    (ModuleCat.extendScalars f).obj M ≅ ModuleCat.of T (T ⊗[R] M) := by
  subst h
  exact Iso.refl _

private theorem extendScalarsObjIso'_hom_tmul {R T : Type} [CommRing R] [CommRing T] [a : Algebra R T]
    (f : R →+* T) (h : f.toAlgebra = a) (M : ModuleCat.{0} R) (t : T) (x : M) :
    (extendScalarsObjIso' f h M).hom (t ⊗ₜ[R,f] x) = t ⊗ₜ[R] x := by
  subst h
  rfl

/-- Identify successive extensions of a module with the ordinary tensor product. -/
private def doubleModuleIso (M : ModuleCat.{0} U) :
    (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars π).obj M) ≅
      ModuleCat.of k (k ⊗[L] (L ⊗[U] M)) :=
  (ModuleCat.extendScalars g).mapIso (extendScalarsObjIso' π rfl M) ≪≫
    extendScalarsObjIso' g toAlgebra_algebraMap (ModuleCat.of L (L ⊗[U] M))

private theorem doubleModuleIso_tmul (M : ModuleCat.{0} U) (c : k) (z : L) (x : M) :
    (doubleModuleIso prime m k M).hom (c ⊗ₜ[L,g] (z ⊗ₜ[U,π] x)) = c ⊗ₜ[L] (z ⊗ₜ[U] x) := by
  erw [doubleModuleIso, Iso.trans_hom, ModuleCat.comp_apply, Functor.mapIso_hom,
    ModuleCat.ExtendScalars.map_tmul, extendScalarsObjIso'_hom_tmul,
    extendScalarsObjIso'_hom_tmul]

private theorem doubleModuleIso_map (f : B →ₐ[U] C) :
    (ModuleCat.extendScalars g).map ((ModuleCat.extendScalars π).map (ModuleCat.ofHom f.toLinearMap)) ≫
      (doubleModuleIso prime m k (ModuleCat.of U C)).hom =
    (doubleModuleIso prime m k (ModuleCat.of U B)).hom ≫ ModuleCat.ofHom (doubleMap prime m k f).toLinearMap := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul l x =>
    change (doubleModuleIso prime m k (ModuleCat.of U C)).hom
      ((ModuleCat.extendScalars g).map ((ModuleCat.extendScalars π).map (ModuleCat.ofHom f.toLinearMap))
        ((1 : k) ⊗ₜ[L,g] ((show L from l) ⊗ₜ[U,π] (show B from x)))) =
      doubleMap prime m k f ((doubleModuleIso prime m k (ModuleCat.of U B)).hom
        ((1 : k) ⊗ₜ[L,g] ((show L from l) ⊗ₜ[U,π] (show B from x))))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul,
      doubleModuleIso_tmul, doubleModuleIso_tmul]
    exact (doubleMap_tmul prime m k f 1 l x).symm
  | add x y hx hy =>
    erw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

end Double

section Stage
variable (A : smoothRings.FullSubcategory) (V : generatingSets A.obj)

/-- Finite chart after ordinary specialization, in nonnegative degrees. -/
@[expose] def stageFibre : CochainComplex (ModuleCat.{0} k) ℕ :=
  ((ModuleCat.extendScalars g).mapHomologicalComplex (.up ℕ)).obj (Normal.model prime m none A V)

end Stage

section MapAlt
variable {V W : Type*} [Category V] [Category W] [Preadditive V] [Preadditive W]
    (F : V ⥤ W) [F.Additive] (X : CosimplicialObject V)

/-- Applying an additive functor degreewise commutes with taking alternating cofaces. -/
private def mapAltIso : ((F).mapHomologicalComplex (.up ℕ)).obj ((alternatingCofaceMapComplex V).obj X) ≅
      (alternatingCofaceMapComplex W).obj (X ⋙ F) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    obtain rfl : i+1 = j := h
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change ((alternatingCofaceMapComplex W).obj (X ⋙ F)).d _ _ =
      (F).map (((alternatingCofaceMapComplex V).obj X).d _ _)
    refine (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD (X ⋙ F)) i).trans ?_
    refine Eq.trans ?_ (congrArg (F).map (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i)).symm
    simp only [AlternatingCofaceMapComplex.objD, F.map_sum, F.map_zsmul]
    rfl)

private theorem mapAltIso_natural {X Y : CosimplicialObject V} (t : X ⟶ Y) :
    (F.mapHomologicalComplex (.up ℕ)).map ((alternatingCofaceMapComplex V).map t) ≫ (mapAltIso F Y).hom =
      (mapAltIso F X).hom ≫ (alternatingCofaceMapComplex W).map (Functor.whiskerRight t F) := by
  apply HomologicalComplex.hom_ext
  intro j
  change F.map (t.app ⦋j⦌) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (t.app ⦋j⦌)
  rw [Category.comp_id, Category.id_comp]

section Twice
variable {Z : Type*} [Category Z] [Preadditive Z] (G : W ⥤ Z) [G.Additive]

private theorem mapAltIso_twice_natural {X Y : CosimplicialObject V} (t : X ⟶ Y) :
    (G.mapHomologicalComplex (.up ℕ)).map ((F.mapHomologicalComplex (.up ℕ)).map
      ((alternatingCofaceMapComplex V).map t)) ≫
      ((G.mapHomologicalComplex (.up ℕ)).map (mapAltIso F Y).hom ≫ (mapAltIso G (Y ⋙ F)).hom) =
    ((G.mapHomologicalComplex (.up ℕ)).map (mapAltIso F X).hom ≫ (mapAltIso G (X ⋙ F)).hom) ≫
      (alternatingCofaceMapComplex Z).map (Functor.whiskerRight (Functor.whiskerRight t F) G) := by
  rw [← Category.assoc, ← Functor.map_comp, mapAltIso_natural, Functor.map_comp,
    Category.assoc, mapAltIso_natural, ← Category.assoc]

end Twice

end MapAlt

section Diagrams
variable (A : smoothRings.FullSubcategory) (V : generatingSets A.obj)

local notation "N" => PolynomialNerve.modules (Normal.nerve prime m none A V)
local notation "E" => (ModuleCat.extendScalars π)
local notation "F" => (ModuleCat.extendScalars g)

/-- The ordinary specialization of the actual cosimplicial module. -/
@[expose] def fibreDiagram : CosimplicialObject (ModuleCat.{0} k) := (N ⋙ E) ⋙ F

/-- The tensor description of a cosimplicial term after specialization. -/
def fibreTermIso (a : SimplexCategory) : (fibreDiagram prime m k A V).obj a ≅
    ModuleCat.of k (k ⊗[L] (L ⊗[U] (PolynomialNerve.ring (chart U A V s) a.len))) :=
  doubleModuleIso prime m k (ModuleCat.of U (PolynomialNerve.ring (chart U A V s) a.len))

/-- Scalar extension commutes with the alternating complex in both stages. -/
def fibreComplexIso : stageFibre prime m k A V ≅ (alternatingCofaceMapComplex _).obj (fibreDiagram prime m k A V) := by
  have : (E).Additive := (ModuleCat.extendRestrictScalarsAdj.{0} π).left_adjoint_additive
  have : (F).Additive := (ModuleCat.extendRestrictScalarsAdj.{0} g).left_adjoint_additive
  exact ((F).mapHomologicalComplex (.up ℕ)).mapIso (mapAltIso E N) ≪≫ mapAltIso F (N ⋙ E)

/-- The algebra tensor comparison is natural for all vertex maps. -/
theorem fibreTermIso_natural {a b : SimplexCategory} (θ : a ⟶ b) :
    (fibreDiagram prime m k A V).map θ ≫ (fibreTermIso prime m k A V b).hom =
    (fibreTermIso prime m k A V a).hom ≫ ModuleCat.ofHom
      (doubleMap prime m k ((chart U A V s).subst θ.toOrderHom)).toLinearMap :=
  doubleModuleIso_map prime m k _

open ToricPresentation (blockIndex)
variable {B : smoothRings.FullSubcategory} (f : A ⟶ B) (W : generatingSets B.obj)

/-- The cosimplicial extension of the actual relabelling maps. -/
private def labelNat (f : A ⟶ B) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    (Normal.nerve prime m none A V).modules ⟶ (Normal.nerve prime m none B W).modules where
  app a := ModuleCat.ofHom (Normal.renameRing prime m f V W none hw a.len).toLinearMap
  naturality a b θ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Normal.nerve prime m none A V).ring a.len at x
    apply Subtype.ext
    change (Normal.renameRing prime m f V W none hw _ ((Normal.nerve prime m none A V).subst θ.toOrderHom x)).val =
          ((Normal.nerve prime m none B W).subst θ.toOrderHom (Normal.renameRing prime m f V W none hw _ x)).val
    erw [Normal.renameRing_val, PolynomialNerve.subst_val, PolynomialNerve.subst_val, Normal.renameRing_val,
          MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    congr 2
    funext i
    simp only [Function.comp_apply, Normal.labels, blockIndex, Equiv.symm_apply_apply]

def fibreNatMap (f : A ⟶ B) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) : fibreDiagram prime m k A V ⟶ fibreDiagram prime m k B W :=
  Functor.whiskerRight (Functor.whiskerRight (labelNat prime m A V W f hw) E) F

/-- The algebra tensor comparison is also natural for the actual changes of labels. -/
theorem fibreTermIso_relabel (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (a : SimplexCategory) :
    (fibreNatMap prime m k A V W f hw).app a ≫ (fibreTermIso prime m k B W a).hom =
      (fibreTermIso prime m k A V a).hom ≫ ModuleCat.ofHom
        (doubleMap prime m k (Normal.renameRing prime m f V W none hw a.len)).toLinearMap :=
  doubleModuleIso_map prime m k _

/-- The original chart map in nonnegative degrees after ordinary specialization. -/
@[expose] def stageFibreMap (f : A ⟶ B) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) : stageFibre prime m k A V ⟶ stageFibre prime m k B W :=
  ((F).mapHomologicalComplex (.up ℕ)).map (Normal.changeLabels prime m f V W none hw)

private theorem changeLabels_f (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (j : ℕ) : (Normal.changeLabels prime m f V W none hw).f j =
    (E).map (ModuleCat.ofHom (Normal.renameRing prime m f V W none hw j).toLinearMap) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  exact Normal.changeLabels_pure prime m f V W none hw j 1 x

/-- The cochain comparison uses exactly the original chart maps. -/
theorem fibreComplexIso_natural (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageFibreMap prime m k A V W f hw ≫ (fibreComplexIso prime m k B W).hom =
      (fibreComplexIso prime m k A V).hom ≫ (alternatingCofaceMapComplex _).map (fibreNatMap prime m k A V W f hw) := by
  let t := labelNat prime m A V W f hw
  let FF := (F).mapHomologicalComplex (.up ℕ)
  have h : Normal.changeLabels prime m f V W none hw =
      ((E).mapHomologicalComplex (.up ℕ)).map ((alternatingCofaceMapComplex _).map t) := by
    apply HomologicalComplex.hom_ext
    intro j
    exact changeLabels_f prime m A V f W hw j
  have hE : (E).Additive := (ModuleCat.extendRestrictScalarsAdj.{0} π).left_adjoint_additive
  have hF : (F).Additive := (ModuleCat.extendRestrictScalarsAdj.{0} g).left_adjoint_additive
  have he := mapAltIso_twice_natural E F t
  have hh := congrArg FF.map h
  change FF.map (Normal.changeLabels prime m f V W none hw) ≫
    (FF.map (mapAltIso E _).hom ≫ (mapAltIso F _).hom) = _
  exact (congrArg (fun r => r ≫ (fibreComplexIso prime m k B W).hom) hh).trans he

end Diagrams
end Masullo.Complete.Globalisation.LineDescent
