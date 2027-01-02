module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericProjection
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedDerived
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRecoveryUnit

/-! Complete II.3.8.4.1, p. 211. Compute the actual restriction to marked tests
using an injective resolution on all affine rings. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural

open CategoryTheory Limits Opposite HomologicalComplex TauCeti Reflection LiftConstants
open PrimeComparison PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
universe u

local notation "N" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ

section

open GenericZero
variable {C V : Type*} [Category* C] [Category* V] [Abelian V]

-- We need naturality in the complex as well as in the test.
private def exchange (M : CochainComplex (C ⥤ V) ℕ) :
    M.extend N ≅ collect M.asFunctor := by
  let e (X : C) := (mapHomologicalComplexExtendIso ((evaluation C V).obj X) M N).symm
  have h {X Y : C} (f : X ⟶ Y) :
      (M.extend N).asFunctor.map f ≫ (e Y).hom =
        (e X).hom ≫ extendMap (M.asFunctor.map f) N :=
    mapHomologicalComplexExtendIso_inv_naturality_functor ((evaluation C V).obj X)
      M ((evaluation C V).map f) N
  let a (i : ℤ) : (M.extend N).X i ≅ (collect M.asFunctor).X i :=
    NatIso.ofComponents (fun X ↦ Hom.isoApp (e X) i)
      (fun f ↦ congrArg (fun g ↦ g.f i) (h f))
  exact Hom.isoOfComponents a (fun i j _ ↦ NatTrans.ext (funext fun X ↦
    (e X).hom.comm i j))

private theorem exchange_square {M L : CochainComplex (C ⥤ V) ℕ} (g : M ⟶ L) :
    (exchange M).hom ≫ collectMap (complexOfFunctorsToFunctorToComplex.map g) =
      extendMap g N ≫ (exchange L).hom := by
  ext i X
  exact congrArg (fun f ↦ f.f i)
    (mapHomologicalComplexExtendIso_inv_naturality ((evaluation C V).obj X) M g N).symm

private theorem collect_quasi {D : Type*} [Category* D] [Abelian D]
    (F : (C ⥤ V) ⥤ D) [F.Additive] {M L : CochainComplex (C ⥤ V) ℕ} (g : M ⟶ L)
    (hg : QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map g)) :
    QuasiIso ((F.mapHomologicalComplex Z).map
      (collectMap (complexOfFunctorsToFunctorToComplex.map g))) := by
  have h := (quasiIso_extendMap_iff _ N).mpr hg
  have k : QuasiIso ((F.mapHomologicalComplex Z).map (extendMap g N)) := by
    refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).mpr h
    exact Arrow.isoMk (mapHomologicalComplexExtendIso F M N).symm
      (mapHomologicalComplexExtendIso F L N).symm
      (mapHomologicalComplexExtendIso_inv_naturality F M g N).symm
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).mp k
  exact Arrow.isoMk ((F.mapHomologicalComplex Z).mapIso (exchange M))
    ((F.mapHomologicalComplex Z).mapIso (exchange L))
    (((F.mapHomologicalComplex Z).map_comp _ _).symm.trans
      (((F.mapHomologicalComplex Z).congr_map (exchange_square g)).trans
        ((F.mapHomologicalComplex Z).map_comp _ _)))

end

section

variable {q : ℕ} (I : CochainComplex (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) ℕ)
local notation "A" => GenericZero.collect (unopUnop _ ⋙ ArcResolution.sections I)

/-- Degreewise comparison of extension by zero before and after evaluation. -/
def termsIso (i : ℤ) : ((I.extend N).X i).obj ≅ (A).X i :=
  let U := sheafToPresheaf (topology.{u} q) AddCommGrpCat.{u+1}
  Hom.isoApp ((mapHomologicalComplexExtendIso U I N).symm ≪≫
    MarkedCover.collectIso ((U.mapHomologicalComplex (.up ℕ)).obj I)) i

/-- Extend the values of the resolution objectwise, retaining the original restriction maps. -/
@[expose] def arcTerms : CochainComplex (Sheaf (topology.{u} q) AddCommGrpCat.{u+1}) ℤ where
  X i := ⟨(A).X i, (Presheaf.isSheaf_of_iso_iff (termsIso I i)).mp ((I.extend N).X i).property⟩
  d i j := ⟨(A).d i j⟩
  shape i j h := Sheaf.hom_ext ((A).shape i j h)
  d_comp_d' i j k _ _ := Sheaf.hom_ext ((A).d_comp_d i j k)

private theorem terms_injective [∀ n, Injective (I.X n)] (i : ℤ) :
    Injective ((arcTerms I).X i) := by
  let e : (I.extend N).X i ≅ (arcTerms I).X i :=
    ⟨⟨(termsIso I i).hom⟩, ⟨(termsIso I i).inv⟩,
      Sheaf.hom_ext (termsIso I i).hom_inv_id, Sheaf.hom_ext (termsIso I i).inv_hom_id⟩
  exact Injective.of_iso e inferInstance

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) (B : CommAlgCat.{u} (T ⧸ P.ideal))

local notation "J" => testTopology p B
variable {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- The same resolution on the site marked by B. -/
@[expose] def onMarked (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) :
    CochainComplex.Plus (Sheaf J AddCommGrpCat.{u+1}) := by
  refine ⟨((MarkedCover.pull P B hp).mapHomologicalComplex Z).obj (arcTerms I), 0, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply (MarkedCover.pull P B hp).map_isZero
  rw [IsZero.iff_id_eq_zero]
  exact Sheaf.hom_ext ((GenericZero.negative (unopUnop _ ⋙ ArcResolution.sections I) i hi).eq_of_src _ _)

theorem onMarked_injective (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    [∀ n, Injective (I.X n)] (i : ℤ) : Injective ((onMarked P B hp I).obj.X i) := by
  have := terms_injective I i
  exact inferInstanceAs (Injective ((MarkedCover.pull P B hp).obj ((arcTerms I).X i)))

private def raw (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) :
    GenericZero.presheaves p B ⟶
      ((sheafToPresheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).obj (onMarked P B hp I).obj :=
  ((MarkedCover.pre P B).mapHomologicalComplex Z).map
    (GenericZero.collectMap (complexOfFunctorsToFunctorToComplex.map (ArcResolution.unit t)))

private def counit :
    (sheafToPresheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z ⋙
      (presheafToSheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z ≅ 𝟭 _ :=
  Functor.mapHomologicalComplexCompIso (asIso (sheafificationAdjunction J AddCommGrpCat.{u+1}).counit) Z ≪≫
    Functor.mapHomologicalComplexIdIso _ Z

/-- The adjoint of the actual map to sections of the resolution over each marked test. -/
def replace (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) :
    GenericZero.model p B ⟶ onMarked P B hp I :=
  ObjectProperty.homMk (((presheafToSheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map (raw P B hp t) ≫
    (counit P B).hom.app (onMarked P B hp I).obj)

theorem replace_quasi (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    QuasiIso (replace P B hp t).hom := by
  change QuasiIso (((presheafToSheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map (raw P B hp t) ≫
    (counit P B).hom.app _)
  rw [quasiIso_iff_comp_right]
  let a := GenericZero.collectMap (complexOfFunctorsToFunctorToComplex.map (ArcResolution.unit t))
  let e := NatIso.mapHomologicalComplex (MarkedCover.pullIso P B hp) Z
  have h := collect_quasi (presheafToSheaf (topology.{u} p.val) _) (ArcResolution.unit t)
    (ArcClopen.unit_quasi t ht)
  have k : QuasiIso (((MarkedCover.pull P B hp).mapHomologicalComplex Z).map
      (((presheafToSheaf (topology.{u} p.val) _).mapHomologicalComplex Z).map a)) := by infer_instance
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (e.app _) (e.app _)
    (e.hom.naturality a).symm)).mpr k

theorem replace_app (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (i : ℤ) (X : (tests p B).FullSubcategory) :
    ((GenericUnit.unit (replace P B hp t)).f i).app (op (op X)) =
      (extendMap ((ArcResolution.recovery t).app ((Generic.perfectResidue p B).obj X)) N).f i := by
  let adj := sheafificationAdjunction J AddCommGrpCat.{u+1}
  let f := (raw P B hp t).f i
  let Y := (onMarked P B hp I).obj.X i
  suffices adj.unit.app _ ≫ (sheafToPresheaf J AddCommGrpCat.{u+1}).map
      ((presheafToSheaf J AddCommGrpCat.{u+1}).map f ≫ adj.counit.app Y ≫ 𝟙 _) = f from
    NatTrans.congr_app this (op (op X))
  rw [Category.comp_id, Functor.map_comp, ← Category.assoc]
  erw [← adj.unit.naturality f, Category.assoc, adj.right_triangle_components, Category.comp_id]
  rfl

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural
