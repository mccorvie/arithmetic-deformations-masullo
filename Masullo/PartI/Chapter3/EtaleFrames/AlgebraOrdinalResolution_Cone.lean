module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalResolution_Strict
public import Masullo.PartI.Chapter3.EtaleFrames.RelativeDerivedAlgebra_Realization

/-!
# The strict diagram connecting the algebra limit to its levels

Paper: Complete I.3.5.5.1, pp. 107–108. Resolve an arbitrary cosimplicial algebra
by ordinal sums. Both blocks are natural in the cosimplicial algebra.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits AlgebraicTopology HomologicalComplex
open Masullo.Foundations.ChartSite Masullo.ADII.Scholze
open Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R]
local notation "Δ" => SimplexCategory
local notation "M" => (ModuleCat R : Type 1)
local notation "Alt" => alternatingCofaceMapComplex M

open Masullo.ADIV.PrimeComparison Masullo.ADII.Higher RelativeTower Masullo.ADII.Hab.PrimePower.CosimplicialCup
open Masullo.ADII.Scholze.RelativeTotal

local notation "Alg" => (CommAlgCat R : Type 1)
local notation "Nerve" => SimplexCategory ⥤ (CommAlgCat R : Type 1)
local notation "U₀" => RelativeTotal.algebraModules R
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor M
local notation "AC" => (affineCochains R ⋙ ι)
variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R)

/-- The first simplex varies outside the totalization, the second inside. -/
@[expose] def blocks : Δ ⥤ (Nerve) :=
  ordinalSum ⋙ (Functor.whiskeringRight Δ Δ Alg).obj Z

/-- A cone on the resolution, from the input cosimplicial algebra. -/
@[expose] def source : Cone (blocks Z) where
  pt := Z
  π :=
    { app m :=
        { app n := (backColumn Z n).app m
          naturality := by
            intro n l g
            have h := secondBlock_map (𝟙 m) g
            rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
            rw [backColumn_app, backColumn_app]
            exact (Z.map_comp _ _).symm.trans
              ((congrArg Z.map h.symm).trans (Z.map_comp _ _)) }
      naturality := by
        intro m l f
        apply NatTrans.ext
        funext n
        exact (backColumn Z n).naturality f }

/-- Comparison from the original levels, constant in the inner direction. -/
@[expose] def levels : Z ⋙ Functor.const Δ ⟶ blocks Z where
  app m := frontRow Z m
  naturality m l f := by
    apply NatTrans.ext
    funext n
    have h := firstBlock_map f (𝟙 n)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    change Z.map f ≫ (frontRow Z l).app n =
      (frontRow Z m).app n ≫ Z.map ((ordinalSum.map f).app n)
    rw [frontRow_app, frontRow_app, ← Z.map_comp, ← Z.map_comp, h]

/-- A morphism of inputs acts on every ordinal sum by evaluation there. -/
@[expose] def maps {Y : Nerve} (f : Z ⟶ Y) : blocks Z ⟶ blocks Y :=
  Functor.whiskerLeft ordinalSum ((Functor.whiskeringRight Δ Δ Alg).map f)

theorem source_map {Y : Nerve} (f : Z ⟶ Y) (m : Δ) :
    f ≫ (source Y).π.app m = (source Z).π.app m ≫ (maps Z f).app m := by
  apply NatTrans.ext
  funext n
  change f.app n ≫ (backColumn Y n).app m =
    (backColumn Z n).app m ≫ f.app ((ordinalSum.obj m).obj n)
  rw [backColumn_app, backColumn_app]
  exact (f.naturality (secondBlock m n)).symm

theorem levels_map {Y : Nerve} (f : Z ⟶ Y) :
    Functor.whiskerRight f (Functor.const Δ) ≫ levels Y = levels Z ≫ maps Z f := by
  apply NatTrans.ext
  funext m
  apply NatTrans.ext
  funext n
  change f.app m ≫ (frontRow Y m).app n =
    (frontRow Z m).app n ≫ f.app ((ordinalSum.obj m).obj n)
  rw [frontRow_app, frontRow_app]
  exact (f.naturality (firstBlock m n)).symm

theorem level_quasi (m : Δ) :
    QuasiIso ((affineCochains R).map ((levels Z).app m)) :=
  by
    have he : (affineCochains R).map ((levels Z).app m) =
        (Alt).map (frontRow (Z ⋙ U₀) m) := by
      apply HomologicalComplex.hom_ext
      intro n
      change (U₀).map ((frontRow Z m).app ⦋n⦌) = (frontRow (Z ⋙ U₀) m).app ⦋n⦌
      rw [frontRow_app, frontRow_app]
      rfl
    rw [he]
    exact front_quasi (Z ⋙ U₀) m

/-- The alternating cochains of the input form the strict limit before inverting weak
equivalences. -/
def alternatingLimit : IsLimit ((affineCochains R).mapCone (source Z)) :=
  HomologicalComplex.isLimitOfEval _ _ fun n => by
    refine IsLimit.ofIsoLimit (columnLimit (Z ⋙ U₀) ⦋n⦌) (Cone.ext (Iso.refl _) ?_)
    intro m
    erw [Iso.refl_hom, Category.id_comp]
    symm
    change (U₀).map ((backColumn Z ⦋n⦌).app m) = (backColumn (Z ⋙ U₀) ⦋n⦌).app m
    rw [backColumn_app, backColumn_app]
    rfl

def extendedLimit : IsLimit ((AC).mapCone (source Z)) :=
  by
    have : PreservesLimitsOfShape Δ (ι) := by
      let e := ComplexShape.embeddingUpNat
      apply HomologicalComplex.preservesLimitsOfShape_of_eval
      intro n
      by_cases hn : ∃ i, e.f i = n
      · obtain ⟨i, hi⟩ := hn
        exact preservesLimitsOfShape_of_natIso (e.extendFunctorCompEvalIso M hi).symm
      · refine Functor.preservesLimitsOfShape_of_isZero _ ?_ _
        rw [Functor.isZero_iff]
        exact fun K => K.isZero_extend_X e n (fun i hi => hn ⟨i, hi⟩)
    exact isLimitOfPreserves (ι) (alternatingLimit Z)

end Masullo.Complete.EInfinity.Holim.OrdinalResolution
