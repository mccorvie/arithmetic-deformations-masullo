module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Projections

/-! # Cartesian descent and coactions from diagrams on double opens -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Thickening
variable {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
  {R : Type} [CommRing R] {d : Thickening A R} {s : Finset R}

namespace Parts
variable (D : Parts d s)
section
variable {k m : Kᵒᵖ} (g : k ⟶ m)

private def next (x : D.sections k) : D.sections m :=
  D.assemble m (fun i => (D.X i).obj.map g (D.proj k i x)) fun i j =>
    ((D.left i j).nat g (D.proj k i x)).symm.trans
      ((congrArg (fun y => ((D.Z i j).obj.map g y : (D.Z i j).obj.obj m))
          (D.proj_match k i j x)).trans ((D.right i j).nat g (D.proj k j x)))

private theorem proj_next (i : s) (x : D.sections k) :
    D.proj m i (D.next g x) = (D.X i).obj.map g (D.proj k i x) :=
  D.proj_assemble _ _ _ _

private def arrow : D.sections k ⟶
    (ModuleCat.restrictScalars (A.map g).hom).obj (D.sections m) :=
  ModuleCat.ofHom (X := D.sections k)
    (Y := (ModuleCat.restrictScalars (A.map g).hom).obj (D.sections m)) {
    toFun := D.next g
    map_add' := by
      intro x y
      apply D.proj_ext (k := m)
      intro i
      change D.proj m i (D.next g (x+y)) = D.proj m i (D.next g x) + D.proj m i (D.next g y)
      rw [D.proj_next,D.proj_next,D.proj_next]
      exact ((D.X i).obj.map g).hom.map_add (D.proj k i x) (D.proj k i y)
    map_smul' := by
      intro r x
      apply D.proj_ext (k := m)
      intro i
      change D.proj m i (D.next g (r • x)) = ((d.localize i).app m).hom ((A.map g).hom r) •
        D.proj m i (D.next g x)
      rw [D.proj_next,D.proj_next]
      have he := CategoryTheory.congr_fun ((d.localize i).naturality g) r
      exact (((D.X i).obj.map g).hom.map_smul (((d.localize i).app k).hom r)
        (D.proj k i x)).trans (congrArg (· • ((D.X i).obj.map g (D.proj k i x) :
          (D.X i).obj.obj m)) he.symm) }

private theorem base (hd : D.Diagonal) (ht : D.Triple) (hs : Ideal.span (s : Set R) = ⊤) :
    Base (A.map g).hom (fun x => D.arrow g x : D.sections k → D.sections m) := by
  refine Patch.base_of_cover _ (d.span s hs m) (fun i => (d.openRings i).obj m)
    (fun i => ((d.localize i).app m).hom) (fun _ => Patch.loc _)
    (fun i => (D.X i).obj.obj m) (D.proj m) (fun i => D.proj_base m i hd ht) (D.arrow g) ?_
  intro i
  have h := (D.proj_base k i hd ht).comp ((base_iff _ _).mpr ((D.X i).property.1 g))
    (congrArg CommRingCat.Hom.hom ((d.localize i).naturality g).symm)
  exact (funext (D.proj_next g i)).symm ▸ h

end

private def system : PresheafOfModulesOfCommRing.{0} A :=
  PresheafOfModulesOfCommRing.mk D.sections (fun g => D.arrow g)
    (fun k => ModuleCat.hom_ext (LinearMap.ext fun x => D.proj_ext _ _ fun i => by
      refine (D.proj_next (𝟙 k) i x).trans ?_
      simp only [PresheafOfModules.map_id]
      rfl))
    (fun {k m n} g h => ModuleCat.hom_ext (LinearMap.ext fun x => D.proj_ext _ _ fun i => by
      refine (D.proj_next (g ≫ h) i x).trans ?_
      refine (PresheafOfModules.map_comp_apply (D.X i).obj g h _).trans ?_
      exact (congrArg (fun y => ((D.X i).obj.map h y : (D.X i).obj.obj n))
        (D.proj_next g i x).symm).trans (D.proj_next h i _).symm))

/-- Compatible tuples give a finite cartesian system, and restriction
identifies its two generators on each intersection. -/
theorem descend (hd : D.Diagonal) (ht : D.Triple) (hs : Ideal.span (s : Set R) = ⊤) :
    ∃ (X : Cart A) (a : ∀ i : s, Move (d.localize i) X (D.X i)),
      ∀ i j k x, D.Match k i j ((a i).app k x) ((a j).app k x) := by
  let X : Cart A := ⟨D.system,fun _ _ g => (base_iff _ _).mp (D.base g hd ht hs),
    D.finite hd ht hs⟩
  exact ⟨X,fun i => ⟨fun k => D.proj k i,fun k => D.proj_base k i hd ht,
    fun g x => (D.proj_next g i x).symm⟩,fun i j k x => D.proj_match k i j x⟩

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. The coactions over
the product of the principal opens realize the given local objects and
the prescribed comparison on each double open. -/
theorem coactions (hd : D.Diagonal) (ht : D.Triple) (hs : Ideal.span (s : Set R) = ⊤) :
    ∃ (F : EtaleData (d.projection s)) (X : Cart A) (t : Realizes F.datum X)
      (a : ∀ i : s, Move (d.component s i) F.obj (D.X i)),
      ∀ i j k x, D.Match k i j ((a i).app k (t.move.app k x)) ((a j).app k (t.move.app k x)) := by
  obtain ⟨X,u,hu⟩ := D.descend hd ht hs
  let P := (exists_extension (d.projection s)).some
  let F := EtaleData.induced P (d.projection_ff s hs) X
  let t : Realizes F.datum X := EtaleData.realizesInduced P (d.projection_ff s hs) X
  choose a ha using fun i => t.move.factor (u i) (d.projection_component s i)
  refine ⟨F,X,t,a,fun i j k x => ?_⟩
  rw [ha,ha]
  exact hu i j k x

end Parts
end Thickening
end Masullo.Complete.Crystals.EtaleDescent
