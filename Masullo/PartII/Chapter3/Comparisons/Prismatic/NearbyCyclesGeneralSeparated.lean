module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRingZero
import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Separation of locally constant functions for finite punctured arc families
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart

open CategoryTheory Category Limits Opposite DerivedCategory
open ArcTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
open ComplexShape (embeddingUpNat)

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u


variable (p : ℕ) [Fact p.Prime] (m : ℕ) [NeZero m]

local notation "H" => DerivedCategory.homologyFunctor
attribute [local instance] Big.enough

section Mono

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}

private theorem separated_mono {U W : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : U ⟶ W) [Mono f] (h : Presheaf.IsSeparated J W) : Presheaf.IsSeparated J U := by
  intro X S hS x y he
  apply (AddCommGrpCat.mono_iff_injective (f.app (op X))).mp inferInstance
  refine h X S hS _ _ fun Z g hg => ?_
  exact (ConcreteCategory.congr_hom (f.naturality g.op) x).symm.trans
    ((congrArg (f.app (op Z)) (he Z g hg)).trans (ConcreteCategory.congr_hom (f.naturality g.op) y))

private theorem separated_zero (I : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (h : Presheaf.IsSeparated J (I.X 0)) :
    Presheaf.IsSeparated J ((H _ 0).obj (Q.obj (I.extend embeddingUpNat))) := by
  let K := I.extend embeddingUpNat
  have hz : IsZero (K.X (-1)) :=
    I.isZero_extend_X embeddingUpNat (-1) (fun n e => by
      change (n : ℤ) = -1 at e
      omega)
  let j := K.pOpcyclesIso (-1) 0 (by simp) (hz.eq_of_src _ _)
  let i := I.extendXIso embeddingUpNat (i := 0) (i' := 0) rfl
  exact separated_mono ((homologyFunctorFactors _ 0).hom.app K ≫
    K.homologyι 0 ≫ j.inv ≫ i.hom) h

end Mono

/-- The finite functions form a separated presheaf. The proof
uses the injective resolution for families and its lower bound. -/
theorem separated :
    Presheaf.IsSeparated (familyTopology.{u} p) (functions p m) := by
  obtain ⟨I, _, ⟨e⟩⟩ := resolved.{u} p m
  let i := (ringZero p m).symm ≪≫ (H _ 0).mapIso e
  exact separated_mono i.hom (separated_zero (underlying I) (I.X 0).isSeparated)

theorem joint_ext {R : CommRingCat.{u}} {ι : Type} [Finite ι] {Y : ι → CommRingCat.{u}}
    (f : ∀ i, R ⟶ Y i) (hf : JointArc p fun i => (f i).hom)
    (s t : (functions p m).obj (op (op R)))
    (h : ∀ i, (functions p m).map (f i).op.op s = (functions p m).map (f i).op.op t) :
    s = t := by
  let S := Presheaf.equalizerSieve (F := functions p m) (X := op (op R)) s t
  exact separated p m (op R) S ⟨ι, inferInstance, Y, f, h, hf⟩ s t fun _ _ he => he

end Masullo.Foundations.PrismaticSite.NearbyAssembly.PerfectChart
