module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentOrdinary_Rational
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentStages

/-!
# Passage to the integral presheaf

Paper: Complete I.3.5.3.1, pp. 102–103. Stagewise unique extensions are
automatically compatible, even for noninjective transition maps.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary

open CategoryTheory CategoryTheory.Limits Opposite TauCeti Huber AdicSpace AnalyticSite
open LocalizedTower ProEtale
open scoped nonZeroDivisors Classical

open ProEtaleAcyclicity

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {U V : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I]
  {A : Stages V.obj I} {B : Stages U.obj I} {f : V ⟶ U} {a : A.F ⟶ B.F}
  {E : Type} [CommRing E]

local notation "F" => integralPresheaf S Γ
local notation "legMap" J:max i:max => CommRingCat.Hom.hom (stageMap S Γ (leg S J i))

private theorem square (ha : A.Represents B f.hom a) (i : I) :
    ((F).map f.op).hom.comp (legMap B i) =
      (legMap A i).comp (Γ.map (a.app i).op).hom := by
  apply RingHom.ext
  intro x
  change (F).map f.op (stageMap S Γ (leg S B i) x) =
    stageMap S Γ (leg S A i) (Γ.map (a.app i).op x)
  rw [stageMap_source_apply, stageMap_target_apply, map_leg S (f := f) ha]

/-- If each stage represents a test, the actual integral presheaf represents
the simultaneous tests on the pullbacks of the base map. -/
theorem universalStages (ha : A.Represents B f.hom a)
    (test : ∀ i, (Γ.obj (op (B.F.obj i)) →+* E) → Prop)
    (hu : ∀ i, Universal (Γ.map (a.app i).op).hom (test i)) :
    Universal ((F).map f.op).hom
      (fun g : (F).obj (op U) →+* E => ∀ i, test i (g.comp (legMap B i))) := by
  constructor
  · intro g i
    rw [RingHom.comp_assoc, square (Γ := Γ) (f := f) ha, ← RingHom.comp_assoc]
    exact (hu i).valid _
  intro g hg
  choose v hv using fun i => ((hu i).lift _ (hg i)).exists
  have step {i j : I} (r : j ⟶ i) :
      (v j).comp (Γ.map (A.F.map r).op).hom = v i := by
    apply (hu i).ext
    have hn : (Γ.map (A.F.map r).op).hom.comp (Γ.map (a.app i).op).hom =
        (Γ.map (a.app j).op).hom.comp (Γ.map (B.F.map r).op).hom := by
      rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Γ.map_comp, ← Γ.map_comp,
        ← op_comp, ← op_comp, a.naturality]
    rw [RingHom.comp_assoc, hn, ← RingHom.comp_assoc, hv, hv, RingHom.comp_assoc,
      ← CommRingCat.hom_comp, stageMap_target, leg_comp]
  let c : Cocone (A.F.op ⋙ Γ) :=
    { pt := CommRingCat.of E
      ι := { app i := CommRingCat.ofHom (v i.unop)
             naturality := by
               intro i j r
               erw [Functor.const_obj_map, Category.comp_id]
               exact CommRingCat.hom_ext (step r.unop) } }
  let w : (F).obj (op V) →+* E := ((integralColimit S Γ A).desc c).hom
  have hw (i : I) : w.comp (legMap A i) = v i :=
    congrArg CommRingCat.Hom.hom ((integralColimit S Γ A).fac c (op i))
  refine ⟨w, ?_, fun k hk => ?_⟩
  · refine RingHom.ext fun x => ?_
    obtain ⟨i, x, rfl⟩ := stage_exists S Γ B x
    have h : (w.comp ((F).map f.op).hom).comp (legMap B i) = g.comp (legMap B i) := by
      erw [RingHom.comp_assoc, square (Γ := Γ) (f := f) ha, ← RingHom.comp_assoc, hw, hv]
    exact DFunLike.congr_fun h x
  · refine RingHom.ext fun x => ?_
    obtain ⟨i, x, rfl⟩ := stage_exists S Γ A x
    have h : k.comp (legMap A i) = w.comp (legMap A i) := by
      apply (hu i).ext
      erw [hw, hv, RingHom.comp_assoc, ← square (Γ := Γ) (f := f) ha, ← RingHom.comp_assoc, hk]
    exact DFunLike.congr_fun h x

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry.Ordinary
