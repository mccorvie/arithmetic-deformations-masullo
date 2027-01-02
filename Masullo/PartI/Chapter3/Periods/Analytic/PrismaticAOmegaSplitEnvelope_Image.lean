module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Tests

/-!
# The image of an idempotent

Paper: Complete I.3.5.3.1–2, pp. 102–104. The image subring of a δ-idempotent is stable under δ. The split arrows preserve the q-PD ideals and the point.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open scoped Classical

open CategoryTheory Opposite TauCeti DeltaRing QCrys
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}

theorem split (T : QTest b) (ht : Supports T) (e : T ⟶ T) (he : e ≫ e = e) :
    ∃ (U : QTest b) (g : T ⟶ U) (s : U ⟶ T), s ≫ g = 𝟙 U ∧ g ≫ s = e := by
  let f := e.map.right.hom.toRingHom
  have hd : IsDeltaMap p.val f := e.map.right.hom.isDeltaMap
  have hδ : ∀ z ∈ f.range, delta p.val z ∈ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hd.map_delta x⟩
  letI : DeltaRing p.val f.range := subring f.range hδ
  let r := f.codRestrict f.range (fun x => ⟨x, rfl⟩)
  let i := f.range.subtype
  have h : Function.LeftInverse r i := by
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    refine (Prism.Hom.comp_apply e.map.right.hom e.map.right.hom x).symm.trans ?_
    exact congrArg (fun v : T ⟶ T => v.map.right.hom.toRingHom x) he
  obtain ⟨U, g, s, h₀, h₁⟩ := splitOfRing T ht i r
    (isDeltaMap_subtype_subring f.range hδ) (hd.codRestrict f.range hδ _)
    h (toTest_over e) e.ideal_le
  exact ⟨U, g, s, h₀, toTest_ext h₁⟩

local notation "Pts" E:max => Functor.Elements (CategoryTheory.Functor.obj (qPoints b) (op E))

theorem splitPointed {E : smoothZ.FullSubcategory} (T : Pts E) (ht : Supports T.obj)
    (e : T ⟶ T) (he : e ≫ e = e) :
    ∃ (U : Pts E) (g : T ⟶ U) (s : U ⟶ T), s ≫ g = 𝟙 U ∧ g ≫ s = e := by
  obtain ⟨U, g, s, h₀, h₁⟩ := split T.obj ht e.hom
    (congrArg (fun v : T ⟶ T => v.hom) he)
  let F := (qPoints b).obj (op E)
  let V : F.Elements := F.elementsMk U (F.map g T.val)
  let g' : T ⟶ V := ⟨g, rfl⟩
  have hs : F.map s (F.map g T.val) = T.val := by
    change (F.map g ≫ F.map s) T.val = _
    rw [← F.map_comp, h₁]
    exact e.map_val
  let s' : V ⟶ T := ⟨s, hs⟩
  exact ⟨V, g', s', Functor.Elements.hom_ext h₀, Functor.Elements.hom_ext h₁⟩

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
