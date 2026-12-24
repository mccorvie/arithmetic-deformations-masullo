module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Limits
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_FiniteFibres
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Points_Imports

/-!
# Lifting points in arbitrary analytic pro-fibre products

Paper: Complete, I.3.5.3.1, p. 102, via BMS §5.2. At each stage we
have a nonempty finite set of lifts. The cofiltered limit of these
sets is nonempty. We do not assume that lifts are unique.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite TauCeti AnalyticSite

universe v u

variable {I : Type v} [SmallCategory I] [IsCofiltered I]

section

variable {U V W : I ⥤ Type v}

private theorem liftLimit {c : Cone U} {d : Cone V} {e : Cone W}
    (hc : IsLimit c) (hd : IsLimit d) (he : IsLimit e)
    (p : W ⟶ U) (q : W ⟶ V) (f : e.pt ⟶ c.pt) (g : e.pt ⟶ d.pt)
    (hf : ∀ i z, c.π.app i (f z) = p.app i (e.π.app i z))
    (hg : ∀ i z, d.π.app i (g z) = q.app i (e.π.app i z))
    (x : c.pt) (y : d.pt)
    (h : ∀ i,
      let L := {z : W.obj i | p.app i z = c.π.app i x ∧ q.app i z = d.π.app i y}
      L.Finite ∧ L.Nonempty) :
    ∃ z : e.pt, f z = x ∧ g z = y := by
  let L (i : I) := {z : W.obj i | p.app i z = c.π.app i x ∧ q.app i z = d.π.app i y}
  let T : I ⥤ Type v := {
    obj i := L i
    map {i j} a := ↾fun z => ⟨W.map a z.val, by
      constructor
      · exact (ConcreteCategory.congr_hom (p.naturality a) z.val).trans
          ((congrArg (U.map a) z.property.1).trans (ConcreteCategory.congr_hom (c.w a) x))
      · exact (ConcreteCategory.congr_hom (q.naturality a) z.val).trans
          ((congrArg (V.map a) z.property.2).trans (ConcreteCategory.congr_hom (d.w a) y))⟩
    map_id i := by
      ext z
      exact ConcreteCategory.congr_hom (W.map_id i) z.val
    map_comp a b := by
      ext z
      exact ConcreteCategory.congr_hom (W.map_comp a b) z.val }
  have (i : I) : Finite (T.obj i) := (h i).1.to_subtype
  have (i : I) : Nonempty (T.obj i) := (h i).2.to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system T
  obtain ⟨z, hz, _⟩ := (Types.isLimit_iff _).mp ⟨he⟩ (fun i => (s i).val)
    (fun a => congrArg Subtype.val (hs a))
  refine ⟨z, ?_, ?_⟩
  · apply ((Types.isLimit_iff_bijective_sectionOfCone c).mp ⟨hc⟩).1
    apply Subtype.ext
    funext i
    exact (hf i z).trans ((congrArg (p.app i) (hz i)).trans (s i).property.1)
  · apply ((Types.isLimit_iff_bijective_sectionOfCone d).mp ⟨hd⟩).1
    apply Subtype.ext
    funext i
    exact (hg i z).trans ((congrArg (q.app i) (hz i)).trans (s i).property.2)

end

section

variable {C : Type u} [Category.{v} C] (S : Data C) {X Y Z : Pro C}
    {A : Stages X I} {B : Stages Y I} {D : Stages Z I}
    {f : X ⟶ Z} {g : Y ⟶ Z} {a : A.F ⟶ D.F} {b : B.F ⟶ D.F}

local notation "H" => (Pro.space S.space ⋙ forget TopCat)

omit [IsCofiltered I] in
private theorem onPoints (ha : A.Represents D f a) (i : I) (x : (H).obj X) :
    (D.pointCone S).π.app i ((H).map f x) =
      (points S).map (a.app i) ((A.pointCone S).π.app i x) := by
  let e : constPro C ⋙ H ≅ points S :=
    Functor.isoWhiskerRight (Pro.extendConst S.space) (forget TopCat)
  suffices h : (H).map f ≫ (H).map (D.π.app i) ≫ e.hom.app _ =
      ((H).map (A.π.app i) ≫ e.hom.app _) ≫ (points S).map (a.app i) from
    ConcreteCategory.congr_hom h x
  rw [← Category.assoc, ← Functor.map_comp, ha i, Functor.map_comp, Category.assoc,
    Category.assoc, ← e.hom.naturality]
  rfl

/-- A criterion for lifting compatible points on all pro-objects. -/
@[expose] def FiniteLifts : Prop :=
  ∀ {U V W T : C} {p : T ⟶ U} {q : T ⟶ V} {r : U ⟶ W} {s : V ⟶ W},
    IsPullback p q r s → ∀ (x : (points S).obj U) (y : (points S).obj V),
    (points S).map r x = (points S).map s y →
    let L := {z : (points S).obj T | (points S).map p z = x ∧ (points S).map q z = y}
    L.Finite ∧ L.Nonempty

variable [HasFiniteLimits C]

private theorem levelLift (h : FiniteLifts S)
    (ha : A.Represents D f a) (hb : B.Represents D g b)
    (x : (H).obj X) (y : (H).obj Y) (hxy : (H).map f x = (H).map g y) :
    ∃ z : (H).obj (pullback f g), (H).map (pullback.fst f g) z = x ∧ (H).map (pullback.snd f g) z = y := by
  obtain ⟨T, p, q, hp, hq, hs⟩ := Stages.fibreStages ha hb
  refine liftLimit (A.pointLimit S) (B.pointLimit S) (T.pointLimit S)
    (Functor.whiskerRight p (points S)) (Functor.whiskerRight q (points S))
    ((H).map (pullback.fst f g)) ((H).map (pullback.snd f g))
    (onPoints S hp) (onPoints S hq) x y fun i => ?_
  exact h (hs i) ((A.pointCone S).π.app i x) ((B.pointCone S).π.app i y)
    ((onPoints S ha i x).symm.trans
      ((congrArg ((D.pointCone S).π.app i) hxy).trans (onPoints S hb i y)))

/-- Joint lifting survives passage from the analytic site to pro-objects. -/
theorem proLift (h : FiniteLifts S) (hX : objects S X) (hY : objects S Y)
    (hZ : objects S Z) (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : (H).obj X) (y : (H).obj Y) (hxy : (H).map f x = (H).map g y) :
    ∃ z : (H).obj (pullback f g), (H).map (pullback.fst f g) z = x ∧ (H).map (pullback.snd f g) z = y := by
  obtain ⟨_, _, _, A, _⟩ := Stages.of_mem S hX
  obtain ⟨_, _, _, B, _⟩ := Stages.of_mem S hY
  obtain ⟨_, _, _, D, _⟩ := Stages.of_mem S hZ
  obtain ⟨_, _, _, G, K, _, _, a, ha⟩ := A.align D f
  obtain ⟨_, _, _, _, L, _, _, b, hb⟩ := B.align (D.reindex K) g
  exact levelLift S h (ha.reindex L) hb x y hxy

end

/-- Finite lifting for actual adic spaces on the small étale site. -/
theorem analyticFiniteLifts (X : AdicSpace.{u}) (hX : X.IsLocallyNoetherianAnalytic) :
    FiniteLifts (analyticData X hX) := by
  intro U V W T p q f g h x y hxy
  have := AnalyticEtale.toAdic_preservesPullbacks hX
  exact ⟨finiteLifts (h.map (AnalyticEtale.toAdic X))
    (U.etale.isLocallyNoetherianAnalytic_source hX) (AnalyticEtale.etale_map hX g) x y hxy,
    analyticLift X hX h x y hxy⟩

end Masullo.Foundations.PrismaticSite.ProEtale
