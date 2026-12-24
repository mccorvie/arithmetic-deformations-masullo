module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Descent
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Towers_Imports

/-!
# Surjectivity of the transfinite part of a pro-étale map

Paper: Scholze1, Lemma 3.10, p. 21. We keep a fixed stage of the target under
every stage of the new presentation of the source. This bounds the fibres
in the inverse system of lifts.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits Opposite ProEtale

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "H" => proPoints S

section

variable {U V : (objects S).FullSubcategory} {I : Type} [SmallCategory I] [IsCofiltered I]

/-- The transfinite part preserves every admissible starting stage. -/
theorem over_leg (G : Geometry S) (L : Rooted.Laws S.transition.op S.covering.op)
    (f : V ⟶ U) (hf : FiniteEtaleTower S f.hom)
    (A : Stages U.obj I) (hA : ∀ {j k} (r : j ⟶ k), S.transition (A.F.map r)) (i : I) :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsCofiltered J) (B : Stages V.obj J),
      (∀ {j k} (r : j ⟶ k), S.transition (B.F.map r)) ∧
      ∀ j, ∃ d : B.F.obj j ⟶ A.F.obj i, S.transition d ∧
        leg S B j ≫ (ν S).map d = f ≫ leg S A i := by
  have := G.products.closure.base
  let c : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone (Cone.mk U.obj A.π)
  have hc : IsColimit c := isColimitCoconeLeftOpOfCone _ A.lim
  have hi := Rooted.stage (P := S.transition.op) hc (fun a => hA a.unop) (op i)
  obtain ⟨J, _, _, F, ι, ⟨h⟩, hF, hι⟩ := Rooted.blocks L hf _ hi
  let K := Cocone.mk V.obj.unop ι
  let B : Stages V.obj Jᵒᵖ := ⟨F.leftOp, K.op.π, h.op⟩
  refine ⟨Jᵒᵖ, inferInstance, inferInstance, B, fun r => hF r.unop, fun j => ?_⟩
  obtain ⟨d, hd, e⟩ := hι j.unop
  exact ⟨d.unop, hd, (objects S).ι.map_injective (congrArg Quiver.Hom.op e)⟩

private theorem onto_stage (G : Geometry S) (L : Rooted.Laws S.transition.op S.covering.op)
    (f : V ⟶ U) (hf : FiniteEtaleTower S f.hom)
    (A : Stages U.obj I) (hA : ∀ {j k} (r : j ⟶ k), S.transition (A.F.map r)) (i : I) :
    Function.Surjective (project S (f ≫ leg S A i)) := by
  obtain ⟨J, _, _, B, hB, h⟩ := over_leg S G L f hf A hA i
  let j : J := Classical.choice IsCofiltered.nonempty
  obtain ⟨d, hd, he⟩ := h j
  rw [← he]
  intro x
  obtain ⟨y, hy⟩ := (S.covering_iff d).mp hd.2 x
  obtain ⟨z, hz⟩ := project_onto S G B hB j y
  exact ⟨z, by rw [project_map, hz]; exact hy⟩

private theorem surjectiveLimit {X Y : I ⥤ Type} {c : Cone X} {d : Cone Y}
    (hc : IsLimit c) (hd : IsLimit d) (a : X ⟶ Y) (f : c.pt → d.pt)
    (h : ∀ i x, a.app i (c.π.app i x) = d.π.app i (f x))
    (hf : ∀ i y, (a.app i ⁻¹' {y}).Finite ∧ (a.app i ⁻¹' {y}).Nonempty) :
    Function.Surjective f := by
  intro y
  let T : I ⥤ Type := {
    obj i := ↥(a.app i ⁻¹' {d.π.app i y})
    map {i j} u := ↾fun z => ⟨X.map u z.val, by
      exact (ConcreteCategory.congr_hom (a.naturality u) z.val).trans
        ((congrArg (Y.map u) (show a.app i z.val = d.π.app i y from z.property)).trans
          (ConcreteCategory.congr_hom (d.w u) y))⟩
    map_id i := by
      ext z
      exact ConcreteCategory.congr_hom (X.map_id i) z.val
    map_comp u v := by
      ext z
      exact ConcreteCategory.congr_hom (X.map_comp u v) z.val }
  have (i : I) : Finite (T.obj i) := (hf i _).1.to_subtype
  have (i : I) : Nonempty (T.obj i) := (hf i _).2.to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system T
  obtain ⟨x, hx, _⟩ := (Types.isLimit_iff _).mp ⟨hc⟩ (fun i => (s i).val)
    (fun u => congrArg Subtype.val (hs u))
  refine ⟨x, ((Types.isLimit_iff_bijective_sectionOfCone d).mp ⟨hd⟩).1 ?_⟩
  apply Subtype.ext
  funext i
  exact (h i x).symm.trans ((congrArg (a.app i) (hx i)).trans (s i).property)

end

section

variable {U V : (objects S).FullSubcategory}

private theorem alignedOnto {I : Type} [SmallCategory I] [IsCofiltered I]
    (G : Geometry S) (L : Rooted.Laws S.transition.op S.covering.op)
    (f : V ⟶ U) (hf : FiniteEtaleTower S f.hom)
    (W : Stages V.obj I) (Z : Stages U.obj I) (a : W.F ⟶ Z.F)
    (hw : ∀ {j k} (r : j ⟶ k), S.transition (W.F.map r))
    (hz : ∀ {j k} (r : j ⟶ k), S.transition (Z.F.map r))
    (ha : W.Represents Z f.hom a)
    (h : ∀ j, ∃ (T : C) (d : W.F.obj j ⟶ T) (b : Z.F.obj j ⟶ T), S.transition d ∧
      leg S W j ≫ (ν S).map d = f ≫ leg S Z j ≫ (ν S).map b) :
    Function.Surjective ((H).map f) := by
  have he (j : I) : f ≫ leg S Z j = leg S W j ≫ (ν S).map (a.app j) := map_leg S ha j
  refine surjectiveLimit (W.pointLimit S) (Z.pointLimit S)
    (Functor.whiskerRight a (ProEtale.points S))
    ((H).map f) (fun j x => ?_) (fun j y => ?_)
  · exact ((project_map S (leg S W j) (a.app j) x).symm.trans
      (congrArg (fun u => project S u x) (he j).symm)).trans (project_comp S f _ x)
  · change ((ProEtale.points S).map (a.app j) ⁻¹' {y}).Finite ∧ _
    constructor
    · obtain ⟨_, d, b, hd, e⟩ := h j
      apply (G.finite d hd ((ProEtale.points S).map b y)).subset
      intro x hx
      obtain ⟨z, rfl⟩ := project_onto S G W hw j x
      change (ProEtale.points S).map (a.app j) (project S (leg S W j) z) = y at hx
      change (ProEtale.points S).map d (project S (leg S W j) z) = (ProEtale.points S).map b y
      rw [← project_map, e, ← Category.assoc, he, project_map, project_map, hx]
    · obtain ⟨z, hz'⟩ := onto_stage S G L f hf Z hz j y
      rw [he, project_map] at hz'
      exact ⟨project S (leg S W j) z, hz'⟩

/-- Paper: Scholze1, Lemma 3.10, p. 21. A tower of finite étale surjections
surjects on points even when the tower is not countable. -/
theorem tower_onto (G : Geometry S) (L : Rooted.Laws S.transition.op S.covering.op)
    (f : V ⟶ U) (hf : FiniteEtaleTower S f.hom) : Function.Surjective ((H).map f) := by
  obtain ⟨I, _, _, A, hA⟩ := Stages.of_mem S U.property
  let i : I := Classical.choice IsCofiltered.nonempty
  obtain ⟨J, _, _, B, hB, h⟩ := over_leg S G L f hf A hA i
  obtain ⟨K, _, _, R, T, _, _, a, ha⟩ := B.align (A.reindex (Over.forget i)) f.hom
  refine alignedOnto S G L f hf _ _ a (fun r => hB (R.map r))
    (fun r => hA (T.map r).left) ha ?_
  intro j
  obtain ⟨d, hd, ed⟩ := h (R.obj j)
  exact ⟨_, d, A.F.map (T.obj j).hom, hd,
    ed.trans (congrArg (f ≫ ·) (leg_comp S A (T.obj j).hom).symm)⟩

end

section

variable {U V W Z : (objects S).FullSubcategory}

/-- Compatible points lift to any square cartesian in the ambient pro-category. -/
theorem lift_square (G : Geometry S) {p : Z ⟶ V} {q : Z ⟶ W} {f : V ⟶ U} {g : W ⟶ U}
    (h : IsPullback p.hom q.hom f.hom g.hom)
    (x : (H).obj V) (y : (H).obj W) (e : (H).map f x = (H).map g y) :
    ∃ z : (H).obj Z, (H).map p z = x ∧ (H).map q z = y := by
  let F := Pro.space S.space ⋙ forget TopCat
  obtain ⟨z, hz, hz'⟩ := proLift S G.lifts V.property W.property U.property f.hom g.hom x y e
  refine ⟨F.map h.isoPullback.inv z, ?_, ?_⟩
  · change F.map p.hom _ = _
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, h.isoPullback_inv_fst]
    exact hz
  · change F.map q.hom _ = _
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, h.isoPullback_inv_snd]
    exact hz'

/-- Eligible images are inverse images of ordinary étale images. -/
theorem image_at_stage (G : Geometry S) (L : Rooted.Laws S.transition.op S.covering.op)
    (f : V ⟶ U) (hf : IsProEtale S f.hom) :
    ∃ (A B : C) (d : A ⟶ B) (b : U ⟶ (ν S).obj B),
      Set.range ((H).map f) = project S b ⁻¹' Set.range ((ProEtale.points S).map d) := by
  obtain ⟨Y, t, e, ht, he, eq⟩ := (isProEtale_iff S _).mp hf
  let Y' : D := ⟨Y, G.products.closure.mem S e (of_relative S he) U.property⟩
  let s : V ⟶ Y' := ObjectProperty.homMk t
  let r : Y' ⟶ U := ObjectProperty.homMk e
  have h : s ≫ r = f := (objects S).hom_ext eq
  obtain ⟨A, B, d, a, b, _, hs⟩ := (relative_iff _ _).mp he
  let l : Y' ⟶ (ν S).obj A := ObjectProperty.homMk a
  let k : U ⟶ (ν S).obj B := ObjectProperty.homMk b
  have w : l ≫ (ν S).map d = r ≫ k := (objects S).hom_ext hs.w
  refine ⟨A, B, d, k, ?_⟩
  rw [← h, Functor.map_comp]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨project S l ((H).map s y), by
      rw [← project_map, w, project_comp]
      rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app A)).2 y
    have hw : (H).map ((ν S).map d) v = (H).map k x := by
      apply (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app B)).1
      exact (ConcreteCategory.congr_hom ((constantPoints S).hom.naturality d) v).trans
        ((congrArg ((ProEtale.points S).map d) hv).trans hy)
    obtain ⟨z, _, hz⟩ := lift_square S G (p := l) (q := r) (f := (ν S).map d) (g := k) hs v x hw
    obtain ⟨u, rfl⟩ := tower_onto S G L s ht z
    exact ⟨u, hz⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
