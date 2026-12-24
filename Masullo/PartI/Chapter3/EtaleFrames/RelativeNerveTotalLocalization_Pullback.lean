module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Equivalence

/-!
# Change of base for interval diagrams

We pull back the witnesses to the interval criterion. This does not
require a stability theorem for categorical equivalences under pullback.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc.Intervals

open CategoryTheory Limits SSet Opposite
open scoped Simplicial

universe u
variable {X Y S P Q T : SSet.{u}}

/-- Project each interval to its right endpoint. -/
@[expose] def endpoint (X : SSet.{u}) : X ⟶ grids X where
  app _ := ↾fun x ↦ {
    app _ := ↾fun t ↦ X.map (stdSimplex.objEquiv t.val.2).op x
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext
      intro t
      exact ConcreteCategory.congr_hom (X.map_comp (stdSimplex.objEquiv t.val.2).op f) x }
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
    exact (ConcreteCategory.congr_hom (X.map_comp f (stdSimplex.objEquiv t.val.2).op) x).symm

private theorem endpoint_naturality (f : X ⟶ Y) :
    endpoint X ≫ gridsMap f = f ≫ endpoint Y := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine NatTrans.ext (funext fun j ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
  exact ConcreteCategory.congr_hom (f.naturality (stdSimplex.objEquiv t.val.2).op) x

private theorem endpoint_diag : endpoint X ≫ diag X = 𝟙 _ :=
  NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ConcreteCategory.congr_hom (X.map_id i) x)

private theorem post_res (f : X ⟶ Y) : gridsMap f ≫ res Y = res X ≫ rectsMap f := rfl
private theorem post_diag (f : X ⟶ Y) : gridsMap f ≫ diag Y = diag X ≫ f := rfl

private theorem gridPB {l : P ⟶ X} {r : P ⟶ Y} {p : X ⟶ S} {q : Y ⟶ S}
    (h : IsPullback l r p q) :
    IsPullback (gridsMap l) (gridsMap r) (gridsMap p) (gridsMap q) where
  w := by
    refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
    change (t ≫ l) ≫ p = (t ≫ r) ≫ q
    erw [Category.assoc,h.w,Category.assoc]
  isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun k ↦ by
    refine (isLimitMapConePullbackConeEquiv _ _).invFun (IsPullback.isLimit ?_)
    dsimp
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro t
      change (t ≫ l) ≫ p = (t ≫ r) ≫ q
      erw [Category.assoc,h.w,Category.assoc]
    · intro a b he
      exact h.hom_ext he.1 he.2
    · intro a b he
      exact ⟨h.lift a b he, h.lift_fst _ _ _, h.lift_snd _ _ _⟩)⟩

private theorem rectPB {l : P ⟶ X} {r : P ⟶ Y} {p : X ⟶ S} {q : Y ⟶ S}
    (h : IsPullback l r p q) :
    IsPullback (rectsMap l) (rectsMap r) (rectsMap p) (rectsMap q) where
  w := by
    refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_)
    change (t ≫ l) ≫ p = (t ≫ r) ≫ q
    erw [Category.assoc,h.w,Category.assoc]
  isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun k ↦ by
    refine (isLimitMapConePullbackConeEquiv _ _).invFun (IsPullback.isLimit ?_)
    dsimp
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro t
      change (t ≫ l) ≫ p = (t ≫ r) ≫ q
      erw [Category.assoc,h.w,Category.assoc]
    · intro a b he
      exact h.hom_ext he.1 he.2
    · intro a b he
      exact ⟨h.lift a b he, h.lift_fst _ _ _, h.lift_snd _ _ _⟩)⟩

/-- Restrict the interval comparison over an arbitrary simplicial base
change. In particular this applies to degenerate indexing simplices. -/
theorem pullback_equivalence (p : X ⟶ S) (q : Y ⟶ S) (b : T ⟶ S)
    (f : X ⟶ Y) (a : Y ⟶ rects X) (s : X ⟶ grids X) (t : Y ⟶ grids Y)
    (hs : s ≫ res X = f ≫ a) (ht : t ≫ res Y = a ≫ rectsMap f)
    (ds : s ≫ diag X = 𝟙 _) (dt : t ≫ diag Y = 𝟙 _)
    (os : s ≫ gridsMap p = p ≫ endpoint S) (ot : t ≫ gridsMap q = q ≫ endpoint S)
    (oa : a ≫ rectsMap p = q ≫ endpoint S ≫ res S)
    {l : P ⟶ X} {r : P ⟶ T} {u : Q ⟶ Y} {v : Q ⟶ T}
    (hP : IsPullback l r p b) (hQ : IsPullback u v q b)
    [Quasicategory Q] (g : P ⟶ Q) (gu : g ≫ u = l ≫ f) (gv : g ≫ v = r) :
    SSet.IsLocalization g ∅ := by
  let A := (rectPB hP).lift (u ≫ a) (v ≫ endpoint T ≫ res T) (by
    rw [Category.assoc, oa, ← Category.assoc u, hQ.w, Category.assoc,
      Category.assoc, Category.assoc, ← post_res, ← Category.assoc (endpoint T),
      endpoint_naturality, Category.assoc])
  let U := (gridPB hP).lift (l ≫ s) (r ≫ endpoint T) (by
    rw [Category.assoc,os,← Category.assoc,hP.w,Category.assoc,Category.assoc,endpoint_naturality])
  let V := (gridPB hQ).lift (u ≫ t) (v ≫ endpoint T) (by
    rw [Category.assoc,ot,← Category.assoc,hQ.w,Category.assoc,Category.assoc,endpoint_naturality])
  apply equivalence g A U V
  · apply (rectPB hP).hom_ext
    · simp only [A,U, Category.assoc, ← post_res, IsPullback.lift_fst,
        IsPullback.lift_fst_assoc, ← Category.assoc g, gu]
      simp only [hs]
    · simp only [A,U, Category.assoc, ← post_res, IsPullback.lift_snd,
        IsPullback.lift_snd_assoc, ← Category.assoc g, gv]
  · apply (rectPB hQ).hom_ext
    · have h : rectsMap g ≫ rectsMap u = rectsMap l ≫ rectsMap f := by
        have comp {J K L : SSet.{u}} (i : J ⟶ K) (j : K ⟶ L) :
            rectsMap i ≫ rectsMap j = rectsMap (i ≫ j) := rfl
        rw [comp,comp,gu]
      simp only [A,V, Category.assoc, ← post_res, h, IsPullback.lift_fst_assoc, ht]
    · have h : rectsMap g ≫ rectsMap v = rectsMap r := by
        rw [← gv]; rfl
      simp only [A,V, Category.assoc, ← post_res, h, IsPullback.lift_snd_assoc, IsPullback.lift_snd]
  · apply hP.hom_ext
    · simp only [U, Category.assoc, ← post_diag, IsPullback.lift_fst_assoc, ds,
        Category.comp_id,Category.id_comp]
    · simp only [U, Category.assoc, ← post_diag, IsPullback.lift_snd_assoc, endpoint_diag,
        Category.comp_id,Category.id_comp]
  · apply hQ.hom_ext
    · simp only [V, Category.assoc, ← post_diag, IsPullback.lift_fst_assoc, dt,
        Category.comp_id,Category.id_comp]
    · simp only [V, Category.assoc, ← post_diag, IsPullback.lift_snd_assoc, endpoint_diag,
        Category.comp_id,Category.id_comp]

end Masullo.Complete.EInfinity.TotalLoc.Intervals
