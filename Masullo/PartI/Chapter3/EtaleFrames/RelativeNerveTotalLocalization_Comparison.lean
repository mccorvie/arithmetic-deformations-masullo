module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization
import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Comparison_Imports

/-!
# Comparing the mapping simplex with the relative nerve

Paper: HinichDK, §2.2.4, p. 20, citing HTT 3.2.2.7.
For each simplex of the relative nerve a rectangle of intervals gives a
simplex in the first-vertex model. Take the face indexed by the left
endpoints, then transport from the last left endpoint to the first right
endpoint. After comparison this extends to every chain of intervals.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc

open CategoryTheory Limits Opposite SSet RelativeNerve Intervals
open scoped Simplicial

universe u
variable {B : Type u} [Category.{u} B] (F : B ⥤ SSet.{u})
  {m n k l : SimplexCategory}

section Transport

variable (b : (nerve B).obj (op n))

private theorem twice {i j t : Fin (n.len+1)} (h : i ≤ j) (g : j ≤ t)
    (x : (F.obj (b.obj i)).obj (op k)) :
    (push F b g).app _ ((push F b h).app _ x) = (push F b (h.trans g)).app _ x :=
  ConcreteCategory.congr_hom (congr_app (push_comp F b h g) _) x

private theorem transport {i j : Fin (n.len+1)} (h : i ≤ j)
    (x : (F.obj (b.obj i)).obj (op k)) (r : l ⟶ k) :
    (F.obj (b.obj j)).map r.op ((push F b h).app _ x) =
      (push F b h).app _ ((F.obj (b.obj i)).map r.op x) :=
  (ConcreteCategory.congr_hom ((push F b h).naturality r.op) x).symm

/-- Restrict along the first index and transport to the first vertex of the second. -/
@[expose] def firstAction (x : (F.obj (b.obj 0)).obj (op n)) (i j : k ⟶ n) :
    (F.obj (b.obj (j.toOrderHom 0))).obj (op k) :=
  (push F b (Fin.zero_le _)).app _ ((F.obj (b.obj 0)).map i.op x)

private theorem act_map (x : (F.obj (b.obj 0)).obj (op n)) (i j : k ⟶ n) (r : l ⟶ k) :
    firstAction F ((nerve B).map j.op b) (firstAction F b x i j) r r = firstAction F b x (r ≫ i) (r ≫ j) := by
  let h := j.toOrderHom.monotone (Fin.zero_le (r.toOrderHom 0))
  let t := Fin.zero_le (j.toOrderHom 0)
  exact (congrArg ((push F b h).app _) (transport F b t _ r)).trans
    ((twice F b t h _).trans (congrArg ((push F b (t.trans h)).app _)
      (ConcreteCategory.congr_hom ((F.obj (b.obj 0)).map_comp i.op r.op) x).symm))

private theorem act_pre (x : (F.obj (b.obj 0)).obj (op n)) (r : m ⟶ n) (i j : k ⟶ m) :
    firstAction F ((nerve B).map r.op b) (firstAction F b x r r) i j = firstAction F b x (i ≫ r) (j ≫ r) := by
  let h := r.toOrderHom.monotone (Fin.zero_le (j.toOrderHom 0))
  let t := Fin.zero_le (r.toOrderHom 0)
  exact (congrArg ((push F b h).app _) (transport F b t _ i)).trans
    ((twice F b t h _).trans (congrArg ((push F b (t.trans h)).app _)
      (ConcreteCategory.congr_hom ((F.obj (b.obj 0)).map_comp r.op i.op) x).symm))

private theorem act_id (x : (F.obj (b.obj 0)).obj (op n)) : firstAction F b x (𝟙 _) (𝟙 _) = x :=
  (ConcreteCategory.congr_hom (congr_app (push_self F b 0) _)
    ((F.obj (b.obj 0)).map (𝟙 _) x)).trans
    (ConcreteCategory.congr_hom ((F.obj (b.obj 0)).map_id _) x)

private def move (x : Family F b) (i : k ⟶ n) {j : Fin (n.len+1)} (h : tip i ≤ j) :
    (F.obj (b.obj j)).obj (op k) := (push F b h).app _ (x.val i)

private theorem move_map (x : Family F b) (i : k ⟶ n) {s t : Fin (n.len+1)}
    (h : tip i ≤ t) (r : l ⟶ k) (g : tip (r ≫ i) ≤ s) (e : s ≤ t) :
    (push F b e).app _ (move F b x (r ≫ i) g) =
      (F.obj (b.obj t)).map r.op (move F b x i h) :=
  (twice F b g e _).trans (((transport F b h _ r).trans
    ((congrArg ((push F b h).app _) (x.compat i r)).trans
      (twice F b (tip_le i r) h _))).symm)

private def shifted (x : Family F b) (i j : k ⟶ n)
    (h : ∀ s, i.toOrderHom s ≤ j.toOrderHom s) :
    Family F ((nerve B).map j.op b) where
  val α := move F b x (α ≫ i) (h (tip α))
  compat α β := (move_map F b x (α ≫ i) (h (tip α)) β (h (tip (β ≫ α)))
    (j.toOrderHom.monotone (tip_le α β))).symm

private theorem shifted_diag (x : Family F b) :
    shifted F b x (𝟙 _) (𝟙 _) (fun _ ↦ le_rfl) = x := by
  apply Family.ext
  funext k i
  have h : ∀ γ : k ⟶ n, γ = i → HEq (x.val γ) (x.val i) := by rintro _ rfl; rfl
  exact (ConcreteCategory.congr_hom (congr_app (push_self F b (tip i)) _)
    (x.val (i ≫ 𝟙 n))).trans (eq_of_heq (h _ (Category.comp_id i)))

private theorem from_move (x : Family F b) (i j : k ⟶ n)
    (h : ∀ a c, i.toOrderHom a ≤ j.toOrderHom c) :
    fromFirst ((nerve B).map j.op b) (D := F) (move F b x i (h _ 0)) =
      shifted F b x i j (fun s ↦ h s s) := by
  apply Family.ext
  funext l r
  let g := j.toOrderHom.monotone (Fin.zero_le (tip r))
  let e := h (Fin.last _) 0
  let t := h (tip r) 0
  exact (congrArg ((push F b g).app _) (move_map F b x i e r t le_rfl).symm).trans
    ((congrArg ((push F b g).app _) (twice F b t le_rfl _)).trans (twice F b t g _))

private theorem move_first (x : (F.obj (b.obj 0)).obj (op n)) (i j : k ⟶ n)
    (h : tip i ≤ j.toOrderHom 0) :
    move F b (fromFirst b x) i h = firstAction F b x i j :=
  twice F b (Fin.zero_le _) h _

private theorem first_act (x : (F.obj (b.obj 0)).obj (op n)) (r : m ⟶ n) :
    fromFirst ((nerve B).map r.op b) (D := F) (firstAction F b x r r) =
      (fromFirst b x).restrict r := by
  apply Family.ext
  funext k i
  exact act_pre F b x r i (SimplexCategory.const _ _ (tip i))

end Transport

/-- The first-vertex construction on the whole base nerve. -/
@[expose] def firstNerve : SSet.{u} where
  obj i := Σ b : (nerve B).obj i, (F.obj (b.obj 0)).obj i
  map f := ↾fun x ↦ ⟨(nerve B).map f x.1, firstAction F x.1 x.2 f.unop f.unop⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (Sigma.mk x.1) (act_id F x.1 x.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (Sigma.mk _) (act_map F x.1 x.2 f.unop f.unop g.unop).symm

/-- Projection to the whole base. -/
@[expose] def firstProj : firstNerve F ⟶ nerve B where
  app _ := ↾fun x ↦ x.1
  naturality _ _ _ := rfl

/-- Comparison on the whole base. -/
@[expose] def firstComparison : firstNerve F ⟶ relNerve F where
  app _ := ↾fun x ↦ ⟨x.1,fromFirst _ x.2⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (Sigma.mk _) (first_act F x.1 x.2 f.unop)

section Witnesses

private def sourceGrid : firstNerve F ⟶ grids (firstNerve F) where
  app _ := ↾fun x ↦ {
    app _ := ↾fun z ↦ ⟨(nerve B).map (stdSimplex.objEquiv z.val.2).op x.1,
      firstAction F x.1 x.2 (stdSimplex.objEquiv z.val.1) (stdSimplex.objEquiv z.val.2)⟩
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext
      intro z
      exact congrArg (Sigma.mk _) (act_map F x.1 x.2 (stdSimplex.objEquiv z.val.1)
        (stdSimplex.objEquiv z.val.2) f.unop).symm }
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    exact congrArg (Sigma.mk _) (act_pre F x.1 x.2 f.unop (stdSimplex.objEquiv z.val.1)
      (stdSimplex.objEquiv z.val.2))

private def targetGrid : relNerve F ⟶ grids (relNerve F) where
  app _ := ↾fun x ↦ {
    app _ := ↾fun z ↦ ⟨(nerve B).map (stdSimplex.objEquiv z.val.2).op x.1,
      shifted F x.1 x.2 (stdSimplex.objEquiv z.val.1) (stdSimplex.objEquiv z.val.2) z.property⟩
    naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

private def reverseRect : relNerve F ⟶ rects (firstNerve F) where
  app _ := ↾fun x ↦ {
    app _ := ↾fun z ↦ ⟨(nerve B).map (stdSimplex.objEquiv z.val.val.2).op x.1,
      move F x.1 x.2 (stdSimplex.objEquiv z.val.val.1) (z.property _ 0)⟩
    naturality _ _ f := by
      apply ConcreteCategory.hom_ext
      intro z
      let i := stdSimplex.objEquiv z.val.val.1
      let j := stdSimplex.objEquiv z.val.val.2
      let g := j.toOrderHom.monotone (Fin.zero_le (f.unop.toOrderHom 0))
      let t := z.property (tip f.unop) 0
      refine congrArg (Sigma.mk _) ?_
      exact ((twice F x.1 t g _).symm.trans
        (congrArg ((push F x.1 g).app _) ((twice F x.1 t le_rfl _).symm.trans
          (move_map F x.1 x.2 i (z.property _ 0) f.unop t le_rfl)))) }
  naturality _ _ _ := rfl

private theorem source_rect :
    sourceGrid F ≫ res _ = firstComparison F ≫ reverseRect F := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine NatTrans.ext (funext fun j ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  exact congrArg (Sigma.mk _) (move_first F x.1 x.2 (stdSimplex.objEquiv z.val.val.1)
    (stdSimplex.objEquiv z.val.val.2) (z.property _ _)).symm

private theorem target_rect :
    targetGrid F ≫ res _ = reverseRect F ≫ rectsMap (firstComparison F) := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine NatTrans.ext (funext fun j ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  exact congrArg (Sigma.mk _) (from_move F x.1 x.2 (stdSimplex.objEquiv z.val.val.1)
    (stdSimplex.objEquiv z.val.val.2) z.property).symm

private theorem source_diag : sourceGrid F ≫ Intervals.diag _ = 𝟙 _ := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact congrArg (Sigma.mk x.1) (act_id F x.1 x.2)

private theorem target_diag : targetGrid F ≫ Intervals.diag _ = 𝟙 _ := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact congrArg (Sigma.mk x.1) (shifted_diag F x.1 x.2)

end Witnesses

/-- Comparison over the whole base, in the mapping-out characterization
of categorical equivalences of simplicial sets. -/
theorem firstComparison_isLocalization [∀ b, Quasicategory (F.obj b)] :
    SSet.IsLocalization (firstComparison F) ∅ := by
  have := quasicategory_of_innerFibration (relNerveProj F)
  exact equivalence _ _ _ _ (source_rect F) (target_rect F) (source_diag F) (target_diag F)

section Chains

variable {d : ℕ} (b : (nerve B) _⦋d⦌)

/-- Include a single chain in the first-vertex construction. -/
@[expose] def chainMap : mappingSimplex F b ⟶ firstNerve F where
  app _ := ↾fun x ↦ ⟨(nerve B).map (stdSimplex.objEquiv x.1).op b,x.2⟩
  naturality _ _ _ := rfl

/-- The mapping simplex is the strict base change of the first-vertex model. -/
theorem chainMap_isPullback :
    IsPullback (chainMap F b) (mappingProj F b) (firstProj F) (SSet.yonedaEquiv.symm b) where
  w := rfl
  isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun k ↦ by
    refine (isLimitMapConePullbackConeEquiv _ _).invFun (IsPullback.isLimit ?_)
    dsimp
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨a,x⟩ ⟨c,y⟩ ⟨h,ha⟩
      change a = c at ha
      subst c
      exact Sigma.ext rfl (Sigma.mk.inj h).2
    · rintro ⟨a,x⟩ c h
      change a = (nerve B).map (stdSimplex.objEquiv c).op b at h
      subst a
      exact ⟨⟨c,x⟩,rfl,rfl⟩)⟩

/-- Paper: HinichDK, §2.2.4, p. 20, HTT 3.2.2.7. Over every simplex
the comparison is a categorical equivalence, expressed by the full
functor-space universal property at the empty marking. -/
theorem onChain_isCategoricalEquivalence [∀ x, Quasicategory (F.obj x)] :
    SSet.IsLocalization (onChain F b) ∅ := by
  let p := relNerveProj F
  let j := SSet.yonedaEquiv.symm b
  have h := IsPullback.of_hasPullback p j
  have := InnerFibration.of_isPullback h
  have := quasicategory_of_innerFibration (pullback.snd p j)
  exact pullback_equivalence (firstProj F) p j (firstComparison F) (reverseRect F)
    (sourceGrid F) (targetGrid F) (source_rect F) (target_rect F) (source_diag F)
    (target_diag F) rfl rfl rfl (chainMap_isPullback F b) h _
    (onChain_fst F b) (onChain_snd F b)

end Chains

end Masullo.Complete.EInfinity.TotalLoc
