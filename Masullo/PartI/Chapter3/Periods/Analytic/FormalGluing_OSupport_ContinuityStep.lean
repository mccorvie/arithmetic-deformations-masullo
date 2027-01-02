module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityColimit
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityLocal
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityZero
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Lifting integral étale cochains to a finite stage

Paper: Complete Theorem I.3.5.3.2, p. 103. For a directed colimit of rings, a closed integral
étale cochain at a finite stage which becomes a boundary in the colimit is a boundary at a
later stage, with control of the primitive. The proof is by induction on the degree. The
problem is solved after an étale cover, and Čech descent removes the cover.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic ArcHigher
universe u

local notation "𝒞" => RigidValue.integral

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Primitives over a directed colimit of rings are
approximated, modulo boundaries, by primitives at a finite stage. -/
@[expose] public def StageLift (n : ℕ) : Prop :=
  ∀ {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (F : I ⥤ CommRingCat.{u})
    (c : Cocone F) (_ : IsColimit c) (i : I)
    (s : ((𝒞).obj (F.obj i)).X (n+1)) (t : ((𝒞).obj c.pt).X n),
    ((𝒞).obj (F.obj i)).d (n+1) (n+2) s = 0 →
    pull (c.ι.app i) (n+1) s = ((𝒞).obj c.pt).d n (n+1) t →
    ∃ (j : I) (g : i ⟶ j) (w : ((𝒞).obj (F.obj j)).X n),
      ((𝒞).obj (F.obj j)).d n (n+1) w = pull (F.map g) (n+1) s ∧
        ∃ z : ((𝒞).obj c.pt).X (n-1),
          pull (c.ι.app j) n w = t + ((𝒞).obj c.pt).d (n-1) n z

section Terms
variable {R S T : CommRingCat.{u}}

private theorem pull_eq {f : R ⟶ S} {g : S ⟶ T} {h : R ⟶ T} (e : f ≫ g = h) (q : ℕ)
    (x : ((𝒞).obj R).X q) : pull g q (pull f q x) = pull h q x := by
  rw [pull_pull, e]

private theorem pull_prim (f : R ⟶ S) {q : ℕ} {x : ((𝒞).obj R).X q} {y : ((𝒞).obj R).X (q+1)}
    (h : ((𝒞).obj R).d q (q+1) x = y) :
    ((𝒞).obj S).d q (q+1) (pull f q x) = pull f (q+1) y := by
  rw [← pull_d, h]

end Terms

section Lower
variable {A : CommRingCat.{u}} {J : Type u} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
  {Q : J ⥤ Under A} {k : Cocone Q} (hk : IsColimit k)

private theorem connected : CategoryTheory.IsConnected J := IsFiltered.isConnected J

include hk in
private theorem compare_zero (X : Under A) (w : ((colimitCochains Q).obj X).X 0)
    (hw : ((colimitCochains Q).obj X).d 0 1 w = 0)
    (h : ((colimitCompare k).app X).f 0 w = 0) : w = 0 := by
  have := connected (J := J)
  obtain ⟨hc⟩ := system_colimit hk X
  obtain ⟨j, y, rfl⟩ := stageMap_onto Q X 0 w
  rw [← stageMap_d] at hw
  obtain ⟨l, g, hl⟩ := stageMap_zero Q j X 1 _ hw
  rw [pull_d] at hl
  rw [colimitCompare_stage, ← k.w g] at h
  obtain ⟨m, g', hm⟩ := integral_zero_stage hc l
    (pull (coprod.map (𝟙 X) (Q.map g)).right 0 y) hl (by
      refine Eq.trans ?_ h
      refine (pull_pull _ (coprod.map (𝟙 X) (k.ι.app l)).right 0 y).trans ?_
      rw [← Under.comp_right, coprod.map_map, Category.id_comp])
  rw [← stageMap_step Q g, ← stageMap_step Q g']
  exact (congrArg _ hm).trans (map_zero _)

include hk in
private theorem compare_lift {n : ℕ} (hn : StageLift.{u} n) (X : Under A)
    (s : ((colimitCochains Q).obj X).X (n+1)) (t : ((baseChanged k.pt).obj X).X n)
    (hs : ((colimitCochains Q).obj X).d (n+1) (n+2) s = 0)
    (h : ((colimitCompare k).app X).f (n+1) s = ((baseChanged k.pt).obj X).d n (n+1) t) :
    ∃ w : ((colimitCochains Q).obj X).X n, ((colimitCochains Q).obj X).d n (n+1) w = s ∧
      ∃ z : ((baseChanged k.pt).obj X).X (n-1),
        ((colimitCompare k).app X).f n w = t + ((baseChanged k.pt).obj X).d (n-1) n z := by
  have := connected (J := J)
  obtain ⟨hc⟩ := system_colimit hk X
  obtain ⟨j, y, rfl⟩ := stageMap_onto Q X (n+1) s
  rw [← stageMap_d] at hs
  obtain ⟨l, g, hl⟩ := stageMap_zero Q j X (n+2) _ hs
  rw [pull_d] at hl
  rw [colimitCompare_stage, ← k.w g] at h
  obtain ⟨m, g', w, hw, z, hz⟩ := hn _ _ hc l
    (pull (coprod.map (𝟙 X) (Q.map g)).right (n+1) y) t hl (by
      refine Eq.trans ?_ h
      refine (pull_pull _ (coprod.map (𝟙 X) (k.ι.app l)).right (n+1) y).trans ?_
      rw [← Under.comp_right, coprod.map_map, Category.id_comp])
  refine ⟨stageMap Q m X n w, ?_, z, (colimitCompare_stage k m X n w).trans hz⟩
  rw [← stageMap_d, ← stageMap_step Q g, ← stageMap_step Q g']
  exact congrArg _ hw

end Lower

section Cover
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] {F : I ⥤ CommRingCat.{u}}
  {c : Cocone F} {i : I} {T : CommRingCat.{u}} (b : F.obj i ⟶ T) (j : Set.Ici i)
  {S : CommRingCat.{u}}

/-- The cover at one stage obtained from a map out of the base change. -/
private def coverAt (h : (Under.mk b ⨿ (above F i).obj j).right ⟶ S) : F.obj j ⟶ S :=
  (coprod.inr : (above F i).obj j ⟶ Under.mk b ⨿ (above F i).obj j).right ≫ h

private theorem factor (h : (Under.mk b ⨿ (above F i).obj j).right ⟶ S) :
    ∃ θ : (Under.mk b ⨿ (aboveCocone F c i).pt).right ⟶
        (Under.mk (coverAt b j h) ⨿ Under.mk (c.ι.app j)).right,
      (coprod.inl : Under.mk b ⟶ Under.mk b ⨿ (aboveCocone F c i).pt).right ≫ θ =
        ((coprod.inl : Under.mk b ⟶ Under.mk b ⨿ (above F i).obj j).right ≫ h) ≫
          (coprod.inl : Under.mk (coverAt b j h) ⟶ _ ⨿ Under.mk (c.ι.app j)).right ∧
      (coprod.inr : (aboveCocone F c i).pt ⟶ Under.mk b ⨿ (aboveCocone F c i).pt).right ≫ θ =
        (coprod.inr : Under.mk (c.ι.app j) ⟶ Under.mk (coverAt b j h) ⨿ _).right ∧
      (coprod.map (𝟙 (Under.mk b)) ((aboveCocone F c i).ι.app j)).right ≫ θ =
        h ≫ (coprod.inl : Under.mk (coverAt b j h) ⟶ _ ⨿ Under.mk (c.ι.app j)).right := by
  have p := coprod_square (Under.mk b) (aboveCocone F c i).pt
  have q := coprod_square (Under.mk b) ((above F i).obj j)
  have r := coprod_square (Under.mk (coverAt b j h)) (Under.mk (c.ι.app j))
  let g : F.obj i ⟶ F.obj j := F.map (homOfLE j.property)
  have hg : g ≫ c.ι.app j = c.ι.app i := c.w _
  have e : b ≫ ((coprod.inl : Under.mk b ⟶ Under.mk b ⨿ (above F i).obj j).right ≫ h) ≫
      (coprod.inl : Under.mk (coverAt b j h) ⟶ _ ⨿ Under.mk (c.ι.app j)).right =
      c.ι.app i ≫ (coprod.inr : Under.mk (c.ι.app j) ⟶ Under.mk (coverAt b j h) ⨿ _).right := by
    have e₁ : b ≫ (coprod.inl : Under.mk b ⟶ Under.mk b ⨿ (above F i).obj j).right =
      g ≫ (coprod.inr : (above F i).obj j ⟶ Under.mk b ⨿ (above F i).obj j).right := q.w
    have e₂ : coverAt b j h ≫ (coprod.inl : Under.mk (coverAt b j h) ⟶ _ ⨿ Under.mk (c.ι.app j)).right =
      c.ι.app j ≫ (coprod.inr : Under.mk (c.ι.app j) ⟶ Under.mk (coverAt b j h) ⨿ _).right := r.w
    rw [← hg, Category.assoc g, ← e₂]
    unfold coverAt
    simp only [← Category.assoc]
    rw [e₁]
    exact congrArg (· ≫ _) (Category.assoc g _ _)
  refine ⟨p.desc _ _ e, p.inl_desc _ _ e, p.inr_desc _ _ e, q.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, ← Under.comp_right, coprod.inl_map, Category.id_comp]
    exact (p.inl_desc _ _ e).trans (Category.assoc _ _ _)
  · rw [← Category.assoc, ← Under.comp_right, coprod.inr_map, Under.comp_right, Category.assoc]
    refine (congrArg (fun t ↦ ((aboveCocone F c i).ι.app j).right ≫ t) (p.inr_desc _ _ e)).trans ?_
    exact r.w.symm.trans (Category.assoc _ _ _)

private theorem coverAt_etale (h₁ : b.hom.Etale) (h₂ : b.hom.FaithfullyFlat)
    (h : (Under.mk b ⨿ (above F i).obj j).right ⟶ S) (h₃ : h.hom.Etale)
    (h₄ : h.hom.FaithfullyFlat) :
    (coverAt b j h).hom.Etale ∧ (coverAt b j h).hom.FaithfullyFlat := by
  obtain ⟨h₅, h₆⟩ := etale_cover_pushout (coprod_square (Under.mk b) ((above F i).obj j)) h₁ h₂
  exact ⟨RingHom.Etale.stableUnderComposition _ _ h₅ h₃,
    RingHom.FaithfullyFlat.stableUnderComposition _ _ h₆ h₄⟩

/-- A lifting problem is solved after one étale cover of a later stage. -/
private theorem solve_cover (hc : IsColimit c) (n : ℕ)
    (s : ((𝒞).obj (F.obj i)).X (n+1)) (t : ((𝒞).obj c.pt).X n)
    (hs : ((𝒞).obj (F.obj i)).d (n+1) (n+2) s = 0)
    (ht : pull (c.ι.app i) (n+1) s = ((𝒞).obj c.pt).d n (n+1) t) :
    ∃ (j : I) (g : i ⟶ j) (S : CommRingCat.{u}) (b : F.obj j ⟶ S),
      b.hom.Etale ∧ b.hom.FaithfullyFlat ∧ ∃ w : ((𝒞).obj S).X n,
        ((𝒞).obj S).d n (n+1) w = pull (F.map g ≫ b) (n+1) s ∧
        ∃ z : ((𝒞).obj (Under.mk b ⨿ Under.mk (c.ι.app j)).right).X (n-1),
          pull (coprod.inl : Under.mk b ⟶ _ ⨿ Under.mk (c.ι.app j)).right n w =
            pull (coprod.inr : Under.mk (c.ι.app j) ⟶ Under.mk b ⨿ _).right n t +
              ((𝒞).obj (Under.mk b ⨿ Under.mk (c.ι.app j)).right).d (n-1) n z := by
  obtain ⟨T, b, h₁, h₂, w, hw⟩ := integral_locally_boundary n (F.obj i) s hs
  change _ = pull b (n+1) s at hw
  have := above_directed i
  have : Nonempty (Set.Ici i) := ⟨⟨i, le_rfl⟩⟩
  have := connected (J := Set.Ici i)
  obtain ⟨hk⟩ := above_colimit i hc
  obtain ⟨hl⟩ := system_colimit hk (Under.mk b)
  let K := (aboveCocone F c i).pt
  let l : T ⟶ (Under.mk b ⨿ K).right := (coprod.inl : Under.mk b ⟶ Under.mk b ⨿ K).right
  let r : c.pt ⟶ (Under.mk b ⨿ K).right := (coprod.inr : K ⟶ Under.mk b ⨿ K).right
  have hlr : b ≫ l = c.ι.app i ≫ r := (coprod_square (Under.mk b) K).w
  let v : ((𝒞).obj (Under.mk b ⨿ K).right).X n := pull r n t - pull l n w
  have hv : ((𝒞).obj (Under.mk b ⨿ K).right).d n (n+1) v = 0 := by
    rw [map_sub, ← pull_d, ← pull_d, hw, ← ht, pull_pull, pull_pull, hlr, sub_self]
  let lj (j : Set.Ici i) : T ⟶ (Under.mk b ⨿ (above F i).obj j).right :=
    (coprod.inl : Under.mk b ⟶ Under.mk b ⨿ (above F i).obj j).right
  have hd (j : Set.Ici i) (S : CommRingCat.{u})
      (h : (Under.mk b ⨿ (above F i).obj j).right ⟶ S) :
      ((𝒞).obj S).d n (n+1) (pull (lj j ≫ h) n w) =
        pull (F.map (homOfLE j.property : i ⟶ j.val) ≫ coverAt b j h) (n+1) s := by
    refine (pull_prim (lj j ≫ h) hw).trans (pull_eq ?_ (n+1) s)
    have e₁ : b ≫ (coprod.inl : Under.mk b ⟶ Under.mk b ⨿ (above F i).obj j).right =
      F.map (homOfLE j.property : i ⟶ j.val) ≫
        (coprod.inr : (above F i).obj j ⟶ Under.mk b ⨿ (above F i).obj j).right :=
      (coprod_square (Under.mk b) ((above F i).obj j)).w
    unfold coverAt
    rw [← Category.assoc, e₁]
    exact Category.assoc _ _ _
  cases n with
  | zero =>
    obtain ⟨j, a, ha, hj⟩ := integral_zero_lift hl v hv
    let S := (Under.mk b ⨿ (above F i).obj j).right
    let h : (Under.mk b ⨿ (above F i).obj j).right ⟶ S := 𝟙 _
    obtain ⟨h₃, h₄⟩ := coverAt_etale b j h₁ h₂ h (RingHom.Etale.of_bijective Function.bijective_id)
      (RingHom.FaithfullyFlat.of_bijective Function.bijective_id)
    obtain ⟨θ, e₁, e₂, e₃⟩ := factor (c := c) b j h
    let a : ((𝒞).obj S).X 0 := a
    refine ⟨j, homOfLE j.property, S, coverAt b j h, h₃, h₄, pull (lj j ≫ h) 0 w + a, ?_, 0, ?_⟩
    · rw [map_add, hd]
      exact (congrArg _ ha).trans (add_zero _)
    · have hj' : pull (coprod.map (𝟙 (Under.mk b)) ((aboveCocone F c i).ι.app j)).right 0 a = v := hj
      have ha' : pull (coprod.inl : Under.mk (coverAt b j h) ⟶ _ ⨿ Under.mk (c.ι.app j)).right 0 a =
          pull θ 0 v := by
        rw [← hj', pull_pull]
        refine Eq.trans ?_ (congrArg (fun q ↦ pull q 0 a) e₃).symm
        rw [Category.id_comp]
      rw [map_add, ha', map_sub, pull_pull, pull_pull, pull_pull, map_zero, add_zero]
      rw [show l ≫ θ = _ from e₁, show r ≫ θ = _ from e₂]
      exact add_sub_cancel _ _
  | succ m =>
    obtain ⟨B, g, h₃, h₄, z, hz⟩ := integral_locally_boundary m _ v hv
    change _ = pull g (m+1) v at hz
    obtain ⟨j, S, h, μ, h₅, h₆, hp⟩ := etale_cover_stage hl g h₃ h₄
    obtain ⟨θ, e₁, e₂, e₃⟩ := factor (c := c) b j h
    obtain ⟨h₇, h₈⟩ := coverAt_etale b j h₁ h₂ h h₅ h₆
    let ψ : B ⟶ (Under.mk (coverAt b j h) ⨿ Under.mk (c.ι.app j)).right := hp.desc θ _ e₃
    have hψ : g ≫ ψ = θ := hp.inl_desc θ _ e₃
    refine ⟨j, homOfLE j.property, S, coverAt b j h, h₇, h₈, _, hd j S h, -pull ψ m z, ?_⟩
    have hz' : ((𝒞).obj (Under.mk (coverAt b j h) ⨿ Under.mk (c.ι.app j)).right).d m (m+1)
        (pull ψ m z) = pull θ (m+1) v := by
      rw [← pull_d, hz, pull_pull, hψ]
    change _ = _ + ((𝒞).obj _).d m (m+1) (-pull ψ m z)
    rw [map_neg, hz', map_sub, pull_pull, pull_pull, pull_pull,
      show l ≫ θ = _ from e₁, show r ≫ θ = _ from e₂]
    abel

end Cover

section Step

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Primitives lift to a finite stage in every
degree. -/
public theorem stageLift (n : ℕ) : StageLift.{u} n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro I _ _ _ F c hc i₀ s₀ t hs₀ ht₀
  obtain ⟨i, g₀, S, b, h₁, h₂, w, hw, z, hz⟩ := solve_cover hc n s₀ t hs₀ ht₀
  let s : ((𝒞).obj (F.obj i)).X (n+1) := pull (F.map g₀) (n+1) s₀
  have hs : ((𝒞).obj (F.obj i)).d (n+1) (n+2) s = 0 := by rw [← pull_d, hs₀, map_zero]
  have ht : pull (c.ι.app i) (n+1) s = ((𝒞).obj c.pt).d n (n+1) t := by
    rw [pull_pull]
    exact (congrArg (fun q ↦ pull q (n+1) s₀) (c.w g₀)).trans ht₀
  have := above_directed i
  have : Nonempty (Set.Ici i) := ⟨⟨i, le_rfl⟩⟩
  obtain ⟨hk⟩ := above_colimit i hc
  let Q := above F i
  let k := aboveCocone F c i
  let X : Under (F.obj i) := Under.mk (𝟙 _)
  let Y : Under (F.obj i) := Under.mk b
  let a : X ⟶ Y := Under.homMk b (Category.id_comp b)
  let o : Set.Ici i := ⟨i, le_rfl⟩
  have ho : (Q.obj o).hom = 𝟙 (F.obj i) := F.map_id i
  let ro (Z : Under (F.obj i)) : F.obj i ⟶ (Z ⨿ Q.obj o).right :=
    (coprod.inr : Q.obj o ⟶ Z ⨿ Q.obj o).right
  let rk (Z : Under (F.obj i)) : c.pt ⟶ (Z ⨿ k.pt).right :=
    (coprod.inr : k.pt ⟶ Z ⨿ k.pt).right
  let lo : S ⟶ (Y ⨿ Q.obj o).right := (coprod.inl : Y ⟶ Y ⨿ Q.obj o).right
  let s' : ((𝒞).obj (X ⨿ Q.obj o).right).X (n+1) := pull (ro X) (n+1) s
  let x := stageMap Q o X (n+1) s'
  let y : ((baseChanged k.pt).obj X).X n := pull (rk X) n t
  have hs' : ((𝒞).obj (X ⨿ Q.obj o).right).d (n+1) (n+2) s' = 0 :=
    (pull_prim (ro X) hs).trans (map_zero _)
  have hx : ((colimitCochains Q).obj X).d (n+1) (n+2) x = 0 :=
    (stageMap_d Q o X (n+1) (n+2) s').symm.trans ((congrArg _ hs').trans (map_zero _))
  have er : ro X ≫ (coprod.map (𝟙 X) (k.ι.app o)).right = c.ι.app i ≫ rk X :=
    congrArg (fun q ↦ q.right) (coprod.inr_map (𝟙 X) (k.ι.app o))
  have hy : ((colimitCompare k).app X).f (n+1) x = ((baseChanged k.pt).obj X).d n (n+1) y :=
    ((colimitCompare_stage k o X (n+1) s').trans (pull_eq er (n+1) s)).trans
      (((pull_pull _ _ _ _).symm.trans (congrArg (pull (rk X) (n+1)) ht)).trans
        (pull_d (rk X) n (n+1) t))
  have hw' : ((𝒞).obj S).d n (n+1) w = pull b (n+1) s := hw.trans (pull_pull _ _ _ _).symm
  have ea : ro X ≫ (coprod.map a (𝟙 (Q.obj o))).right = ro Y :=
    congrArg (fun q ↦ q.right)
      ((coprod.inr_map a (𝟙 (Q.obj o))).trans (Category.id_comp _))
  have eb : b ≫ lo = ro Y := by
    have e : b ≫ lo = (Q.obj o).hom ≫ ro Y := (coprod_square Y (Q.obj o)).w
    rw [e, ho]
    exact Category.id_comp _
  have ec : lo ≫ (coprod.map (𝟙 Y) (k.ι.app o)).right =
      (coprod.inl : Y ⟶ Y ⨿ k.pt).right :=
    congrArg (fun q ↦ q.right)
      ((coprod.inl_map (𝟙 Y) (k.ι.app o)).trans (Category.id_comp _))
  have ed : rk X ≫ (coprod.map a (𝟙 k.pt)).right = rk Y :=
    congrArg (fun q ↦ q.right) ((coprod.inr_map a (𝟙 k.pt)).trans (Category.id_comp _))
  have hsol : Solved (colimitCompare k) a n x y := by
    refine ⟨stageMap Q o Y n (pull lo n w), ?_, z, ?_⟩
    · refine Eq.trans ?_ (stageMap_map Q o a (n+1) s').symm
      refine (stageMap_d Q o Y n (n+1) _).symm.trans (congrArg (stageMap Q o Y (n+1)) ?_)
      exact ((pull_prim lo hw').trans (pull_eq eb (n+1) s)).trans (pull_eq ea (n+1) s).symm
    · refine (colimitCompare_stage k o Y n _).trans ((pull_eq ec n w).trans ?_)
      exact hz.trans (congrArg (· + _) (pull_eq ed n t).symm)
  obtain ⟨u, hu, v, hv⟩ := ArcRelative.pullback ((colimitCompare k).app X) _ _ _
    (square (colimitCompare k) (Arrow.mk a)) (colimitCochains_descends Q a h₁ h₂)
    (baseChanged_descends k.pt a h₁ h₂) n x y hx hy
    (solved_total (colimitCompare k) (Arrow.mk a) n (compare_zero hk)
      (fun T m hm ↦ compare_lift hk (ih m hm) T) x y hsol)
  obtain ⟨j, u, rfl⟩ := stageMap_onto Q X n u
  let g : o ⟶ j := homOfLE j.property
  obtain ⟨l, g', hl⟩ := stageMap_zero Q j X (n+1)
    (((𝒞).obj (X ⨿ Q.obj j).right).d n (n+1) u - pull (coprod.map (𝟙 X) (Q.map g)).right (n+1) s')
    (by rw [map_sub, stageMap_d, hu, stageMap_step, sub_self])
  rw [map_sub, sub_eq_zero] at hl
  let ρ (Z : Under (F.obj i)) : X ⨿ Z ⟶ Z := coprod.desc (Under.homMk Z.hom (Category.id_comp _)) (𝟙 Z)
  have hρ (Z : Under (F.obj i)) : (coprod.inr : Z ⟶ X ⨿ Z) ≫ ρ Z = 𝟙 Z := coprod.inr_desc _ _
  have hρ' {Z Z' : Under (F.obj i)} (q : Z ⟶ Z') : coprod.map (𝟙 X) q ≫ ρ Z' = ρ Z ≫ q := by
    ext1
    · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc, coprod.inl_desc_assoc]
      exact Under.UnderMorphism.ext (Under.w q).symm
    · rw [coprod.inr_map_assoc, hρ, coprod.inr_desc_assoc, Category.id_comp, Category.comp_id]
  let β : (X ⨿ Q.obj j).right ⟶ (X ⨿ Q.obj l).right := (coprod.map (𝟙 X) (Q.map g')).right
  let ρl : (X ⨿ Q.obj l).right ⟶ F.obj l := (ρ (Q.obj l)).right
  let ρk : (X ⨿ k.pt).right ⟶ c.pt := (ρ k.pt).right
  have e₁ : ro X ≫ (coprod.map (𝟙 X) (Q.map g)).right ≫ β ≫ ρl =
      F.map (homOfLE l.property : i ⟶ l.val) := by
    have e : (coprod.inr : Q.obj o ⟶ X ⨿ Q.obj o) ≫ coprod.map (𝟙 X) (Q.map g) ≫
        coprod.map (𝟙 X) (Q.map g') ≫ ρ (Q.obj l) = Q.map (g ≫ g') := by
      rw [hρ', reassoc_of% (hρ' (Q.map g)), ← Category.assoc, hρ, Category.id_comp, Q.map_comp]
    exact congrArg (fun q ↦ q.right) e
  have e₂ : β ≫ ρl ≫ c.ι.app l = (coprod.map (𝟙 X) (k.ι.app j)).right ≫ ρk := by
    have e : coprod.map (𝟙 X) (Q.map g') ≫ ρ (Q.obj l) ≫ k.ι.app l =
        coprod.map (𝟙 X) (k.ι.app j) ≫ ρ k.pt := by
      rw [← hρ', coprod.map_map_assoc, Category.id_comp, k.w]
      rfl
    exact congrArg (fun q ↦ q.right) e
  have e₃ : rk X ≫ ρk = 𝟙 c.pt := congrArg (fun q ↦ q.right) (hρ k.pt)
  have e₄ : F.map g₀ ≫ F.map (homOfLE l.property : i ⟶ l.val) =
      F.map (g₀ ≫ homOfLE l.property) := (F.map_comp _ _).symm
  refine ⟨l, g₀ ≫ homOfLE l.property, pull (β ≫ ρl) n u, ?_, pull ρk (n-1) v, ?_⟩
  · have h := congrArg (pull ρl (n+1)) hl
    refine ((pull_d (β ≫ ρl) n (n+1) u).symm.trans (pull_pull β ρl (n+1) _).symm).trans
      (h.trans ?_)
    refine (pull_pull β ρl (n+1) _).trans ((pull_pull _ (β ≫ ρl) (n+1) s').trans ?_)
    exact (pull_eq e₁ (n+1) s).trans (pull_eq e₄ (n+1) s₀)
  · have h := congrArg (pull ρk n) ((colimitCompare_stage k j X n u).symm.trans hv)
    refine (pull_eq (Category.assoc β ρl _) n u).trans ?_
    refine (congrArg (fun q ↦ pull q n u) e₂).trans ((pull_pull _ ρk n u).symm.trans (h.trans ?_))
    refine (map_add (pull ρk n) _ _).trans (congrArg₂ (· + ·) ?_ (pull_d ρk (n-1) n v))
    exact (pull_eq e₃ n t).trans (pull_id n t)

end Step
end Masullo.Complete.BettiLattices.FormalGluing.Support
