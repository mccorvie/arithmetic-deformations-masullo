module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Simplices
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Homotopies

/-!
# Relative descent along the first vertex map of a simplex

The first vertex map from the nerve of the category of elements of `Δ[n]` to `Δ[n]` has a section,
and the composite in the other order is homotopic to the identity through a homotopy which maps
marked arrows to marked arrows. This gives the descent of maps along the first vertex map of a
simplex, relative to a map with the extension property for invertible homotopies.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
open Limits

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Transformation

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}

/-- The homotopy given by a natural transformation. -/
@[expose] def slide (τ : F ⟶ G) : Δ[1] ⊗ nerve C ⟶ nerve D where
  app n := ↾fun x ↦ ((stdSimplex.objEquiv x.1).toOrderHom.monotone.functor.prod'
    (show ComposableArrows C n.unop.len from x.2)) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ τ)
  naturality _ _ _ := rfl

theorem atEnd_slide_zero (τ : F ⟶ G) : atEnd 0 _ ≫ slide τ = nerveMap F := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun
    (c : ComposableArrows C n.unop.len) ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun i j h ↦ ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.id_comp (F.map (c.map h))

theorem atEnd_slide_one (τ : F ⟶ G) : atEnd 1 _ ≫ slide τ = nerveMap G := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun
    (c : ComposableArrows C n.unop.len) ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun i j h ↦ ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.id_comp (G.map (c.map h))

theorem track_slide (τ : F ⟶ G) (c : ComposableArrows C 0) :
    track (slide τ) c = ComposableArrows.mk₁ (τ.app (c.obj 0)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change τ.app _ ≫ G.map (c.map _) = τ.app _
  refine (congrArg (fun k ↦ τ.app (c.obj 0) ≫ G.map k) (c.map_id 0)).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end Transformation

section Simplex

variable (n : ℕ)

/-- The last vertices of a simplex. -/
private def tail (i : Fin (n + 1)) : ⦋n - i⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom
  { toFun := fun a ↦ ⟨a + i, by have := a.isLt; have := i.isLt; simp at *; omega⟩
    monotone' := fun a b h ↦ by
      rw [Fin.le_def] at h ⊢
      exact Nat.add_le_add_right h _ }

private def tailMap {i j : Fin (n + 1)} (h : i ≤ j) : ⦋n - j⦌ ⟶ ⦋n - i⦌ := SimplexCategory.mkHom
  { toFun := fun a ↦ ⟨a + (j - i), by
      have := a.isLt; have := j.isLt; rw [Fin.le_def] at h; simp at *; omega⟩
    monotone' := fun a b h ↦ by
      rw [Fin.le_def] at h ⊢
      exact Nat.add_le_add_right h _ }

/-- The chain of the last faces of a simplex. -/
private def tails : ComposableArrows (Δ[n] : SSet.{u}).Elements n where
  obj i := .mk (obj := op ⦋n - i⦌) (stdSimplex.objEquiv.symm (tail n i))
  map {i j} h := ⟨(tailMap n (leOfHom h)).op, by
    apply stdSimplex.objEquiv.injective
    ext a
    have := leOfHom h
    rw [Fin.le_def] at this
    change a.val + (j.val - i.val) + i.val = a.val + j.val
    omega⟩
  map_id i := by
    apply Functor.Elements.Hom.ext
    apply Quiver.Hom.unop_inj
    ext a
    change a.val + (i.val - i.val) = a.val
    omega
  map_comp {i j k} f g := by
    apply Functor.Elements.Hom.ext
    apply Quiver.Hom.unop_inj
    ext a
    have := leOfHom f
    have := leOfHom g
    rw [Fin.le_def] at *
    change a.val + (k.val - i.val) = a.val + (k.val - j.val) + (j.val - i.val)
    omega

/-- The first vertex of a simplex of a simplex. -/
private def start : (Δ[n] : SSet.{u}).Elements ⥤ Fin (n + 1) where
  obj x := (stdSimplex.objEquiv x.val).toOrderHom 0
  map {x y} f := homOfLE (by
    rw [← f.map_val]
    exact (stdSimplex.objEquiv x.val).toOrderHom.monotone (Fin.zero_le _))

private def toTails : start.{u} n ⋙ tails n ⟶ 𝟭 _ where
  app x := ⟨Quiver.Hom.op (SimplexCategory.mkHom
    { toFun := fun a ↦ ⟨(stdSimplex.objEquiv x.val).toOrderHom a -
        (stdSimplex.objEquiv x.val).toOrderHom 0, by
        have := ((stdSimplex.objEquiv x.val).toOrderHom a).isLt
        have e : ((start n).obj x).val = ((stdSimplex.objEquiv x.val).toOrderHom 0).val := rfl
        change _ < n - ((start n).obj x).val + 1
        dsimp at *
        omega⟩
      monotone' := fun a b h ↦ by
        have := (stdSimplex.objEquiv x.val).toOrderHom.monotone h
        rw [Fin.le_def] at this ⊢
        exact Nat.sub_le_sub_right this _ }), by
    apply stdSimplex.objEquiv.injective
    ext a
    have := (stdSimplex.objEquiv x.val).toOrderHom.monotone (Fin.zero_le a)
    rw [Fin.le_def] at this
    exact Nat.sub_add_cancel this⟩
  naturality x y f := by
    have hy : stdSimplex.objEquiv y.val = f.hom.unop ≫ stdSimplex.objEquiv x.val := by
      rw [← f.map_val]; rfl
    have hz (a) : (stdSimplex.objEquiv y.val).toOrderHom a =
        (stdSimplex.objEquiv x.val).toOrderHom (f.hom.unop.toOrderHom a) := by rw [hy]; rfl
    apply Functor.Elements.Hom.ext
    apply Quiver.Hom.unop_inj
    ext a
    change ((stdSimplex.objEquiv y.val).toOrderHom a).val -
        ((stdSimplex.objEquiv y.val).toOrderHom 0).val +
        (((stdSimplex.objEquiv y.val).toOrderHom 0).val -
          ((stdSimplex.objEquiv x.val).toOrderHom 0).val) =
      ((stdSimplex.objEquiv x.val).toOrderHom (f.hom.unop.toOrderHom a)).val -
        ((stdSimplex.objEquiv x.val).toOrderHom 0).val
    have h₁ := (stdSimplex.objEquiv y.val).toOrderHom.monotone (Fin.zero_le a)
    have h₂ := (stdSimplex.objEquiv x.val).toOrderHom.monotone
      (Fin.zero_le (f.hom.unop.toOrderHom 0))
    rw [← hz] at h₂ ⊢
    rw [Fin.le_def] at h₁ h₂
    omega

/-- The section of the first vertex map. -/
private def cellsSection : Δ[n] ⟶ cells.{u} Δ[n] := yonedaEquiv.symm (tails n)

private theorem section_first : cellsSection n ≫ first Δ[n] = 𝟙 (Δ[n] : SSet.{u}) := by
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  refine (congrArg stdSimplex.objEquiv ((yonedaEquiv_comp _ _).trans (congrArg _
    (yonedaEquiv.apply_symm_apply _)))).trans ?_
  ext a
  change 0 + (a.val - 0) + 0 = a.val
  omega

private theorem first_vertex {m : ℕ} (c : ComposableArrows (Δ[n] : SSet.{u}).Elements m)
    (i : Fin (m + 1)) : (stdSimplex.objEquiv ((first Δ[n]).app (op ⦋m⦌) c)).toOrderHom i =
      (start n).obj (c.obj i) :=
  (((c.map (homOfLE (Fin.zero_le i))).map_val.symm ▸ rfl) :
      _ = (stdSimplex.objEquiv (c.obj i).val).toOrderHom 0)

private theorem first_section : first.{u} Δ[n] ≫ cellsSection n = nerveMap (start n ⋙ tails n) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun
    (c : ComposableArrows (Δ[n] : SSet.{u}).Elements m.unop.len) ↦ ?_)
  let g : m.unop ⟶ ⦋n⦌ := stdSimplex.objEquiv ((first Δ[n]).app m c)
  have h : (cellsSection n).app m ((first Δ[n]).app m c) =
      g.toOrderHom.monotone.functor ⋙ tails n :=
    (congrArg ((cellsSection n).app m) (stdSimplex.objEquiv.symm_apply_apply _).symm).trans
      (yonedaEquiv_symm_app_objEquiv_symm (X := cells Δ[n]) (tails n) g)
  refine h.trans ?_
  have h' : g.toOrderHom.monotone.functor = c ⋙ start n := by
    exact CategoryTheory.Functor.ext (first_vertex n c) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [h']
  rfl

private theorem section_natural {Z : SSet.{u}} (a : cells Δ[n] ⟶ Z)
    (ha : ∀ w ∈ firstMarking Δ[n], (Edge.mk' (a.app _ w)).IsEquivalence) :
    ∃ κ : Δ[1] ⊗ cells.{u} Δ[n] ⟶ cells Δ[n], atEnd 0 _ ≫ κ = first _ ≫ cellsSection n ∧
      atEnd 1 _ ≫ κ = 𝟙 _ ∧ κ ≫ first _ = snd _ _ ≫ first _ ∧ Invertible (κ ≫ a) := by
  refine ⟨slide (toTails n), ?_, ?_, ?_, ?_⟩
  · rw [first_section]
    exact atEnd_slide_zero _
  · exact atEnd_slide_one _
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨e, c⟩ ↦ ?_)
    apply stdSimplex.objEquiv.injective
    ext i
    refine congrArg Fin.val ((first_vertex n _ i).trans (Eq.trans ?_ (first_vertex n _ i).symm))
    change (start n).obj (((ComposableArrows.mk₁ (toTails n)).obj
      ((stdSimplex.objEquiv e).toOrderHom i)).obj
        ((show ComposableArrows _ m.unop.len from c).obj i)) = _
    generalize (stdSimplex.objEquiv e).toOrderHom i = j
    fin_cases j
    · exact Fin.ext (Nat.zero_add _)
    · rfl
  · intro (c : ComposableArrows (Δ[n] : SSet.{u}).Elements 0)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (ha (track (slide (toTails n)) c) ?_)
    · exact track_comp (Z := cells Δ[n]) (X := cells Δ[n]) (slide (toTails n)) a c
    refine (congrArg (· ∈ firstMarking Δ[n]) (track_slide (toTails n) c)).mpr ?_
    apply Fin.ext
    exact Nat.sub_self _

end Simplex

section Solve

variable {X Y Z T : SSet.{u}}

/-- The maps which carry the arrows preserving the first vertex to equivalences. -/
@[expose] def Marked (a : cells X ⟶ Z) : Prop :=
  ∀ w ∈ firstMarking X, (Edge.mk' (a.app _ w)).IsEquivalence

theorem Marked.pre {a : cells Y ⟶ Z} (ha : Marked a) (f : X ⟶ Y) : Marked (cellsMap f ≫ a) :=
  fun w hw ↦ ha _ (mapElements_mem_firstMarking f w hw)

/-- A lift of a descended map and of its comparison homotopy. -/
@[expose] def Descends (p : Z ⟶ T) (a : cells X ⟶ Z) (t : X ⟶ T) (S : Δ[1] ⊗ cells X ⟶ T)
    (h : X ⟶ Z) (H : Δ[1] ⊗ cells X ⟶ Z) : Prop :=
  h ≫ p = t ∧ H ≫ p = S ∧ atEnd 0 _ ≫ H = a ∧ atEnd 1 _ ≫ H = first X ≫ h ∧ Invertible H

/-- Relative descent along the first vertex map of `X`. -/
@[expose] def Solvable (p : Z ⟶ T) (X : SSet.{u}) : Prop :=
  ∀ (a : cells X ⟶ Z) (t : X ⟶ T) (S : Δ[1] ⊗ cells X ⟶ T), Marked a →
    atEnd 0 _ ≫ S = a ≫ p → atEnd 1 _ ≫ S = first X ≫ t → Liftable p S →
      ∃ h H, Descends p a t S h H

/-- Relative descent for a simplex, with prescribed solution on the boundary. -/
@[expose] def SolvableCell (p : Z ⟶ T) (n : ℕ) : Prop :=
  ∀ (a : cells Δ[n] ⟶ Z) (t : Δ[n] ⟶ T) (S : Δ[1] ⊗ cells Δ[n] ⟶ T), Marked a →
    atEnd 0 _ ≫ S = a ≫ p → atEnd 1 _ ≫ S = first Δ[n] ≫ t → Liftable p S →
      ∀ (h' : (∂Δ[n] : SSet) ⟶ Z) (H' : Δ[1] ⊗ cells (∂Δ[n] : SSet) ⟶ Z),
        Descends p (cellsMap ∂Δ[n].ι ≫ a) (∂Δ[n].ι ≫ t) (Δ[1] ◁ cellsMap ∂Δ[n].ι ≫ S) h' H' →
          ∃ h H, Descends p a t S h H ∧ ∂Δ[n].ι ≫ h = h' ∧ Δ[1] ◁ cellsMap ∂Δ[n].ι ≫ H = H'

private theorem elim_bot {X : SSet.{u}} {n} (x : (((⊥ : X.Subcomplex) : SSet)).obj n) : False :=
  x.property

theorem invertible_of_ends {B W : SSet.{u}} {b : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ W}
    (h : ∀ j, Invertible (Δ[1] ◁ atEnd j B ≫ b)) : Invertible b := by
  intro ⟨t, z⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have h' := h j z
  rw [track_whisker, atEnd_app] at h'
  exact h'

theorem Invertible.far {B W : SSet.{u}} [Quasicategory W] {H : Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ W}
    (h : Invertible H) (h' : Invertible (atEnd 0 _ ≫ H)) : Invertible (atEnd 1 _ ≫ H) := by
  intro z
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 Δ[1])
  let P (x y : (Δ[1] : SSet.{u}) _⦋2⦌) : W _⦋2⦌ :=
    H.app _ (x, y, (SSet.const z : Δ[1] ⟶ B).app _ x)
  let s := P (Δ[1].σ 1 ι) (Δ[1].σ 0 ι)
  let r := P (Δ[1].σ 0 ι) (Δ[1].σ 1 ι)
  have hs₂ : W.δ 2 s = track H (stdSimplex.obj₀Equiv.symm 0, z) := by
    refine (NatTrans.naturality_apply H _ _).symm.trans
      (congrArg (H.app _) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact (NatTrans.naturality_apply (SSet.const z : Δ[1] ⟶ B) _ (Δ[1].σ 0 ι)).symm
  have hr₀ : W.δ 0 r = track H (stdSimplex.obj₀Equiv.symm 1, z) := by
    refine (NatTrans.naturality_apply H _ _).symm.trans
      (congrArg (H.app _) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact (NatTrans.naturality_apply (SSet.const z : Δ[1] ⟶ B) _ (Δ[1].σ 0 ι)).symm
  have hr₂ : W.δ 2 r = track (atEnd 0 _ ≫ H) z := by
    refine (NatTrans.naturality_apply H _ _).symm.trans
      (congrArg (H.app _) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact (NatTrans.naturality_apply (SSet.const z : Δ[1] ⟶ B) _ (Δ[1].σ 0 ι)).symm
  have hs₀ : W.δ 0 s = track (atEnd 1 _ ≫ H) z := by
    refine (NatTrans.naturality_apply H _ _).symm.trans
      (congrArg (H.app _) (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact (NatTrans.naturality_apply (SSet.const z : Δ[1] ⟶ B) _ (Δ[1].σ 0 ι)).symm
  have hd : W.δ 1 s = W.δ 1 r := by
    refine (NatTrans.naturality_apply H _ _).symm.trans
      ((congrArg (H.app _) (Prod.ext ?_ (Prod.ext ?_ ?_))).trans (NatTrans.naturality_apply H _ _))
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl
    · exact (NatTrans.naturality_apply (SSet.const z : Δ[1] ⟶ B) _ (Δ[1].σ 0 ι)).symm.trans
        (NatTrans.naturality_apply (SSet.const z : Δ[1] ⟶ B) _ (Δ[1].σ 0 ι))
  have k := Edge.isEquivalence_mk'_δ_one r (by rw [hr₂]; exact h' z) (by rw [hr₀]; exact h _)
  rw [← hd] at k
  have := Edge.isEquivalence_mk'_δ_zero s (by rw [hs₂]; exact h _) k
  rwa [hs₀] at this

private theorem hom_ext_empty {X W : SSet.{u}} {f g : X ⟶ W}
    (hX : ∀ {n} (_ : X.obj n), False) : f = g :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hX x).elim)

private def fromBot (X W : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet) ⟶ W where
  app _ := ↾fun x ↦ (elim_bot x).elim
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦ (elim_bot x).elim

theorem Extends.lift {p : Z ⟶ T} (hp : Extends p) (b : Δ[1] ⊗ X ⟶ T) (x : X ⟶ Z)
    (hx : x ≫ p = atEnd 0 X ≫ b) (hb : Liftable p b) :
    ∃ H : Δ[1] ⊗ X ⟶ Z, H ≫ p = b ∧ atEnd 0 X ≫ H = x ∧ Invertible H := by
  obtain ⟨H, -, h⟩ := hp (⊥ : X.Subcomplex).ι b x (snd _ _ ≫ fromBot X Z) hx
    (hom_ext_empty fun x ↦ elim_bot x.2) (hom_ext_empty elim_bot) (fun x ↦ (elim_bot x).elim) hb
  exact ⟨H, h⟩

theorem Extends.fill {p : Z ⟶ T} (hp : Extends p) (b : Δ[1] ⊗ (Δ[1] ⊗ X) ⟶ T)
    (x : Δ[1] ⊗ X ⟶ Z) (v : Fin 2 → (Δ[1] ⊗ X ⟶ Z)) (hx : x ≫ p = atEnd 0 _ ≫ b)
    (hv : ∀ j, v j ≫ p = Δ[1] ◁ atEnd j X ≫ b) (hvx : ∀ j, atEnd 0 X ≫ v j = atEnd j X ≫ x)
    (hv' : ∀ j, Invertible (v j)) :
    ∃ H : Δ[1] ⊗ (Δ[1] ⊗ X) ⟶ Z, (∀ j, Δ[1] ◁ atEnd j X ≫ H = v j) ∧
      H ≫ p = b ∧ atEnd 0 _ ≫ H = x ∧ Invertible H := by
  obtain ⟨H, h, -, h'⟩ := hp.ends (⊥ : X.Subcomplex).ι b x v
    (snd _ _ ≫ snd _ _ ≫ fromBot X Z) hx hv hvx (hom_ext_empty fun x ↦ elim_bot x.2.2)
    (hom_ext_empty fun x ↦ elim_bot x.2) (fun _ ↦ hom_ext_empty fun x ↦ elim_bot x.2) hv'
    (fun x ↦ (elim_bot x.2).elim)
  exact ⟨H, h, h'⟩

theorem solvable_simplex [Quasicategory Z] {p : Z ⟶ T} (hp : Extends p) (n : ℕ) :
    Solvable p Δ[n] := by
  intro a t S ha h₀ h₁ hS
  obtain ⟨κ, hκ₀, hκ₁, hκ₂, hκ₃⟩ := section_natural n a ha
  have hs₁ := section_first.{u} n
  obtain ⟨Λ, hΛ₁, hΛ₂, hΛ₃⟩ := hp.lift (Δ[1] ◁ cellsSection n ≫ S) (cellsSection n ≫ a)
    (by rw [reassoc_of% (atEnd_natural 0 (cellsSection n)), h₀, Category.assoc]) (hS.whisker _)
  let h : Δ[n] ⟶ Z := atEnd 1 _ ≫ Λ
  have hh : h ≫ p = t := by
    rw [Category.assoc, hΛ₁, reassoc_of% (atEnd_natural 1 (cellsSection n)), h₁, reassoc_of% hs₁]
  let v : Fin 2 → (Δ[1] ⊗ cells Δ[n] ⟶ Z) := ![κ ≫ a, snd _ _ ≫ first _ ≫ h]
  obtain ⟨H, hH₁, hH₂, hH₃, hH₄⟩ := hp.fill (exchange _ _ _ ≫ Δ[1] ◁ κ ≫ S)
    (Δ[1] ◁ first _ ≫ Λ) v
    (by rw [Category.assoc, hΛ₁, atEnd_exchange_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, hκ₀])
    (fun j ↦ by
      rw [whisker_atEnd_exchange_assoc, reassoc_of% (atEnd_natural j κ)]
      fin_cases j
      · exact (Category.assoc _ _ _).trans (congrArg (κ ≫ ·) h₀.symm)
      · refine Eq.trans ?_ (congrArg (κ ≫ ·) h₁.symm)
        rw [reassoc_of% hκ₂, ← hh]
        rfl)
    (fun j ↦ by
      rw [reassoc_of% (atEnd_natural j (first Δ[n]))]
      fin_cases j
      · change atEnd 0 _ ≫ κ ≫ a = _
        rw [reassoc_of% hκ₀, ← hΛ₂]
        rfl
      · change atEnd 0 _ ≫ snd _ _ ≫ first _ ≫ h = _
        rw [atEnd_snd_assoc]
        rfl)
    (fun j ↦ by
      fin_cases j
      · exact hκ₃
      · exact invertible_snd _)
  refine ⟨h, atEnd 1 _ ≫ H, hh, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hH₂, atEnd_exchange_assoc, ← whiskerLeft_comp_assoc, hκ₁,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [← reassoc_of% (atEnd_natural 1 (atEnd 0 (cells Δ[n]))), hH₁]
    change atEnd 1 _ ≫ κ ≫ a = a
    rw [reassoc_of% hκ₁]
  · rw [← reassoc_of% (atEnd_natural 1 (atEnd 1 (cells Δ[n]))), hH₁]
    change atEnd 1 _ ≫ snd _ _ ≫ first _ ≫ h = _
    rw [atEnd_snd_assoc]
  · refine hH₄.far ?_
    rw [hH₃]
    exact hΛ₃.whisker _

/-- The first vertex map is surjective on vertices. -/
theorem first_surjective (z : X _⦋0⦌) : ∃ c, (first X).app _ c = z := by
  refine ⟨ComposableArrows.mk₀ (.mk (obj := op ⦋0⦌) z), ?_⟩
  refine (firstVertex_app _).trans ?_
  refine (congrArg (fun f ↦ X.map f z) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (X.map_id_apply _ z)

theorem Invertible.of_first {θ : Δ[1] ⊗ X ⟶ Z} (h : Invertible (Δ[1] ◁ first X ≫ θ)) :
    Invertible θ := by
  intro z
  obtain ⟨c, rfl⟩ := first_surjective z
  rw [← track_whisker]
  exact h c

private theorem pathMap_end (p : Z ⟶ T) (j : Fin 2) :
    pathMap p ≫ pullback.fst _ _ ≫ (![fst Z Z, snd Z Z] j) =
      evalAt (stdSimplex.obj₀Equiv.symm j) Z := by
  have h : pathMap p ≫ pullback.fst _ _ = pathEnds Z := pullback.lift_fst _ _ _
  rw [reassoc_of% h]
  fin_cases j
  · exact lift_fst _ _
  · exact lift_snd _ _

private theorem pathMap_snd (p : Z ⟶ T) :
    pathMap p ≫ pullback.snd _ _ = (ihom Δ[1]).map p := pullback.lift_snd _ _ _

private theorem end_uncurry (g : X ⟶ (ihom Δ[1]).obj Z) (j : Fin 2) :
    atEnd j X ≫ uncurry g = g ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Z := uncurry_evalAt g _

/-- Two solutions of a relative descent problem are joined by an invertible homotopy. -/
theorem Descends.unique [Quasicategory Z] {p : Z ⟶ T} (hp : Extends p)
    (hs : Solvable (pathMap p) X) {a : cells X ⟶ Z} (ha : Marked a) {t : X ⟶ T}
    {S : Δ[1] ⊗ cells X ⟶ T} {h : Fin 2 → (X ⟶ Z)} {H : Fin 2 → (Δ[1] ⊗ cells X ⟶ Z)}
    (d : ∀ j, Descends p a t S (h j) (H j)) :
    ∃ (θ : Δ[1] ⊗ X ⟶ Z) (G : Δ[1] ⊗ (Δ[1] ⊗ cells X) ⟶ Z),
      (∀ j, atEnd j _ ≫ θ = h j) ∧ θ ≫ p = snd _ _ ≫ t ∧ Invertible θ ∧
      (∀ j, atEnd j _ ≫ G = H j) ∧ Δ[1] ◁ atEnd 0 _ ≫ G = snd _ _ ≫ a ∧
      Δ[1] ◁ atEnd 1 _ ≫ G = Δ[1] ◁ first X ≫ θ ∧ G ≫ p = snd _ _ ≫ S ∧ Invertible G := by
  obtain ⟨F, hF₁, hF₂, hF₃, hF₄⟩ := hp.fill (Δ[1] ◁ snd _ _ ≫ S) (snd _ _ ≫ a) H
    (by rw [reassoc_of% (atEnd_natural 0 (snd Δ[1] (cells X))), Category.assoc, ← (d 0).2.2.1,
      Category.assoc, (d 0).2.1])
    (fun j ↦ by rw [(d j).2.1, ← whiskerLeft_comp_assoc, atEnd_snd,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (fun j ↦ by rw [(d j).2.2.1, atEnd_snd_assoc])
    (fun j ↦ (d j).2.2.2.2)
  let F' : Δ[1] ⊗ cells X ⟶ (ihom Δ[1]).obj Z := curry (exchange _ _ _ ≫ F)
  have ha' : atEnd 0 _ ≫ F' = curry (snd _ _ ≫ a) := by
    rw [← curry_natural_left, whisker_atEnd_exchange_assoc, hF₃]
  have hF' (j : Fin 2) : F' ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Z = H j := by
    rw [← end_uncurry, uncurry_curry, atEnd_exchange_assoc, hF₁]
  have hF'' : F' ≫ (ihom Δ[1]).map p = curry (snd _ _ ≫ S) := by
    rw [← curry_natural_right, Category.assoc, hF₂]
    congr 1
  have hend (j : Fin 2) : lift (h 0) (h 1) ≫ (![fst Z Z, snd Z Z] j) = h j := by
    fin_cases j
    · exact lift_fst _ _
    · exact lift_snd _ _
  let t' : X ⟶ pullback (p ⊗ₘ p) (pathEnds T) :=
    pullback.lift (lift (h 0) (h 1)) (curry (snd _ _ ≫ t)) (by
      have hj (j : Fin 2) : curry (snd Δ[1] X ≫ t) ≫
          evalAt (stdSimplex.obj₀Equiv.symm j) T = t := by
        rw [← end_uncurry, uncurry_curry, atEnd_snd_assoc]
      rw [lift_map, (d 0).1, (d 1).1, pathEnds, comp_lift, hj, hj])
  have ht' : t' ≫ pullback.fst _ _ = lift (h 0) (h 1) := pullback.lift_fst _ _ _
  have ht'' : t' ≫ pullback.snd _ _ = curry (snd _ _ ≫ t) := pullback.lift_snd _ _ _
  obtain ⟨g, G, hg, hG, hG₀, hG₁, hG₂⟩ := hs (atEnd 0 _ ≫ F') t' (F' ≫ pathMap p)
    (fun w hw ↦ by
      refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun v ↦ ?_
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (ha w hw)
      have : curry (snd Δ[1] _ ≫ a) ≫ evalAt v Z = a := by
        rw [← uncurry_evalAt, uncurry_curry, lift_snd_assoc, Category.id_comp]
      rw [ha']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app this _) w)
    (Category.assoc _ _ _).symm
    (by
      apply pullback.hom_ext
      · have hj (j : Fin 2) : ((atEnd 1 _ ≫ F' ≫ pathMap p) ≫ pullback.fst _ _) ≫
            (![fst Z Z, snd Z Z] j) =
              ((first X ≫ t') ≫ pullback.fst _ _) ≫ (![fst Z Z, snd Z Z] j) := by
          rw [Category.assoc, Category.assoc, Category.assoc, pathMap_end, hF', (d j).2.2.2.1,
            Category.assoc, Category.assoc, reassoc_of% ht', hend]
        exact CartesianMonoidalCategory.hom_ext _ _ (hj 0) (hj 1)
      · rw [Category.assoc, Category.assoc, pathMap_snd, hF'', Category.assoc, ht'',
          ← curry_natural_left, ← curry_natural_left, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc,
          (d 0).2.1.symm, reassoc_of% (d 0).2.2.2.1, (d 0).1])
    (hF₄.curried.liftable _)
  have hg₁ (j : Fin 2) : atEnd j _ ≫ uncurry g = h j := by
    rw [end_uncurry, ← pathMap_end p, reassoc_of% hg, reassoc_of% ht', hend]
  have hg₂ : uncurry g ≫ p = snd _ _ ≫ t := by
    rw [← uncurry_natural_right, ← pathMap_snd, reassoc_of% hg, ht'', uncurry_curry]
  have hG₃ (j : Fin 2) : atEnd j _ ≫ uncurry G = H j := by
    rw [end_uncurry, ← pathMap_end p, reassoc_of% hG, pathMap_end, hF']
  have hG₄ : uncurry G ≫ p = snd _ _ ≫ S := by
    rw [← uncurry_natural_right, ← pathMap_snd, reassoc_of% hG, pathMap_snd, hF'', uncurry_curry]
  have hG₅ : Δ[1] ◁ atEnd 0 _ ≫ uncurry G = snd _ _ ≫ a := by
    rw [← uncurry_natural_left, hG₀, ha', uncurry_curry]
  have hG₆ : Δ[1] ◁ atEnd 1 _ ≫ uncurry G = Δ[1] ◁ first X ≫ uncurry g := by
    rw [← uncurry_natural_left, hG₁, uncurry_natural_left]
  have h₁ : Invertible (Δ[1] ◁ atEnd 1 _ ≫ uncurry G) := by
    rw [← atEnd_exchange_assoc]
    refine hG₂.uncurried.far ?_
    rw [atEnd_exchange_assoc, hG₅]
    exact invertible_snd a
  refine ⟨uncurry g, uncurry G, hg₁, hg₂, .of_first (hG₆ ▸ h₁), hG₃, hG₅, hG₆, hG₄,
    invertible_of_ends fun j ↦ ?_⟩
  fin_cases j
  · exact (congrArg Invertible hG₅).mpr (invertible_snd a)
  · exact h₁

/-- Relative descent on the boundary for path objects gives relative descent on a simplex with
prescribed boundary. -/
theorem solvableCell_of_boundary [Quasicategory Z] {p : Z ⟶ T} (hp : Extends p) (n : ℕ)
    (hs : Solvable (pathMap p) (∂Δ[n] : SSet)) : SolvableCell p n := by
  intro a t S ha h₀ h₁ hS h' H' d'
  obtain ⟨f, F, hf, hF, hF₀, hF₁, hF₂⟩ := solvable_simplex hp n a t S ha h₀ h₁ hS
  let i := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  have d : Descends p (cellsMap i ≫ a) (i ≫ t) (Δ[1] ◁ cellsMap i ≫ S) (i ≫ f)
      (Δ[1] ◁ cellsMap i ≫ F) :=
    ⟨by rw [Category.assoc, hf], by rw [Category.assoc, hF],
      by rw [reassoc_of% (atEnd_natural 0 (cellsMap i)), hF₀],
      by rw [reassoc_of% (atEnd_natural 1 (cellsMap i)), hF₁, cellsMap_first_assoc],
      hF₂.whisker _⟩
  obtain ⟨θ, G, hθ, hθ₁, hθ₂, hG, hG₀, hG₁, hG₂, hG₃⟩ := Descends.unique hp hs (ha.pre i)
    (h := ![i ≫ f, h']) (H := ![Δ[1] ◁ cellsMap i ≫ F, H']) (fun j ↦ by
      fin_cases j
      · exact d
      · exact d')
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ₃, hΦ₄⟩ := hp i (snd _ _ ≫ t) f θ (by rw [atEnd_snd_assoc, hf])
    (by rw [hθ₁, whiskerLeft_snd_assoc]) (hθ 0) hθ₂
    (by rw [← hf, ← Category.assoc]; exact (invertible_snd f).liftable p)
  have key := hp.ends (cellsMap i) (snd _ _ ≫ S) F ![snd _ _ ≫ a, Δ[1] ◁ first _ ≫ Φ] G
    (by rw [atEnd_snd_assoc, hF])
    (fun j ↦ by
      rw [whiskerLeft_snd_assoc]
      fin_cases j
      · exact (Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) h₀.symm)
      · refine Eq.trans ?_ (congrArg (snd _ _ ≫ ·) h₁.symm)
        refine (Category.assoc _ _ _).trans ?_
        rw [hΦ₂, whiskerLeft_snd_assoc])
    (fun j ↦ by
      fin_cases j
      · exact (atEnd_snd_assoc _ _).trans hF₀.symm
      · refine Eq.trans ?_ hF₁.symm
        change atEnd 0 _ ≫ Δ[1] ◁ first _ ≫ Φ = _
        rw [reassoc_of% (atEnd_natural 0 (first Δ[n])), hΦ₃])
    (by rw [hG₂, whiskerLeft_snd_assoc])
    (hG 0)
    (fun j ↦ by
      fin_cases j
      · refine hG₀.trans ?_
        change _ = Δ[1] ◁ cellsMap i ≫ snd _ _ ≫ a
        rw [whiskerLeft_snd_assoc]
      · refine hG₁.trans ?_
        change _ = Δ[1] ◁ cellsMap i ≫ Δ[1] ◁ first _ ≫ Φ
        rw [← hΦ₁, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, cellsMap_first])
    (fun j ↦ by
      fin_cases j
      · exact invertible_snd a
      · exact hΦ₄.whisker _)
    hG₃
  obtain ⟨K, hK₁, hK₂, hK₃, hK₄, hK₅⟩ := key
  refine ⟨atEnd 1 _ ≫ Φ, atEnd 1 _ ≫ K, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hΦ₂, atEnd_snd_assoc]
  · rw [Category.assoc, hK₃, atEnd_snd_assoc]
  · rw [← reassoc_of% (atEnd_natural 1 (atEnd 0 (cells Δ[n]))), hK₁]
    exact atEnd_snd_assoc _ _
  · rw [← reassoc_of% (atEnd_natural 1 (atEnd 1 (cells Δ[n]))), hK₁]
    change atEnd 1 _ ≫ Δ[1] ◁ first _ ≫ Φ = _
    rw [reassoc_of% (atEnd_natural 1 (first Δ[n]))]
  · refine hK₅.far ?_
    rw [hK₄]
    exact hF₂
  · rw [← reassoc_of% (atEnd_natural 1 i), hΦ₁]
    exact hθ 1
  · rw [← reassoc_of% (atEnd_natural 1 (Δ[1] ◁ cellsMap i)), hK₂]
    exact hG 1

end Solve

end Masullo.Complete.EInfinity.SectionLimit
