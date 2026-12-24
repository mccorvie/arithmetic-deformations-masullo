module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Nerve_Imports

/-!
# The relative nerve of a strict diagram

In HTT 3.2.5.2 one takes a simplex for every nonempty subset of the chain.
Here the indices are all monotone maps into the chain, including repetitions.
The compatibility equation forces every repetition to be the corresponding
degeneracy. This formulation makes restriction strictly associative.
-/

public section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory SSet Opposite
open scoped Simplicial

universe u

variable {B : Type u} [Category.{u} B] (D : B ⥤ SSet.{u})

/-- Last vertex of the (possibly degenerate) face indexed by a simplex operator. -/
@[expose] def tip {k n : SimplexCategory} (α : k ⟶ n) : Fin (n.len + 1) :=
  α.toOrderHom (Fin.last k.len)

theorem tip_le {l k n : SimplexCategory} (α : k ⟶ n) (β : l ⟶ k) :
    tip (β ≫ α) ≤ tip α := α.toOrderHom.monotone (Fin.le_last _)

/-- Transport an entire simplex between two vertices of a base chain. -/
@[expose] def push {n : SimplexCategory} (b : (nerve B).obj (op n))
    {i j : Fin (n.len + 1)} (h : i ≤ j) :
    D.obj (b.obj i) ⟶ D.obj (b.obj j) := D.map (b.map (homOfLE h))

theorem push_self {n : SimplexCategory} (b : (nerve B).obj (op n))
    (i : Fin (n.len + 1)) : push D b (le_refl i) = 𝟙 _ := by
  change D.map (b.map (𝟙 i)) = _
  exact (congrArg D.map (b.map_id i)).trans (D.map_id _)

theorem push_comp {n : SimplexCategory} (b : (nerve B).obj (op n))
    {i j k : Fin (n.len + 1)} (h : i ≤ j) (g : j ≤ k) :
    push D b h ≫ push D b g = push D b (h.trans g) := by
  unfold push
  exact (D.map_comp _ _).symm.trans (congrArg D.map (b.map_comp (homOfLE h) (homOfLE g)).symm)

/-- Compatible simplices over a fixed chain. Restriction to a subface
agrees after transport from its last vertex to the old last vertex. -/
@[ext] structure Family {n : SimplexCategory} (b : (nerve B).obj (op n)) where
  val : ∀ {k : SimplexCategory} (α : k ⟶ n), (D.obj (b.obj (tip α))).obj (op k)
  compat : ∀ {k l : SimplexCategory} (α : k ⟶ n) (β : l ⟶ k),
    (D.obj (b.obj (tip α))).map β.op (val α) =
      (push D b (tip_le α β)).app _ (val (β ≫ α))

variable {D}

/-- Restrict a compatible family along any simplex operator. -/
@[expose] def Family.restrict {m n : SimplexCategory} {b : (nerve B).obj (op n)}
    (x : Family D b) (f : m ⟶ n) : Family D ((nerve B).map f.op b) where
  val α := x.val (α ≫ f)
  compat α β := x.compat (α ≫ f) β

variable (D)

/-- The relative nerve, with a base chain and a compatible family above it. -/
@[expose] def relNerve : SSet.{u} where
  obj n := Σ b : (nerve B).obj n, Family D b
  map f := ↾fun x ↦ ⟨(nerve B).map f x.1, x.2.restrict f.unop⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b,x⟩
    change (Sigma.mk b (x.restrict (𝟙 n.unop)) : Σ b, Family D b) = Sigma.mk b x
    congr 1
    apply Family.ext
    funext k α
    have H : ∀ γ : k ⟶ n.unop, γ = α → HEq (x.val γ) (x.val α) := by
      rintro _ rfl
      rfl
    exact eq_of_heq (H _ (Category.comp_id α))
  map_comp _ _ := rfl

/-- The projection remembers the chain in the ordinary category. -/
@[expose] def relNerveProj : relNerve D ⟶ nerve B where
  app _ := ↾fun x ↦ x.1
  naturality _ _ _ := rfl

variable {D}

/-- Read the family using a specified identification of the underlying chain. -/
@[expose] def over {n : SimplexCategory} (x : (relNerve D).obj (op n))
    {b : (nerve B).obj (op n)} (e : (relNerveProj D).app _ x = b) : Family D b :=
  e ▸ x.2

theorem over_mk {n : SimplexCategory} (x : (relNerve D).obj (op n))
    {b : (nerve B).obj (op n)} (e : (relNerveProj D).app _ x = b) :
    (⟨b, over x e⟩ : (relNerve D).obj (op n)) = x := by
  subst b
  rfl

theorem over_restrict {m n : SimplexCategory} (x : (relNerve D).obj (op n))
    {b : (nerve B).obj (op n)} (e : (relNerveProj D).app _ x = b) (f : m ⟶ n)
    (y : (relNerve D).obj (op m)) (hy : (relNerveProj D).app _ y = (nerve B).map f.op b)
    (eq : (relNerve D).map f.op x = y) :
    (over x e).restrict f = over y hy := by
  subst y b
  rfl

section Partial

variable {n : ℕ} {b : (nerve B) _⦋n⦌} {A : (Δ[n] : SSet.{u}).Subcomplex}

private theorem restrict_id_val {m k : SimplexCategory} {c : (nerve B).obj (op m)}
    (x : Family D c) (α : k ⟶ m) :
    (x.restrict α).val (𝟙 k) = x.val α := by
  have H : ∀ γ : k ⟶ m, γ = α → HEq (x.val γ) (x.val α) := by
    rintro _ rfl
    rfl
  exact eq_of_heq (H _ (Category.id_comp α))

private def faceFamily (s : (A : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = A.ι ≫ SSet.yonedaEquiv.symm b)
    {k : SimplexCategory} (α : k ⟶ ⦋n⦌)
    (h : stdSimplex.objEquiv.symm α ∈ A.obj (op k)) :
    Family D ((nerve B).map α.op b) :=
  over (s.app _ ⟨_, h⟩) (ConcreteCategory.congr_hom (congr_app e _) ⟨_, h⟩)

private theorem face_restrict (s : (A : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = A.ι ≫ SSet.yonedaEquiv.symm b)
    {k l : SimplexCategory} (α : k ⟶ ⦋n⦌)
    (h : stdSimplex.objEquiv.symm α ∈ A.obj (op k)) (β : l ⟶ k) :
    (faceFamily s e α h).restrict β =
      faceFamily s e (β ≫ α) (A.map β.op h) :=
  over_restrict _ _ _ _ _ (ConcreteCategory.congr_hom (s.naturality β.op) ⟨_, h⟩).symm

private def faceVal (s : (A : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = A.ι ≫ SSet.yonedaEquiv.symm b)
    {k : SimplexCategory} (α : k ⟶ ⦋n⦌)
    (h : stdSimplex.objEquiv.symm α ∈ A.obj (op k)) :
    (D.obj (b.obj (tip α))).obj (op k) :=
  (faceFamily s e α h).val (𝟙 k)

private theorem face_val (s : (A : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = A.ι ≫ SSet.yonedaEquiv.symm b)
    {k l : SimplexCategory} (α : k ⟶ ⦋n⦌)
    (h : stdSimplex.objEquiv.symm α ∈ A.obj (op k)) (β : l ⟶ k) :
    (faceFamily s e α h).val β = faceVal s e (β ≫ α) (A.map β.op h) := by
  exact (restrict_id_val _ _).symm.trans
    (congrArg (fun y ↦ y.val (𝟙 l)) (face_restrict s e α h β))

private theorem face_compat (s : (A : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = A.ι ≫ SSet.yonedaEquiv.symm b)
    {k l : SimplexCategory} (α : k ⟶ ⦋n⦌)
    (h : stdSimplex.objEquiv.symm α ∈ A.obj (op k)) (β : l ⟶ k) :
    (D.obj (b.obj (tip α))).map β.op (faceVal s e α h) =
      (push D b (tip_le α β)).app _ (faceVal s e (β ≫ α) (A.map β.op h)) := by
  let x := faceFamily s e α h
  exact (x.compat (𝟙 k) β).trans (congrArg ((push D b (tip_le α β)).app _)
    ((restrict_id_val x β).trans (face_val s e α h β)))

/-- Transport every face of a partial lift to the final fibre. -/
private def finalFace (s : (A : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = A.ι ≫ SSet.yonedaEquiv.symm b) :
    (A : SSet) ⟶ D.obj (b.obj (Fin.last n)) where
  app _ := ↾fun x ↦ (push D b (Fin.le_last _)).app _
    (faceVal s e (stdSimplex.objEquiv x.val) x.property)
  naturality k l β := by
    apply ConcreteCategory.hom_ext
    intro x
    let α := stdSimplex.objEquiv x.val
    have h := face_compat s e α x.property β.unop
    have hn := ConcreteCategory.congr_hom
      ((push D b (Fin.le_last (tip α))).naturality β) (faceVal s e α x.property)
    exact (ConcreteCategory.congr_hom (congr_app
      (push_comp D b (tip_le α β.unop) (Fin.le_last _)).symm l)
      (faceVal s e (β.unop ≫ α) (A.map β x.property))).trans
      ((congrArg ((push D b (Fin.le_last (tip α))).app l) h.symm).trans hn)

end Partial

section Fill

variable {n : ℕ} {b : (nerve B) _⦋n⦌} {i : Fin (n + 1)}

private theorem final_bijective (hi : i < Fin.last n)
    {k : SimplexCategory} (α : k ⟶ ⦋n⦌)
    (h : stdSimplex.objEquiv.symm α ∉ (horn.{u} n i).obj (op k))
    (l : SimplexCategoryᵒᵖ) :
    Function.Bijective ((push D b (Fin.le_last (tip α))).app l) := by
  have ht : tip α = Fin.last n := by
    apply le_antisymm (Fin.le_last _)
    by_contra hn
    apply h
    rw [mem_horn_iff]
    intro hu
    have H := (Set.eq_univ_iff_forall.mp hu) (Fin.last n)
    rcases H with ⟨j, hj⟩ | hj
    · exact hn (hj ▸ α.toOrderHom.monotone (Fin.le_last j))
    · exact hi.ne' hj
  rw [ht, push_self]
  exact Function.bijective_id

private theorem choose_val (hi : i < Fin.last n) (s : (Λ[n, i] : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = Λ[n, i].ι ≫ SSet.yonedaEquiv.symm b)
    (z : Δ[n] ⟶ D.obj (b.obj (Fin.last n))) (hz : finalFace s e = Λ[n, i].ι ≫ z)
    (k : SimplexCategory) (α : k ⟶ ⦋n⦌) :
    ∃ v : (D.obj (b.obj (tip α))).obj (op k),
      (push D b (Fin.le_last (tip α))).app _ v = z.app _ (stdSimplex.objEquiv.symm α) ∧
      ∀ h, v = faceVal s e α h := by
  by_cases h : stdSimplex.objEquiv.symm α ∈ Λ[n, i].obj (op k)
  · exact ⟨faceVal s e α h, ConcreteCategory.congr_hom (congr_app hz _) ⟨_, h⟩, fun _ ↦ rfl⟩
  obtain ⟨v,hv⟩ := (final_bijective (D := D) (b := b) hi α h (op k)).surjective
    (z.app _ (stdSimplex.objEquiv.symm α))
  exact ⟨v, hv, fun h' ↦ (h h').elim⟩

private theorem fill (hi : i < Fin.last n) (s : (Λ[n, i] : SSet) ⟶ relNerve D)
    (e : s ≫ relNerveProj D = Λ[n, i].ι ≫ SSet.yonedaEquiv.symm b)
    (z : Δ[n] ⟶ D.obj (b.obj (Fin.last n))) (hz : finalFace s e = Λ[n, i].ι ≫ z) :
    ∃ σ : Δ[n] ⟶ relNerve D, Λ[n, i].ι ≫ σ = s ∧ σ ≫ relNerveProj D = SSet.yonedaEquiv.symm b := by
  choose v hv hs using choose_val hi s e z hz
  have hc {k l : SimplexCategory} (α : k ⟶ ⦋n⦌) (β : l ⟶ k) :
      (D.obj (b.obj (tip α))).map β.op (v k α) =
        (push D b (tip_le α β)).app _ (v l (β ≫ α)) := by
    by_cases h : stdSimplex.objEquiv.symm α ∈ Λ[n, i].obj (op k)
    · rw [hs k α h, hs l (β ≫ α) (Λ[n, i].map β.op h)]
      exact face_compat s e α h β
    apply (final_bijective hi α h (op l)).injective
    exact (ConcreteCategory.congr_hom
        ((push D b (Fin.le_last (tip α))).naturality β.op) (v k α)).trans
      ((congrArg ((D.obj (b.obj (Fin.last n))).map β.op) (hv k α)).trans
      ((ConcreteCategory.congr_hom (z.naturality β.op) (stdSimplex.objEquiv.symm α)).symm.trans
      ((hv l (β ≫ α)).symm.trans (ConcreteCategory.congr_hom (congr_app
        (push_comp D b (tip_le α β) (Fin.le_last _)).symm _) (v l (β ≫ α))))))
  let x : Family D b := ⟨fun {k} ↦ v k, hc⟩
  refine ⟨SSet.yonedaEquiv.symm ⟨b, x⟩, ?_, rfl⟩
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro a
  let α := stdSimplex.objEquiv a.val
  have H : x.restrict α = faceFamily s e α a.property := by
    apply Family.ext
    funext l β
    exact (hs l (β ≫ α) (Λ[n, i].map β.op a.property)).trans
      (face_val s e α a.property β).symm
  exact (congrArg (fun t ↦ (⟨_, t⟩ : (relNerve D).obj k)) H).trans
    (over_mk (s.app _ a) _)

end Fill

/-- Inner horn lifting reduces to one inner horn in the final fibre. -/
instance relNerveInner [∀ b, Quasicategory (D.obj b)] : InnerFibration (relNerveProj D) where
  mem := by
    rintro _ _ _ ⟨i, h₀, hn⟩
    constructor
    intro s τ sq
    obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
    obtain ⟨z, hz⟩ := Quasicategory.hornFilling h₀ hn (finalFace s sq.w)
    obtain ⟨σ,hσ,hp⟩ := fill hn s sq.w z hz
    exact ⟨⟨σ,hσ,hp⟩⟩

section Transport

/-- The comparison on a simplex of the mapping simplex. Restrict in
the first fibre, then transport to the last vertex of each face. -/
@[expose] def fromFirst {n : SimplexCategory} (b : (nerve B).obj (op n))
    (x : (D.obj (b.obj 0)).obj (op n)) : Family D b where
  val α := (push D b (Fin.zero_le (tip α))).app _ ((D.obj (b.obj 0)).map α.op x)
  compat α β := by
    have h := ConcreteCategory.congr_hom ((push D b (Fin.zero_le (tip α))).naturality β.op)
      ((D.obj (b.obj 0)).map α.op x)
    refine h.symm.trans ?_
    have H := ConcreteCategory.congr_hom ((D.obj (b.obj 0)).map_comp α.op β.op) x
    exact (congrArg ((push D b (Fin.zero_le (tip α))).app _) H.symm).trans
      (ConcreteCategory.congr_hom (congr_app
        (push_comp D b (Fin.zero_le _) (tip_le α β)).symm _) ((D.obj (b.obj 0)).map (β ≫ α).op x))

theorem fromFirst_top {n : SimplexCategory} (b : (nerve B).obj (op n))
    (x : (D.obj (b.obj 0)).obj (op n)) :
    (fromFirst (D := D) b x).val (𝟙 n) =
      (push D b (Fin.zero_le (Fin.last n.len))).app _ x :=
  congrArg ((push D b (Fin.zero_le (Fin.last n.len))).app _)
    (ConcreteCategory.congr_hom ((D.obj (b.obj 0)).map_id _) x)

/-- The vertical part of an edge is an equivalence in its target fibre. -/
@[expose] def Good (x : (relNerve D) _⦋1⦌) : Prop :=
  (Edge.mk' (x.2.val (𝟙 ⦋1⦌))).IsEquivalence

private theorem good_over {x : (relNerve D) _⦋1⦌} (h : Good x)
    {b : (nerve B) _⦋1⦌} (e : (relNerveProj D).app _ x = b) :
    (Edge.mk' ((over x e).val (𝟙 ⦋1⦌))).IsEquivalence := by
  subst b
  exact h

/-- A vertical equivalence gives a coCartesian edge. The initial edge of
the transported horn is its image under a transition functor. -/
theorem coCartesian_of_good [∀ b, Quasicategory (D.obj b)]
    {x y : (relNerve D) _⦋0⦌} (f : Edge x y) (h : Good f.edge) :
    f.IsCoCartesian (relNerveProj D) := by
  refine Edge.isCoCartesian_of_hornFilling_zero _ _ fun n s τ he hτ ↦ ?_
  obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let a := horn.edge.{u} (n + 2) 0 0 1 (Fin.zero_le _) (by simp)
  have h' : Good (s.app _ a) := he.symm ▸ h
  have ht := good_over h' (b := (nerve B).map (stdSimplex.objEquiv a.val).op b)
    (ConcreteCategory.congr_hom (congr_app hτ _) a)
  obtain ⟨z, hz⟩ := Quasicategory.hornFilling_zero (finalFace s hτ)
    ((Edge.isEquivalence_mk'_edge_iff _).2
      (ht.map (push D b (Fin.le_last (tip (stdSimplex.objEquiv a.val))))))
  exact fill (i := 0) (n := n + 2) (by change 0 < n + 2; omega) s hτ z hz

private theorem vertex_ext {b : (nerve B) _⦋0⦌} {x y : Family D b}
    (h : x.val (𝟙 ⦋0⦌) = y.val (𝟙 ⦋0⦌)) : x = y := by
  apply Family.ext
  funext k α
  obtain rfl : α = SimplexCategory.const k ⦋0⦌ 0 := Subsingleton.elim _ _
  let α := SimplexCategory.const k ⦋0⦌ 0
  have H (z : Family D b) : (D.obj (b.obj 0)).map α.op (z.val (𝟙 ⦋0⦌)) = z.val α := by
    have hz := z.compat (𝟙 ⦋0⦌) α
    have g : 𝟙 (D.obj (b.obj 0)) = push D b (tip_le (𝟙 ⦋0⦌) α) := by
      exact (push_self D b 0).symm
    exact hz.trans ((ConcreteCategory.congr_hom (congr_app g.symm _) _).trans (restrict_id_val z α))
  exact (H x).symm.trans ((congrArg ((D.obj (b.obj 0)).map α.op) h).trans (H y))

private theorem lift_source (b : (nerve B) _⦋1⦌) (x : Family D ((nerve B).δ 1 b)) :
    (fromFirst (D := D) b ((D.obj (b.obj 0)).σ 0 (x.val (𝟙 ⦋0⦌)))).restrict
      (SimplexCategory.δ 1) = x := by
  apply vertex_ext
  refine (restrict_id_val _ _).trans ?_
  exact (ConcreteCategory.congr_hom (congr_app (push_self D b 0) _)
    ((D.obj (b.obj 0)).δ 1 ((D.obj (b.obj 0)).σ 0 (x.val (𝟙 ⦋0⦌))))).trans
    (SSet.δ_comp_σ_succ_apply 0 _)

/-- The relative nerve of a diagram of quasicategories is coCartesian
over the nerve of the base. The chosen lifts have degenerate vertical part. -/
instance relNerveCoCartesian [∀ b, Quasicategory (D.obj b)] :
    CoCartesianFibration (relNerveProj D) where
  exists_isCoCartesian_lift {x t} e := by
    let b := e.edge
    let a := over x e.src_eq.symm
    let v : (D.obj (b.obj 0)) _⦋0⦌ := a.val (𝟙 ⦋0⦌)
    let z := (D.obj (b.obj 0)).σ 0 v
    let w : (relNerve D) _⦋1⦌ := ⟨b, fromFirst b z⟩
    have hs : (relNerve D).δ 1 w = x :=
      (congrArg (fun r ↦ (⟨_,r⟩ : (relNerve D) _⦋0⦌)) (lift_source b a)).trans
        (over_mk x e.src_eq.symm)
    refine ⟨_, Edge.mk w hs rfl, coCartesian_of_good _ ?_, rfl⟩
    change (Edge.mk' ((fromFirst (D := D) b z).val (𝟙 ⦋1⦌))).IsEquivalence
    rw [fromFirst_top]
    exact (Edge.isEquivalence_mk'_edge_iff _).2 ((Edge.isEquivalence_id v).map _)

end Transport

section Fibres

variable (D) (b : B)

private def constantChain (n : SimplexCategoryᵒᵖ) : (nerve B).obj n :=
  (CategoryTheory.Functor.const (Fin (n.unop.len + 1))).obj b

private def constantFamily {n : SimplexCategoryᵒᵖ} (x : (D.obj b).obj n) :
    Family D (constantChain b n) where
  val α := (D.obj b).map α.op x
  compat α β := (ConcreteCategory.congr_hom ((D.obj b).map_comp α.op β.op) x).symm.trans
    (ConcreteCategory.congr_hom (congr_app (D.map_id b).symm _)
      ((D.obj b).map (β ≫ α).op x))

private theorem constantFamily_top {n : SimplexCategoryᵒᵖ}
    (x : Family D (constantChain b n)) :
    constantFamily D b (n := n) (x.val (𝟙 n.unop)) = x := by
  apply Family.ext
  funext k α
  exact (x.compat (𝟙 n.unop) α).trans
    ((ConcreteCategory.congr_hom (congr_app (D.map_id b) _)
      (x.val (α ≫ 𝟙 n.unop))).trans (restrict_id_val x α))

local notation "Fibre" => (fiber (relNerveProj D) (ComposableArrows.mk₀ b) : SSet)

private def fibreEquiv (n : SimplexCategoryᵒᵖ) :
    (D.obj b).obj n ≃ (Fibre).obj n where
  toFun x := ⟨⟨_, constantFamily D b x⟩, (mem_fiber_iff _ _ _).2 rfl⟩
  invFun y := (over y.val ((mem_fiber_iff _ _ _).1 y.property)).val (𝟙 n.unop)
  left_inv x := ConcreteCategory.congr_hom ((D.obj b).map_id n) x
  right_inv y := by
    apply Subtype.ext
    have e : (relNerveProj D).app _ y.val = constantChain b n :=
      (mem_fiber_iff _ _ _).1 y.property
    exact (congrArg (fun z ↦ (⟨_, z⟩ : (relNerve D).obj n))
      (constantFamily_top D b (over y.val e))).trans (over_mk y.val e)

/-- The strict fibre is isomorphic to the given simplicial set, even
before assuming that the values are quasicategories. -/
def relNerveFibreIso : D.obj b ≅ Fibre :=
  NatIso.ofComponents (fun n ↦ (fibreEquiv D b n).toIso) (by
    intro k l f
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply congrArg (fun z ↦ (⟨constantChain b l, z⟩ : (relNerve D).obj l))
    apply Family.ext
    funext m α
    exact (ConcreteCategory.congr_hom ((D.obj b).map_comp f α.op) x).symm)

/-- The fibre inclusion is characterized by the restrictions of the original simplex. -/
theorem fibre_inclusion_eq {n : SimplexCategoryᵒᵖ} (x : (D.obj b).obj n)
    (y : Family D ((CategoryTheory.Functor.const (Fin (n.unop.len + 1))).obj b :
      (nerve B).obj n))
    (h : ∀ (k : SimplexCategory) (α : k ⟶ n.unop), (D.obj b).map α.op x = y.val α) :
    ((relNerveFibreIso D b).hom ≫ (fiber (relNerveProj D) (ComposableArrows.mk₀ b)).ι).app _ x =
      ⟨_,y⟩ := by
  have e : constantFamily D b x = y := by
    apply Family.ext
    funext k α
    exact h k α
  exact congrArg (fun z ↦ (⟨constantChain b n, z⟩ : (relNerve D).obj n)) e

end Fibres

end Masullo.Complete.EInfinity.RelativeNerve
