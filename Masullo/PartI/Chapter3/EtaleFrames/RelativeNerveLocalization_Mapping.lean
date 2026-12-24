module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveLocalization_Nerve
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Hinich's mapping simplex

Paper: HinichDK, §§2.2.4–2.2.5, p. 20. Use the first vertex description
and prove the colimit presentation (38) by its mapping-out property.
The copies of standard simplices are the final faces of the base simplex.
-/

public section

namespace Masullo.Complete.EInfinity.RelativeNerve

open CategoryTheory SSet Opposite MonoidalCategory
open scoped Simplicial

universe u
section Diagram


variable {B : Type u} [Category.{u} B] {F G : B ⥤ SSet.{u}}

/-- Functoriality of the relative nerve in strict maps of diagrams. -/
@[expose] def relMap (q : F ⟶ G) : relNerve F ⟶ relNerve G where
  app _ := ↾fun x ↦ ⟨x.1, {
    val := fun α ↦ (q.app (x.1.obj (tip α))).app _ (x.2.val α)
    compat := by
      intro k l α β
      exact (ConcreteCategory.congr_hom ((q.app _).naturality β.op) (x.2.val α)).symm.trans
        ((congrArg ((q.app (x.1.obj (tip α))).app _) (x.2.compat α β)).trans
          (ConcreteCategory.congr_hom (congr_app
            (q.naturality (x.1.map (homOfLE (tip_le α β)))) _) (x.2.val (β ≫ α)))) }⟩
  naturality _ _ _ := rfl

theorem relMap_over (q : F ⟶ G) : relMap q ≫ relNerveProj G = relNerveProj F := rfl

end Diagram

variable {B : Type u} [Category.{u} B] (F : B ⥤ SSet.{u}) {n : ℕ}
  (b : (nerve B) _⦋n⦌)

namespace Mapping

/-- First vertex of a simplex in the base. -/
@[expose] def first {k : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj k) : Fin (n + 1) :=
  (stdSimplex.objEquiv a).toOrderHom 0

theorem first_le {k l : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj k) (f : k ⟶ l) :
    first a ≤ first (Δ[n].map f a) :=
  (stdSimplex.objEquiv a).toOrderHom.monotone (Fin.zero_le _)

/-- Restrict an indexed simplex, transporting when the first vertex changes. -/
@[expose] def restrict {k l : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj k)
    (x : (F.obj (b.obj (first a))).obj k) (f : k ⟶ l) :
    (F.obj (b.obj (first (Δ[n].map f a)))).obj l :=
  (push F b (first_le a f)).app _ ((F.obj (b.obj (first a))).map f x)

theorem restrict_id {k : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj k)
    (x : (F.obj (b.obj (first a))).obj k) : restrict F b a x (𝟙 k) = x :=
  (ConcreteCategory.congr_hom (congr_app (push_self F b (first a)) _)
    ((F.obj (b.obj (first a))).map (𝟙 k) x)).trans
    (ConcreteCategory.congr_hom ((F.obj (b.obj (first a))).map_id k) x)

theorem restrict_comp {k l j : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj k)
    (x : (F.obj (b.obj (first a))).obj k) (f : k ⟶ l) (g : l ⟶ j) :
    restrict F b a x (f ≫ g) = restrict F b (Δ[n].map f a) (restrict F b a x f) g := by
  let h := first_le a f
  let h' := first_le (Δ[n].map f a) g
  let X := F.obj (b.obj (first a))
  exact (ConcreteCategory.congr_hom (congr_app (push_comp F b h h').symm j)
    (X.map (f ≫ g) x)).trans (congrArg ((push F b h').app j)
      ((congrArg ((push F b h).app j) (ConcreteCategory.congr_hom (X.map_comp f g) x)).trans
        (ConcreteCategory.congr_hom ((push F b h).naturality g) (X.map f x))))

end Mapping

open Mapping

/-- Paper: HinichDK, §2.2.4, p. 20. A simplex over `a` is a simplex of
the fibre at the first vertex of `a`. -/
@[expose] def mappingSimplex : SSet.{u} where
  obj k := Σ a : (Δ[n] : SSet.{u}).obj k, (F.obj (b.obj (first a))).obj k
  map f := ↾fun x ↦ ⟨Δ[n].map f x.1, restrict F b x.1 x.2 f⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a,x⟩
    exact Sigma.ext (ConcreteCategory.congr_hom (Δ[n].map_id _) a) (heq_of_eq (restrict_id F b a x))
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a,x⟩
    exact Sigma.ext (ConcreteCategory.congr_hom (Δ[n].map_comp f g) a)
      (heq_of_eq (restrict_comp F b a x f g))

/-- Projection to the indexing simplex. -/
@[expose] def mappingProj : mappingSimplex F b ⟶ Δ[n] where
  app _ := ↾fun x ↦ x.1
  naturality _ _ _ := rfl

namespace Mapping

private theorem compare_nat {k l : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj k)
    (x : (F.obj (b.obj (first a))).obj k) (f : k ⟶ l) :
    fromFirst (D := F) ((nerve B).map (stdSimplex.objEquiv (Δ[n].map f a)).op b)
      (restrict F b a x f) =
    (fromFirst (D := F) ((nerve B).map (stdSimplex.objEquiv a).op b) x).restrict f.unop := by
  apply Family.ext
  funext j α
  let h := first_le a f
  let t := (stdSimplex.objEquiv a).toOrderHom (f.unop.toOrderHom (tip α))
  have g : first (Δ[n].map f a) ≤ t :=
    (stdSimplex.objEquiv a).toOrderHom.monotone (f.unop.toOrderHom.monotone (Fin.zero_le _))
  let X := F.obj (b.obj (first a))
  exact (congrArg ((push F b g).app (op j))
    (ConcreteCategory.congr_hom ((push F b h).naturality α.op) (X.map f x)).symm).trans
    ((ConcreteCategory.congr_hom (congr_app (push_comp F b h g) _) (X.map α.op (X.map f x))).trans
      (congrArg ((push F b (h.trans g)).app _)
        (ConcreteCategory.congr_hom (X.map_comp f α.op) x).symm))

end Mapping

/-- Comparison over the indexing simplex. Each face is transported
from its first vertex to its own last vertex. -/
@[expose] def mappingComparison : mappingSimplex F b ⟶ relNerve F where
  app _ := ↾fun x ↦ ⟨(nerve B).map (stdSimplex.objEquiv x.1).op b, fromFirst _ x.2⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (Sigma.mk _) (Mapping.compare_nat F b x.1 x.2 f)

theorem mappingComparison_over :
    mappingComparison F b ≫ relNerveProj F = mappingProj F b ≫ SSet.yonedaEquiv.symm b := rfl

namespace Mapping

/-- The final face spanned by `i,…,n`. -/
@[expose] def tail (i : Fin (n + 1)) : (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face (Finset.Ici i)

theorem mem_tail (i : Fin (n + 1)) {k : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj k) :
    a ∈ (tail i).obj k ↔ i ≤ first a := by
  obtain ⟨⟨k⟩⟩ := k
  rw [tail, stdSimplex.mem_face_iff]
  exact ⟨fun h ↦ Finset.mem_Ici.mp (h 0), fun h j ↦ Finset.mem_Ici.mpr
    (h.trans ((stdSimplex.objEquiv a).toOrderHom.monotone (Fin.zero_le j)))⟩

/-- The final face is the standard simplex of dimension `n-i`. -/
noncomputable def tailIso (i : Fin (n + 1)) :
    Δ[n - i.val] ≅ (tail i : SSet.{u}) :=
  stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy _ _
    ((Finset.Ici i).orderIsoOfFin (by rw [Fin.card_Ici]; omega)))

variable {i j : Fin (n + 1)}

/-- Inclusion of a later final face. For consecutive indices it omits vertex zero. -/
@[expose] def inc (h : i ≤ j) : (tail j : SSet.{u}) ⟶ tail i :=
  Subcomplex.homOfLE (by
    intro k a ha
    exact (mem_tail i a).2 (h.trans ((mem_tail j a).1 ha)))

instance incMono (h : i ≤ j) : Mono (inc.{u} h) := by
  unfold inc
  infer_instance

/-- The prism based at vertex `i`. -/
@[expose] def prism (i : Fin (n + 1)) :
    F.obj (b.obj i) ⊗ (tail i : SSet) ⟶ mappingSimplex F b where
  app _ := ↾fun x ↦ ⟨x.2.val, (push F b ((mem_tail i x.2.val).1 x.2.property)).app _ x.1⟩
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, a, ha⟩
    let h := (mem_tail i a).1 ha
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (ConcreteCategory.congr_hom (congr_app (push_comp F b h (first_le a f)).symm l)
        ((F.obj (b.obj i)).map f x)).trans
      (congrArg ((push F b (first_le a f)).app l)
        (ConcreteCategory.congr_hom ((push F b h).naturality f) x))

/-- The prism inclusions agree on all gluing faces. -/
theorem prism_glue (h : i ≤ j) :
    F.obj (b.obj i) ◁ inc h ≫ prism F b i =
      push F b h ▷ (tail j : SSet) ≫ prism F b j := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨x, a, ha⟩
  have e := ConcreteCategory.congr_hom (congr_app (push_comp F b h ((mem_tail j a).1 ha)).symm k) x
  exact Sigma.ext rfl (heq_of_eq e)

variable {F b} {Z : SSet.{u}}

/-- A cocone on the prisms, with the relations for composite inclusions
as well as for adjacent ones. -/
structure Gluing (F : B ⥤ SSet.{u}) (b : (nerve B) _⦋n⦌) (Z : SSet.{u}) where
  leg : ∀ i, F.obj (b.obj i) ⊗ (tail i : SSet) ⟶ Z
  glue : ∀ {i j} (h : i ≤ j), F.obj (b.obj i) ◁ inc h ≫ leg i =
    push F b h ▷ (tail j : SSet) ≫ leg j

private theorem at_simplex {X Y : SSet.{u}} {f g : X ⟶ Y} (e : f = g)
    (k : SimplexCategoryᵒᵖ) (x : X.obj k) : f.app k x = g.app k x :=
  ConcreteCategory.congr_hom (congr_app e k) x

/-- Descend by using the prism indexed by the first vertex. -/
@[expose] def Gluing.desc (G : Gluing F b Z) : mappingSimplex F b ⟶ Z where
  app k := ↾fun x ↦ (G.leg (first x.1)).app k
    (x.2, ⟨x.1, (mem_tail _ _).2 le_rfl⟩)
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a,x⟩
    let a' := Δ[n].map f a
    let v : (tail (first a') : SSet).obj l := ⟨a', (mem_tail _ _).2 le_rfl⟩
    let p : (F.obj (b.obj (first a)) ⊗ (tail (first a) : SSet)).obj k :=
      (x, ⟨a, (mem_tail _ _).2 le_rfl⟩)
    exact (at_simplex (G.glue (first_le a f)) l
      ((F.obj (b.obj (first a))).map f x, v)).symm.trans
      (ConcreteCategory.congr_hom ((G.leg (first a)).naturality f) p)

theorem Gluing.fac (G : Gluing F b Z) (i : Fin (n + 1)) :
    prism F b i ≫ G.desc = G.leg i := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨x,a,ha⟩
  exact (at_simplex (G.glue ((mem_tail i a).1 ha)) k
    (x, ⟨a, (mem_tail _ _).2 le_rfl⟩)).symm

theorem hom_ext {f g : mappingSimplex F b ⟶ Z}
    (h : ∀ i, prism F b i ≫ f = prism F b i ≫ g) : f = g := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨a,x⟩
  let v : (tail (first a) : SSet).obj k := ⟨a,(mem_tail _ _).2 le_rfl⟩
  have h₀ := ConcreteCategory.congr_hom (congr_app (push_self F b (first a)) k) x
  have e : (prism F b (first a)).app k (x,v) = ⟨a,x⟩ :=
    Sigma.ext rfl (heq_of_eq h₀)
  exact (congrArg (f.app k) e.symm).trans
    ((at_simplex (h (first a)) k (x,v)).trans (congrArg (g.app k) e))

/-- Paper: HinichDK, Lemma 2.2.5, p. 20, (38). The mapping simplex
satisfies the colimit universal property of the diagram of prisms. -/
theorem existsUnique_desc (G : Gluing F b Z) :
    ∃! f : mappingSimplex F b ⟶ Z, ∀ i, prism F b i ≫ f = G.leg i :=
  ⟨G.desc, G.fac, fun _ h ↦ hom_ext fun i ↦ (h i).trans (G.fac i).symm⟩

variable {G : B ⥤ SSet.{u}} (b)

/-- Strict action of a map of diagrams on their mapping simplices. -/
@[expose] def map (q : F ⟶ G) : mappingSimplex F b ⟶ mappingSimplex G b where
  app _ := ↾fun x ↦ ⟨x.1, (q.app (b.obj (first x.1))).app _ x.2⟩
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a,x⟩
    have e := at_simplex (q.naturality (b.map (homOfLE (first_le a f)))) l
      ((F.obj (b.obj (first a))).map f x)
    have e' := ConcreteCategory.congr_hom ((q.app (b.obj (first a))).naturality f) x
    exact Sigma.ext rfl (heq_of_eq (e.trans (congrArg ((push G b (first_le a f)).app l) e')))

theorem prism_map (q : F ⟶ G) (i : Fin (n + 1)) :
    prism F b i ≫ map b q = q.app (b.obj i) ▷ (tail i : SSet) ≫ prism G b i := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨x,a,ha⟩
  have e := at_simplex (q.naturality (b.map (homOfLE ((mem_tail i a).1 ha)))) k x
  exact Sigma.ext rfl (heq_of_eq e)

/-- The comparison to the relative nerve is natural in the diagram. -/
theorem map_comparison (q : F ⟶ G) :
    map b q ≫ mappingComparison G b = mappingComparison F b ≫ relMap q := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨a,x⟩
  apply congrArg (fun z ↦ (⟨(nerve B).map (stdSimplex.objEquiv a).op b, z⟩ :
    (relNerve G).obj k))
  apply Family.ext
  funext l α
  let t := (stdSimplex.objEquiv a).toOrderHom (tip α)
  have h : first a ≤ t := (stdSimplex.objEquiv a).toOrderHom.monotone (Fin.zero_le _)
  exact (congrArg ((push G b h).app (op l))
    (ConcreteCategory.congr_hom ((q.app (b.obj (first a))).naturality α.op) x).symm).trans
    (at_simplex (q.naturality (b.map (homOfLE h))) _ ((F.obj (b.obj (first a))).map α.op x)).symm

/-- Checking the adjacent gluing conditions suffices for all overlaps. -/
theorem glue_of_adjacent (g : ∀ i, F.obj (b.obj i) ⊗ (tail i : SSet) ⟶ Z)
    (hg : ∀ i : Fin n, F.obj (b.obj i.castSucc) ◁ inc (Fin.castSucc_lt_succ (i := i)).le ≫
      g i.castSucc = push F b Fin.castSucc_lt_succ.le ▷ (tail i.succ : SSet) ≫ g i.succ)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    F.obj (b.obj i) ◁ inc h ≫ g i = push F b h ▷ (tail j : SSet) ≫ g j := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le i)
    rw [push_self]
    change _ ◁ 𝟙 _ ≫ _ = _
    rw [whiskerLeft_id, id_whiskerRight]
  | succ j ih =>
    rcases h.eq_or_lt with rfl | ht
    · rw [push_self]
      change _ ◁ 𝟙 _ ≫ _ = _
      rw [whiskerLeft_id, id_whiskerRight]
    have h₀ := Fin.le_castSucc_iff.mpr ht
    have h₁ := (Fin.castSucc_lt_succ (i := j)).le
    have he : inc.{u} h = inc h₁ ≫ inc h₀ := rfl
    rw [he, whiskerLeft_comp_assoc, ih h₀, whisker_exchange_assoc, hg,
      ← comp_whiskerRight_assoc, push_comp]

end Mapping

end Masullo.Complete.EInfinity.RelativeNerve
