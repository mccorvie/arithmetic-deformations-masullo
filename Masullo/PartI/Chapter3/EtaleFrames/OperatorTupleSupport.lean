module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Ring

/-!
# Support of tuples indexing Čech intersections

Paper: Complete I.3.5.3.1, pp. 102–103. For a finite affine cover, an intersection
depends only on the set of labels in the tuple. We compare each tuple with the
increasing enumeration of this set by concatenating the two tuples.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TupleSupport

open CategoryTheory Opposite
open scoped Simplicial

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Tuples of cover indices, with simplicial
operators acting by precomposition. -/
@[expose] def labels (ι : Type) : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := Fin (n.unop.len + 1) → ι
  map f := TypeCat.ofHom fun x => x ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

section TupleMaps

variable {ι : Type} {X Y : (labels ι).Elementsᵒᵖ}

private def entry (X : (labels ι).Elementsᵒᵖ) : Fin (X.unop.obj.unop.len + 1) → ι :=
  X.unop.val

private def index (f : X ⟶ Y) :
    Fin (X.unop.obj.unop.len + 1) →o Fin (Y.unop.obj.unop.len + 1) :=
  f.unop.hom.unop.toOrderHom

private lemma entry_index (f : X ⟶ Y) (i) : entry Y (index f i) = entry X i :=
  congrFun (show entry Y ∘ index f = entry X from f.unop.map_val) i

private def tuple {n : ℕ} (v : Fin (n + 1) → ι) : (labels ι).Elementsᵒᵖ :=
  op ((labels ι).elementsMk (op ⦋n⦌) v)

private def arrow (u : Fin (X.unop.obj.unop.len + 1) →o Fin (Y.unop.obj.unop.len + 1))
    (h : ∀ i, entry Y (u i) = entry X i) : X ⟶ Y :=
  (Functor.Elements.homMk (x := Y.unop) (y := X.unop)
    (Quiver.Hom.op (SimplexCategory.Hom.mk u)) (funext h)).op

private lemma arrow_ext {f g : X ⟶ Y} (h : ∀ i, index f i = index g i) : f = g :=
  Quiver.Hom.unop_inj (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))))

end TupleMaps

/-- Paper: Complete I.3.5.3.1, pp. 102–103. Forget the order and repetitions of
the labels in a tuple, with morphisms inducing inclusions of supports. -/
@[expose] def support (ι : Type) : (labels ι).Elementsᵒᵖ ⥤ {s : Set ι // s.Nonempty} where
  obj X := ⟨Set.range X.unop.val, Set.range_nonempty _⟩
  map {X Y} f := homOfLE (by
    rintro _ ⟨i, rfl⟩
    exact ⟨index f i, entry_index f i⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

section Enumeration

open scoped Classical

variable {ι : Type} [Fintype ι] [LinearOrder ι]

private def enumerate (s : {t : Set ι // t.Nonempty}) :
    Fin (Fintype.card s.val - 1 + 1) ≃o s.val :=
  Fintype.orderIsoFinOfCardEq _ (by
    have : Nonempty s.val := s.property.to_subtype
    exact (Nat.sub_add_cancel Fintype.card_pos).symm)

private def sorted (s : {t : Set ι // t.Nonempty}) : (labels ι).Elementsᵒᵖ :=
  tuple fun i => (enumerate s i).val

private def sortedMap {s t : {u : Set ι // u.Nonempty}} (f : s ⟶ t) :
    sorted s ⟶ sorted t :=
  let inc : s.val →o t.val := ⟨Set.inclusion (leOfHom f), fun _ _ h => h⟩
  let u : Fin (Fintype.card s.val - 1 + 1) →o Fin (Fintype.card t.val - 1 + 1) :=
    ⟨fun i => (enumerate t).symm (inc (enumerate s i)),
      (enumerate t).symm.monotone.comp (inc.monotone.comp (enumerate s).monotone)⟩
  arrow u
    (fun i => congrArg Subtype.val ((enumerate t).apply_symm_apply (inc (enumerate s i))))

-- A label occurs at most once in the target, so any two arrows into it agree.
private lemma sorted_ext {X : (labels ι).Elementsᵒᵖ} {s : {t : Set ι // t.Nonempty}}
    (f g : X ⟶ sorted s) : f = g := by
  apply arrow_ext
  intro i
  exact (enumerate s).injective (Subtype.ext ((entry_index f i).trans (entry_index g i).symm))

private def listing (ι : Type) [Fintype ι] [LinearOrder ι] :
    {t : Set ι // t.Nonempty} ⥤ (labels ι).Elementsᵒᵖ where
  obj := sorted
  map := sortedMap
  map_id _ := sorted_ext _ _
  map_comp _ _ := sorted_ext _ _

private lemma support_listing (s : {t : Set ι // t.Nonempty}) :
    (support ι).obj ((listing ι).obj s) = s := by
  apply Subtype.ext
  refine Set.ext fun x => ⟨?_, fun h => ?_⟩
  · rintro ⟨i, rfl⟩
    exact (enumerate s i).property
  · exact ⟨(enumerate s).symm ⟨x, h⟩,
      congrArg Subtype.val ((enumerate s).apply_symm_apply ⟨x, h⟩)⟩

end Enumeration

section Concatenation

private def blocks {m n p q : ℕ} (f : Fin m →o Fin p) (g : Fin n →o Fin q) :
    Fin (m + n) →o Fin (p + q) where
  toFun := Fin.append (fun i => Fin.castAdd q (f i)) (fun i => Fin.natAdd p (g i))
  monotone' := by
    intro i j h
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Fin.le_def, Fin.val_castAdd,
        Fin.val_natAdd, Nat.add_le_add_iff_left] at h ⊢
    · exact f.monotone h
    · omega
    · omega
    · exact g.monotone h

private lemma blocks_left {m n p q : ℕ} (f : Fin m →o Fin p) (g : Fin n →o Fin q) (i) :
    blocks f g (Fin.castAdd n i) = Fin.castAdd q (f i) :=
  Fin.append_left (fun j => Fin.castAdd q (f j)) (fun j => Fin.natAdd p (g j)) i

private lemma blocks_right {m n p q : ℕ} (f : Fin m →o Fin p) (g : Fin n →o Fin q) (i) :
    blocks f g (Fin.natAdd m i) = Fin.natAdd p (g i) :=
  Fin.append_right (fun j => Fin.castAdd q (f j)) (fun j => Fin.natAdd p (g j)) i

variable {ι : Type} {X Y U V : (labels ι).Elementsᵒᵖ}

private def concat (X Y : (labels ι).Elementsᵒᵖ) : (labels ι).Elementsᵒᵖ :=
  let v := Fin.append (entry X) (entry Y)
  tuple (n := X.unop.obj.unop.len + 1 + Y.unop.obj.unop.len) v

private def left (X Y : (labels ι).Elementsᵒᵖ) : X ⟶ concat X Y :=
  arrow (Fin.castAddOrderEmb (Y.unop.obj.unop.len + 1)).toOrderHom
    (Fin.append_left (entry X) (entry Y))

private def right (X Y : (labels ι).Elementsᵒᵖ) : Y ⟶ concat X Y :=
  arrow (Fin.natAddOrderEmb (X.unop.obj.unop.len + 1)).toOrderHom
    (Fin.append_right (entry X) (entry Y))

private def concatMap (f : X ⟶ U) (g : Y ⟶ V) : concat X Y ⟶ concat U V :=
  let u := blocks (index f) (index g)
  arrow u (by
    intro i
    change Fin.append (entry U) (entry V) (blocks (index f) (index g) i) =
      Fin.append (entry X) (entry Y) i
    cases i using Fin.addCases (m := X.unop.obj.unop.len + 1) (n := Y.unop.obj.unop.len + 1) <;>
      simp only [blocks_left, blocks_right, Fin.append_left, Fin.append_right, entry_index])

private lemma left_naturality (f : X ⟶ U) (g : Y ⟶ V) :
    f ≫ left U V = left X Y ≫ concatMap f g :=
  arrow_ext fun i => (blocks_left (index f) (index g) i).symm

private lemma right_naturality (f : X ⟶ U) (g : Y ⟶ V) :
    g ≫ right U V = right X Y ≫ concatMap f g :=
  arrow_ext fun i => (blocks_right (index f) (index g) i).symm

-- Equality can be tested separately on the positions in the two blocks.
private lemma concat_ext {f g : concat X Y ⟶ U}
    (hl : left X Y ≫ f = left X Y ≫ g) (hr : right X Y ≫ f = right X Y ≫ g) :
    f = g := by
  apply arrow_ext
  intro i
  cases i using Fin.addCases (m := X.unop.obj.unop.len + 1) (n := Y.unop.obj.unop.len + 1) with
  | left j => exact congrArg (fun k => index k j) hl
  | right j => exact congrArg (fun k => index k j) hr

private lemma support_concat (h : (support ι).obj Y = (support ι).obj X) :
    (support ι).obj (concat X Y) = (support ι).obj X := by
  refine le_antisymm ?_ (leOfHom ((support ι).map (left X Y)))
  rintro _ ⟨i, rfl⟩
  cases i using Fin.addCases (m := X.unop.obj.unop.len + 1) (n := Y.unop.obj.unop.len + 1) with
  | left j => exact ⟨j, (Fin.append_left (entry X) (entry Y) j).symm⟩
  | right j =>
    rw [← h]
    exact ⟨j, (Fin.append_right (entry X) (entry Y) j).symm⟩

variable (F : (labels ι).Elementsᵒᵖ ⥤ (labels ι).Elementsᵒᵖ)

private def extend : (labels ι).Elementsᵒᵖ ⥤ (labels ι).Elementsᵒᵖ where
  obj X := concat X (F.obj X)
  map f := concatMap f (F.map f)
  map_id X := by
    apply concat_ext
    · rw [← left_naturality, Category.id_comp, Category.comp_id]
    · rw [← right_naturality, F.map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply concat_ext
    · rw [← left_naturality, ← Category.assoc, ← left_naturality, Category.assoc,
        Category.assoc, ← left_naturality]
    · rw [← right_naturality, ← Category.assoc, ← right_naturality, Category.assoc,
        ← right_naturality, F.map_comp, Category.assoc]

private def original : 𝟭 _ ⟶ extend F where
  app X := left X (F.obj X)
  naturality _ _ f := left_naturality f (F.map f)

private def extra : F ⟶ extend F where
  app X := right X (F.obj X)
  naturality _ _ f := right_naturality f (F.map f)

end Concatenation

/-- Paper: Complete I.3.5.3.1, pp. 102–103. For a finite index set, support admits
a section up to natural isomorphism. Each tuple and the chosen enumeration of its
support map naturally to their concatenation, preserving support on both sides. -/
theorem retraction (ι : Type) [Finite ι] :
    ∃ (s : {t : Set ι // t.Nonempty} ⥤ (labels ι).Elementsᵒᵖ)
      (e : s ⋙ support ι ≅ 𝟭 _)
      (m : (labels ι).Elementsᵒᵖ ⥤ (labels ι).Elementsᵒᵖ)
      (a : 𝟭 _ ⟶ m) (b : support ι ⋙ s ⟶ m),
      (∀ j, IsIso ((support ι).map (a.app j))) ∧ ∀ j, IsIso ((support ι).map (b.app j)) := by
  let _ := Fintype.ofFinite ι
  let _ := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let F := support ι ⋙ listing ι
  have h (j) : (support ι).obj (F.obj j) = (support ι).obj j := support_listing _
  refine ⟨listing ι, NatIso.ofComponents (fun s => eqToIso (support_listing s))
    (fun _ => Subsingleton.elim _ _), extend F, original F, extra F, ?_, ?_⟩
  · exact fun j => (PartialOrder.isIso_iff_eq _).mpr (support_concat (h j)).symm
  · exact fun j => (PartialOrder.isIso_iff_eq _).mpr ((h j).trans (support_concat (h j)).symm)

end Masullo.Complete.EInfinity.TupleSupport
