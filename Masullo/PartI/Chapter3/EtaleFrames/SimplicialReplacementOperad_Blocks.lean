module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Append
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Coordinates
public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Gather

/-! # Simultaneous evaluation of the blocks of a substitution -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.InjectionBar

open CategoryTheory Limits MonoidalCategory HomologicalComplex Opposite SimplicialShuffle
  BarrattEccles Equiv Element Masullo.ADII.Higher
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}} (A : ChainAlgebra R) {r m n : ℕ}
local notation "Ch" => CochainComplex (ModuleCat R) ℤ
local notation "Sm" => SimplicialObject Ch
local notation "T" => simplicialTotal R
local notation "P" D:max => parameters R (E D)
local notation "H" D:max => Homogeneous (BarrattEccles.N R D)
local notation "G" i:max => Perm (Fin i)
local notation "X" => replacement A
local notation "L" => Element (R := R) (Functor.obj (realization R) A)
local notation "Pow" Y:max i:max => many (fun _ : Fin i ↦ Y)

variable {s : SimplexCategoryᵒᵖ}

/-- Evaluate an operation on homogeneous arguments. -/
@[expose] def evaluate (a : H (G n)) (x : Fin n → L) : L :=
  (mix T (realizeWord R a) (batch T X x)).map ((T).map (simplicialAction A n))

/-- The same evaluation directly on the tensor in the source of the dg map. -/
theorem evaluate_eq (a : H (G n)) (x : Fin n → L) :
    evaluate A a x =
      ((Element.mk (-↑a.deg)
        (((BarrattEccles.N R (G n)).extendXIso ComplexShape.embeddingDownNat
          (ComplexShape.embeddingDownNat_f a.deg)).inv a.val) : Element (R := R) (beCochains R n)).pair
            (Element.pack x) |>.map (dgAction A n)) := by
  erw [dgAction, realizeOperation, Element.map_comp, Element.tensor]
  rfl

theorem atom_join {D D' D'' : Type} (f : D × D' → D'')
    (x : (E D).obj s) (y : (E D').obj s) :
    ((atom R _ x).pair (atom R _ y)).map ((joinWord R f).app s) =
      atom R _ ((EMap f).app s (zipWord D D' x y)) := by
  rw [atom, atom, ← Element.tensor, ← Element.map_comp, joinWord_ι, Element.map_comp, map_left]
  rfl

theorem atom_action (a : (E (G n)).obj s) (x : Fin n → Element (R := R) (row A s.unop)) :
    ((atom R _ a).pair (Element.pack x)).map ((simplicialAction A n).app s) =
      (Element.pack x).map (rowAction A a) := by
  let y := Element.pack x
  have h : (atom R _ a).pair y = ((Element.one R).pair y).map (parameter R _ a ▷ _) := by
    rw [← tensorHom_id, Element.tensor, Element.map_id]
    rfl
  erw [h, ← Element.map_comp, parameterRow_ι, Element.map_comp, map_left]
  rfl

/-- Projection of a word of tuples to its i-th component. -/
@[expose] def componentWord {k : Fin r → ℕ} (w : (E ((∀ i, G (k i)))).obj s) (i : Fin r) :
    (E (G (k i))).obj s := (EMap fun d : (∀ i, G (k i)) ↦ d i).app s w

/-- The products of the generators in each inner block. -/
@[expose] def evaluateRows {k : Fin r → ℕ} (w : (E ((∀ i, G (k i)))).obj s)
    (x : ∀ i, Fin (k i) → Input A s.unop) (i : Fin r) : Element (R := R) (row A s.unop) :=
  (Element.pack fun j ↦ (x i j).elem).map (rowAction A (componentWord w i))

/-- On every row, generators have two presentations. One lists the
word and all leaves, and one evaluates the separate inner operations. -/
structure Blocks (k : Fin r → ℕ) (m : ℕ) where
  obj : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ)
  flat : obj ⟶ P ((∀ i, G (k i))) ⊗ power X m
  products : obj ⟶ power X r
  generators (s : SimplexCategoryᵒᵖ) :
    ∃ (I : Type) (u : I → Element (R := R) (obj.obj s)), Generates u ∧
      ∀ i, ∃ (w : (E ((∀ i, G (k i)))).obj s) (x : ∀ j, Fin (k j) → Input A s.unop)
        (z : Fin m → Input A s.unop), leaves k x = List.ofFn z ∧
          (u i).map (flat.app s) = (atom R _ w).pair (Element.pack fun j ↦ (z j).elem) ∧
          (u i).map (products.app s) = Element.pack (evaluateRows A w x)

section

variable {W Y Z V D D' D'' : CochainComplex (ModuleCat.{0} R) ℤ}

private lemma flatten_row (w : Element W) (x : Element Y) (t : Element V)
    (y : Element Z) {U : CochainComplex (ModuleCat.{0} R) ℤ} (z : Element U)
    (f : V ⟶ Z ⊗ U) (g : W ⊗ Z ⟶ D) (h : Y ⊗ U ⟶ D')
    (e : t.map f = y.pair z) (a : y.deg = 0) :
    ((w.pair x).pair t).map ((𝟙 _ ⊗ₘ f) ≫ tensorμ W Y Z U ≫ (g ⊗ₘ h)) =
      ((w.pair y).map g).pair ((x.pair z).map h) := by
  rw [Element.map_comp, Element.tensor, Element.map_id, e, Element.map_comp,
    Element.interchange, a, mul_zero, Int.negOnePow_zero, Element.sign_one, Element.tensor]

end

section

variable (k : Fin (r+1) → ℕ)
local notation "tailK" => (fun i : Fin r ↦ k i.succ)
local notation "J" => joinWord R (Fin.consEquiv (fun i ↦ G (k i)))

private def combineWord (v : (E (G (k 0))).obj s) (w : (E ((∀ i : Fin r, G (k i.succ)))).obj s) :
    (E ((∀ i, G (k i)))).obj s :=
  (EMap (Fin.consEquiv (fun i ↦ G (k i)))).app s (zipWord _ _ v w)

private theorem products_cons (v : (E (G (k 0))).obj s) (w : (E ((∀ i : Fin r, G (k i.succ)))).obj s)
    (u : Fin (k 0) → Input A s.unop) (x : ∀ i : Fin r, Fin (k i.succ) → Input A s.unop) :
    Element.pack (evaluateRows A (combineWord k v w) (Fin.cons u x)) =
      ((Element.pack fun j ↦ (u j).elem).map (rowAction A v)).pair
        (Element.pack (evaluateRows A w x)) := by
  erw [Element.pack]
  rfl

private def flattenMap (a : Append T X (k 0) n m) (B : Blocks A tailK n) :
    (P (G (k 0)) ⊗ power X (k 0)) ⊗ B.obj ⟶ P ((∀ i, G (k i))) ⊗ power X m :=
  (𝟙 _ ⊗ₘ B.flat) ≫ tensorμ _ _ _ _ ≫ (J ⊗ₘ a.app)

private theorem map_three {D V : Type} {l n m : ℕ} (f : D → V) {a : Fin l → D}
    {b : Fin n → D} {d : Fin m → D} (e : List.ofFn a ++ List.ofFn b = List.ofFn d) :
    List.ofFn (fun j ↦ f (a j)) ++ List.ofFn (fun j ↦ f (b j)) = List.ofFn (fun j ↦ f (d j)) := by
  simpa only [List.map_append, List.ofFn_eq_map, List.map_map, Function.comp_def] using
    congrArg (List.map f) e

private def prependOp {D : Type*} [Category* D] [MonoidalCategory D]
    {S U V : SimplicialObject D} (f : U ⟶ S) (g : V ⟶ power S r) :
    U ⊗ V ⟶ power S (r+1) := f ⊗ₘ g

private theorem flattenMap_gen (a : Append T X (k 0) n m) (B : Blocks A tailK n)
    (v : (E (G (k 0))).obj s) (u : Fin (k 0) → Input A s.unop)
    (t : Element (R := R) (B.obj.obj s)) (w : (E ((∀ i : Fin r, G (k i.succ)))).obj s)
    (y : Fin n → Input A s.unop) (z : Fin m → Input A s.unop)
    (h : t.map (B.flat.app s) = (atom R _ w).pair (Element.pack fun j ↦ (y j).elem))
    (e : List.ofFn u ++ List.ofFn y = List.ofFn z) :
    (((atom R _ v).pair (Element.pack fun j ↦ (u j).elem)).pair t).map
      ((flattenMap A k a B).app s) =
        (atom R _ (combineWord k v w)).pair (Element.pack fun j ↦ (z j).elem) := by
  have h' := flatten_row (atom R _ v) (Element.pack fun j ↦ (u j).elem) t _ _
    (B.flat.app s) ((J).app s) (a.app.app s) h rfl
  have ha := a.row s (fun j ↦ (u j).elem) (fun j ↦ (y j).elem) (fun j ↦ (z j).elem)
    (map_three Input.elem e)
  exact h'.trans (congrArg₂ Element.pair (atom_join (R := R)
    (Fin.consEquiv (fun i ↦ G (k i))) v w) ha)

private def grow (a : Append T X (k 0) n m) (len : k 0+n = m) (B : Blocks A tailK n) :
    Blocks A k m where
  obj := (P (G (k 0)) ⊗ power X (k 0)) ⊗ B.obj
  flat := flattenMap A k a B
  products := prependOp (simplicialAction A (k 0)) B.products
  generators s := by
    obtain ⟨I,t,h,hg⟩ := B.generators s
    have hd := ((atom_generates R (E (G (k 0))) (s := s)).pair
      (tuple_generates (A := A) (t := s.unop) (k 0))).pair h
    refine ⟨_,_,hd,?_⟩
    rintro ⟨⟨v,u⟩,i⟩
    obtain ⟨w,x,y,hy,hf,hp⟩ := hg i
    obtain ⟨z,hz⟩ := exists_tuple (m := m) (l := List.ofFn u ++ List.ofFn y)
      (by rw [List.length_append, List.length_ofFn, List.length_ofFn, len])
    refine ⟨combineWord k v w, Fin.cons u x, z, ?_, flattenMap_gen A k a B v u (t i) w y z hf hz.symm, ?_⟩
    · rw [leaves_succ, hz, ← hy]
      rfl
    · erw [prependOp, Monoidal.tensorHom_app, Element.tensor, hp, atom_action, products_cons]
      rfl

end

section Empty

variable (k : Fin 0 → ℕ)

private def emptyBlocks : Blocks A k 0 where
  obj := 𝟙_ _
  flat := (λ_ _).inv ≫ (pointWord R (A := ∀ i, G (k i)) (fun i ↦ Fin.elim0 i) ⊗ₘ 𝟙 (𝟙_ _))
  products := 𝟙 _
  generators s := by
    refine ⟨_,_,Generates.unit R,fun _ ↦ ?_⟩
    let v : ∀ i, G (k i) := fun i ↦ Fin.elim0 i
    refine ⟨(word _ s).symm (fun _ ↦ v),fun i ↦ Fin.elim0 i,Fin.elim0,?_,?_,?_⟩
    · simp [leaves]
    · erw [NatTrans.comp_app, Element.map_comp, Monoidal.leftUnitor_inv_app,
        Element.map_left_inv, Monoidal.tensorHom_app, Element.tensor, pointWord_app]
      rfl
    · rfl

end Empty

section

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
  (F : D ⥤ CochainComplex (ModuleCat.{0} R) ℤ) [F.LaxBraided]
  {W Y Z V U Q Q' : D}

private lemma flatten_empty (p : 𝟙_ D ⟶ W) :
    (Element.empty F).map (F.map ((λ_ (𝟙_ D)).inv ≫ (p ⊗ₘ 𝟙 (𝟙_ D)))) =
      mix F ((Element.empty F).map (F.map p)) (Element.empty F) := by
  rw [F.map_comp, Element.map_comp, mix_left_inv, mix_map, F.map_id, Element.map_id]

private lemma flatten_total (w : Element (F.obj W)) (x : Element (F.obj Y))
    (t : Element (F.obj V)) (y : Element (F.obj Z)) (z : Element (F.obj U))
    (f : V ⟶ Z ⊗ U) (g : W ⊗ Z ⟶ Q) (h : Y ⊗ U ⟶ Q') (c : ℤ)
    (e : t.map (F.map f) = (mix F y z).sign c.negOnePow) :
    (mix F (mix F w x) t).map (F.map ((𝟙 _ ⊗ₘ f) ≫ tensorμ W Y Z U ≫ (g ⊗ₘ h))) =
      (mix F ((mix F w y).map (F.map g)) ((mix F x z).map (F.map h))).sign
        (x.deg*y.deg+c).negOnePow := by
  rw [F.map_comp, F.map_comp, Element.map_comp, mix_map, F.map_id, Element.map_id, e,
    sign_mix, map_sign, Element.map_comp, mix_interchange, map_sign, mix_map,
    Element.sign_sign, Int.negOnePow_add]

end

/-- The exponent counts the crossings of each block of leaves with
the subsequent inner operation parameters. Degrees are cohomological. -/
@[expose] def crossings :
    {r : ℕ} → (k : Fin r → ℕ) → (∀ i, H (G (k i))) → (∀ i, Fin (k i) → L) → ℤ
  | 0, _, _, _ => 0
  | r+1, k, y, x =>
    (batch T X (x 0)).deg * (realizeWord R (gather R (fun i : Fin r ↦ y i.succ))).deg +
      crossings (fun i : Fin r ↦ k i.succ) (fun i ↦ y i.succ) (fun i ↦ x i.succ)

/-- Two evaluations of the same tensor, before and after interleaving
the parameters and the leaf blocks. -/
theorem blocks_realized (k : Fin r → ℕ) (y : ∀ i, H (G (k i))) (x : ∀ i, Fin (k i) → L)
    (z : Fin m → L) (e : leaves k x = List.ofFn z) :
    ∃ (B : Blocks A k m) (t : Element (R := R) ((T).obj B.obj)),
      t.map ((T).map B.flat) =
        (mix T (realizeWord R (gather R y)) (batch T X z)).sign
          (crossings A k y x).negOnePow ∧
      t.map ((T).map B.products) = batch T X (fun i ↦ evaluate A (y i) (x i)) := by
  induction r generalizing m with
  | zero =>
    have h : m = 0 := by simpa [leaves] using congrArg List.length e.symm
    subst m
    refine ⟨emptyBlocks A k, Element.empty T, ?_, ?_⟩
    · rw [crossings, Int.negOnePow_zero, Element.sign_one, gather_nil]
      exact flatten_empty T (pointWord R (A := ∀ i, G (k i)) (fun i ↦ Fin.elim0 i))
    · exact (congrArg (fun g ↦ (Element.empty T).map g)
        ((T).map_id (𝟙_ _))).trans (Element.map_id _)
  | succ r ih =>
    let k' := fun i : Fin r ↦ k i.succ
    let y' := fun i : Fin r ↦ y i.succ
    let x' := fun i : Fin r ↦ x i.succ
    let n := ∑ i, k' i
    obtain ⟨u,hu⟩ := exists_tuple (leaves_length (k := k') x')
    obtain ⟨B,t,hf,hp⟩ := ih k' y' x' u hu.symm
    have he : List.ofFn (x 0) ++ List.ofFn u = List.ofFn z := by
      rw [hu, ← e, leaves_succ]
    have len : k 0+n = m := by simpa using congrArg List.length he
    let a := append T X (k 0) n m len
    let w := mix T (realizeWord R (y 0)) (batch T X (x 0))
    refine ⟨grow A k a len B, mix T w t, ?_, ?_⟩
    · have ht := flatten_total T (realizeWord R (y 0)) (batch T X (x 0)) t
        (realizeWord R (gather R y')) (batch T X u) B.flat
        (joinWord R (Fin.consEquiv (fun i ↦ G (k i)))) a.app (crossings A k' y' x') hf
      rw [a.total _ _ _ he, ← gather_cons R y] at ht
      exact ht
    · have ht := mix_map T (simplicialAction A (k 0)) B.products w t
      rw [hp] at ht
      erw [batch_succ T X (fun i ↦ evaluate A (y i) (x i))]
      exact ht

end Masullo.Complete.EInfinity.InjectionBar
