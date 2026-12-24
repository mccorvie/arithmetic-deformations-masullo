module

public import Masullo.PartI.Chapter3.EtaleFrames.SimplicialReplacementOperad_Blocks

/-! # Operadic composition on the normalized unbounded realization -/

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

variable {k : Fin r → ℕ}
local notation "size" k:max => Finset.sum Finset.univ k
local notation "gamma" k:max => Function.uncurry (substitute (slots k))

private lemma composed_rows (s : SimplexCategoryᵒᵖ) (v : (E (G r)).obj s)
    (w : (E (∀ i, G (k i))).obj s) (x : ∀ i, Fin (k i) → Input A s.unop)
    (z : Fin (size k) → Input A s.unop) (e : leaves k x = List.ofFn z) :
    (Element.pack fun j ↦ (z j).elem).map
        (rowAction A ((EMap (gamma k)).app s (zipWord _ _ v w))) =
      (Element.pack (evaluateRows A w x)).map (rowAction A v) := by
  have hx := leaves_injective (e.trans (leaves_slots (k := k) z).symm)
  subst x
  have h := rowAction_substitute A v (slots k) (componentWord w)
    (fun j ↦ (z j).flag) (fun j ↦ (z j).coeff)
  rw [slotOrder, inversionDegree_finRange, Int.negOnePow_zero, Element.sign_one] at h
  exact h

section

variable {D : Type*} [Category* D] [MonoidalCategory D]
  {W U V Y Z Z' Q : D}

private def combine (f : U ⟶ V ⊗ Y) (g : W ⊗ V ⟶ Z) (a : Z ⊗ Y ⟶ Q) :
    W ⊗ U ⟶ Q :=
  (𝟙 _ ⊗ₘ f) ≫ (α_ _ _ _).inv ≫ (g ⊗ₘ 𝟙 _) ≫ a

private def iterate (p : U ⟶ Z') (a : W ⊗ Z' ⟶ Q) : W ⊗ U ⟶ Q :=
  (𝟙 _ ⊗ₘ p) ≫ a

variable (F : D ⥤ CochainComplex (ModuleCat.{0} R) ℤ) [F.LaxMonoidal]

private lemma combine_total (f : U ⟶ V ⊗ Y) (g : W ⊗ V ⟶ Z) (a : Z ⊗ Y ⟶ Q)
    (w : Element (F.obj W)) (u : Element (F.obj U)) (v : Element (F.obj V))
    (y : Element (F.obj Y)) (c : ℤˣ) (h : u.map (F.map f) = (mix F v y).sign c) :
    (mix F w u).map (F.map (combine f g a)) =
      ((mix F ((mix F w v).map (F.map g)) y).map (F.map a)).sign c := by
  rw [combine, F.map_comp, F.map_comp, F.map_comp, Element.map_comp, mix_map,
    F.map_id, Element.map_id, h, sign_mix, map_sign, Element.map_comp, mix_unassoc,
    Element.map_comp, mix_map, F.map_id, Element.map_id]

private lemma iterate_total (p : U ⟶ Z') (a : W ⊗ Z' ⟶ Q)
    (w : Element (F.obj W)) (u : Element (F.obj U)) (z : Element (F.obj Z'))
    (h : u.map (F.map p) = z) :
    (mix F w u).map (F.map (iterate p a)) = (mix F w z).map (F.map a) := by
  rw [iterate, F.map_comp, Element.map_comp, mix_map, F.map_id, Element.map_id, h]

end

section

variable {W U V Y Z Z' Q : CochainComplex (ModuleCat.{0} R) ℤ}

private lemma combine_elem (f : U ⟶ V ⊗ Y) (g : W ⊗ V ⟶ Z) (a : Z ⊗ Y ⟶ Q)
    (w : Element W) (u : Element U) (v : Element V) (y : Element Y) (h : u.map f = v.pair y) :
    (w.pair u).map (combine f g a) = (((w.pair v).map g).pair y).map a := by
  rw [combine, Element.map_comp, Element.tensor, Element.map_id, h, Element.map_comp,
    map_unassoc, Element.map_comp, Element.tensor, Element.map_id]

private lemma iterate_elem (p : U ⟶ Z') (a : W ⊗ Z' ⟶ Q)
    (w : Element W) (u : Element U) (z : Element Z') (h : u.map p = z) :
    (w.pair u).map (iterate p a) = (w.pair z).map a := by
  rw [iterate, Element.map_comp, Element.tensor, Element.map_id, h]

end

variable (B : Blocks A k (size k))

private theorem composition_generator (s : SimplexCategoryᵒᵖ)
    (v : (E (G r)).obj s) (w : (E (∀ i, G (k i))).obj s)
    (x : ∀ i, Fin (k i) → Input A s.unop) (z : Fin (size k) → Input A s.unop)
    (e : leaves k x = List.ofFn z) :
    ((((atom R _ v).pair (atom R _ w)).map ((joinWord R (gamma k)).app s)).pair
      (Element.pack fun j ↦ (z j).elem)).map ((simplicialAction A (size k)).app s) =
      ((atom R _ v).pair (Element.pack (evaluateRows A w x))).map ((simplicialAction A r).app s) := by
  rw [atom_join (R := R) (gamma k) v w]
  exact (atom_action A ((EMap (gamma k)).app s (zipWord _ _ v w))
    (fun j ↦ (z j).elem)).trans ((composed_rows A s v w x z e).trans
      (atom_action A v (evaluateRows A w x)).symm)

private theorem row_composition (s : SimplexCategoryᵒᵖ) :
    combine (B.flat.app s) ((joinWord R (gamma k)).app s)
      ((simplicialAction A (size k)).app s) =
    iterate (B.products.app s) ((simplicialAction A r).app s) := by
  obtain ⟨I,u,h,hu⟩ := B.generators s
  refine ((atom_generates R (E (G r)) (s := s)).pair h).ext ?_
  rintro ⟨v,i⟩
  obtain ⟨w,x,z,e,hf,hp⟩ := hu i
  have h₁ := combine_elem _ ((joinWord R (gamma k)).app s) ((simplicialAction A (size k)).app s)
    (atom R _ v) (u i) _ _ hf
  have h₂ := iterate_elem _ ((simplicialAction A r).app s) (atom R _ v) (u i) _ hp
  exact h₁.trans ((composition_generator A s v w x z e).trans h₂.symm)

private theorem simplicial_composition :
    combine B.flat (joinWord R (gamma k)) (simplicialAction A (size k)) =
    iterate B.products (simplicialAction A r) := by
  ext s : 1
  exact row_composition A B s

/-- Full composition on homogeneous chains in the consecutive numbering.
The signed direct operation equals the iteration over the blocks. -/
theorem evaluate_slots (k : Fin r → ℕ) (a : H (G r)) (y : ∀ i, H (G (k i)))
    (z : Fin (size k) → L) :
    let x := fun i j ↦ z (slots k ⟨i,j⟩)
    (evaluate A (composeWord R (slots k) a y) z).sign (crossings A k y x).negOnePow =
      evaluate A a (fun i ↦ evaluate A (y i) (x i)) := by
  let x := fun i j ↦ z (slots k ⟨i,j⟩)
  obtain ⟨B,t,hf,hp⟩ := blocks_realized A k y x z (leaves_slots z)
  have h₁ := combine_total T B.flat (joinWord R (gamma k)) (simplicialAction A (size k))
    (realizeWord R a) t _ _ _ hf
  have h₂ := iterate_total T B.products (simplicialAction A r) (realizeWord R a) t _ hp
  rw [simplicial_composition] at h₁
  erw [← composeWord_realize R (slots k) a y] at h₁
  exact h₁.symm.trans h₂

section

variable {D : Type*} [Category* D] [MonoidalCategory D]
  (F : D ⥤ CochainComplex (ModuleCat.{0} R) ℤ) [F.LaxMonoidal]
  {W U Q : D}

private theorem mix_act (f : W ⟶ W) (g : U ⟶ U) (h : W ⊗ U ⟶ Q) (e : (f ⊗ₘ g) ≫ h = h)
    (w : Element (F.obj W)) (u u' : Element (F.obj U)) (c : ℤˣ)
    (hu : u.map (F.map g) = u'.sign c) :
    ((mix F (w.map (F.map f)) u').map (F.map h)).sign c = (mix F w u).map (F.map h) := by
  have he := congrArg (fun m ↦ (mix F w u).map (F.map m)) e
  rw [F.map_comp, Element.map_comp, mix_map, hu, sign_mix, map_sign] at he
  exact he

end

private theorem batch_perm (S : SimplicialObject (CochainComplex (ModuleCat.{0} R) ℤ))
    (ρ : G m) (z : Fin m → Element (R := R) ((T).obj S)) :
    (batch T S z).map ((T).map (permuteRows S ρ)) =
      (batch T S (fun i ↦ z (ρ i))).sign
        (Labelled.inversionDegree (fun i ↦ (z i).deg) ((List.finRange m).map ρ)).negOnePow := by
  rw [batch, ← Element.map_comp, ← permuteTotal_shufflePower, Element.map_comp,
    permuteTotal_pack, map_sign]
  rfl

/-- Reindexing the inputs and acting on the operation simultaneously. -/
theorem evaluate_act (ρ : G m) (a : H (G m)) (z : Fin m → L) :
    (evaluate A (a.map (dgAct R ρ)) (fun i ↦ z (ρ i))).sign
      (Labelled.inversionDegree (fun i ↦ (z i).deg) ((List.finRange m).map ρ)).negOnePow =
      evaluate A a z := by
  erw [evaluate, dgAct, realizeWord_map]
  exact mix_act T _ _ _ (simplicialAction_act A ρ) (realizeWord R a) _ _ _ (batch_perm X ρ z)

section

variable (b : (Σ i, Fin (k i)) ≃ Fin (size k))

private def renumber : G (size k) := inputPerm b 1 (slots k) (fun _ ↦ 1)

private theorem renumber_apply (i : Fin r) (j : Fin (k i)) :
    renumber b (slots k ⟨i,j⟩) = b ⟨i,j⟩ :=
  inputPerm_apply b 1 (slots k) (fun _ ↦ 1) i j

private theorem renumber_order :
    (List.finRange (size k)).map (renumber b) = leafOrder b := by
  rw [← slotOrder k, leafOrder, List.map_flatMap]
  simp only [leafOrder, List.map_map, Function.comp_def, renumber_apply]

private theorem renumber_sub :
    (fun σ ↦ σ * renumber b) ∘ Function.uncurry (substitute b) = gamma k := by
  funext ⟨σ,τ⟩
  have h := substitute_equivariant b σ τ 1 (slots k) (fun _ ↦ 1)
  simp only [mul_one] at h
  exact h.symm

private theorem composeWord_renumber (a : H (G r)) (y : ∀ i, H (G (k i))) :
    (composeWord R b a y).map (dgAct R (renumber b)) = composeWord R (slots k) a y := by
  let μ := (canonicalLaxSymmetricShuffle R).μ (G r) (fun i ↦ G (k i))
  change (a.pair (Homogeneous.pack y)).map
      ((μ ≫ push R (Function.uncurry (substitute b))) ≫ push R (· * renumber b)) =
    (a.pair (Homogeneous.pack y)).map (μ ≫ push R (gamma k))
  rw [Category.assoc, push_comp, renumber_sub]

end

private theorem double_sign {W : CochainComplex (ModuleCat.{0} R) ℤ}
    (u : Element W) (p : ℤ) : (u.sign p.negOnePow).sign p.negOnePow = u := by
  rw [Element.sign_sign, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Element.sign_one]

/-- Operadic associativity for the actual dg action (see `evaluate_eq`).
The two signs arise from concatenating the leaves in the chosen numbering,
then interleaving the leaf blocks with the normalized inner parameters.
There are no restrictions on the degrees, the arities or the slot bijection. -/
theorem dgAction_substitute (b : (Σ i, Fin (k i)) ≃ Fin m)
    (a : H (G r)) (y : ∀ i, H (G (k i))) (z : Fin m → L) :
    let x := fun i j ↦ z (b ⟨i,j⟩)
    ((evaluate A (composeWord R b a y) z).sign
      (Labelled.inversionDegree (fun i ↦ (z i).deg) (leafOrder b)).negOnePow).sign
      (crossings A k y x).negOnePow = evaluate A a (fun i ↦ evaluate A (y i) (x i)) := by
  have e : (∑ i, k i) = m := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr b
  subst m
  have h := evaluate_act A (renumber b) (composeWord R b a y) z
  erw [composeWord_renumber (R := R) b a y, renumber_order] at h
  dsimp only
  rw [← h, double_sign]
  have t := evaluate_slots A k a y (fun i ↦ z (renumber b i))
  simp only [renumber_apply] at t
  exact t

end Masullo.Complete.EInfinity.InjectionBar
