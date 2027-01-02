module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsSlice
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Leg

/-!
# Mixed components of the cone over an edge

Paper: Complete I.2.1.2.1, pp. 55–56. Composition with the projections is evaluated
on each string of the indexing category.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


open TauCeti TauCeti.DGNerve Opposite SSet Simplicial Splice
open CochainComplex CochainComplex.HomComplex
open Limits SectionLimit
attribute [local instance] CategoryTheory.uliftCategory

local notation "Y" => dgNerve R (KInj R)

variable (D : Diagram R J) {X : KInj R} (f : X.obj ⟶ D.limit.obj)

theorem ofHom_tail :
    tailOf (ofJoin (edgeJoin D f)) (edgeJoin_left D f)
        (Diagram.ofJoin_vertex (edgeJoin_right D f)) 0 ∅ 0 =
      (Cochain.ofHom f : DGHom R 0 X D.limit) := by
  apply eq_of_heq
  refine (unlinkOf_heq (n := 0) (m := 0) _ _ _ 0 ∅ 0 ∅ 0).trans ?_
  refine (tot_congr (ofJoin_toJoin (n := 0) (m := 0) (Simplex.edge
    ⟨_, ofHom_mem X D.limit f⟩)) _ _ _ _).trans ?_
  have e : jn (∅ : Finset (Fin 1)) (∅ : Finset (Fin 1)) = ∅ := by simp [jn]
  rw [e, tot_eq (Simplex.edge ⟨_, ofHom_mem X D.limit f⟩) (lv_lt_rv (n := 0) (m := 0) 0 0).le (empty_subset _) (by simp)]
  exact heq_of_eq (Simplex.edge_coh_zero_one ⟨_, ofHom_mem X D.limit f⟩)

/-- A concrete cone obtained by composing with the homotopy limit projections. -/
@[expose] def edgeCone : join Δ[0] (nerve (ULift.{1} J)) ⟶ Y :=
  Diagram.compose (edgeJoin D f) (edgeJoin_right D f)

theorem edgeCone_left :
    join.inl _ _ ≫ edgeCone D f = Splice.cell (Simplex.vertex X) := by
  rw [edgeCone, Diagram.inl_compose, edgeJoin_left]

theorem edgeCone_right :
    join.inr _ _ ≫ edgeCone D f = D.toNerve :=
  Diagram.inr_compose _ _

theorem edgeCone_mixed {k : ℕ} (κ : (nerve (ULift.{1} J)) _⦋k⦌)
    (j : Fin (k+1)) (S : Finset (Fin (k+1))) (hS : S ⊆ Iio j) :
    tot (part (edgeCone D f) κ) (lv 0) (rv j) (jn ∅ S) (-#S) ≍
      mul (X := X) (Z := D.X ((Diagram.down κ).obj j))
        (Cochain.ofHom f) (D.pr (Diagram.down κ) j S (-#S)) (-#S) := by
  rw [edgeCone, Diagram.compose_eq _ _ (edgeJoin_left D f), Diagram.part_coneOf]
  refine (joined_cross _ _ (empty_subset _) hS (by simp)).trans ?_
  exact heq_of_eq (congrArg (fun a : DGHom R 0 X D.limit ↦
    mul (Z := D.X ((Diagram.down κ).obj j)) a (D.pr (Diagram.down κ) j S (-#S)) (-#S))
    (ofHom_tail D f))

theorem ofHom_proj {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k+1)) (S : Finset (Fin (k+1))) {m r : ℤ} (h : m + -↑(#S) = r) (x : X.obj.X m) :
    ev R x (-#S) r h
      (mul (X := X) (Z := D.X (κ.obj j))
        (Cochain.ofHom f) (D.pr κ j S (-#S)) (-#S)) =
      (show D.system.total m from (f.f m).hom x).val k κ j S r := by
  rw [mul_eq _ _ (zero_add _), zero_mul, Int.negOnePow_zero, one_smul,
    ev_comp R x _ _ _ (add_zero m) h, zero_mul, Int.negOnePow_zero, one_smul,
    ev_ofHom]
  exact D.ev_proj _ _ _ _ _ _ _ _ _

end Masullo.Complete.EInfinity.Holim.RowLimit
