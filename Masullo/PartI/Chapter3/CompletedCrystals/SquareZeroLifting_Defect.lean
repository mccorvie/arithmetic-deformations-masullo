module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Cech
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Cohomology

/-! The curvature, its Bianchi identity, and the discrepancy of an intertwiner.
We keep representatives of order-s errors on the complete projectives.
Passing to the special fibre gives cochains of the existing Hom diagram. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

namespace Step

local notation "pos" i:max => SimplexCategory.const ⦋0⦌ ⦋_⦌ i
variable {B D E F : Δ ⥤ CommRingCat.{0}} {m n : ℕ}
  {P Q L : ModuleCat.{0} (B.obj ⦋0⦌)}
  {M N H : Strat D} {i j l : Fin (m+1)}
  {u : B ⟶ D}

local notation "E₁" P:max Q:max => (pull B (1 : Fin 2) P ⟶ pull B (0 : Fin 2) Q)
local notation "E₂" P:max Q:max => (pull B (2 : Fin 3) P ⟶ pull B (0 : Fin 3) Q)
local notation "E₃" P:max Q:max => (pull B (3 : Fin 4) P ⟶ pull B (0 : Fin 4) Q)
local notation "d" i:max => SimplexCategory.δ i
local notation "s₀" => SimplexCategory.σ (0 : Fin 1)
local notation:max "v" i:max => pullMap (B := B) (i : Fin 2)
local notation:max "V₂" i:max => pullMap (B := B) (i : Fin 3)

/-- Pull a map along a simplex map with both new positions specified. -/
@[expose] def cut (θ : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (m+1)) (i' j' : Fin (n+1))
    (hi : θ.toOrderHom i = i') (hj : θ.toOrderHom j = j') :
    (pull B i P ⟶ pull B j Q) →+ (pull B i' P ⟶ pull B j' Q) := by
  subst i' j'
  exact face θ i j

section
variable {θ : ⦋m⦌ ⟶ ⦋n⦌} {i' j' : Fin (n+1)}
private theorem cut_smul (hi : θ.toOrderHom i = i') (hj : θ.toOrderHom j = j')
    (z : B.obj ⦋m⦌) (f : pull B i P ⟶ pull B j Q) :
    cut θ i j i' j' hi hj (z • f) = B.map θ z • cut θ i j i' j' hi hj f := by
  subst i' j'
  exact face_smul _ _ _

private theorem cut_comp {a : Fin (m+1)} {a' : Fin (n+1)} (hi : θ.toOrderHom i = i')
    (hj : θ.toOrderHom j = j') (ha : θ.toOrderHom a = a')
    (f : pull B i P ⟶ pull B a Q) (g : pull B a Q ⟶ pull B j L) :
    cut θ i j i' j' hi hj (f ≫ g) = cut θ i a i' a' hi ha f ≫ cut θ a j a' j' ha hj g := by
  subst i' j' a'
  exact face_comp _ _ _

private theorem cut_pull (hi : θ.toOrderHom i = i') (f : P ⟶ Q) :
    cut θ i i i' i' hi hi (pullMap (B := B) i f) = pullMap (B := B) i' f := by
  subst i'
  exact face_pull _ _ _

theorem eval_cut (A : Model u M) (G : Model u N) (hi : θ.toOrderHom i = i')
    (hj : θ.toOrderHom j = j') (f : pull B i A.V ⟶ pull B j G.V) :
    A.eval G i' j' (cut θ i j i' j' hi hj f) =
      act _ (Model.along M θ) (Model.along N θ) (A.eval G i j f) := by
  subst i' j'
  exact A.eval_face G θ f

theorem change_cut (α : B ⟶ D) {X Y : ModuleCat.{0} (D.obj ⦋0⦌)}
    (a : (extendScalars (α.app ⦋0⦌).hom).obj P ≅ X)
    (b : (extendScalars (α.app ⦋0⦌).hom).obj Q ≅ Y)
    (hi : θ.toOrderHom i = i') (hj : θ.toOrderHom j = j') (f : pull B i P ⟶ pull B j Q) :
    changeAt α a b i' j' (cut θ i j i' j' hi hj f) =
      cut θ i j i' j' hi hj (changeAt α a b i j f) := by
  subst i' j'
  exact change_face _ _ _ _ _
end

local notation:max "t₀" => cut (d (0 : Fin 3)) 1 0 2 1 (by decide) (by decide)
local notation:max "t₁" => cut (d (1 : Fin 3)) 1 0 2 0 (by decide) (by decide)
local notation:max "t₂" => cut (d (2 : Fin 3)) 1 0 1 0 (by decide) (by decide)
local notation:max "q₀" => cut (d (0 : Fin 4)) 2 0 3 1 (by decide) (by decide)
local notation:max "q₁" => cut (d (1 : Fin 4)) 2 0 3 0 (by decide) (by decide)
local notation:max "q₂" => cut (d (2 : Fin 4)) 2 0 3 0 (by decide) (by decide)
local notation:max "q₃" => cut (d (3 : Fin 4)) 2 0 2 0 (by decide) (by decide)
local notation:max "q₀'" => cut (d (0 : Fin 4)) 2 1 3 2 (by decide) (by decide)
local notation:max "q₃'" => cut (d (3 : Fin 4)) 1 0 1 0 (by decide) (by decide)

/-- A scalar compatible with every simplex map. -/
structure Parameter (B : Δ ⥤ CommRingCat.{0}) where
  val (n : ℕ) : B.obj ⦋n⦌
  natural {i j : ℕ} (θ : ⦋i⦌ ⟶ ⦋j⦌) : B.map θ (val i) = val j

variable (w : Parameter B)

@[expose] def curv (e : E₁ P P) : E₂ P P := (t₀ e ≫ t₂ e) - t₁ e

@[expose] def diff (e : E₁ P P) (g : E₁ Q Q) (a : P ⟶ Q) : E₁ P Q :=
  (v 1 a ≫ g) - (e ≫ v 0 a)

@[expose] def linear (e : E₁ P P) (g : E₁ Q Q) (b : E₁ P Q) : E₂ P Q :=
  (t₀ b ≫ t₂ g) - t₁ b + (t₀ e ≫ t₂ b)

@[expose] def bianchi (e : E₁ P P) (z : E₂ P P) : E₃ P P :=
  (q₀ z ≫ q₃' (t₂ e)) - q₁ z + q₂ z - (q₀' (t₀ e) ≫ q₃ z)

theorem cocycle (e : pull B (1 : Fin 2) P ≅ pull B (0 : Fin 2) P) :
    StratCocycle B e ↔ curv e.hom = 0 := by
  rw [curv, sub_eq_zero]
  rfl

private theorem same {θ φ : ⦋m⦌ ⟶ ⦋n⦌} (h : θ = φ) (f : pull B i P ⟶ pull B j Q) :
    HEq (face θ i j f) (face φ i j f) := by subst φ; rfl

private theorem collapse (e : E₁ P P) (i : Fin 3) :
    face (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) _ _ (face (d i) 1 0 e) = face s₀ 1 0 e := by
  rw [face_face]
  exact eq_of_heq (same (φ := s₀)
    (by ext x; exact congrArg Fin.val (show (_ : Fin 1) = _ from Subsingleton.elim _ _)) e)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Restricting the triangle to
three equal vertices gives an invertible idempotent, hence normalization. -/
theorem normalize (e : pull B (1 : Fin 2) P ≅ pull B (0 : Fin 2) P)
    (h : curv e.hom = 0) : StratNormalized B e := by
  rw [curv, sub_eq_zero] at h
  have k := congrArg (face (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) 2 0) h
  have k' := face_comp (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (t₀ e.hom) (t₂ e.hom)
  let a := face s₀ 1 0 e.hom
  have ha : a ≫ a = a := (congrArg₂ (· ≫ ·) (collapse e.hom 0).symm
    (collapse e.hom 2).symm).trans (k'.symm.trans (k.trans (collapse e.hom 1)))
  have hi : IsIso a := act_iso _ _ _ inferInstance
  have he : a = 𝟙 _ := (cancel_epi a).mp (ha.trans (Category.comp_id a).symm)
  exact he

theorem linear_diff (e : E₁ P P) (g : E₁ Q Q) (a : P ⟶ Q) :
    linear e g (diff e g a) = (V₂ 2 a ≫ curv g) - (curv e ≫ V₂ 0 a) := by
  simp only [linear, diff, curv, map_sub,
    cut_comp (θ := d (0 : Fin 3)) (a := 0) (a' := 1) _ _ (by decide),
    cut_comp (θ := d (0 : Fin 3)) (a := 1) (a' := 2) _ _ (by decide),
    cut_comp (θ := d (1 : Fin 3)) (a := 0) (a' := 0) _ _ (by decide),
    cut_comp (θ := d (1 : Fin 3)) (a := 1) (a' := 2) _ _ (by decide),
    cut_comp (θ := d (2 : Fin 3)) (a := 0) (a' := 0) _ _ (by decide),
    cut_comp (θ := d (2 : Fin 3)) (a := 1) (a' := 1) _ _ (by decide),
    cut_pull, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
  abel

theorem linear_smul (e : E₁ P P) (g : E₁ Q Q) (b : E₁ P Q) :
    linear e g (w.val 1 • b) = w.val 2 • linear e g b := by
  unfold linear
  simp only [cut_smul, w.natural, Linear.smul_comp, Linear.comp_smul,
    smul_add, smul_sub]

private theorem pull_smul (i : Fin (m+1)) (a : P ⟶ Q) :
    pullMap (B := B) i (w.val 0 • a) = w.val m • pullMap (B := B) i a := by
  apply gen_ext (B.map (pos i)).hom
  intro x
  refine (map_gen _ _ _).trans ?_
  change gen (B.map (pos i)).hom (w.val 0 • a x) =
    w.val m • (extendScalars (B.map (pos i)).hom).map a (gen (B.map (pos i)).hom x)
  rw [map_gen, gen_smul, w.natural]

theorem diff_smul (e : E₁ P P) (g : E₁ Q Q) (a : P ⟶ Q) :
    diff e g (w.val 0 • a) = w.val 1 • diff e g a := by
  simp only [diff, pull_smul, Linear.smul_comp, Linear.comp_smul, smul_sub]

theorem bianchi_smul (e : E₁ P P) (z : E₂ P P) :
    bianchi e (w.val 2 • z) = w.val 3 • bianchi e z := by
  unfold bianchi
  simp only [cut_smul, w.natural, Linear.smul_comp, Linear.comp_smul, smul_add, smul_sub]

private theorem pair (e : E₁ P P) (i j : Fin 3) (h : i ≤ j) :
    HEq (face (d j.succ) _ _ (face (d i) 1 0 e))
      (face (d i.castSucc) _ _ (face (d j) 1 0 e)) :=
  HEq.trans (heq_of_eq (face_face _ _ _))
    ((same (SimplexCategory.δ_comp_δ h) e).trans (heq_of_eq (face_face _ _ _).symm))

private theorem pair00 (e : E₁ P P) :
    cut (d (1 : Fin 4)) 2 1 3 2 (by decide) (by decide) (t₀ e) =
    cut (d (0 : Fin 4)) 2 1 3 2 (by decide) (by decide) (t₀ e) :=
  eq_of_heq (pair e 0 0 (by decide))

private theorem pair01 (e : E₁ P P) :
    cut (d (2 : Fin 4)) 2 1 3 1 (by decide) (by decide) (t₀ e) =
    cut (d (0 : Fin 4)) 2 0 3 1 (by decide) (by decide) (t₁ e) :=
  eq_of_heq (pair e 0 1 (by decide))

private theorem pair02 (e : E₁ P P) :
    cut (d (3 : Fin 4)) 2 1 2 1 (by decide) (by decide) (t₀ e) =
    cut (d (0 : Fin 4)) 1 0 2 1 (by decide) (by decide) (t₂ e) :=
  eq_of_heq (pair e 0 2 (by decide))

private theorem pair11 (e : E₁ P P) :
    cut (d (2 : Fin 4)) 2 0 3 0 (by decide) (by decide) (t₁ e) =
    cut (d (1 : Fin 4)) 2 0 3 0 (by decide) (by decide) (t₁ e) :=
  eq_of_heq (pair e 1 1 (by decide))

private theorem pair12 (e : E₁ P P) :
    cut (d (3 : Fin 4)) 2 0 2 0 (by decide) (by decide) (t₁ e) =
    cut (d (1 : Fin 4)) 1 0 2 0 (by decide) (by decide) (t₂ e) :=
  eq_of_heq (pair e 1 2 (by decide))

private theorem pair22 (e : E₁ P P) :
    cut (d (3 : Fin 4)) 1 0 1 0 (by decide) (by decide) (t₂ e) =
    cut (d (2 : Fin 4)) 1 0 1 0 (by decide) (by decide) (t₂ e) :=
  eq_of_heq (pair e 2 2 (by decide))

theorem bianchi_curv (e : E₁ P P) : bianchi e (curv e) = 0 := by
  simp only [bianchi, curv, map_sub,
    cut_comp (θ := d (0 : Fin 4)) (a := 1) (a' := 2) _ _ (by decide),
    cut_comp (θ := d (1 : Fin 4)) (a := 1) (a' := 2) _ _ (by decide),
    cut_comp (θ := d (2 : Fin 4)) (a := 1) (a' := 1) _ _ (by decide),
    cut_comp (θ := d (3 : Fin 4)) (a := 1) (a' := 1) _ _ (by decide),
    pair00, pair01, pair02, pair11, pair12, pair22,
    Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
  abel

theorem curv_add (e b : E₁ P P) :
    curv (e + w.val 1 • b) =
      curv e + w.val 2 • (linear e e b + w.val 2 • (t₀ b ≫ t₂ b)) := by
  simp only [curv, linear, map_add, cut_smul, w.natural, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, smul_add, smul_sub]
  abel

private theorem pull_add (i : Fin (m+1)) (a b : P ⟶ Q) :
    pullMap (B := B) i (a+b) = pullMap (B := B) i a + pullMap (B := B) i b := by
  apply gen_ext (B.map (pos i)).hom
  intro x
  refine (map_gen _ _ _).trans ?_
  change gen (B.map (pos i)).hom (a x + b x) = (extendScalars (B.map (pos i)).hom).map a
    (gen (B.map (pos i)).hom x) + (extendScalars (B.map (pos i)).hom).map b (gen (B.map (pos i)).hom x)
  rw [map_gen, map_gen, gen_add]

theorem diff_add (e : E₁ P P) (g : E₁ Q Q) (a y : P ⟶ Q) :
    diff e g (a+y) = diff e g a + diff e g y := by
  simp only [diff, pull_add, Preadditive.add_comp, Preadditive.comp_add]
  abel

theorem diff_change (e b : E₁ P P) (g : E₁ Q Q) (a y : P ⟶ Q) :
    diff (e + w.val 1 • b) g (a + w.val 0 • y) =
      diff e g a + w.val 1 • (diff e g y - (b ≫ v 0 (a + w.val 0 • y))) := by
  rw [diff, Preadditive.add_comp, Linear.smul_comp, ← sub_sub, ← diff, diff_add,
    diff_smul, smul_sub, add_sub_assoc]

end Step
end Masullo.ADII.Site.Lifting
