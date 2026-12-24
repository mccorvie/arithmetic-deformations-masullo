module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Defect

/-! Cochains of errors on the special fibre. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

namespace Step

local notation:max "pos" i:max => SimplexCategory.const ⦋0⦌ ⦋_⦌ i
variable {B D : Δ ⥤ CommRingCat.{0}} {m n : ℕ}
  {P Q : ModuleCat.{0} (B.obj ⦋0⦌)}
  {M N : Strat D} {i j : Fin (m+1)}
  {u : B ⟶ D}

local notation:max "E₁" P:max Q:max => (pull B (1 : Fin 2) P ⟶ pull B (0 : Fin 2) Q)
local notation:max "E₂" P:max Q:max => (pull B (2 : Fin 3) P ⟶ pull B (0 : Fin 3) Q)
local notation:max "d" i:max => SimplexCategory.δ i
local notation:max "t₀" => cut (d (0 : Fin 3)) 1 0 2 1 (by decide) (by decide)
local notation:max "t₁" => cut (d (1 : Fin 3)) 1 0 2 0 (by decide) (by decide)
local notation:max "t₂" => cut (d (2 : Fin 3)) 1 0 1 0 (by decide) (by decide)
local notation:max "v" i:max => pullMap (B := B) (i : Fin 2)
local notation:max "V₂" i:max => pullMap (B := B) (i : Fin 3)

namespace Model
variable (A : Model u M) (G : Model u N)

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Compatibility on representatives
of the kernel identification. The image of a multiple of the parameter has
the coefficient prescribed by the Čech map for every simplex map. -/
theorem kernel_face (w : Parameter B) (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : pull B i A.V ⟶ pull B j G.V)
    (z : (homCech M N).obj ⦋m⦌) (hz : A.eval G i j f = homCechValue M N _ z) :
    face θ i j (w.val m • f) = w.val n • face θ i j f ∧
    A.eval G _ _ (face θ i j f) = homCechValue M N _ ((homCech M N).map θ z) := by
  constructor
  · rw [face_smul, w.natural]
  · rw [eval_face, hz, transport]

private theorem remove_inverse (e : pull B i A.V ≅ pull B j A.V)
    (he : A.eval A i j e.hom = 𝟙 _) (b : pull B i A.V ⟶ pull B j G.V) :
    A.eval G j j (e.inv ≫ b) = A.eval G i j b := by
  have h := A.eval_comp A A e.hom e.inv
  rw [e.hom_inv_id, he, Category.id_comp] at h
  have hi : A.eval A j i e.inv = 𝟙 _ := h.symm.trans (act_id _)
  rw [eval_comp A A G, hi, Category.id_comp]

theorem diff_value (e : E₁ A.V A.V) (g : E₁ G.V G.V)
    (he : A.eval A 1 0 e = 𝟙 _) (hg : G.eval G 1 0 g = 𝟙 _)
    {a : A.V ⟶ G.V} {z : (homCech M N).obj ⦋0⦌} (ha : A.eval₀ G a = homCechValue M N ⦋0⦌ z) :
    A.eval G 1 0 (diff e g a) = homCechValue M N ⦋1⦌ (δ (homCech M N) z) := by
  rw [diff, map_sub, eval_comp A G G, eval_comp A A G, he, hg, Category.comp_id,
    Category.id_comp, eval_pull, eval_pull, ha, δ₀, map_sub, ← transport, ← transport]
  rw [SimplexCategory.δ_zero_eq_const, SimplexCategory.δ_one_eq_const]

theorem linear_value (e : E₁ A.V A.V) (g : E₁ G.V G.V)
    (he : A.eval A 1 0 e = 𝟙 _) (hg : G.eval G 1 0 g = 𝟙 _)
    {b : E₁ A.V G.V} {z : (homCech M N).obj ⦋1⦌} (hb : A.eval G 1 0 b = homCechValue M N ⦋1⦌ z) :
    A.eval G 2 0 (linear e g b) = homCechValue M N ⦋2⦌ (δ (homCech M N) z) := by
  rw [linear, map_add, map_sub, eval_comp A G G, eval_comp A A G]
  simp only [eval_cut, he, hg, hb, act_id, Category.comp_id, Category.id_comp,
    transport, δ₁, map_add, map_sub]

private theorem bianchi_value (e : E₁ A.V A.V) (he : A.eval A 1 0 e = 𝟙 _)
    {b : E₂ A.V A.V} {z : (homCech M M).obj ⦋2⦌} (hb : A.eval A 2 0 b = homCechValue M M _ z) :
    A.eval A 3 0 (bianchi e b) = homCechValue M M _ (δ (homCech M M) z) := by
  simp only [bianchi, map_add, map_sub, eval_comp A A A, eval_cut, he, hb, act_id,
    Category.comp_id, Category.id_comp, transport, δ₂]

theorem zero_curv (e : E₁ A.V A.V) (he : A.eval A 1 0 e = 𝟙 _) :
    A.eval A 2 0 (curv e) = 0 := by
  simp only [curv, map_sub, eval_comp A A A, eval_cut, he, act_id,
    Category.id_comp, sub_self]

theorem fp_pull (i : Fin (m+1)) : FP (pull B i A.V) :=
  FP.ext _ A.fp

private theorem eval_smul (r : B.obj ⦋m⦌) (b : pull B i A.V ⟶ pull B j G.V) :
    A.eval G i j (r • b) = u.app ⦋m⦌ r • A.eval G i j b :=
  act_smul _ _ _ _

theorem eval₀_smul (r : B.obj ⦋0⦌) (a : A.V ⟶ G.V) :
    A.eval₀ G (r • a) = u.app ⦋0⦌ r • A.eval₀ G a :=
  act_smul _ _ _ _

/-- Cancellation of the parameter after reduction. This applies both on the
upper quotient, where the annihilator is the reduction ideal, and on the
complete ring, where the annihilator is zero. -/
private theorem eval_cancel {x r : B.obj ⦋m⦌} (hp : Quot (u.app ⦋m⦌).hom r)
    (hr : ∀ t, x * t = 0 → r ∣ t) (b : pull B i A.V ⟶ pull B j G.V)
    (hb : x • b = 0) : A.eval G i j b = 0 :=
  (act_ker _ _ hp (A.fp_pull i) (G.fp_pull j) b).mpr
    (cancel hr (A.fp_pull i) (G.fp_pull j) b hb)

end Model

/-- Endomorphism cochains in the existing Hom complex. -/
@[expose] def EndCochain (M : Strat D) (n : ℕ) : AddCommGrpCat.{0} :=
  (homCech M M).obj ⦋n⦌

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. A lifted edge and its triangle
error divided by the order parameter. Evaluation at the two endpoints
automatically composes with the reduced inverse long edge. -/
structure LiftedEdges (A : Model u M) (w : Parameter B) where
  edge : E₁ A.V A.V
  residue : A.eval A 1 0 edge = 𝟙 _
  error : E₂ A.V A.V
  equation : curv edge = w.val 2 • error

variable {A : Model u M} {G : Model u N} {w : Parameter B}

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The obstruction in degree two of the
endomorphism cochains of the reduced stratification. -/
def defect (J : LiftedEdges A w) : EndCochain M 2 :=
  (homCechValue M M _).symm (A.eval A 2 0 J.error)

theorem defect_value (J : LiftedEdges A w) :
    A.eval A 2 0 J.error = homCechValue M M _ (defect J) :=
  ((homCechValue M M _).apply_symm_apply _).symm

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Composing with the inverse
long edge gives precisely the endomorphism in the multiplicative formula. -/
theorem defect_formula (J : LiftedEdges A w)
    (e : pull B (2 : Fin 3) A.V ≅ pull B (0 : Fin 3) A.V) (he : e.hom = t₁ J.edge) :
    t₀ J.edge ≫ t₂ J.edge = e.hom ≫ (𝟙 _ + w.val 2 • (e.inv ≫ J.error)) ∧
    A.eval A 0 0 (e.inv ≫ J.error) = homCechValue M M _ (defect J) := by
  constructor
  · rw [Preadditive.comp_add, Category.comp_id, Linear.comp_smul, e.hom_inv_id_assoc, he]
    exact (sub_eq_iff_eq_add.mp J.equation).trans (add_comm _ _)
  · refine (A.remove_inverse A e ?_ J.error).trans (defect_value J)
    rw [he, eval_cut, J.residue, act_id]

/-- On the upper quotient the obstruction vanishes exactly when the
triangle identity holds. -/
theorem defect_zero_iff (J : LiftedEdges A w) {r : B.obj ⦋2⦌} (hp : Quot (u.app ⦋2⦌).hom r)
    (hr : ∀ t, w.val 2 * t = 0 ↔ r ∣ t) :
    defect J = 0 ↔ curv J.edge = 0 := by
  have eq := kernel_iff (A.coord (2 : Fin 3)) (A.coord 0) hp hr (A.fp_pull 2)
    (A.fp_pull 0) J.error 0
  rw [smul_zero, map_zero] at eq
  change (show (homCech M M).obj ⦋2⦌ from defect J) = 0 ↔ _
  rw [← (homCechValue M M _).injective.eq_iff, ← defect_value, map_zero, J.equation]
  exact eq.symm

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. Associativity on four vertices
makes the obstruction closed. -/
theorem defect_closed (J : LiftedEdges A w) {r : B.obj ⦋3⦌} (hp : Quot (u.app ⦋3⦌).hom r)
    (hr : ∀ t, w.val 3 * t = 0 → r ∣ t) :
    δ (homCech M M) (defect J) = 0 := by
  have h := bianchi_curv J.edge
  rw [J.equation, bianchi_smul] at h
  apply (homCechValue M M _).injective
  rw [← A.bianchi_value J.edge J.residue (defect_value J), map_zero]
  exact A.eval_cancel A hp hr _ h

theorem unchanged (A : Model u M) (G : Model u N) (i j : Fin (m+1)) {r : B.obj ⦋m⦌}
    (hr : u.app ⦋m⦌ r = 0) (e b : pull B i A.V ⟶ pull B j G.V) :
    A.eval G i j (e + r • b) = A.eval G i j e := by
  rw [map_add, A.eval_smul, hr, zero_smul, add_zero]

/-- Correct a lifted edge using a representative of a reduced 1-cochain. -/
@[expose] def correct (J : LiftedEdges A w) (hw : ∀ n, u.app ⦋n⦌ (w.val n) = 0)
    (b : E₁ A.V A.V) : LiftedEdges A w where
  edge := J.edge + w.val 1 • b
  residue := (unchanged A A _ _ (hw 1) _ _).trans J.residue
  error := J.error + (linear J.edge J.edge b + w.val 2 • (t₀ b ≫ t₂ b))
  equation := by rw [curv_add, J.equation, ← smul_add]

/-- The additive correction is left multiplication by the corresponding
endomorphism correction in the coordinates of the target vertex. -/
theorem correct_formula (J : LiftedEdges A w) (hw : ∀ n, u.app ⦋n⦌ (w.val n) = 0)
    (e : pull B (1 : Fin 2) A.V ≅ pull B (0 : Fin 2) A.V) (he : e.hom = J.edge)
    (b : E₁ A.V A.V) :
    (correct J hw b).edge = e.hom ≫ (𝟙 _ + w.val 1 • (e.inv ≫ b)) ∧
    A.eval A 0 0 (e.inv ≫ b) = A.eval A 1 0 b := by
  constructor
  · rw [Preadditive.comp_add, Category.comp_id, Linear.comp_smul, e.hom_inv_id_assoc, he]
    rfl
  · exact A.remove_inverse A e (he.symm ▸ J.residue) b

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. An edge correction changes
curvature by its alternating differential. -/
theorem defect_change (J : LiftedEdges A w) (hw : ∀ n, u.app ⦋n⦌ (w.val n) = 0)
    (b : E₁ A.V A.V) (z : (homCech M M).obj ⦋1⦌)
    (hb : A.eval A 1 0 b = homCechValue M M _ z) :
    defect (correct J hw b) =
      (show (homCech M M).obj ⦋2⦌ from defect J) + δ (homCech M M) z := by
  apply (homCechValue M M _).injective
  rw [← defect_value, map_add, ← defect_value]
  change A.eval A 2 0 (J.error + (_ + w.val 2 • _)) = _
  rw [map_add, unchanged A A _ _ (hw 2), A.linear_value A _ _ J.residue J.residue hb]

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The discrepancy of a lifted
intertwiner after identifying both endpoints on the special fibre. -/
def discrepancy (A : Model u M) (G : Model u N) (b : E₁ A.V G.V) :
    (homCech M N).obj ⦋1⦌ := (homCechValue M N _).symm (A.eval G 1 0 b)

theorem discrepancy_value (A : Model u M) (G : Model u N) (b : E₁ A.V G.V) :
    A.eval G 1 0 b = homCechValue M N _ (discrepancy A G b) :=
  ((homCechValue M N _).apply_symm_apply _).symm

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. The divided difference represents
the error of the conjugated map relative to the value at vertex zero. -/
theorem discrepancy_formula (A : Model u M) (G : Model u N)
    (e : pull B (1 : Fin 2) A.V ≅ pull B (0 : Fin 2) A.V)
    (g : E₁ G.V G.V) (a : A.V ⟶ G.V) (b : E₁ A.V G.V)
    (re : A.eval A 1 0 e.hom = 𝟙 _) (ha : diff e.hom g a = w.val 1 • b) :
    (e.inv ≫ v 1 a ≫ g) - v 0 a = w.val 1 • (e.inv ≫ b) ∧
    A.eval G 0 0 (e.inv ≫ b) = homCechValue M N _ (discrepancy A G b) := by
  refine ⟨?_, (A.remove_inverse G e re b).trans (discrepancy_value A G b)⟩
  have h := congrArg (e.inv ≫ ·) ha
  rw [diff, Preadditive.comp_sub, e.inv_hom_id_assoc, Linear.comp_smul] at h
  exact h

/-- The change in a lifted map by a parameter multiple adds the coboundary
of its coefficient to the discrepancy. -/
theorem discrepancy_change (A : Model u M) (G : Model u N)
    (e : E₁ A.V A.V) (g : E₁ G.V G.V) (a y : A.V ⟶ G.V) (b : E₁ A.V G.V)
    (re : A.eval A 1 0 e = 𝟙 _) (rg : G.eval G 1 0 g = 𝟙 _)
    (ha : diff e g a = w.val 1 • b) (z : (homCech M N).obj ⦋0⦌)
    (hy : A.eval₀ G y = homCechValue M N _ z) :
    diff e g (a + w.val 0 • y) = w.val 1 • (b + diff e g y) ∧
    discrepancy A G (b + diff e g y) = discrepancy A G b + δ (homCech M N) z := by
  constructor
  · rw [diff_add, diff_smul, ha, smul_add]
  · apply (homCechValue M N _).injective
    rw [← discrepancy_value, map_add, A.diff_value G _ _ re rg hy, discrepancy_value, map_add]

/-- On the upper quotient the discrepancy vanishes precisely when the
intertwining equation holds. -/
theorem discrepancy_zero_iff (A : Model u M) (G : Model u N)
    (e : E₁ A.V A.V) (g : E₁ G.V G.V) (a : A.V ⟶ G.V) (b : E₁ A.V G.V)
    {r : B.obj ⦋1⦌} (hp : Quot (u.app ⦋1⦌).hom r)
    (hr : ∀ t, w.val 1 * t = 0 ↔ r ∣ t) (ha : diff e g a = w.val 1 • b) :
    discrepancy A G b = 0 ↔ v 1 a ≫ g = e ≫ v 0 a := by
  have eq := kernel_iff (A.coord (1 : Fin 2)) (G.coord 0) hp hr (A.fp_pull 1) (G.fp_pull 0) b 0
  rw [smul_zero, map_zero] at eq
  rw [← (homCechValue M N _).injective.eq_iff, ← discrepancy_value, map_zero,
    ← sub_eq_zero (a := v 1 a ≫ g), ← diff, ha]
  exact eq.symm

theorem mixed (e : E₁ P P) (g : E₁ Q Q) (a : P ⟶ Q) (b : E₁ P Q) (z : E₂ P P)
    (hr : Function.Injective (w.val 2 * ·)) (hQ : FP Q)
    (he : curv e = w.val 2 • z) (hg : curv g = 0) (ha : diff e g a = w.val 1 • b) :
    linear e g b = -(z ≫ V₂ 0 a) := by
  apply regular hr (FP.ext (B.map (pos (0 : Fin 3))).hom hQ)
  change w.val 2 • linear e g b = w.val 2 • -(z ≫ V₂ 0 a)
  rw [← linear_smul, ← ha, linear_diff, he, hg, Limits.comp_zero, zero_sub,
    Linear.smul_comp, smul_neg]

/-- Paper: Complete Lemma I.3.4.2.5, p. 95. With both triangles exact,
the discrepancy is a 1-cocycle. -/
theorem discrepancy_closed (A : Model u M) (G : Model u N)
    (e : E₁ A.V A.V) (g : E₁ G.V G.V) (a : A.V ⟶ G.V) (b : E₁ A.V G.V)
    {r : B.obj ⦋2⦌} (hp : Quot (u.app ⦋2⦌).hom r)
    (hr : ∀ t, w.val 2 * t = 0 → r ∣ t)
    (re : A.eval A 1 0 e = 𝟙 _) (rg : G.eval G 1 0 g = 𝟙 _)
    (he : curv e = 0) (hg : curv g = 0) (ha : diff e g a = w.val 1 • b) :
    δ (homCech M N) (discrepancy A G b) = 0 := by
  apply (homCechValue M N _).injective
  rw [← A.linear_value G e g re rg (discrepancy_value _ _ _), map_zero]
  apply A.eval_cancel G hp hr
  rw [← linear_smul, ← ha, linear_diff, he, hg, Limits.zero_comp, Limits.comp_zero, sub_self]

end Step
end Masullo.ADII.Site.Lifting
