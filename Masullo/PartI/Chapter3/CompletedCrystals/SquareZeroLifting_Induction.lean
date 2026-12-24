module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Comparison
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Adic

/-! One-step lifting with a prescribed image. Orders start at one. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

namespace Step

variable {B D E F : Δ ⥤ CommRingCat.{0}} {m n : ℕ}
  {P Q L : ModuleCat.{0} (B.obj ⦋0⦌)}
  {M N H : Strat D} {i j l : Fin (m+1)}
  {u : B ⟶ D}

local notation:max "E₁" P:max Q:max => (pull B (1 : Fin 2) P ⟶ pull B (0 : Fin 2) Q)

variable {p : B ⟶ E} {r : E ⟶ F} {g : D ⟶ F}
local notation:max "extMap" =>
  CategoryTheory.Functor.map (extendScalars (CommRingCat.Hom.hom (NatTrans.app p ⦋0⦌)))
local notation:max "push" i:max j:max => changeAt p (Iso.refl _) (Iso.refl _) i j

local notation:max "T₁" P:max Q:max => (pull E (1 : Fin 2) P ⟶ pull E (0 : Fin 2) Q)
open Model

/-- Complete regular coefficient rings with the chosen order-one quotient. -/
structure Adic (u : B ⟶ D) where
  x : Parameter B
  quot (n : ℕ) : Quot (u.app ⦋n⦌).hom (x.val n)
  reg (n : ℕ) : Function.Injective (x.val n * ·)
  complete (n : ℕ) : IsAdicComplete (Ideal.span {x.val n}) (B.obj ⦋n⦌)

namespace Adic
variable (U : Adic u)

@[expose] def pow (s : ℕ) : Parameter B where
  val n := U.x.val n ^ (s+1)
  natural f := by rw [map_pow, U.x.natural]

private theorem reg_pow (s n : ℕ) : Function.Injective ((U.pow s).val n * ·) :=
  IsSMulRegular.pow (s+1) (show IsSMulRegular (B.obj ⦋n⦌) (U.x.val n) from U.reg n)

private theorem ann (s n : ℕ) (t : B.obj ⦋n⦌) (ht : (U.pow s).val n * t = 0) :
    U.x.val n ∣ t := by
  rw [U.reg_pow s n (ht.trans (mul_zero _).symm)]
  exact dvd_zero _

theorem van (s n : ℕ) : u.app ⦋n⦌ ((U.pow s).val n) = 0 := by
  change (u.app ⦋n⦌).hom (U.x.val n ^ (s+1)) = 0
  rw [map_pow, (U.quot n).zero, zero_pow (Nat.succ_ne_zero _)]

variable (A : Model u M) (G : Model u N)
theorem ker (i j : Fin (m+1)) (f : pull B i A.V ⟶ pull B j G.V) :
    A.eval G i j f = 0 ↔ ∃ y, U.x.val m • y = f :=
  act_ker _ _ (U.quot m) (A.fp_pull i) (G.fp_pull j) f

theorem ker₀ (f : A.V ⟶ G.V) : A.eval₀ G f = 0 ↔ ∃ y, U.x.val 0 • y = f :=
  act_ker _ _ (U.quot 0) A.fp G.fp f

include U
theorem onto (i j : Fin (m+1)) : Function.Surjective (A.eval G i j) :=
  act_onto _ _ (U.quot m).onto (A.fp_pull i)

theorem onto₀ : Function.Surjective (A.eval₀ G) := act_onto _ _ (U.quot 0).onto A.fp

theorem unit_edge (e : E₁ A.V A.V) (he : A.eval A 1 0 e = 𝟙 _) : IsIso e := by
  have := U.complete 1
  exact reflect (A.coord 1) (A.coord 0) (U.quot 1) (IsAdicComplete.le_jacobson _)
    (A.fp_pull _) (A.fp_pull _) e (by change IsIso (A.eval A 1 0 e); rw [he]; infer_instance)

theorem unit_map (K : Model u M) (f : A.V ⟶ K.V) (hf : A.eval₀ K f = 𝟙 _) : IsIso f := by
  have := U.complete 0
  exact reflect A.origin K.origin (U.quot 0) (IsAdicComplete.le_jacobson _)
    A.fp K.fp f (by change IsIso (A.eval₀ K f); rw [hf]; infer_instance)

private theorem advance (s : ℕ) (i j : Fin (m+1)) (f b : pull B i A.V ⟶ pull B j G.V)
    (hf : f = (U.pow s).val m • b) (hb : A.eval G i j b = 0) :
    ∃ z, f = (U.pow (s+1)).val m • z := by
  obtain ⟨z,hz⟩ := (U.ker A G i j b).mp hb
  exact ⟨z, by rw [hf, ← hz, smul_smul]; exact congrArg (· • z) (pow_succ _ _).symm⟩

private theorem advance₀ (s : ℕ) (f b : A.V ⟶ G.V)
    (hf : f = (U.pow s).val 0 • b) (hb : A.eval₀ G b = 0) :
    ∃ z, f = (U.pow (s+1)).val 0 • z := by
  obtain ⟨z,hz⟩ := (U.ker₀ A G b).mp hb
  exact ⟨z, by rw [hf, ← hz, smul_smul]; exact congrArg (· • z) (pow_succ _ _).symm⟩

end Adic

/-- A map of complete diagrams, its reduction and the comparison on Hom cohomology. -/
structure Square (u : B ⟶ D) (p : B ⟶ E) (r : E ⟶ F) (g : D ⟶ F) where
  src : Adic u
  tgt : Adic r
  comm : u ≫ g = p ≫ r
  param (n : ℕ) : p.app ⦋n⦌ (src.x.val n) = tgt.x.val n
  hh : H012 g

namespace Square
variable (S : Square u p r g) (A : Model u M) (G : Model u N)
  (T : Model r ((bc g).obj M))

private theorem pow_eq (s n : ℕ) :
    p.app ⦋n⦌ ((S.src.pow s).val n) = (S.tgt.pow s).val n := by
  change p.app _ (S.src.x.val n ^ (s+1)) = S.tgt.x.val n ^ (s+1)
  rw [map_pow, S.param]

@[expose] def image (i j : Fin (m+1)) :
    (pull B i A.V ⟶ pull B j G.V) →+
      (pull E i (base S.comm A).V ⟶ pull E j (base S.comm G).V) := push i j

@[expose] def image₀ : (A.V ⟶ G.V) →+ ((base S.comm A).V ⟶ (base S.comm G).V) :=
  act (p.app ⦋0⦌).hom (Iso.refl _) (Iso.refl _)

theorem image₀_eq (a : A.V ⟶ G.V) : S.image₀ A G a = extMap a := refl_map a

private theorem image_value (a : pull B i A.V ⟶ pull B j G.V) :
    (base S.comm A).eval (base S.comm G) i j (S.image A G i j a) =
      act _ (nerveChange g M ⦋m⦌) (nerveChange g N ⦋m⦌) (A.eval G i j a) :=
  A.base_eval G S.comm a

theorem image₀_value (a : A.V ⟶ G.V) :
    (base S.comm A).eval₀ (base S.comm G) (S.image₀ A G a) =
      act _ (nerveChange g M ⦋0⦌) (nerveChange g N ⦋0⦌) (A.eval₀ G a) :=
  (congrArg ((base S.comm A).eval₀ (base S.comm G)) (S.image₀_eq A G a)).trans
    (A.base_eval₀ G S.comm a)

theorem image_edge (e : E₁ A.V A.V) (he : A.eval A 1 0 e = 𝟙 _) :
    (base S.comm A).eval (base S.comm A) 1 0 (S.image A A 1 0 e) = 𝟙 _ :=
  A.base_residue S.comm e he

theorem image_smul (s : ℕ) (b : pull B i A.V ⟶ pull B j G.V) :
    S.image A G i j ((S.src.pow s).val m • b) = (S.tgt.pow s).val m • S.image A G i j b :=
  (change_smul p (Iso.refl _) (Iso.refl _) _ b).trans
    (congrArg (· • S.image A G i j b) (S.pow_eq s m))

theorem image₀_smul (s : ℕ) (a : A.V ⟶ G.V) :
    S.image₀ A G ((S.src.pow s).val 0 • a) = (S.tgt.pow s).val 0 • S.image₀ A G a :=
  (act_smul (p := (p.app ⦋0⦌).hom) (Iso.refl _) (Iso.refl _) _ a).trans
    (congrArg (· • S.image₀ A G a) (S.pow_eq s 0))

private theorem image_curv (e : E₁ A.V A.V) :
    curv (S.image A A 1 0 e) = S.image A A 2 0 (curv e) := push_curv e

private theorem image_diff (e : E₁ A.V A.V) (f : E₁ G.V G.V) (a : A.V ⟶ G.V) :
    diff (S.image A A 1 0 e) (S.image G G 1 0 f) (S.image₀ A G a) =
      S.image A G 1 0 (diff e f a) := by
  exact (congrArg (diff (S.image A A 1 0 e) (S.image G G 1 0 f))
    (S.image₀_eq A G a)).trans (push_diff e f a)

private theorem mixed_value (s : ℕ) (J : LiftedEdges A (S.src.pow s))
    (f : T₁ T.V T.V) (hf : curv f = 0) (rf : T.eval T 1 0 f = 𝟙 _)
    (a : (base S.comm A).V ⟶ T.V) (ra : (base S.comm A).eval₀ T a = 𝟙 _)
    (z : T₁ (base S.comm A).V T.V)
    (hz : diff (S.image A A 1 0 J.edge) f a = (S.tgt.pow s).val 1 • z) :
    δ (homCech ((bc g).obj M) ((bc g).obj M)) (discrepancy (base S.comm A) T z) =
      -((homCechMap g M M).app ⦋2⦌ (defect J)) := by
  have he : curv (S.image A A 1 0 J.edge) = (S.tgt.pow s).val 2 • S.image A A 2 0 J.error := by
    rw [image_curv, J.equation, image_smul]
  have h := mixed _ _ _ _ _ (S.tgt.reg_pow s 2) T.fp he hf hz
  apply (homCechValue _ _ _).injective
  rw [← linear_value (base S.comm A) T _ _ (S.image_edge A _ J.residue) rf
    (discrepancy_value _ _ _), h, map_neg, eval_comp (base S.comm A) (base S.comm A) T,
    eval_pull, ra, act_id, Category.comp_id, image_value, defect_value, map_neg]
  exact congrArg Neg.neg (comparison g M M (n := 2) (defect J))

private theorem correct_edge (s : ℕ) (J : LiftedEdges A (S.src.pow s)) (b : E₁ A.V A.V)
    (l : (homCech M M).obj ⦋1⦌) (hb : A.eval A 1 0 b = homCechValue M M _ l)
    (hl : (show (homCech M M).obj ⦋2⦌ from defect J) + δ (homCech M M) l = 0) :
    ∃ z, curv (J.edge + (S.src.pow s).val 1 • b) = (S.src.pow (s+1)).val 2 • z := by
  let K := correct J (S.src.van s) b
  apply S.src.advance A A s 2 0 _ K.error K.equation
  rw [defect_value, show defect K = 0 from (defect_change J (S.src.van s) b l hb).trans hl]
  exact map_zero (homCechValue M M ⦋2⦌)

private theorem correct_iso (s : ℕ) (J : LiftedEdges A (S.src.pow s))
    (f : T₁ T.V T.V) (rf : T.eval T 1 0 f = 𝟙 _)
    (a y : (base S.comm A).V ⟶ T.V) (ra : (base S.comm A).eval₀ T a = 𝟙 _)
    (z : T₁ (base S.comm A).V T.V)
    (hz : diff (S.image A A 1 0 J.edge) f a = (S.tgt.pow s).val 1 • z)
    (b : E₁ A.V A.V) (l : (homCech M M).obj ⦋1⦌)
    (hb : A.eval A 1 0 b = homCechValue M M _ l)
    (y₀ : (homCech ((bc g).obj M) ((bc g).obj M)).obj ⦋0⦌)
    (hy : (base S.comm A).eval₀ T y = homCechValue _ _ _ y₀)
    (h : discrepancy (base S.comm A) T z - (homCechMap g M M).app ⦋1⦌ l +
      δ (homCech ((bc g).obj M) ((bc g).obj M)) y₀ = 0) :
    ∃ z', diff (S.image A A 1 0 (J.edge + (S.src.pow s).val 1 • b)) f
      (a + (S.tgt.pow s).val 0 • y) = (S.tgt.pow (s+1)).val 1 • z' := by
  rw [map_add, image_smul, diff_change, hz, ← smul_add]
  apply S.tgt.advance (base S.comm A) T s 1 0 _ _ rfl
  rw [map_add, map_sub, eval_comp (base S.comm A) (base S.comm A) T, eval_pull,
    map_add, eval₀_smul,
    S.tgt.van, zero_smul, add_zero, ra, act_id, Category.comp_id, image_value, hb,
    comparison, diff_value (base S.comm A) T _ _ (S.image_edge A _ J.residue) rf hy,
    discrepancy_value, ← map_sub, ← map_add, ← add_sub_assoc, ← sub_add_eq_add_sub]
  rw [h, map_zero]

/-- A simultaneous finite-order solution for the edge and the comparison. -/
@[expose] def Approx (f : T₁ T.V T.V) (s : ℕ) (e : E₁ A.V A.V) (a : (base S.comm A).V ⟶ T.V) : Prop :=
  A.eval A 1 0 e = 𝟙 _ ∧ (base S.comm A).eval₀ T a = 𝟙 _ ∧
  (∃ z, curv e = (S.src.pow s).val 2 • z) ∧
    ∃ y, diff (S.image A A 1 0 e) f a = (S.tgt.pow s).val 1 • y

theorem start (f : T₁ T.V T.V) (rf : T.eval T 1 0 f = 𝟙 _) :
    ∃ e a, S.Approx A T f 0 e a := by
  obtain ⟨e,he⟩ := S.src.onto A A (1 : Fin 2) 0 (𝟙 _)
  obtain ⟨a,ha⟩ := S.tgt.onto₀ (base S.comm A) T (𝟙 _)
  refine ⟨e,a,he,ha,?_,?_⟩
  · obtain ⟨z,hz⟩ := (S.src.ker A A 2 0 _).mp (A.zero_curv e he)
    exact ⟨z, by rw [← hz]; change _ = S.src.x.val 2 ^ 1 • z; rw [pow_one]⟩
  · have h : (base S.comm A).eval T 1 0 (diff (S.image A A 1 0 e) f a) = 0 := by
      rw [diff, map_sub, eval_comp (base S.comm A) T T, eval_comp (base S.comm A) (base S.comm A) T,
        S.image_edge A e he,
        rf, eval_pull, eval_pull, ha, act_id, act_id, sub_self]
    obtain ⟨z,hz⟩ := (S.tgt.ker (base S.comm A) T 1 0 _).mp h
    exact ⟨z, by rw [← hz]; change _ = S.tgt.x.val 1 ^ 1 • z; rw [pow_one]⟩

/-- Paper: Complete Lemma I.3.4.2.5, pp. 95–96. The two corrections preserve
the specified edge and the specified comparison at the preceding order. -/
theorem improve (f : T₁ T.V T.V) (hf : curv f = 0) (rf : T.eval T 1 0 f = 𝟙 _)
    (s : ℕ) (e : E₁ A.V A.V) (a : (base S.comm A).V ⟶ T.V) (h : S.Approx A T f s e a) :
    ∃ b y, S.Approx A T f (s+1) (e + (S.src.pow s).val 1 • b)
      (a + (S.tgt.pow s).val 0 • y) := by
  obtain ⟨re, ra, ⟨d', hd⟩, z, hz⟩ := h
  let J : LiftedEdges A (S.src.pow s) := ⟨e,re,d',hd⟩
  obtain ⟨l,hl,y₀,hy⟩ := solve₂ S.hh (M := M) (N := M) (defect J)
    (defect_closed J (S.src.quot 3) (S.src.ann s 3))
    (discrepancy (base S.comm A) T z) (S.mixed_value A T s J f hf rf a ra z hz)
  obtain ⟨b,hb⟩ := S.src.onto A A (1 : Fin 2) 0 (homCechValue M M _ l)
  obtain ⟨y,hy'⟩ := S.tgt.onto₀ (base S.comm A) T (homCechValue ((bc g).obj M) ((bc g).obj M) _ y₀)
  refine ⟨b,y,(unchanged _ _ _ _ (S.src.van s 1) _ _).trans re, ?_,
    S.correct_edge A s J b l hb hl, S.correct_iso A T s J f rf a y ra z hz b l hb y₀ hy' hy⟩
  rw [map_add, eval₀_smul, S.tgt.van, zero_smul, add_zero, ra]

/-- A simultaneous finite-order solution for an intertwiner and its specified image. -/
@[expose] def Matches (e : E₁ A.V A.V) (f : E₁ G.V G.V) (l : (base S.comm A).V ⟶ (base S.comm G).V)
    (s : ℕ) (a : A.V ⟶ G.V) : Prop :=
  (∃ z, diff e f a = (S.src.pow s).val 1 • z) ∧
    ∃ y, l - S.image₀ A G a = (S.tgt.pow s).val 0 • y

theorem diff_sub (e : E₁ P P) (f : E₁ Q Q) (a b : P ⟶ Q) :
    diff e f (a - b) = diff e f a - diff e f b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← diff_add, sub_add_cancel]

private theorem target_diff (e : E₁ A.V A.V) (f : E₁ G.V G.V) (l : (base S.comm A).V ⟶ (base S.comm G).V)
    (hl : diff (S.image A A 1 0 e) (S.image G G 1 0 f) l = 0)
    (s : ℕ) (a : A.V ⟶ G.V) (z : E₁ A.V G.V) (y : (base S.comm A).V ⟶ (base S.comm G).V)
    (hz : diff e f a = (S.src.pow s).val 1 • z)
    (hy : l - S.image₀ A G a = (S.tgt.pow s).val 0 • y) :
    diff (S.image A A 1 0 e) (S.image G G 1 0 f) y = -S.image A G 1 0 z := by
  apply regular (S.tgt.reg_pow s 1) ((base S.comm G).fp_pull 0)
  dsimp only
  rw [← diff_smul, ← hy, diff_sub, hl, S.image_diff, hz, image_smul, zero_sub, smul_neg]

/-- Paper: Complete Lemma I.3.4.2.5, p. 96. Solve the horizontal map problem,
including the discrepancy from the prescribed image. -/
theorem improve_map (e : E₁ A.V A.V) (f : E₁ G.V G.V)
    (re : A.eval A 1 0 e = 𝟙 _) (rf : G.eval G 1 0 f = 𝟙 _)
    (he : curv e = 0) (hf : curv f = 0) (l : (base S.comm A).V ⟶ (base S.comm G).V)
    (hl : diff (S.image A A 1 0 e) (S.image G G 1 0 f) l = 0)
    (s : ℕ) (a : A.V ⟶ G.V) (h : S.Matches A G e f l s a) :
    ∃ b, S.Matches A G e f l (s+1) (a + (S.src.pow s).val 0 • b) := by
  obtain ⟨⟨z,hz⟩, y,hy⟩ := h
  let y₀ := (homCechValue ((bc g).obj M) ((bc g).obj N) ⦋0⦌).symm ((base S.comm A).eval₀ (base S.comm G) y)
  have ry : (base S.comm A).eval₀ (base S.comm G) y = homCechValue ((bc g).obj M) ((bc g).obj N) _ y₀ :=
    ((homCechValue ((bc g).obj M) ((bc g).obj N) _).apply_symm_apply _).symm
  have hδ : δ (homCech ((bc g).obj M) ((bc g).obj N)) y₀ =
      -((homCechMap g M N).app ⦋1⦌ (discrepancy A G z)) := by
    apply (homCechValue ((bc g).obj M) ((bc g).obj N) _).injective
    rw [← diff_value (base S.comm A) (base S.comm G) _ _ (S.image_edge A _ re) (S.image_edge G _ rf) ry,
      S.target_diff A G e f l hl s a z y hz hy, map_neg, image_value, discrepancy_value,
      comparison, map_neg]
  obtain ⟨b₀,hb₀,hb⟩ := solve₁ S.hh _ (discrepancy_closed A G e f a z
    (S.src.quot 2) (S.src.ann s 2) re rf he hf hz) y₀ hδ
  obtain ⟨b,rb⟩ := S.src.onto₀ A G (homCechValue M N _ b₀)
  refine ⟨b,?_,?_⟩
  · rw [diff_add, diff_smul, hz, ← smul_add]
    apply S.src.advance A G s 1 0 _ _ rfl
    rw [map_add, discrepancy_value, diff_value A G _ _ re rf rb, ← map_add, hb₀, map_zero]
  · rw [map_add, image₀_smul, ← sub_sub, hy, ← smul_sub]
    apply S.tgt.advance₀ (base S.comm A) (base S.comm G) s _ _ rfl
    rw [map_sub, ry, image₀_value, rb, comparison, ← map_sub, hb, map_zero]

end Square
end Step
end Masullo.ADII.Site.Lifting
