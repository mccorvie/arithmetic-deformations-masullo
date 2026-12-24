module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Induction

/-! Pass simultaneous solutions to the limit on fixed finite projective presentations. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

namespace Step

variable {B D E F : Δ ⥤ CommRingCat.{0}} {M N : Strat D}
  {u : B ⟶ D}

local notation:max "E₁" P:max Q:max => (pull B (1 : Fin 2) P ⟶ pull B (0 : Fin 2) Q)

variable {p : B ⟶ E} {r : E ⟶ F} {g : D ⟶ F}

local notation:max "T₁" P:max Q:max => (pull E (1 : Fin 2) P ⟶ pull E (0 : Fin 2) Q)
open Model

namespace Square
variable (S : Square u p r g) (A : Model u M) (G : Model u N)
  (T : Model r ((bc g).obj M))

private theorem approxSeq (f : T₁ T.V T.V) (hf : curv f = 0) (rf : T.eval T 1 0 f = 𝟙 _) :
    ∃ (e : ℕ → E₁ A.V A.V) (a : ℕ → ((base S.comm A).V ⟶ T.V)),
      (∀ s, S.Approx A T f s (e s) (a s)) ∧
      (∀ s, ∃ b, e (s+1) = e s + (S.src.pow s).val 1 • b) ∧
      ∀ s, ∃ y, a (s+1) = a s + (S.tgt.pow s).val 0 • y := by
  let X := (E₁ A.V A.V) × ((base S.comm A).V ⟶ T.V)
  let P : ℕ → X → Prop := fun s z => S.Approx A T f s z.1 z.2
  let K : ℕ → X → X → Prop := fun s z z' =>
    (∃ b, z'.1 = z.1 + (S.src.pow s).val 1 • b) ∧ ∃ y, z'.2 = z.2 + (S.tgt.pow s).val 0 • y
  obtain ⟨e,a,ha⟩ := S.start A T f rf
  have init : ∃ z, P 0 z := ⟨(e,a),ha⟩
  have step (s) (z) (h : P s z) : ∃ z', P (s+1) z' ∧ K s z z' := by
    obtain ⟨b,y,hby⟩ := S.improve A T f hf rf s _ _ h
    exact ⟨(_, _), hby, ⟨b,rfl⟩, y,rfl⟩
  obtain ⟨z,hz,hz'⟩ := sequence P K init step
  exact ⟨fun s => (z s).1, fun s => (z s).2, hz, fun s => (hz' s).1, fun s => (hz' s).2⟩

/-- Paper: Complete Lemma I.3.4.2.5, p. 96. The compatible lifted edges and
isomorphisms converge and satisfy the two equations on the complete rings. -/
theorem lift_obj (f : T₁ T.V T.V) (hf : curv f = 0) (rf : T.eval T 1 0 f = 𝟙 _) :
    ∃ (e : E₁ A.V A.V) (a : (base S.comm A).V ⟶ T.V),
      IsIso e ∧ curv e = 0 ∧ IsIso a ∧ diff (S.image A A 1 0 e) f a = 0 := by
  obtain ⟨e,a,h,he,ha⟩ := S.approxSeq A T f hf rf
  obtain ⟨l,hl⟩ := hom_limit (S.src.complete 1) (A.fp_pull 1) (A.fp_pull 0) e he
  obtain ⟨z,hz⟩ := hom_limit (S.tgt.complete 0) (base S.comm A).fp T.fp a ha
  refine ⟨l,z,S.src.unit_edge A l ?_, separated (S.src.complete 2) (A.fp_pull 0) _ ?_,
    S.tgt.unit_map (base S.comm A) T z ?_, separated (S.tgt.complete 1) (T.fp_pull 0) _ ?_⟩
  · obtain ⟨b,hb⟩ := hl 0
    rw [hb]
    exact (unchanged A A _ _ (S.src.van 0 1) _ _).trans (h 0).1
  · intro s
    obtain ⟨b,hb⟩ := hl s
    obtain ⟨w,hw⟩ := (h s).2.2.1
    change l = e s + (S.src.pow s).val 1 • b at hb
    rw [hb, curv_add, hw, ← smul_add]
    exact ⟨_,rfl⟩
  · obtain ⟨y,hy⟩ := hz 0
    change z = a 0 + (S.tgt.pow 0).val 0 • y at hy
    rw [hy, map_add, eval₀_smul, S.tgt.van, zero_smul, add_zero, (h 0).2.1]
  · intro s
    obtain ⟨b,hb⟩ := hl s
    obtain ⟨y,hy⟩ := hz s
    obtain ⟨w,hw⟩ := (h s).2.2.2
    change l = e s + (S.src.pow s).val 1 • b at hb
    change z = a s + (S.tgt.pow s).val 0 • y at hy
    rw [hb, hy, map_add, image_smul, diff_change, hw, ← smul_add]
    exact ⟨_,rfl⟩

private theorem closed (e : E₁ A.V A.V) (f : E₁ G.V G.V)
    (re : A.eval A 1 0 e = 𝟙 _) (rf : G.eval G 1 0 f = 𝟙 _)
    (a : A.V ⟶ G.V) (ha : diff e f a = 0) :
    δ (homCech M N) ((homCechValue M N ⦋0⦌).symm (A.eval₀ G a)) = 0 := by
  apply (homCechValue M N _).injective
  rw [← diff_value A G e f re rf ((homCechValue M N _).apply_symm_apply (A.eval₀ G a)).symm,
    ha, map_zero, map_zero]

private theorem start_map (e : E₁ A.V A.V) (f : E₁ G.V G.V)
    (re : A.eval A 1 0 e = 𝟙 _) (rf : G.eval G 1 0 f = 𝟙 _)
    (l : (base S.comm A).V ⟶ (base S.comm G).V)
    (hl : diff (S.image A A 1 0 e) (S.image G G 1 0 f) l = 0) :
    ∃ a, S.Matches A G e f l 0 a := by
  let z := (homCechValue ((bc g).obj M) ((bc g).obj N) ⦋0⦌).symm ((base S.comm A).eval₀ (base S.comm G) l)
  have hz : δ (homCech ((bc g).obj M) ((bc g).obj N)) z = 0 :=
    closed (base S.comm A) (base S.comm G) _ _ (S.image_edge A e re) (S.image_edge G f rf) _ hl
  obtain ⟨b,hb,hz'⟩ := solve₁ S.hh (M := M) (N := N) 0 (map_zero _) z
    (by rw [hz, map_zero, neg_zero])
  obtain ⟨a,ha⟩ := S.src.onto₀ A G (homCechValue M N _ b)
  rw [zero_add] at hb
  have h : A.eval G 1 0 (diff e f a) = 0 := by
    rw [diff_value A G e f re rf ha, hb, map_zero]
  have h' : (base S.comm A).eval₀ (base S.comm G) (l - S.image₀ A G a) = 0 := by
    rw [map_sub, image₀_value, ha, comparison, ← sub_eq_zero.mp hz']
    exact sub_eq_zero.mpr ((homCechValue ((bc g).obj M) ((bc g).obj N) _).apply_symm_apply _).symm
  obtain ⟨x,hx⟩ := (S.src.ker A G 1 0 _).mp h
  obtain ⟨y,hy⟩ := (S.tgt.ker₀ (base S.comm A) (base S.comm G) _).mp h'
  refine ⟨a,⟨x,?_⟩,y,?_⟩
  · rw [← hx]; change _ = S.src.x.val 1 ^ 1 • x; rw [pow_one]
  · rw [← hy]; change _ = S.tgt.x.val 0 ^ 1 • y; rw [pow_one]

/-- Paper: Complete Lemma I.3.4.2.5, p. 96. Construct a horizontal map on
the complete source with the prescribed image at every positive order. -/
theorem lift_map (e : E₁ A.V A.V) (f : E₁ G.V G.V)
    (re : A.eval A 1 0 e = 𝟙 _) (rf : G.eval G 1 0 f = 𝟙 _)
    (he : curv e = 0) (hf : curv f = 0) (l : (base S.comm A).V ⟶ (base S.comm G).V)
    (hl : diff (S.image A A 1 0 e) (S.image G G 1 0 f) l = 0) :
    ∃ a, diff e f a = 0 ∧
      ∀ s : ℕ, ∃ y, (S.tgt.pow s).val 0 • y = l - S.image₀ A G a := by
  let K := fun s (a b : A.V ⟶ G.V) => ∃ y, b = a + (S.src.pow s).val 0 • y
  obtain ⟨a,h,ha⟩ := sequence (S.Matches A G e f l) K (S.start_map A G e f re rf l hl)
    (fun s x h => by
      obtain ⟨y,hy⟩ := S.improve_map A G e f re rf he hf l hl s x h
      exact ⟨_,hy,y,rfl⟩)
  obtain ⟨z,hz⟩ := hom_limit (S.src.complete 0) A.fp G.fp a ha
  refine ⟨z,separated (S.src.complete 1) (G.fp_pull 0) _ ?_, ?_⟩
  · intro s
    obtain ⟨y,hy⟩ := hz s
    obtain ⟨w,hw⟩ := (h s).1
    change z = a s + (S.src.pow s).val 0 • y at hy
    rw [hy, diff_add, diff_smul, hw, ← smul_add]
    exact ⟨_,rfl⟩
  · intro s
    obtain ⟨y,hy⟩ := hz s
    obtain ⟨w,hw⟩ := (h s).2
    change z = a s + (S.src.pow s).val 0 • y at hy
    rw [hy, map_add, image₀_smul, ← sub_sub, hw, ← smul_sub]
    exact ⟨_,rfl⟩

private theorem divide_zero (e : E₁ A.V A.V) (f : E₁ G.V G.V)
    (re : A.eval A 1 0 e = 𝟙 _) (rf : G.eval G 1 0 f = 𝟙 _)
    (a : A.V ⟶ G.V) (ha : diff e f a = 0) (hz : S.image₀ A G a = 0) :
    ∃ b, S.src.x.val 0 • b = a ∧ diff e f b = 0 ∧ S.image₀ A G b = 0 := by
  have hv := closed A G e f re rf a ha
  have hv' := detect₀ S.hh _ hv (by
    apply (homCechValue ((bc g).obj M) ((bc g).obj N) _).injective
    rw [← comparison, AddEquiv.apply_symm_apply, ← image₀_value, hz, map_zero, map_zero])
  obtain ⟨b,hb⟩ := (S.src.ker₀ A G a).mp ((homCechValue M N _).symm.injective
    (hv'.trans (map_zero _).symm))
  refine ⟨b,hb,?_,?_⟩
  · apply regular (S.src.reg 1) (G.fp_pull 0)
    dsimp only
    rw [← diff_smul, hb, ha, smul_zero]
  · apply regular (S.tgt.reg 0) (base S.comm G).fp
    dsimp only
    have hs : S.image₀ A G (S.src.x.val 0 • b) = S.tgt.x.val 0 • S.image₀ A G b :=
      (act_smul (p := (p.app ⦋0⦌).hom) (Iso.refl _) (Iso.refl _) _ b).trans
        (congrArg (· • S.image₀ A G b) (S.param 0))
    rw [← hs, hb, hz, smul_zero]

theorem faith_orders (e : E₁ A.V A.V) (f : E₁ G.V G.V)
    (re : A.eval A 1 0 e = 𝟙 _) (rf : G.eval G 1 0 f = 𝟙 _)
    (a : A.V ⟶ G.V) (ha : diff e f a = 0) (hz : S.image₀ A G a = 0) (n : ℕ) :
    ∃ b, S.src.x.val 0 ^ n • b = a := by
  induction n generalizing a with
  | zero => exact ⟨a, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨b,hb,hb',hb''⟩ := S.divide_zero A G e f re rf a ha hz
    obtain ⟨z,hz⟩ := ih b hb' hb''
    exact ⟨z, by rw [pow_succ', mul_smul, hz, hb]⟩

end Square
end Step
end Masullo.ADII.Site.Lifting
