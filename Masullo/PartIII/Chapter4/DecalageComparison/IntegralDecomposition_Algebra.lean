module

public import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_DigitOperators
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
import Masullo.PartIII.Chapter4.DecalageComparison.IntegralDecomposition_Algebra_Imports

/-! The successive digit decompositions of Complete (III.4.5.2.4), pp. 345–346. -/

public section

noncomputable section

namespace Masullo.ADIII.IntegralTate

open CategoryTheory Limits

section Transport

variable {V A B : Type 1} [CommRing V] [AddCommGroup A] [Module V A]
  [AddCommGroup B] [Module V B] {ι : Type} {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Mon" => (Finset Idx × (Idx →₀ ℕ))

private def restrictedEquiv (t : V) (e : A ≃ₗ[V] B) :
    restrictedFamilies t (fun _ : ι => A) ≃ₗ[V] restrictedFamilies t (fun _ : ι => B) :=
  LinearEquiv.ofLinearMap (restrictedMap t fun _ => e.toLinearMap)
    (restrictedMap t fun _ => e.symm.toLinearMap)
    (LinearMap.ext fun _ => Subtype.ext (funext fun _ => e.apply_symm_apply _))
    (LinearMap.ext fun _ => Subtype.ext (funext fun _ => e.symm_apply_apply _))

private theorem mapTateCoeff (t : V) (e : A ≃ₗ[V] B) {n : ℤ}
    (x : restrictedFamilies t (fun _ : {b : Mon // tateDegree b = n} => A)) (b : Mon) :
    tateCoeff (restrictedEquiv t e x) b = e (tateCoeff x b) := by
  by_cases hb : tateDegree b = n
  · rw [tateCoeff, tateCoeff, dite_eq_left hb, dite_eq_left hb]
    rfl
  · rw [tateCoeff, tateCoeff, dite_eq_right hb, dite_eq_right hb, map_zero]

private theorem mapTateDiff (p : ℕ) (lam : ℕ → V) (e : A ≃ₗ[V] B)
    (X : Idx → Module.End V A) (Y : Idx → Module.End V B)
    (he : ∀ i x, e (X i x) = Y i (e x)) (x : Mon → A) (b : Mon) :
    e (tateDiffCoeff p X lam x b) = tateDiffCoeff p Y lam (e ∘ x) b := by
  have hp (i : Idx) (n : ℕ) (a : A) : e ((X i ^ n) a) = (Y i ^ n) (e a) := by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, he, ih]
  simp only [tateDiffCoeff, map_add, map_sum, map_sub, map_zsmul, he, hp,
    Function.comp_apply, apply_ite e, map_zero, map_smul]

/-- Coordinate changes on the coefficient module intertwining the operators give
coordinate changes on the entire Tate complex. -/
private theorem tateCoordinates_transport (t : V) (p : ℕ) (lam : ℕ → V) (e : A ≃ₗ[V] B)
    (X : Idx → Module.End V A) (Y : Idx → Module.End V B)
    (he : ∀ i x, e (X i x) = Y i (e x)) (K : CochainComplex (ModuleCat V) ℤ)
    (hK : TateCoordinates t p X lam K) : Nonempty (TateCoordinates t p Y lam K) := by
  refine ⟨⟨fun n => (hK.equiv n).trans (restrictedEquiv t e), fun n x b => ?_⟩⟩
  change e ((hK.equiv (n+1) (K.d n (n+1) x)).val b) =
    tateDiffCoeff p Y lam (tateCoeff (restrictedEquiv t e (hK.equiv n x))) b.val
  rw [hK.differential, mapTateDiff p lam e X Y he]
  exact congrArg (fun z => tateDiffCoeff p Y lam z b.val)
    (funext fun a => (mapTateCoeff t e (hK.equiv n x) a).symm)

end Transport

section Split

variable {V : Type 1} [CommRing V]
local notation "CC" => CochainComplex (ModuleCat V) ℤ

/-- A cochain retract with specified section. On the complement the scalar homotopy
is obtained by restricting the homotopy of the complementary projector. -/
private def ScalarRetract (a : V) (K L : CC) : Prop :=
  ∃ (p : K ⟶ L) (s : L ⟶ K), s ≫ p = 𝟙 L ∧ Nonempty (Homotopy (a • (𝟙 K - p ≫ s)) 0)

private theorem scalarRetract_refl (a : V) (K : CC) : ScalarRetract a K K := by
  refine ⟨𝟙 _, 𝟙 _, Category.id_comp _, ?_⟩
  rw [Category.id_comp, sub_self, smul_zero]
  exact ⟨Homotopy.refl _⟩

private theorem scalarRetract_trans (a : V) {K L B : CC}
    (e : ScalarRetract a K L) (f : ScalarRetract a L B) : ScalarRetract a K B := by
  obtain ⟨p, s, hs, ⟨h⟩⟩ := e
  obtain ⟨q, u, hu, ⟨k⟩⟩ := f
  refine ⟨p ≫ q, u ≫ s, by rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, hu], ?_⟩
  have H := h.add ((k.compLeft p).compRight s)
  simp only [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.comp_id, Category.assoc, ← smul_add, sub_add_sub_cancel, comp_zero, zero_comp,
    add_zero] at H
  rw [Category.assoc]
  exact ⟨H⟩

/-- A strict retract with null-homotopic scalar on the complementary projector
gives a direct sum with the required scalar homotopy on the second summand. -/
private theorem ScalarRetract.split {a : V} {K L : CC} (e : ScalarRetract a K L) :
    ∃ T : CC, Nonempty (K ≅ biprod L T) ∧ Nonempty (Homotopy (a • 𝟙 T) 0) := by
  obtain ⟨p, s, hs, ⟨h⟩⟩ := e
  let r := kernel.lift p (𝟙 K - p ≫ s) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, Category.comp_id, sub_self])
  have hr : r ≫ kernel.ι p = 𝟙 K - p ≫ s := kernel.lift_ι _ _ _
  have hi : kernel.ι p ≫ r = 𝟙 _ := by
    apply (cancel_mono (kernel.ι p)).mp
    rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id, kernel.condition_assoc,
      zero_comp, sub_zero, Category.id_comp]
  have hsr : s ≫ r = 0 := by
    apply (cancel_mono (kernel.ι p)).mp
    rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      hs, Category.id_comp, sub_self, zero_comp]
  refine ⟨kernel p, ⟨⟨biprod.lift p r, biprod.desc s (kernel.ι p), ?_, ?_⟩⟩, ?_⟩
  · rw [biprod.lift_desc, hr, add_sub_cancel]
  · apply biprod.hom_ext <;> apply biprod.hom_ext'
    all_goals simp only [Category.assoc, Category.id_comp, biprod.lift_fst,
      biprod.lift_snd, biprod.inl_desc_assoc, biprod.inr_desc_assoc, kernel.condition,
      biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd, hs, hi, hsr]
  · have H := (h.compLeft (kernel.ι p)).compRight r
    rw [Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, kernel.condition_assoc,
      zero_comp, sub_zero, Linear.smul_comp, hi, comp_zero, zero_comp] at H
    exact ⟨H⟩

end Split

section Digits

variable {V B R : Type} [CommRing V] [CommRing R] [Algebra V R]
  [CommRing B] [Algebra V B] {l : ℕ}
local notation "Digits[" n "]" => (Fin l → Fin n)
local notation "Rows[" p ";" k "]" => (Digits[p ^ k] → B)

/-- The inclusion of the j-th coefficient space by the k remaining digits, j+k=J. -/
@[expose] def digitSum (p j k : ℕ) (x : Fin l → R) (inc : B →ₐ[V] R) :
    Rows[p;k] →ₗ[V] R where
  toFun z := ∑ a, inc (z a) * ∏ i, x i ^ (p ^ j * (a i).val)
  map_add' y z := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' s y := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum]

/-- The summand with initial base-p digit d in each direction. -/
@[expose] def digitBlock (p j k : ℕ) (x : Fin l → R) (inc : B →ₐ[V] R)
    (d : Digits[p]) (z : Rows[p;k]) : R :=
  digitSum p (j+1) k x inc z * ∏ i, x i ^ (p ^ j * (d i).val)

private def joinDigits (l p k : ℕ) :
    (Fin l → Fin p) × (Fin l → Fin (p ^ k)) ≃ (Fin l → Fin (p ^ (k+1))) :=
  ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans
      (finProdFinEquiv.trans (finCongr (pow_succ p k).symm)))))

private def separateDigit (V B : Type) [CommRing V] [CommRing B] [Algebra V B]
    (l p k : ℕ) :
    ((Fin l → Fin (p ^ (k+1))) → B) ≃ₗ[V] ((Fin l → Fin p) → (Fin l → Fin (p ^ k)) → B) :=
  (LinearEquiv.funCongrLeft V B (joinDigits l p k)).trans (LinearEquiv.curry _ _ _ _)

private theorem digitSum_separate (p j k : ℕ) (x : Fin l → R) (inc : B →ₐ[V] R)
    (z : Rows[p;k+1]) :
    digitSum p j (k+1) x inc z =
      ∑ d, digitBlock p j k x inc d (separateDigit V B l p k z d) := by
  simp only [digitBlock, digitSum, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp (joinDigits l p k), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    change x i ^ (p ^ j * ((d i).val + p * (a i).val)) = _
    rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_succ, add_comm, pow_add]

private theorem digitSum_single (p j k : ℕ) (x : Fin l → R) (inc : B →ₐ[V] R)
    (d : Digits[p]) (z : Rows[p;k]) :
    digitSum p j (k+1) x inc ((separateDigit V B l p k).symm (Pi.single d z)) =
      digitBlock p j k x inc d z := by
  rw [digitSum_separate, LinearEquiv.apply_symm_apply, Finset.sum_eq_single d, Pi.single_eq_same]
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha, digitBlock, map_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem digitBlock_zero (p j k : ℕ) [NeZero p] (x : Fin l → R) (inc : B →ₐ[V] R)
    (z : Rows[p;k]) : digitBlock p j k x inc 0 z = digitSum p (j+1) k x inc z := by
  simp only [digitBlock, Pi.zero_apply, Fin.val_zero, mul_zero, pow_zero, Finset.prod_const_one, mul_one]

private theorem digitSum_injective (p j k : ℕ) [NeZero p] (x : Fin l → R) (inc : B →ₐ[V] R)
    (h : Function.Injective (digitSum p j (k+1) x inc)) :
    Function.Injective (digitSum p (j+1) k x inc) := by
  intro y z hy
  rw [← digitBlock_zero p j k x inc, ← digitBlock_zero p j k x inc,
    ← digitSum_single, ← digitSum_single] at hy
  have he := (separateDigit V B l p k).symm.injective (h hy)
  simpa only [Pi.single_eq_same] using congrFun he 0

private theorem digitSum_last (p j : ℕ) [NeZero p] (x : Fin l → R) (inc : B →ₐ[V] R) :
    ∃ e : Rows[p;0] ≃ₗ[V] B, ∀ z, digitSum p j 0 x inc z = inc (e z) := by
  have : Unique (Fin (p ^ 0)) := by rw [pow_zero]; infer_instance
  refine ⟨LinearEquiv.funUnique _ V B, fun z => ?_⟩
  have h (a : Fin (p ^ 0)) : a.val = 0 := by
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (a.isLt.trans_eq (pow_zero p)))
  simp only [digitSum, LinearMap.coe_mk, AddHom.coe_mk, h, mul_zero, pow_zero,
    Finset.prod_const_one, mul_one, Fintype.sum_unique]
  rfl

end Digits

section OneStep

variable {V A B : Type} [CommRing V] [AddCommGroup A] [Module V A]
  [AddCommGroup B] [Module V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Digits[" n "]" => (Fin l → Fin n)
local notation "LV" => (ULift V : Type 1)
local notation "CC" => CochainComplex (ModuleCat LV) ℤ

/-- An endomorphism on universe-lifted coefficients. -/
@[expose] def endUp (f : Module.End V A) : Module.End (ULift.{1} V) (ULift.{1} A) :=
  ((moduleCatLift V).map (ModuleCat.ofHom f)).hom

/-- The Tate coordinates on the simultaneous lift of ring and coefficients. -/
@[expose] def HasLiftedTate (t : V) (p : ℕ) (X : Idx → Module.End V A)
    (lam : ℕ → V) (K : CC) : Prop :=
  Nonempty (TateCoordinates (ULift.up t) p (endUp ∘ X) (ULift.up ∘ lam) K)

private theorem transportUp {t : V} {p : ℕ} {lam : ℕ → V}
    {X : Idx → Module.End V A} {K : CC}
    (e : A ≃ₗ[V] B) (hK : HasLiftedTate t p X lam K) :
    HasLiftedTate t p (fun q => e.conj (X q)) lam K := by
  let u := ((moduleCatLift V).mapIso e.toModuleIso).toLinearEquiv
  refine tateCoordinates_transport _ _ _ u _ _ ?_ K hK.some
  intro q a
  exact congrArg ULift.up
    (show e (X q a.down) = e.conj (X q) (e a.down) by
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply])

private def liftDigitEquiv {ι : Type} (e : A ≃ₗ[V] (ι → B)) :
    ULift.{1} A ≃ₗ[LV] (ι → ULift.{1} B) where
  toFun a i := ULift.up (e a.down i)
  invFun f := ULift.up (e.symm (fun i => (f i).down))
  left_inv x := congrArg ULift.up (e.symm_apply_apply x.down)
  right_inv f := funext fun i => congrArg ULift.up
    (congrFun (e.apply_symm_apply (fun i => (f i).down)) i)
  map_add' x y := funext fun i => congrArg ULift.up (congrFun (map_add e x.down y.down) i)
  map_smul' a x := funext fun i => congrArg ULift.up (congrFun (map_smul e a.down x.down) i)

private theorem liftDigit_single {ι : Type} [DecidableEq ι] (e : A ≃ₗ[V] (ι → B))
    (d : ι) (z : ULift.{1} B) :
    (liftDigitEquiv e).symm (Pi.single d z) = ULift.up (e.symm (Pi.single d z.down)) := by
  change ULift.up (e.symm (fun i => (Pi.single (M := fun _ => ULift.{1} B) d z i).down)) = _
  congr 2
  funext i
  by_cases h : i = d
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; rfl

/-- Paper: Complete Theorem III.4.5.2.1, p. 346. The purely cochain calculation for
one digit in each direction. The leading maps off digit zero are r times isomorphisms.
The section on weight zero uses the integral quotient of lam 0 by r^(p-1), and
the homotopies on the other weights and the kernel are scaled to the common scalar a. -/
private theorem splitTateDigit (t r a : V) (p : ℕ) [NeZero p] (hp : 1 < p)
    (hr : IsSMulRegular B r) (lam : ℕ → V) (ha : r^(p-1) ∣ a) (hl : r^(p-1) ∣ lam 0)
    (X : Idx → Module.End V A) (e : A ≃ₗ[V] (Digits[p] → B))
    (M : Idx → Digits[p] → Module.End V B)
    (hM : ∀ (i : Fin l) (d : Digits[p]), d i ≠ 0 → ∃ u : B ≃ₗ[V] B, M (i,0) d = r • u.toLinearMap)
    (hact : ∀ q d z, X q (e.symm (Pi.single d z)) =
      e.symm (Pi.single (lowerDigit p q d) (M q d z)))
    (hc : ∀ q s, Commute (X q) (X s))
    (K : CC) (hK : HasLiftedTate t p X lam K) :
    ∃ L : CC, HasLiftedTate t p (fun q : Idx => M (q.1,q.2+1) 0)
      (fun n => lam (n+1)) L ∧ ScalarRetract (ULift.up a) K L := by
  have hr' : IsSMulRegular (ULift.{1} B) (ULift.up r : LV) :=
    fun _ _ h => congrArg ULift.up (hr (congrArg ULift.down h))
  have hM' (i : Fin l) (d : Digits[p]) (h : d i ≠ 0) :
      ∃ u : ULift.{1} B ≃ₗ[LV] ULift.{1} B, endUp (M (i,0) d) = (ULift.up r : LV) • u.toLinearMap := by
    obtain ⟨u,hu⟩ := hM i d h
    exact ⟨((moduleCatLift V).mapIso u.toModuleIso).toLinearEquiv, congrArg endUp hu⟩
  have hact' (q : Idx) (d : Digits[p]) (z : ULift.{1} B) :
      endUp (X q) ((liftDigitEquiv e).symm (Pi.single d z)) =
      (liftDigitEquiv e).symm (Pi.single (lowerDigit p q d) (endUp (M q d) z)) := by
    rw [liftDigit_single, liftDigit_single]
    exact congrArg ULift.up (hact q d z.down)
  obtain ⟨u⟩ := digitReduction_exists p (liftDigitEquiv e) hp (ULift.up r) hr'
    (endUp ∘ X) (fun q d => endUp (M q d)) hM' hact' (fun i j => congrArg endUp (hc i j).eq)
  obtain ⟨m,hm⟩ := hl
  obtain ⟨L,hL,pr,s,he,⟨hh⟩⟩ := initialPairRetract (ULift.up t) _ p (ULift.up ∘ lam)
    ⟨ULift.up m, congrArg ULift.up hm⟩ _ _ u K hK.some
  obtain ⟨c,hc⟩ := ha
  refine ⟨L,hL,pr,s,he,?_⟩
  rw [hc, mul_comm]
  have hs := hh.smul (ULift.up c : LV)
  rw [smul_zero, smul_smul] at hs
  exact ⟨hs⟩

end OneStep

section Iteration

variable {V B R : Type} [CommRing V] [CommRing R] [Algebra V R]
  [CommRing B] [Algebra V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)
local notation "Digits[" n "]" => (Fin l → Fin n)
local notation "Rows[" p ";" k "]" => (Digits[p ^ k] → B)
local notation "LV" => (ULift V : Type 1)
local notation "CC" => CochainComplex (ModuleCat LV) ℤ

/-- Paper: Complete (III.4.5.2.4) and (III.4.5.2.7), pp. 345–346. Action on the
coefficient summands only. The direction i loses one unit of digit j under X_{i,j}.
On a nonzero digit the remaining map is an isomorphism times the given scalar.
Higher indices act diagonally with respect to these digits. -/
@[expose] def DigitAction (p J : ℕ) [NeZero p] (x : Fin l → R) (inc : B →ₐ[V] R)
    (r : ℕ → V) (X : Idx → Module.End V R) : Prop :=
  ∀ j k : ℕ, j + (k+1) = J →
    ∃ M : Idx → Digits[p] → Module.End V Rows[p;k],
      (∀ (i : Fin l) (d : Digits[p]), d i ≠ 0 →
        ∃ u : Rows[p;k] ≃ₗ[V] Rows[p;k], M (i,0) d = r j • u.toLinearMap) ∧
      ∀ q d z, X (q.1,j+q.2) (digitBlock p j k x inc d z) =
        digitBlock p j k x inc (lowerDigit p q d) (M q d z)

private theorem intertwine_pow {A : Type} [AddCommGroup A] [Module V A] (ι : A →ₗ[V] R)
    (X : Module.End V R) (Y : Module.End V A) (h : ∀ z, ι (Y z) = X (ι z)) (m : ℕ) (z : A) :
    ι ((Y ^ m) z) = (X ^ m) (ι z) := by
  induction m with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

private theorem restrictRelations {A : Type} [AddCommGroup A] [Module V A]
    (ι : A →ₗ[V] R) (hi : Function.Injective ι) (p : ℕ) (lam : ℕ → V)
    (X : Idx → Module.End V R) (hc : ∀ q s, Commute (X q) (X s))
    (hrel : ∀ i j, X (i,j) ^ p = lam j • X (i,j+1))
    (j : ℕ) (Y : Idx → Module.End V A)
    (he : ∀ q z, ι (Y q z) = X (q.1,j+q.2) (ι z)) :
    (∀ q s, Commute (Y q) (Y s)) ∧
      ∀ i n, Y (i,n) ^ p = lam (j+n) • Y (i,n+1) := by
  constructor
  · intro q s
    apply LinearMap.ext
    intro z
    apply hi
    rw [mul_apply_eq_comp, mul_apply_eq_comp, he, he, he, he]
    exact DFunLike.congr_fun (hc _ _).eq _
  · intro i n
    apply LinearMap.ext
    intro z
    apply hi
    rw [intertwine_pow ι _ _ (he (i,n)), hrel, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, he]
    rfl

variable (p J : ℕ) [NeZero p] (x : Fin l → R) (inc : B →ₐ[V] R)
  (X : Fin l × ℕ → Module.End V R) (r lam : ℕ → V) (t a : V)

private theorem descendOne (hp : 1 < p) (ha : DigitAction p J x inc r X)
    (hc : ∀ q s, Commute (X q) (X s))
    (hrel : ∀ i j, X (i,j) ^ p = lam j • X (i,j+1))
    (j k : ℕ) (hjk : j + (k+1) = J)
    (hr : IsSMulRegular B (r j)) (hd : r j ^ (p-1) ∣ a) (hl : r j ^ (p-1) ∣ lam j)
    (hi : Function.Injective (digitSum p j (k+1) x inc))
    (Y : Idx → Module.End V Rows[p;k+1])
    (he : ∀ q z, digitSum p j (k+1) x inc (Y q z) =
      X (q.1,j+q.2) (digitSum p j (k+1) x inc z))
    (K : CC) (hK : HasLiftedTate t p Y (fun n => lam (j+n)) K) :
    ∃ (Z : Idx → Module.End V Rows[p;k]) (L : CC),
      (∀ q z, digitSum p (j+1) k x inc (Z q z) =
        X (q.1,j+1+q.2) (digitSum p (j+1) k x inc z)) ∧
      HasLiftedTate t p Z (fun n => lam (j+1+n)) L ∧ ScalarRetract (ULift.up a) K L := by
  obtain ⟨M, hM, hact⟩ := ha j k hjk
  obtain ⟨hcomm, _⟩ := restrictRelations _ hi p lam X hc hrel j Y he
  have hr' : IsSMulRegular Rows[p;k] (r j) :=
    fun _ _ h => funext fun i => hr (congrFun h i)
  obtain ⟨L, hL, hret⟩ := splitTateDigit t (r j) a p hp hr' (fun n => lam (j+n))
    hd hl Y (separateDigit V B l p k) M hM (fun q d z => hi (by
      rw [he, digitSum_single, digitSum_single, hact])) hcomm K hK
  refine ⟨fun q => M (q.1,q.2+1) 0, L, fun q z => ?_, ?_, hret⟩
  · have h := hact (q.1,q.2+1) 0 z
    simp only [lowerDigit, Nat.succ_ne_zero, ite_false, digitBlock_zero] at h
    simpa only [Nat.add_assoc, Nat.add_comm 1] using h.symm
  · have h : (fun n => lam (j+1+n)) = (fun n => lam (j+(n+1))) :=
      funext fun n => congrArg lam (by omega)
    rw [h]
    exact hL

private theorem descendDigits (hp : 1 < p) (ha : DigitAction p J x inc r X)
    (hc : ∀ q s, Commute (X q) (X s))
    (hrel : ∀ i j, X (i,j) ^ p = lam j • X (i,j+1))
    (hr : ∀ j < J, IsSMulRegular B (r j))
    (hdiv : ∀ j < J, r j ^ (p-1) ∣ a ∧ r j ^ (p-1) ∣ lam j)
    (j k : ℕ) (hjk : j + k = J)
    (hi : Function.Injective (digitSum p j k x inc))
    (Y : Idx → Module.End V Rows[p;k])
    (he : ∀ q z, digitSum p j k x inc (Y q z) = X (q.1,j+q.2) (digitSum p j k x inc z))
    (K : CC) (hK : HasLiftedTate t p Y (fun n => lam (j+n)) K) :
    ∃ (Z : Idx → Module.End V B) (L : CC),
      (∀ q z, inc (Z q z) = X (q.1,J+q.2) (inc z)) ∧
      HasLiftedTate t p Z (fun n => lam (J+n)) L ∧ ScalarRetract (ULift.up a) K L := by
  induction k generalizing j K with
  | zero =>
    rw [Nat.add_zero] at hjk
    subst j
    obtain ⟨e, h⟩ := digitSum_last p J x inc
    refine ⟨_, K, ?_, transportUp e hK, scalarRetract_refl _ K⟩
    intro q z
    rw [LinearEquiv.conj_apply_apply, ← h, he, h, LinearEquiv.apply_symm_apply]
  | succ k ih =>
    have hj : j < J := by omega
    obtain ⟨hd, hl⟩ := hdiv j hj
    obtain ⟨Z, L, hZ, hL, hret⟩ := descendOne p J x inc X r lam t a hp ha hc hrel
      j k hjk (hr j hj) hd hl hi Y he K hK
    obtain ⟨W, U, hW, hU, hret'⟩ := ih (j+1) (by omega)
      (digitSum_injective p j k x inc hi) Z hZ L hL
    exact ⟨W, U, hW, hU, scalarRetract_trans _ hret hret'⟩

/-- Paper: Complete Theorem III.4.5.2.1, p. 346. Iterate the digit retract, preserving
the same scalar throughout, and identify the final coefficient module by the marked
inclusion. This includes J=0, when there are no digits to remove. -/
theorem lowerTateDecomposition (hp : 1 < p)
    (hb : Function.Bijective
      (fun c : Digits[p ^ J] → B => ∑ d, inc (c d) * ∏ i, x i ^ (d i).val))
    (ha : DigitAction p J x inc r X)
    (hc : ∀ q s, Commute (X q) (X s))
    (hrel : ∀ i j, X (i,j) ^ p = lam j • X (i,j+1))
    (hr : ∀ j < J, IsSMulRegular B (r j))
    (hdiv : ∀ j < J, r j ^ (p-1) ∣ a ∧ r j ^ (p-1) ∣ lam j)
    (K : CC) (hK : HasLiftedTate t p X lam K) :
    ∃ (Z : Idx → Module.End V B) (L T : CC),
      (∀ i j z, inc (Z (i,j) z) = X (i,J+j) (inc z)) ∧
      HasLiftedTate t p Z (fun n => lam (J+n)) L ∧
      Nonempty (K ≅ biprod L T) ∧ Nonempty (Homotopy ((ULift.up a : LV) • 𝟙 T) 0) := by
  have h : Function.Bijective (digitSum p 0 J x inc) := by
    simpa only [digitSum, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, one_mul] using hb
  let e := LinearEquiv.ofBijective (digitSum p 0 J x inc) h
  let Y := fun q => e.symm.conj (X q)
  have he (q : Idx) z : digitSum p 0 J x inc (Y q z) =
      X (q.1,0+q.2) (digitSum p 0 J x inc z) := by
    change e (e.symm.conj (X q) z) = X (q.1,0+q.2) (e z)
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply, zero_add]
    rfl
  have hy := transportUp e.symm hK
  have hshift : (fun n => lam (0+n)) = lam := funext fun n => congrArg lam (Nat.zero_add n)
  obtain ⟨Z, L, hZ, hL, hret⟩ := descendDigits p J x inc X r lam t a hp ha hc hrel
    hr hdiv 0 J (Nat.zero_add _) h.1 Y he K (by rw [hshift]; exact hy)
  obtain ⟨T, heT, hT⟩ := hret.split
  exact ⟨Z, L, T, fun i j => hZ (i,j), hL, heT, hT⟩

end Iteration

section Upper

variable {V B R : Type} [CommRing V] [CommRing R] [Algebra V R]
  [CommRing B] [Algebra V B] {l : ℕ}
local notation "Idx" => (Fin l × ℕ)

private theorem projection_of_basis {q : ℕ} [NeZero q] (x : Fin l → R) (inc : B →ₐ[V] R)
    (hb : Function.Bijective (fun c : (Fin l → Fin q) → B =>
      ∑ d, inc (c d) * ∏ i, x i ^ (d i).val)) :
    ∃ P : R →ₗ[V] B, ∀ b, P (inc b) = b := by
  let S : ((Fin l → Fin q) → B) →ₗ[V] R := {
    toFun z := ∑ d, inc (z d) * ∏ i, x i ^ (d i).val
    map_add' y z := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    map_smul' a y := by
      simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let e := LinearEquiv.ofBijective S hb
  refine ⟨(LinearMap.proj 0).comp e.symm.toLinearMap, fun b => ?_⟩
  have h : e (Pi.single 0 b) = inc b := by
    change (∑ d : Fin l → Fin q, inc (Pi.single (M := fun _ => B) 0 b d) *
      ∏ i, x i ^ (d i).val) = _
    rw [Finset.sum_eq_single (0 : Fin l → Fin q)]
    · simp only [Pi.single_eq_same, Pi.zero_apply, Fin.val_zero, pow_zero, Finset.prod_const_one,
        mul_one]
    · intro a _ ha
      rw [Pi.single_eq_of_ne ha, map_zero, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  change e.symm (inc b) 0 = _
  rw [← h, LinearEquiv.symm_apply_apply, Pi.single_eq_same]

private theorem cancelEnd {t : V} (ht : IsSMulRegular B t) {X Y : Module.End V B}
    (h : t • X = t • Y) : X = Y :=
  LinearMap.ext fun a => ht (DFunLike.congr_fun h a)

private theorem commute_quotient {t : V} (ht : IsSMulRegular B t) {X Y Z : Module.End V B}
    {n : ℕ} (hX : t • X = Y ^ n) (h : Commute Y Z) : Commute X Z := by
  apply cancelEnd ht
  rw [← smul_mul_assoc, ← mul_smul_comm, hX, (h.pow_left n).eq]

private theorem dividePower (t : V) (u b m : ℕ) (a : V) (ha : Associated a (t ^ b))
    (h : b ≤ m * u) (T : Module.End V B) :
    ∃ Z : Module.End V B, a • (t ^ (m * u - b) • Z) = (t ^ u • T) ^ m := by
  obtain ⟨s, hs⟩ := ha
  refine ⟨(s : V) • T ^ m, ?_⟩
  rw [smul_pow, ← pow_mul, Nat.mul_comm u, smul_smul, smul_smul,
    mul_comm a, mul_assoc, hs, ← pow_add, Nat.sub_add_cancel h]

/-- Integral quotients A for the exterior substitution, including commutation of
their coefficients and divisibility by arbitrarily large powers in the tail. -/
structure UpperDivision (t : V) (p : ℕ) (Y : Idx → Module.End V B) (lam : ℕ → V) where
  A : Idx → Module.End V B
  division : ∀ q, lam q.2 • A q = Y q ^ (p-1)
  next : ∀ q, A q * Y q = Y (tateNext q)
  commute : ∀ q s, Commute (A q) (Y s)
  commuteA : ∀ q s, Commute (A q) (A s)
  decay : ∀ r : ℕ, ∃ N : ℕ, ∀ q : Idx, N ≤ q.2 → ∃ Z : Module.End V B, A q = t ^ r • Z

private theorem upperDivision_of_scaled (t : V) (ht : IsSMulRegular B t) (p : ℕ) (hp : 1 < p)
    (Y : Idx → Module.End V B) (lam : ℕ → V)
    (hc : ∀ q s, Commute (Y q) (Y s)) (hrel : ∀ i j, Y (i,j) ^ p = lam j • Y (i,j+1))
    (u b : ℕ → ℕ) (hY : ∀ q, ∃ T : Module.End V B, Y q = t ^ u q.2 • T)
    (hl : ∀ j, Associated (lam j) (t ^ b j))
    (hbound : ∀ j, b j ≤ (p-1) * u j)
    (hgrowth : ∀ r : ℕ, ∃ N : ℕ, ∀ j ≥ N, r ≤ (p-1) * u j - b j) :
    Nonempty (UpperDivision t p Y lam) := by
  let d (q : Idx) := (p-1) * u q.2 - b q.2
  have hex (q : Idx) : ∃ Z : Module.End V B, lam q.2 • (t ^ d q • Z) = Y q ^ (p-1) := by
    obtain ⟨T, hT⟩ := hY q
    rw [hT]
    exact dividePower t _ _ _ _ (hl q.2) (hbound q.2) T
  choose Z hZ using hex
  let A (q : Idx) := t ^ d q • Z q
  have hr (j : ℕ) : IsSMulRegular B (lam j) := by
    obtain ⟨u, hu⟩ := (hl j).symm
    rw [← hu]
    exact (ht.pow _).mul (u.isSMulRegular B)
  have hcomm (q s) : Commute (A q) (Y s) := commute_quotient (hr q.2) (hZ q) (hc q s)
  refine ⟨⟨A, hZ, fun q => ?_, hcomm, fun q s =>
    commute_quotient (hr q.2) (hZ q) (hcomm s q).symm, fun r => ?_⟩⟩
  · apply cancelEnd (hr q.2)
    rw [← smul_mul_assoc, show lam q.2 • A q = _ from hZ q,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    exact hrel q.1 q.2
  · obtain ⟨N, hN⟩ := hgrowth r
    refine ⟨N, fun q hq => ?_⟩
    obtain ⟨a, ha⟩ := pow_dvd_pow t (show r ≤ d q from hN q.2 hq)
    exact ⟨a • Z q, by rw [smul_smul, ← ha]⟩

/-- Paper: Complete Theorem III.4.5.2.1, p. 347. The scalar divisibilities descend to
the lift by its constant-digit projection. Division by the relation scalars there
gives the commuting operators in the triangular change of exterior generators. -/
theorem upperDivision_of_basis (t : V) (ht : IsSMulRegular B t) (p J : ℕ) [NeZero p]
    (hp : 1 < p) (x : Fin l → R) (inc : B →ₐ[V] R)
    (hb : Function.Bijective (fun c : (Fin l → Fin (p ^ J)) → B =>
      ∑ d, inc (c d) * ∏ i, x i ^ (d i).val))
    (D : Idx → Module.End V R) (lam : ℕ → V) (u b : ℕ → ℕ)
    (hl : ∀ j, Associated (lam j) (t ^ b j))
    (hbound : ∀ j, b (J+j) ≤ (p-1) * u (J+j))
    (hgrowth : ∀ r : ℕ, ∃ N : ℕ, ∀ j ≥ N, r ≤ (p-1) * u (J+j) - b (J+j))
    (Y : Idx → Module.End V B) :
    let X := fun q : Idx => t ^ u q.2 • D q
    (∀ q s, Commute (X q) (X s)) → (∀ i j, X (i,j) ^ p = lam j • X (i,j+1)) →
    (∀ i j z, inc (Y (i,j) z) = X (i,J+j) (inc z)) →
    Nonempty (UpperDivision t p Y (fun j => lam (J+j))) := by
  intro X hc hrel he
  obtain ⟨P, hP⟩ := projection_of_basis x inc hb
  have hi : Function.Injective inc := Function.LeftInverse.injective (g := P) hP
  obtain ⟨hc', hrel'⟩ := restrictRelations inc.toLinearMap hi p lam X hc hrel J Y
    (fun q => he q.1 q.2)
  refine upperDivision_of_scaled t ht p hp Y _ hc' hrel' (fun j => u (J+j)) (fun j => b (J+j))
    (fun q => ?_) (fun j => hl (J+j)) hbound hgrowth
  refine ⟨P.comp ((D (q.1,J+q.2)).comp inc.toLinearMap), LinearMap.ext fun z => ?_⟩
  rw [← hP (Y q z), he q.1 q.2]
  exact P.map_smul _ _

end Upper

end Masullo.ADIII.IntegralTate
