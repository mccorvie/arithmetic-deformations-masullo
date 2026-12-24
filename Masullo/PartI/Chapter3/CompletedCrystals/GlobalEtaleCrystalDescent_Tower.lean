module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Algebra

/-! # The diagonal tower on an actual principal open -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory


section
variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]

private theorem invert (x y : R) (h : IsNilpotent (x-y)) [IsLocalization.Away y T] :
    IsUnit (algebraMap R T x) := by
  have u : IsUnit (algebraMap R T y) := IsLocalization.Away.algebraMap_isUnit y
  have v := (h.map (algebraMap R T)).isUnit_add_right_of_commute u (Commute.all _ _)
  rwa [map_sub, sub_add_cancel] at v

theorem away_nil (x y : R) (h : IsNilpotent (x-y)) [IsLocalization.Away y T] :
    IsLocalization.Away x T := by
  have h' : IsNilpotent (y-x) := by rw [← neg_sub]; exact h.neg
  obtain ⟨n,a,ha⟩ := (IsLocalization.Away.algebraMap_isUnit_iff
    (S := Localization.Away x) x).mp (invert y x h')
  refine IsLocalization.Away.mk x (invert x y h) ?_ ?_
  · intro z
    obtain ⟨k,b,hb⟩ := IsLocalization.Away.surj y z
    refine ⟨n*k,b * a^k, ?_⟩
    rw [← map_pow, pow_mul, ha, mul_pow, map_mul, map_pow, ← mul_assoc, hb, map_mul]
  · intro b c e
    obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq y e
    refine ⟨n*k, ?_⟩
    rw [pow_mul, ha, mul_pow, mul_right_comm, hk, mul_right_comm]

end

section
variable (P : Presented) (r : P.ring.obj)
local notation "d" => levelThickening P.ring P.list
local notation "L" => listLabel P.ring P.list
local notation "ix" a:arg n:arg => op (op (a, op n, op n))

@[expose] def tower : J ⥤ Δ ⥤ CommRingCat.{0} :=
  Functor.diag J ⋙ (Functor.curry.obj
    ((opOpEquivalence Shape).inverse ⋙ (d).openRings r)).flip

@[expose] def locAt (a : Δ) (n : ℕ+) : P.levels.obj (a, op n, op n) →+*
    ((tower P r).obj (op n)).obj a := (((d).localize r).app (ix a n)).hom

theorem loc_step (a : Δ) {n m : J} (g : n ⟶ m) (x) :
    ((tower P r).map g).app a (locAt P r a n.unop x) =
      locAt P r a m.unop (P.levels.map (CategoryTheory.Prod.mkHom (𝟙 a)
        (CategoryTheory.Prod.mkHom g g)) x) :=
  (d).awayMap_mk (CategoryTheory.Prod.mkHom (𝟙 a) (CategoryTheory.Prod.mkHom g g)).op.op r x

theorem loc_face {a b : Δ} (g : a ⟶ b) (n : ℕ+) (x) :
    ((tower P r).obj (op n)).map g (locAt P r a n x) =
      locAt P r b n (P.levels.map (CategoryTheory.Prod.mkHom g (𝟙 (op n, op n))) x) :=
  (d).awayMap_mk (CategoryTheory.Prod.mkHom g (𝟙 (op n, op n))).op.op r x

/-- The prescribed polynomial scalars at every precision. -/
def scalars : (Functor.const Δ).obj (CommRingCat.of (Polynomial ℤ)) ⟶ limit (tower P r) :=
  limit.lift (tower P r) {
    pt := (Functor.const Δ).obj (CommRingCat.of (Polynomial ℤ))
    π := {
      app n := {
        app a := CommRingCat.ofHom ((locAt P r a n.unop).comp (chartScalar L (a,n,n)))
        naturality := fun {a b} g => ConcreteCategory.hom_ext _ _ fun z =>
          ((loc_face P r g n.unop _).trans (congrArg (locAt P r b n.unop)
            (chartScalar_map L (t := (a,n,n)) (u := (b,n,n)) (g,𝟙 _) z))).symm }
      naturality := fun {n m} g => NatTrans.ext (funext fun a =>
        ConcreteCategory.hom_ext _ _ fun z => ((loc_step P r a g _).trans
          (congrArg (locAt P r a m.unop)
            (chartScalar_map L (t := (a,n,n)) (u := (a,m,m)) (𝟙 _,g,g) z))).symm) } }

@[expose] def completedOpen := overS _ (scalars P r)

@[expose] def proj (a : Δ) (n : ℕ+) := (limit.π (tower P r) (op n)).app a

theorem proj_scalar (a : Δ) (n : ℕ+) (z : Polynomial ℤ) :
    proj P r a n (algebraMap _ ((completedOpen P r).obj a) z) =
      locAt P r a n (chartScalar L (a,op n,op n) z) := by
  change ((scalars P r ≫ limit.π _ (op n)).app a) z = _
  rw [scalars, limit.lift_π]
  rfl

end

section
open scoped TensorProduct
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
variable (A : Sm) (V : generatingSets A.obj)
local notation "B[" n "]" => ToricPresentation.blocks (stage A V) n
local notation "d" => V.val.card
theorem exists_stageAug (n : ℕ) :
    ∃ p : stageRing A V n →+* A.obj, Function.Surjective p ∧
      RingHom.ker p = (stageRing A V n).ideal ∧
      ∀ j i, p (stageVariable A V j i) = (V.val.equivFin.symm i).val := by
  let R := S ⊗[ℤ] A.obj
  have hl : level (algebraMap S R h) 1 = Ideal.span {algebraMap S R h} := pow_one _
  let e := (Ideal.quotEquivOfEq hl).trans (fiberEquiv A)
  let b := (B[n]).toPresentation
  have hs : Function.Surjective b.specialAug := by
    have hcomp : Function.Surjective (b.specialAug.comp (algebraMap P[(n+1)*d] b.C)) := by
      rw [b.specialAug_spec.1]
      exact Ideal.Quotient.mk_surjective.comp b.onto
    exact Function.Surjective.of_comp hcomp
  refine ⟨e.toRingHom.comp b.specialAug, e.surjective.comp hs,
    (RingHom.ker_comp_of_injective _ (f := e.toRingHom) e.injective).trans b.ker_specialAug, ?_⟩
  intro j i
  let X : P[(n+1)*d] := MvPolynomial.X (finProdFinEquiv (j,i))
  refine (congrArg e (RingHom.congr_fun b.specialAug_spec.1 X)).trans ?_
  change fiberEquiv A (Ideal.quotEquivOfEq hl (Ideal.Quotient.mk _ ((B[n]).ε X))) = _
  rw [Ideal.quotEquivOfEq_mk, ToricPresentation.blocks_eval, ToricPresentation.blockEval]
  simp only [X, MvPolynomial.aeval_X, Equiv.symm_apply_apply]
  exact stage_label A V i
end
section

variable {D : J ⥤ CommRingCat.{0}} (c : Cone D)

/-- A Cauchy sequence has an element inducing all its eventual residues. -/
private theorem compatibleResidues (hc : IsLimit c) (t : c.pt)
    (hn : ∀ i : J, (c.π.app i).hom (t ^ i.unop.val) = 0)
    (x : ℕ → c.pt) (hx : ∀ m n, m ≤ n → t ^ m ∣ x m - x n) :
    ∃ y : c.pt, ∀ (i : J) (n : ℕ), i.unop.val ≤ n →
      (c.π.app i).hom y = (c.π.app i).hom (x n) := by
  have eq (i : J) (n : ℕ) (h : i.unop.val ≤ n) :
      (c.π.app i).hom (x i.unop.val) = (c.π.app i).hom (x n) := by
    obtain ⟨d, hd⟩ := hx _ _ h
    rw [← sub_eq_zero, ← map_sub, hd, map_mul, hn, zero_mul]
  let w : (D ⋙ forget CommRingCat).sections :=
    ⟨fun i => (c.π.app i).hom (x i.unop.val), fun {i j} f =>
      (CategoryTheory.congr_fun (c.w f) (x i.unop.val)).trans
        (eq j _ (leOfHom f.unop)).symm⟩
  let h := isLimitOfPreserves (forget CommRingCat) hc
  exact ⟨(Types.isLimitEquivSections h).symm w, fun i n hi =>
    (Types.isLimitEquivSections_symm_apply h w i).trans (eq i n hi)⟩

-- Cancelling the fixed power tⁿ gives another Cauchy sequence. Its limit
-- witnesses divisibility in the limit ring itself.
theorem completeOfRegular (hc : IsLimit c) (t : c.pt)
    (hn : ∀ i : J, (c.π.app i).hom (t ^ i.unop.val) = 0)
    (ht : IsLeftRegular t) : IsAdicComplete (Ideal.span {t}) c.pt := by
  rw [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff]
  simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, sub_zero]
  constructor
  · intro x hx
    refine Concrete.isLimit_ext D hc x 0 fun i => ?_
    obtain ⟨d, hd⟩ := hx i.unop.val
    change (c.π.app i).hom x = (c.π.app i).hom 0
    rw [hd, map_mul, hn, zero_mul, map_zero]
  · intro x hx
    obtain ⟨y, hy⟩ := compatibleResidues c hc t hn x (fun _ _ h => hx h)
    refine ⟨y, fun n => ?_⟩
    choose z hz using fun m => hx (Nat.le_add_right n m)
    have hdiff (i j : ℕ) (h : i ≤ j) : t ^ i ∣ z i - z j := by
      obtain ⟨d, hd⟩ := hx (Nat.add_le_add_left h n)
      refine ⟨-d, ht.pow n ?_⟩
      dsimp only
      rw [mul_sub, ← hz, ← hz, sub_sub_sub_cancel_left, ← mul_assoc, ← pow_add,
        mul_neg, ← hd, neg_sub]
    obtain ⟨u, hu⟩ := compatibleResidues c hc t hn z hdiff
    refine ⟨u, Concrete.isLimit_ext D hc _ _ fun i => ?_⟩
    change (c.π.app i).hom (x n - y) = (c.π.app i).hom (t ^ n * u)
    rw [map_sub, hy i (n + i.unop.val) (Nat.le_add_left _ _), ← map_sub, hz, map_mul,
      map_mul, hu i _ le_rfl]

end

section
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C]

private theorem common_rep (s : Set R) (hs : Algebra.adjoin ℤ s = ⊤)
    (f g : B →+* R) (hl : ∀ y ∈ s, ∃ x, f x = y ∧ g x = y) (r : R) :
    ∃ x, f x = r ∧ g x = r := by
  have hr : r ∈ Algebra.adjoin ℤ s := by rw [hs]; exact Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun r _ => ∃ x, f x = r ∧ g x = r)
    hl ?_ ?_ ?_ hr
  · intro n
    exact ⟨(n : B), map_intCast f n, map_intCast g n⟩
  · rintro u v _ _ ⟨x,h,k⟩ ⟨y,l,m⟩
    exact ⟨x+y, by rw [map_add,h,l], by rw [map_add,k,m]⟩
  · rintro u v _ _ ⟨x,h,k⟩ ⟨y,l,m⟩
    exact ⟨x*y, by rw [map_mul,h,l], by rw [map_mul,k,m]⟩

private theorem localStep {L T : Type} [CommRing L] [CommRing T] [Algebra R L] [Algebra C T]
    (f : R →+* C) (hs : Function.Surjective f) (hn : ∀ x, f x = 0 → IsNilpotent x)
    (x : R) (y : C) [IsLocalization.Away x L] [IsLocalization.Away y T]
    (h : IsNilpotent (f x - y)) (g : L →+* T)
    (he : ∀ z, g (algebraMap R L z) = algebraMap C T (f z)) :
    Function.Surjective g ∧ ∀ z, g z = 0 → IsNilpotent z := by
  have := away_nil (T := T) (f x) y h
  obtain ⟨ha,hb⟩ := localQuot f hs x g he
  refine ⟨ha, fun z hz => ?_⟩
  rw [← RingHom.mem_ker, hb] at hz
  obtain ⟨⟨a,u⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff (.powers x) L).mp hz
  change z * algebraMap R L u.val = algebraMap R L a.val at e
  obtain ⟨n,hn'⟩ := (hn _ a.property).map (algebraMap R L)
  rw [← e, mul_pow] at hn'
  exact ⟨n, ((IsLocalization.map_units L u).pow n).mul_right_cancel
    (hn'.trans (zero_mul _).symm)⟩

end

section
variable (P : Presented) (r : P.ring.obj)
local notation "d" => levelThickening P.ring P.list
local notation "L" => listLabel P.ring P.list
local notation "ix" a:arg n:arg => op (op (a, op n, op n))

private theorem awayStep {I : Type} [SmallCategory I] {R : Type} [CommRing R]
    {A : Iᵒᵖ ⥤ CommRingCat.{0}} (t : Thickening A R) (b : R) {i j : Iᵒᵖ} (g : i ⟶ j)
    (hs : Function.Surjective (A.map g)) (hn : ∀ x, A.map g x = 0 → IsNilpotent x) :
    Function.Surjective ((t.openRings b).map g) ∧
    ∀ z, (t.openRings b).map g z = 0 → IsNilpotent z := by
  refine localStep («L» := Localization.Away (t.rep i b)) (T := Localization.Away (t.rep j b))
    (A.map g).hom hs hn (t.rep i b) (t.rep j b) ?_ (t.awayMap g b) (t.awayMap_mk g b)
  apply t.nil j
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr ((t.nat g (t.rep i b)).trans
    ((t.aug_rep i b).trans (t.aug_rep j b).symm)))

theorem steps (n : ℕ+) (a : Δ) :
    Function.Surjective (((tower P r).map (orderStep n)).app a) ∧
    ∀ x, ((tower P r).map (orderStep n)).app a x = 0 → IsNilpotent x :=
  awayStep (d) r (CategoryTheory.Prod.mkHom (𝟙 a)
    (CategoryTheory.Prod.mkHom (orderStep n) (orderStep n))).op.op
    (diagonalTower_surj P.ring P.list n a) (diagonalTower_nil P.ring P.list n a)

variable (a : Δ)
local notation "B" => listPresentation L a
local notation "T" => Ambient.Bf (Presentation.toAmbient (ToricPresentation.toPresentation B))
  (Presentation.J (ToricPresentation.toPresentation B))
local notation "D" => stageRing P.ring P.list a.len
local notation "X" => ToricPresentation.fractional B
local notation:max "res" n:arg => chartRes L (a, op n, op n)

/-- One lift of the denominator both on the special fibre and on every
diagonal order. The lift may be taken in the polynomial generators. -/
structure Choice where
  aug : D →+* P.ring.obj
  ker : RingHom.ker aug = (D).ideal
  var : ∀ (j : Fin (a.len+1)) i, aug (stageVariable P.ring P.list j i) = (P.list.val.equivFin.symm i).val
  den : T
  special : aug ((X).rho den) = r
  value (n : ℕ+) : chartAug L (a,op n,op n) (res n den) = r

theorem choice : Nonempty (Choice P r a) := by
  obtain ⟨p, _, hk, hp⟩ := exists_stageAug P.ring P.list a.len
  let v := (chartAug L (a, op 1, op 1)).comp (res 1)
  obtain ⟨b,hb,he⟩ := common_rep (P.list.val : Set P.ring.obj) P.list.property
    (p.comp (X).rho) v (by
      intro x hx
      let w : ↥P.list.val := ⟨x,hx⟩
      let i := P.list.val.equivFin w
      let z := MvPolynomial.X (R := Polynomial ℤ) (finProdFinEquiv ((0 : Fin (a.len+1)),i))
      refine ⟨(listIndex L (a, op 1, op 1)).coeff z, ?_, chartAug_point L (a, op 1, op 1) 0 w⟩
      exact (congrArg p (PDFrame.rho_coeff X z)).trans
        ((hp 0 i).trans (congrArg Subtype.val (P.list.val.equivFin.symm_apply_apply w)))) r
  refine ⟨⟨p,hk,hp,b,hb,fun n => ?_⟩⟩
  have h : (1 : ℕ+) ≤ n := one_le
  exact (chartAug_map L (t := (a,op n,op n)) (u := (a,op 1,op 1))
    (𝟙 a,(homOfLE h).op,(homOfLE h).op) (res n b)).symm.trans
      ((congrArg (chartAug L _) (chartRes_change L a h h b)).trans he)

end
end Masullo.Complete.Crystals.EtaleDescent.OpenNerve
