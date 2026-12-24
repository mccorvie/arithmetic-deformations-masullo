module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Basic

/-! # Inverse limits with an inverse defined at three times the order -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDFrame
open CategoryTheory Limits Opposite
local notation "J" => (ℕ+)ᵒᵖ

section
variable {T : Type} [CommRing T] (F : Masullo.System T)
  (D : J ⥤ CommRingCat.{0})

theorem triple (i : ℕ+) : i ≤ 3*i := by
  change i.val ≤ (3*i).val
  rw [PNat.mul_coe, PNat.val_ofNat]
  omega

/-- In the forward direction precision is unchanged. In the reverse direction
the maps from T descend at precision 3n. The two composites are tested
on elements at these same orders. -/
theorem towerEquiv
    (a : ∀ i : ℕ+, D.obj (op i) →+* T ⧸ F.level i.val)
    (b : ∀ i : ℕ+, T →+* D.obj (op i))
    (hk : ∀ i, F.level (3*i).val ≤ RingHom.ker (b i))
    (ha : ∀ {i j : ℕ+} (h : i ≤ j) (x : D.obj (op j)),
      Ideal.Quotient.factor (F.anti (show i.val ≤ j.val from h)) (a j x) =
        a i (D.map (homOfLE h).op x))
    (hab : ∀ i x, a i (b i x) = Ideal.Quotient.mk _ x)
    (hba : ∀ {i j : ℕ+} (h : 3*i ≤ j) (x : D.obj (op j)) (y : T),
      a j x = Ideal.Quotient.mk _ y → D.map (homOfLE ((triple i).trans h)).op x = b i y) :
    ∃ e : (limit D : CommRingCat) ≃+* F.limit,
      ∀ (x : (limit D : CommRingCat)) (i : ℕ+), (e x).val i.val = a i (limit.π D (op i) x) := by
  have hb {i j : ℕ+} (h : i ≤ j) (y : T) : D.map (homOfLE h).op (b j y) = b i y := by
    rw [← hba (i := j) (j := 3*j) le_rfl (b _ y) y (hab _ _), ← ConcreteCategory.comp_apply,
      ← D.map_comp]
    exact hba (Nat.mul_le_mul_left 3 (show i.val ≤ j.val from h)) _ _ (hab _ _)
  let z (i : ℕ+) : F.limit →+* D.obj (op i) :=
    (Ideal.Quotient.lift _ (b i) (hk i)).comp
      ((Pi.evalRingHom _ (3*i).val).comp F.limit.subtype)
  have hz (i : ℕ+) (x : F.limit) (y : T)
      (h : x.val (3*i).val = Ideal.Quotient.mk _ y) : z i x = b i y := by
    change Ideal.Quotient.lift _ (b i) (hk i) (x.val (3*i).val) = _
    rw [h]
    rfl
  let c : Cone D := {
    pt := CommRingCat.of F.limit
    π := {
      app := fun i => CommRingCat.ofHom (z i.unop)
      naturality := by
        intro i j f
        refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
        have h : j.unop ≤ i.unop := leOfHom f.unop
        obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (x.val (3*i.unop).val)
        have he := F.compat x (show (3*j.unop).val ≤ (3*i.unop).val from
          Nat.mul_le_mul_left 3 (show j.unop.val ≤ i.unop.val from h))
        rw [← hy, Ideal.Quotient.factor_mk] at he
        exact (hz _ x y he.symm).trans ((hb h y).symm.trans
          (congrArg (D.map f) (hz _ x y hy.symm).symm)) } }
  let g := (limit.lift D c).hom
  have hg (i : ℕ+) (x : F.limit) : limit.π D (op i) (g x) = z i x :=
    CategoryTheory.congr_fun (limit.lift_π c (op i)) x
  have hw (i : ℕ+) (x : F.limit) : a i (limit.π D (op i) (g x)) = x.val i.val := by
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (x.val (3*i).val)
    have he := F.compat x (show i.val ≤ (3*i).val from triple i)
    rw [← hy, Ideal.Quotient.factor_mk] at he
    rw [hg, hz _ x y hy.symm, hab, he]
  have hi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext n
    have h' : x.val (n+1) = y.val (n+1) := by
      let k : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
      exact (hw k x).symm.trans ((congrArg (fun w => a k (limit.π D (op k) w)) h).trans (hw k y))
    exact (F.compat x (Nat.le_succ n)).symm.trans
      ((congrArg (Ideal.Quotient.factor (F.anti (Nat.le_succ n))) h').trans (F.compat y (Nat.le_succ n)))
  have hs : Function.Surjective g := by
    intro x
    let w (i : ℕ+) := a i (limit.π D (op i) x)
    have hc {i j : ℕ+} (h : i ≤ j) :
        Ideal.Quotient.factor (F.anti (show i.val ≤ j.val from h)) (w j) = w i :=
      (ha h _).trans (congrArg (a i) (CategoryTheory.congr_fun (limit.w D (homOfLE h).op) x))
    let k (n : ℕ) : ℕ+ := ⟨n+1, Nat.succ_pos _⟩
    let y : F.limit := ⟨fun n => Ideal.Quotient.factor (F.anti (Nat.le_succ n)) (w (k n)), by
      rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
      intro n
      exact congrArg (Ideal.Quotient.factor (F.anti (Nat.le_succ n)))
        (hc (i := k n) (j := k (n+1)) (Nat.le_succ _))⟩
    refine ⟨y, Concrete.isLimit_ext _ (limit.isLimit D) _ _ ?_⟩
    intro i
    let j := 3*i.unop
    obtain ⟨u,hu⟩ := Ideal.Quotient.mk_surjective (w j)
    have h : y.val j.val = Ideal.Quotient.mk _ u :=
      (hc (i := j) (j := k j.val) (Nat.le_succ _)).trans hu.symm
    exact (hg i.unop y).trans ((hz i.unop y u h).trans
      ((hba (i := i.unop) (j := j) le_rfl _ u hu.symm).symm.trans
        (CategoryTheory.congr_fun (limit.w D (homOfLE (triple i.unop)).op) x)))
  let e := RingEquiv.ofBijective g ⟨hi, hs⟩
  refine ⟨e.symm, fun x i => (hw i (e.symm x)).symm.trans ?_⟩
  exact congrArg (fun w => a i (limit.π D (op i) w)) (e.apply_symm_apply x)

end
end Masullo.Complete.Crystals.PDFrame
