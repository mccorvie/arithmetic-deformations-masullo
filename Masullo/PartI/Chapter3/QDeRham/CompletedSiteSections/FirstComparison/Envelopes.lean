module

public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.FirstComparison.Quotients
public import Masullo.GeneralBases.Sec5

/-!
# Finite labelled thickenings and the GB tensor presentation

ADII v1, Theorem 8.2.1, p. 18 and GB v1, Proposition 5.2.1, p. 28.
The ordinary envelope in the special fibre has polynomial blocks over the
reduced coefficient ring. The GB nerve uses tensor powers over the PD base.
We compare the finite quotients by their universal properties, keeping the
specified images of the generators.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.FirstComparison
open CategoryTheory Opposite Crystalline Masullo.ADII.Affine Masullo.ADII.Affine.ClassicalCech
open scoped Pointwise
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
open scoped PiTensorProduct
local notation "Z₀" => botDPRing ℤ
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "Poly(" V ")" => MvPolynomial (Fin (Finset.card V)) (botDPRing ℤ)

section Integral

private theorem bot_map {B : Type} [CommRing B] {I : Ideal B} (δ : DividedPowers I)
    (f : ℤ →+* B) : (Z₀).dividedPowers.IsDPMorphism δ f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ Ideal.span_empty.symm ?_ ?_
  · exact fun _ hx ↦ (Set.notMem_empty _ hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private theorem compatible (D : DividedPowerRing.{0}) (f : ℤ →+* D) :
    Crystalline.DividedPowerRing.IsCompatible Z₀ D f := by
  have hm : (Z₀).ideal.map f = (⊥ : Ideal D) := Ideal.map_bot
  have he : D.ideal + (Z₀).ideal.map f = D.ideal :=
    (congrArg (fun I : Ideal D => D.ideal + I) hm).trans (add_zero _)
  change ∃ δ : DividedPowers (D.ideal + (Z₀).ideal.map f),
    (Z₀).dividedPowers.IsDPMorphism δ f ∧ D.dividedPowers.IsDPMorphism δ (RingHom.id D)
  rw [he]
  exact ⟨D.dividedPowers, bot_map _ _, (DividedPowers.DPMorphism.id _).isDPMorphism⟩

variable (A : SmoothZ)

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. The affine base of GB over the
integers with the zero divided power ideal. -/
@[expose] def base : CrisBase Z₀ where
  R := A.obj
  alg := inferInstanceAs (Algebra ℤ A.obj)
  extends_pd := by
    let f := algebraMap ℤ A.obj
    exact ⟨_, bot_map (I := (Z₀).ideal.map f)
      ((show (Z₀).ideal.map f = ⊥ from Ideal.map_bot).symm ▸ dividedPowersBot _) f⟩

theorem finiteType : Algebra.FiniteType Z₀ (base A).R := by
  have : Algebra.Smooth ℤ A.obj := A.property
  exact inferInstanceAs (Algebra.FiniteType ℤ A.obj)

attribute [local instance] finiteType

variable (V : generatingSets A.obj)

/-- The integral single-block polynomial presentation on the specified labels. -/
@[expose] def present : Poly(V.val) →ₐ[Z₀] (base A).R :=
  MvPolynomial.aeval fun i => (V.val.equivFin.symm i).val

theorem present_X (i : Fin V.val.card) :
    present A V (MvPolynomial.X i) = (V.val.equivFin.symm i).val :=
  MvPolynomial.aeval_X (R := Z₀) (S₁ := (base A).R) (fun j => (V.val.equivFin.symm j).val) i

/-- The hypothesis on the actual labels gives the required smooth presentation. -/
theorem present_surjective : Function.Surjective (present A V) := by
  let p : MvPolynomial (Fin V.val.card) ℤ →ₐ[ℤ] A.obj := present A V
  have hle : Algebra.adjoin ℤ (V.val : Set A.obj) ≤ p.range := by
    apply Algebra.adjoin_le
    intro x hx
    refine ⟨MvPolynomial.X (V.val.equivFin ⟨x, hx⟩), ?_⟩
    exact (present_X A V _).trans (congrArg Subtype.val (V.val.equivFin.symm_apply_apply ⟨x, hx⟩))
  have hall (x : A.obj) : x ∈ p.range :=
    hle (eq_top_iff.mp V.property (Algebra.mem_top : x ∈ (⊤ : Subalgebra ℤ A.obj)))
  exact fun x => hall x

/-- Paper: GB Proposition 5.2.1, p. 28. The precise tensor nerve associated
to the labels. Its index n is the positive ADII precision n+1. -/
@[expose] def gbNerve : Idx ⥤ (AffineCris (base A))ᵒᵖ :=
  AffineCris.nerve (base A) (present A V) (present_surjective A V)

/-- The thickenings in the GB nerve, with the augmentation to A. -/
@[expose] def gb (i : Idx) : Cris (base A) :=
  ((gbNerve A V).obj i).unop.thickening

/-- Image of the specified variable in the given tensor factor. -/
@[expose] def gbVariable (i : Idx) (j : Fin (i.1.len+1)) (v : Fin V.val.card) :
    (gb A V i).B :=
  AffineCris.nerveFactor (base A) (present A V) (present_surjective A V) i j (MvPolynomial.X v)

end Integral

attribute [local instance] finiteType

section Tensor

private theorem tensor_lift {T : Type} [CommRing T] [Algebra Z₀ T]
    {P : Type} [CommRing P] [Algebra Z₀ P] {k : ℕ}
    (f : Fin (k+1) → P →ₐ[Z₀] T) :
    ∃ a : PiTensorProduct Z₀ (fun _ : Fin (k+1) => P) →ₐ[Z₀] T,
      ∀ j, a.comp (PiTensorProduct.singleAlgHom j) = f j := by
  let m := (MultilinearMap.mkPiAlgebra Z₀ (Fin (k+1)) T).compLinearMap
    (fun j => (f j).toLinearMap)
  have hm (x : Fin (k+1) → P) : m x = ∏ j, f j (x j) := rfl
  let a := PiTensorProduct.liftAlgHom m
    (by simp only [hm, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y => by simp only [hm, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])
  refine ⟨a, fun j => AlgHom.ext fun x => ?_⟩
  change PiTensorProduct.lift m (PiTensorProduct.tprod Z₀ (MonoidHom.mulSingle _ j x)) = f j x
  rw [PiTensorProduct.lift.tprod, hm, Finset.prod_eq_single j]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
  · intro l _ hl
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hl, map_one]
  · exact fun h => (h (Finset.mem_univ j)).elim

private def asIntegral {B C : Type} [CommRing B] [CommRing C] [Algebra Z₀ B] [Algebra Z₀ C]
    (g : B →+* C) : B →ₐ[Z₀] C :=
  { __ := g
    commutes' := RingHom.congr_fun (RingHom.ext_int (g.comp (algebraMap Z₀ B)) (algebraMap Z₀ C)) }

end Tensor

section GB

variable (A : SmoothZ) (V : generatingSets A.obj)
local notation "PV" => Poly(V.val)
local notation "powR(" k ")" => PiTensorProduct Z₀ (fun _ : Fin (k+1) => PV)
local notation "π" => present A V
local notation "Q(" k "," n ")" => AffineCris.level (base A) π (present_surjective A V) k n
local notation "fk(" k "," n "," j ")" =>
  AffineCris.factor (base A) π (present_surjective A V) k n j
local notation "prec(" n ")" => (Subtype.mk (n+1) (Nat.zero_lt_succ n) : ℕ+)
local notation "fac(" n ")" => (Subtype.mk (Nat.factorial (n+1)) (Nat.factorial_pos _) : ℕ+)

private theorem factor_aug (k n : ℕ) (j : Fin (k+1)) (v : Fin V.val.card) :
    (Q(k,n)).augmentation (fk(k,n,j) (MvPolynomial.X v)) = (V.val.equivFin.symm v).val := by
  let p := AffineCris.tensorAugmentation (base A) π k
  let h := AffineCris.tensorAugmentation_surjective (base A) π (present_surjective A V) k
  have := AffineCris.tensorPower_smooth (A := Z₀) (P := PV) k
  have he := (Cris.presentation_augmentation (base A) p h fac(n) prec(n)).choose_spec.1
  have hi := (AffineCris.exists_tensorAugmentation (base A) π k).exists.choose_spec j
  exact (RingHom.congr_fun he (PiTensorProduct.singleAlgHom j (MvPolynomial.X v))).trans
    ((AlgHom.congr_fun hi _).trans (present_X A V v))

/-- The residue of a GB factor is its label. -/
theorem gbVariable_aug (i : Idx) (j : Fin (i.1.len+1)) (v : Fin V.val.card) :
    (gb A V i).augmentation (gbVariable A V i j v) = (V.val.equivFin.symm v).val := by
  let e := AffineCris.nerveIsoLevel (base A) π (present_surjective A V) i
  exact (AlgHom.congr_fun e.inv.over (fk(i.1.len,i.2.unop,j) (MvPolynomial.X v))).trans
    (factor_aug A V _ _ _ _)

/-- The GB nerve really has the indicated bound even after transport
from the chosen truncation. -/
theorem gb_bound (i : Idx) :
    (pdSystem (gb A V i).B.dividedPowers).level (i.2.unop+1) = ⊥ := by
  let e := AffineCris.nerveIsoLevel (base A) π (present_surjective A V) i
  have he : (pdSystem (Q(i.1.len,i.2.unop)).B.dividedPowers).level (i.2.unop+1) = ⊥ :=
    truncatedCompatibleEnvelope_smul_pdFiltration_eq_bot Z₀ (algebraMap Z₀ powR(i.1.len))
      (RingHom.ker (AffineCris.tensorAugmentation (base A) π i.1.len).toRingHom)
      fac(i.2.unop) prec(i.2.unop)
  apply le_bot_iff.mp
  intro x hx
  have hz := pd_le e.hom.pd (i.2.unop+1) hx
  rw [he] at hz
  have hi : e.inv.hom (e.hom.hom x) = x := congrArg (fun g => Cris.Hom.hom g x) e.hom_inv_id
  exact Ideal.mem_bot.mpr (hi.symm.trans ((congrArg e.inv.hom (Ideal.mem_bot.mp hz)).trans
    (map_zero _)))

private theorem level_lift (k n : ℕ) (D : DividedPowerRing.{0})
    (p : D →+* A.obj) (hp : RingHom.ker p = D.ideal)
    (hb : (pdSystem D.dividedPowers).level (n+1) = ⊥)
    (x : Fin (k+1) → Fin V.val.card → D)
    (hx : ∀ j v, p (x j v) = (V.val.equivFin.symm v).val) :
    ∃! g : (Q(k,n)).B ⟶ D, ∀ j v, g (fk(k,n,j) (MvPolynomial.X v)) = x j v := by
  let _ : Algebra Z₀ D := inferInstanceAs (Algebra ℤ D)
  let b : Fin (k+1) → PV →ₐ[Z₀] D := fun j => MvPolynomial.aeval (x j)
  obtain ⟨a, ha⟩ := tensor_lift b
  let ε := AffineCris.tensorAugmentation (base A) π k
  let p' : D →ₐ[Z₀] (base A).R := asIntegral p
  have he : p'.comp a = ε := by
    apply PiTensorProduct.algHom_ext
    intro j
    rw [AlgHom.comp_assoc, ha, show ε.comp (PiTensorProduct.singleAlgHom j) = π from
      (AffineCris.exists_tensorAugmentation (base A) π k).exists.choose_spec j]
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, show b j (MvPolynomial.X v) = x j v from MvPolynomial.aeval_X _ _]
    exact (hx j v).trans (present_X A V v).symm
  let T : CompatibleTarget Z₀ (algebraMap Z₀ powR(k)) (RingHom.ker ε.toRingHom) :=
    { object := D
      map := a.toRingHom
      carries := Ideal.map_le_iff_le_comap.mpr fun z hz => by
        rw [← hp]
        exact RingHom.mem_ker.mpr ((AlgHom.congr_fun he z).trans (RingHom.mem_ker.mp hz))
      compat := compatible D _ }
  let Q₀ := truncatedCompatibleEnvelope Z₀ (algebraMap Z₀ powR(k))
    (RingHom.ker ε.toRingHom) fac(n) prec(n)
  obtain ⟨g, ⟨hg, hpd⟩, hu⟩ :=
    truncatedCompatibleEnvelope_existsUnique Z₀ _ _ fac(n) prec(n) T hb
  refine ⟨DividedPowers.DPMorphism.mk' hpd, fun j v => ?_, fun g' hg' => ?_⟩
  · exact (RingHom.congr_fun hg (PiTensorProduct.singleAlgHom j (MvPolynomial.X v))).trans
      ((AlgHom.congr_fun (ha j) _).trans (MvPolynomial.aeval_X (R := Z₀) (x j) v))
  · have hga : asIntegral (C := D) (g'.toRingHom.comp Q₀.map) = a := by
      apply PiTensorProduct.algHom_ext
      intro j
      rw [ha]
      apply MvPolynomial.algHom_ext
      intro v
      exact (hg' j v).trans (MvPolynomial.aeval_X (R := Z₀) (x j) v).symm
    have hh := hu g'.toRingHom ⟨congrArg AlgHom.toRingHom hga, g'.isDPMorphism⟩
    exact DividedPowers.DPMorphism.ext (funext (RingHom.congr_fun hh))

/-- Paper: GB Proposition 5.2.1, p. 28. A list of lifts of the labels
in each vertex gives exactly one PD morphism out of the corresponding
GB thickening, provided the target has the same factorial bound. -/
theorem gb_lift (i : Idx) (D : DividedPowerRing.{0})
    (p : D →+* A.obj) (hp : RingHom.ker p = D.ideal)
    (hb : (pdSystem D.dividedPowers).level (i.2.unop+1) = ⊥)
    (x : Fin (i.1.len+1) → Fin V.val.card → D)
    (hx : ∀ j v, p (x j v) = (V.val.equivFin.symm v).val) :
    ∃! g : (gb A V i).B ⟶ D, ∀ j v, g (gbVariable A V i j v) = x j v := by
  let e := AffineCris.nerveIsoLevel (base A) π (present_surjective A V) i
  let f : (gb A V i).B ⟶ (Q(i.1.len,i.2.unop)).B := DividedPowers.DPMorphism.mk' e.hom.pd
  let r : (Q(i.1.len,i.2.unop)).B ⟶ (gb A V i).B := DividedPowers.DPMorphism.mk' e.inv.pd
  have h₁ : f ≫ r = 𝟙 _ := DividedPowers.DPMorphism.ext (funext fun z =>
    congrArg (fun g => Cris.Hom.hom g z) e.hom_inv_id)
  have h₂ : r ≫ f = 𝟙 _ := DividedPowers.DPMorphism.ext (funext fun z =>
    congrArg (fun g => Cris.Hom.hom g z) e.inv_hom_id)
  obtain ⟨g, hg, hu⟩ := level_lift A V i.1.len i.2.unop D p hp hb x hx
  refine ⟨f ≫ g, fun j v => ?_, fun g' hg' => ?_⟩
  · change (r ≫ f ≫ g) (fk(i.1.len,i.2.unop,j) (MvPolynomial.X v)) = _
    rw [← Category.assoc, h₂, Category.id_comp]
    exact hg j v
  · have h : r ≫ g' = g := hu _ hg'
    rw [← h, ← Category.assoc, h₁, Category.id_comp]

end GB

section SpecialLift

open scoped TensorProduct

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
local notation "MS(" e ")" => MvPolynomial (Fin e) S

private theorem lift_special (D : DividedPowerRing.{0}) (a : MS(e) →+* D)
    (hh : a (MvPolynomial.C h) = 0) (hj : ∀ z ∈ U.J, a z ∈ D.ideal) :
    ∃ f : U.specialEnvelope.object ⟶ D, f.toRingHom.comp (algebraMap MS(e) U.C) = a := by
  let B := trunc (CommAlgCat.of MS(e) MS(e)) 1
  have hk : level (parameter (CommAlgCat.of MS(e) MS(e))) 1 ≤ RingHom.ker a := by
    rw [level, pow_one, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hh
  let b : B →+* D := Ideal.Quotient.lift _ a hk
  have hb : b.comp (algebraMap MS(e) B) = a := Ideal.Quotient.lift_comp_mk _ _ _
  have hc : (U.J.map (algebraMap MS(e) B)).map b ≤ D.ideal := by
    rw [Ideal.map_map, hb, Ideal.map_le_iff_le_comap]
    exact hj
  obtain ⟨f, hf⟩ := exists_lift U.specialEnvelope D b hc
  exact ⟨f, (congrArg (fun u : B →+* D => u.comp (algebraMap MS(e) B)) hf).trans hb⟩

variable (A : SmoothZ) (V : generatingSets A.obj)

private theorem lift_stage {R : Type} [CommRing R] (k : ℕ) (D : DividedPowerRing.{0})
    (p : D →+* R) (hp : RingHom.ker p = D.ideal) (r : A.obj →+* R)
    (x : Fin (k+1) → Fin V.val.card → D)
    (hx : ∀ j v, p (x j v) = r (V.val.equivFin.symm v).val) :
    ∃ f : stageRing A V k ⟶ D, ∀ j v, f (stageVariable A V j v) = x j v := by
  let B := (stage A V).blocks k
  let ev : (S ⊗[ℤ] A.obj) →+* A.obj :=
    (fiberEquiv A).toRingHom.comp (Ideal.Quotient.mk _)
  have hev : ev (algebraMap S (S ⊗[ℤ] A.obj) Polynomial.X) = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one ev, ← map_sub, ← map_one (algebraMap S (S ⊗[ℤ] A.obj)), ← map_sub]
    exact (congrArg (fiberEquiv A)
      (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self (algebraMap S (S ⊗[ℤ] A.obj) h)))).trans (map_zero _)
  let c := (algebraMap ℤ D).comp (Polynomial.evalRingHom (1 : ℤ))
  let a := MvPolynomial.eval₂Hom c (fun i : Fin ((k+1)*V.val.card) =>
    x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  have he : p.comp a = (r.comp ev).comp B.ε.toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · change p (a (MvPolynomial.C Polynomial.X)) = r (ev (B.ε (MvPolynomial.C Polynomial.X)))
        rw [MvPolynomial.eval₂Hom_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hev]
        simp only [c, RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one]
    · intro i
      change p (a (MvPolynomial.X i)) = r (ev (B.ε (MvPolynomial.X i)))
      rw [MvPolynomial.eval₂Hom_X', hx, show B.ε = (stage A V).blockEval k from
        (stage A V).blocks_eval k, ToricPresentation.blockEval, MvPolynomial.aeval_X]
      exact congrArg r (stage_label A V _).symm
  have hh : a (MvPolynomial.C h) = 0 := by
    simp only [a, MvPolynomial.eval₂Hom_C, c, RingHom.comp_apply, Polynomial.coe_evalRingHom,
      h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, map_zero]
  have hj : ∀ z ∈ B.J, a z ∈ D.ideal := by
    intro z hz
    rw [← hp]
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun he z).trans
      ((congrArg (r.comp ev) (show B.ε z = 0 from hz)).trans (map_zero _)))
  obtain ⟨f, hf⟩ := lift_special B D a hh hj
  refine ⟨f, fun j v => (RingHom.congr_fun hf _).trans ?_⟩
  simp only [a, MvPolynomial.eval₂Hom_X', Equiv.symm_apply_apply]

private theorem descend {B D : DividedPowerRing.{0}} (f : B ⟶ D) (n : ℕ)
    (hb : (pdSystem D.dividedPowers).level n = ⊥) :
    ∃ g : quotient B n ⟶ D, residue B n ≫ g = f := by
  have hk : (pdSystem B.dividedPowers).level n ≤ RingHom.ker f.toRingHom := by
    have hu := pd_le f.isDPMorphism n
    rw [hb] at hu
    exact hu
  let g : quotient B n →+* D := Ideal.Quotient.lift _ f.toRingHom hk
  have he : g.comp (residue B n).toRingHom = f.toRingHom := Ideal.Quotient.lift_comp_mk _ _ _
  have hg : (quotient B n).dividedPowers.IsDPMorphism D.dividedPowers g := by
    apply DividedPowers.IsDPMorphism.of_comp _ _ _ (residue B n).toRingHom _ rfl
      (residue B n).isDPMorphism
    rw [he]
    exact f.isDPMorphism
  exact ⟨DividedPowers.DPMorphism.mk' hg, DividedPowers.DPMorphism.ext (funext (RingHom.congr_fun he))⟩

end SpecialLift

section Relative

variable (t : Stage)

/-- PD maps out of a chart are determined by the values on the
labelled variables, including when the residue open changes. -/
theorem chart_hom_ext (hm : t.m = 1) {D : DividedPowerRing.{0}} (f g : chart t ⟶ D)
    (h : ∀ j v, f (identify t hm (t.variableAt j v)) = g (identify t hm (t.variableAt j v))) :
    f = g := by
  let q := residue (stageRing t.A t.V t.a.len) t.n
  have hq : q ≫ f = q ≫ g := by
    apply stageRing_ext
    intro j v
    obtain ⟨u,rfl⟩ := t.V.val.equivFin.surjective v
    have hu := h j u
    rw [identify_variable] at hu
    exact hu
  apply DividedPowers.DPMorphism.ext
  funext y
  obtain ⟨z, rfl⟩ := residue_surjective (stageRing t.A t.V t.a.len) t.n y
  exact ConcreteCategory.congr_hom hq z

/-- Lifts of the restricted labels in a sufficiently bounded test
thickening determine a unique PD map. The closed ring is allowed to
vary by an arbitrary ring homomorphism. -/
theorem chart_lift (hm : t.m = 1) (D : DividedPowerRing.{0})
    {B : Type} [CommRing B] (p : D →+* B) (hp : RingHom.ker p = D.ideal)
    (r : t.A.obj →+* B) (hb : (pdSystem D.dividedPowers).level t.n = ⊥)
    (x : Fin (t.a.len+1) → t.V.val → D) (hx : ∀ j v, p (x j v) = r v.val) :
    ∃! f : chart t ⟶ D, ∀ j v, f (identify t hm (t.variableAt j v)) = x j v := by
  obtain ⟨a, ha⟩ := lift_stage t.A t.V t.a.len D p hp r
    (fun j v => x j (t.V.val.equivFin.symm v)) (fun _ _ => hx _ _)
  obtain ⟨f, hf⟩ := descend a t.n hb
  have h (j v) : f (identify t hm (t.variableAt j v)) = x j v := by
    rw [identify_variable]
    exact (ConcreteCategory.congr_hom hf _).trans
      ((ha j _).trans (congrArg (x j) (t.V.val.equivFin.symm_apply_apply v)))
  exact ⟨f, h, fun g hg => chart_hom_ext t hm g f (fun j v => (hg j v).trans (h j v).symm)⟩

end Relative

section First

/-- Paper: ADII §8.1 (earlier-edition h-completed labelled Zariski site; not the current edition's Part I §2.1.1 definition), p. 54. Hold the parameter index at one,
letting the simplex and positive factorial precision vary independently. -/
@[expose] def first (A : SmoothZ) (V : generatingSets A.obj) (i : Idx) : Stage :=
  ⟨A, V, i.1, 1, ⟨i.2.unop+1, Nat.zero_lt_succ _⟩⟩

variable (A : SmoothZ) (V : generatingSets A.obj) (i : Idx)
local notation "t" => first A V i

/-- Variable of the ordinary chart indexed using the same enumeration as
the GB polynomial presentation. -/
@[expose] def chartVariable (j : Fin (i.1.len+1)) (v : Fin V.val.card) : chart t :=
  residue (stageRing A V i.1.len) (i.2.unop+1) (stageVariable A V j v)

theorem identify_variable_fin (j : Fin (i.1.len+1)) (v : Fin V.val.card) :
    identify t rfl ((t).variableAt j (V.val.equivFin.symm v)) = chartVariable A V i j v := by
  refine (identify_variable t rfl j (V.val.equivFin.symm v)).trans ?_
  exact congrArg (fun w => residue (stageRing A V i.1.len) (i.2.unop+1) (stageVariable A V j w))
    (V.val.equivFin.apply_symm_apply v)

theorem chartVariable_aug (j : Fin (i.1.len+1)) (v : Fin V.val.card) :
    marking t rfl (chartVariable A V i j v) = (V.val.equivFin.symm v).val := by
  erw [← identify_variable_fin, marking_apply]
  exact Stage.augmentation_variable t _ _

/-- At finite precision, PD maps out of a chart are determined by the
specified endpoint variables. -/
theorem chart_ext {T : DividedPowerRing.{0}} (f g : chart t ⟶ T)
    (he : ∀ j v, f (chartVariable A V i j v) = g (chartVariable A V i j v)) : f = g := by
  let q := residue (stageRing A V i.1.len) (i.2.unop+1)
  have hq : q ≫ f = q ≫ g := stageRing_ext A V _ _ he
  apply DividedPowers.DPMorphism.ext
  funext y
  obtain ⟨z, rfl⟩ := residue_surjective (stageRing A V i.1.len) (i.2.unop+1) y
  exact ConcreteCategory.congr_hom hq z

/-- Paper: Complete Theorem I.3.2.1.4, p. 84. At each simplex and each exact
precision, the ordinary special-fibre quotient is isomorphic as a PD ring
to the GB relative envelope of the tensor presentation. The comparison
respects every vertex and generator. -/
theorem exists_chartIso :
    ∃ e : chart t ≅ (gb A V i).B,
      ∀ j v, e.hom (chartVariable A V i j v) = gbVariable A V i j v := by
  let B := gb A V i
  obtain ⟨g, hg, -⟩ := gb_lift A V i (chart t) (marking t rfl) (marking_ker t rfl)
    (quotient_bound _ _) (chartVariable A V i) (chartVariable_aug A V i)
  obtain ⟨a, ha⟩ := lift_stage A V i.1.len B.B B.augmentation.toRingHom B.ker_eq (RingHom.id _)
    (gbVariable A V i) (gbVariable_aug A V i)
  obtain ⟨f, hf⟩ := descend a (i.2.unop+1) (gb_bound A V i)
  have hf' (j v) : f (chartVariable A V i j v) = gbVariable A V i j v :=
    (ConcreteCategory.congr_hom hf (stageVariable A V j v)).trans (ha j v)
  have h₁ : f ≫ g = 𝟙 (chart t) := by
    refine chart_ext A V i _ _ (fun j v => ?_)
    exact (congrArg g (hf' j v)).trans (hg j v)
  have h₂ : g ≫ f = 𝟙 B.B := by
    apply (gb_lift A V i B.B B.augmentation.toRingHom B.ker_eq (gb_bound A V i)
      (gbVariable A V i) (gbVariable_aug A V i)).unique
    · exact fun j v => (congrArg f (hg j v)).trans (hf' j v)
    · exact fun _ _ => rfl
  exact ⟨⟨f, g, h₁, h₂⟩, hf'⟩

/-- The finite comparison in the category of PD rings. -/
def chartIso : chart t ≅ (gb A V i).B := (exists_chartIso A V i).choose

/-- The finite comparison on each integral polynomial generator. -/
theorem chartIso_variable (j : Fin (i.1.len+1)) (v : Fin V.val.card) :
    (chartIso A V i).hom (chartVariable A V i j v) = gbVariable A V i j v :=
  (exists_chartIso A V i).choose_spec j v

/-- The finite PD isomorphism respects the prescribed residue point. -/
theorem chartIso_marking (x : chart t) :
    (gb A V i).augmentation ((chartIso A V i).hom x) = marking t rfl x := by
  let X := gb A V i
  let f : X.B ⟶ botDPRing A.obj := dpMorphismToBot X.B.dividedPowers X.augmentation.toRingHom
    (fun _ hz => RingHom.mem_ker.mp (X.ker_eq.symm ▸ hz))
  let g : chart t ⟶ botDPRing A.obj := dpMorphismToBot (chart t).dividedPowers (marking t rfl)
    (fun _ hz => RingHom.mem_ker.mp ((marking_ker t rfl).symm ▸ hz))
  have h : (chartIso A V i).hom ≫ f = g := by
    apply chart_ext
    intro j v
    exact (congrArg f (chartIso_variable A V i j v)).trans
      ((gbVariable_aug A V i j v).trans (chartVariable_aug A V i j v).symm)
  exact ConcreteCategory.congr_hom h x

/-- The first-level quotient ring compared to the actual GB nerve value. -/
@[expose] def finiteEquiv : (t).ring ≃+* (gb A V i).B :=
  let e := chartIso A V i
  (identify t rfl).trans
    { __ := e.hom.toRingHom
      invFun := e.inv
      left_inv := fun z => ConcreteCategory.congr_hom e.hom_inv_id z
      right_inv := fun z => ConcreteCategory.congr_hom e.inv_hom_id z }

/-- The identification carries the given augmentation to the classical one. -/
theorem finiteEquiv_augmentation (z : (t).ring) :
    (gb A V i).augmentation (finiteEquiv A V i z) = (t).augmentation z :=
  (chartIso_marking A V i _).trans (marking_apply t rfl z)

end First

section Naturality

variable (A : SmoothZ) (V : generatingSets A.obj) {i j : Idx}

/-- The actual simplex and precision maps in the two finite systems agree.
The base-map equality allows the identity restriction of an open, whose
presheaf map need only be propositionally equal to the identity. -/
theorem finiteEquiv_natural (f : i ⟶ j)
    (s : (first A V i).Substitution (first A V j))
    (hs : s.base = 𝟙 A) (hθ : s.θ = f.1) (z : (first A V i).ring) :
    finiteEquiv A V j (s.map z) =
      ((gbNerve A V).map f).unop.ring (finiteEquiv A V i z) := by
  let r : chart (first A V i) ⟶ chart (first A V j) :=
    DividedPowers.DPMorphism.mk' (chartMap_pd s rfl rfl)
  let m : (gb A V i).B ⟶ (gb A V j).B :=
    DividedPowers.DPMorphism.mk' ((gbNerve A V).map f).unop.pd
  have hr (a v) : r (chartVariable A V i a v) = chartVariable A V j (f.1.toOrderHom a) v := by
    let u := V.val.equivFin.symm v
    have hu : (⟨s.base.hom.hom u.val, s.labels _ u.property⟩ : V.val) = u := by
      apply Subtype.ext
      change s.base.hom.hom u.val = u.val
      erw [hs]
      rfl
    rw [← identify_variable_fin, ← identify_variable_fin]
    refine (chartMap_variable s rfl rfl a u).trans ?_
    erw [hu, hθ]
    rfl
  have he : r ≫ (chartIso A V j).hom = (chartIso A V i).hom ≫ m := by
    apply chart_ext
    intro a v
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hr,
      chartIso_variable, chartIso_variable]
    exact (RingHom.congr_fun (AffineCris.nerveFactor_map (base A) (present A V)
      (present_surjective A V) f a) (MvPolynomial.X v)).symm
  exact (congrArg (chartIso A V j).hom (chartMap_apply s rfl rfl z).symm).trans
    (ConcreteCategory.congr_hom he _)

end Naturality

end Masullo.ADII.Site.FirstComparison
