module

public import Masullo.PartI.Chapter1.TaylorModel.DeRham.Cochains
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.FlatSlots
public import Masullo.PartI.Chapter1.TaylorModel.DeRham.OldColumn
public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
import Masullo.PartI.Chapter3.QDeRham.FramedSpecialFibre_Evaluation_Imports

/-!
# Evaluation of the framed double complex at q = 1

Complete, Corollary I.3.2.4.2, p. 89, equation (I.3.2.4.3). Evaluate each block in
the corresponding copy of the special fibre. The chain rule in the distinguished
block and compatibility with the other vertices give a map of bicomplexes over ℤ.
After totalizing, descend through the reduction modulo h and compute the two
augmentations on representatives. The resulting strict diagram is used in
`frameEquiv_reduction`.
-/

noncomputable section
namespace Masullo.ADII.Affine

open CategoryTheory Limits HomologicalComplex₂ ClassicalCech
attribute [local instance] AffineCris.cochainSigns
local notation "upN" => ComplexShape.up ℕ
local notation "S" => Polynomial ℤ
local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Sh" => AdicCompletion Ih S
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "hat(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "H" => ToricPresentation.hCompletion.mapHomologicalComplex upN
local notation "resZ" => ModuleCat.restrictScalars (algebraMap ℤ S)
local notation "η₀" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj completedBaseAug)
local notation "E₀" => ModuleCat.extendScalars completedBaseAug
local notation "baseChange" => Functor.mapHomologicalComplex (E₀) upN
local notation "cls" => flatSlotConnections.vertical.bicomplex
local notation "old" => flatSlotConnections.oldInclude slotConnection_oldSlot
local notation "cechEdge" => ClassicalCech.comparison ≫ fromRow (old)
local notation "formsEdge" => fromColumn (D := cls) flatSlotConnections.vertical.augmentation

variable {d : ℕ} {R : Type} [CommRing R] [Algebra S R]

/-! ### Evaluation on the completed envelopes and on exterior symbols -/

section

open Crystalline ToricPresentation
open scoped Simplicial

variable {e : ℕ}
variable (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
variable (W : generatingSets A.obj) (v : Fin e → Fin W.val.card)

private theorem fibre_exists_evaluationPD
    (hv : ∀ i, ((fiberEquiv A).symm.toRingHom.comp φ.toRingHom)
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ ((stage A W).ε (MvPolynomial.X (v i))))
    (n : ℕ) :
    ∃ t : (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object,
      (∀ (j : Fin (n+1)) (i : Fin e),
        t (algebraMap P[(n+1)*e] (U.blocks n).C (MvPolynomial.X (finProdFinEquiv (j, i)))) =
          vertex A j (φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))))) ∧
      ∀ z : coefficient (U.blocks n),
        completeMap t (specialize (U.blocks n) z) =
          evaluate A W n ((substitution U (stage A W) _ v hv).app ⦋n⦌ z) := by
  obtain ⟨g, hg, he⟩ := substitution_spec U (stage A W) _ v hv ⦋n⦌
  obtain ⟨s, hs, hmap⟩ := specialize_natural (U.blocks n) ((stage A W).blocks n) g
  refine ⟨s ≫ stagePD A W n, ?_, ?_⟩
  · intro j i
    change stagePD A W n (s (algebraMap P[(n+1)*e] (U.blocks n).C
      (MvPolynomial.X (finProdFinEquiv (j, i))))) = _
    rw [hs, hg]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X,
      Equiv.symm_apply_apply, stagePD_X]
    exact congrArg (vertex A j)
      ((stage_label A W (v i)).symm.trans
        ((congrArg (fiberEquiv A) (hv i).symm).trans ((fiberEquiv A).apply_symm_apply _)))
  · intro z
    have hs₁ := ConcreteCategory.congr_hom (completeMap_comp s (stagePD A W n))
      (specialize (U.blocks n) z)
    have hs₂ := congrArg (completeMap (stagePD A W n)).hom.toRingHom (hmap z)
    have hs₃ := congrArg (evaluate A W n) (RingHom.congr_fun he z).symm
    exact hs₁.trans (hs₂.trans hs₃)

private theorem fibre_evaluationPD_block (n m : ℕ) (f : Fin (n+1) → Fin (m+1))
    (tn : (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object)
    (tm : (U.blocks m).specialEnvelope.object ⟶ (envelope A m).object)
    (hn : ∀ (j : Fin (n+1)) (i : Fin e),
      tn (algebraMap P[(n+1)*e] (U.blocks n).C (MvPolynomial.X (finProdFinEquiv (j, i)))) =
        vertex A j (φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i)))))
    (hm : ∀ (j : Fin (m+1)) (i : Fin e),
      tm (algebraMap P[(m+1)*e] (U.blocks m).C (MvPolynomial.X (finProdFinEquiv (j, i)))) =
        vertex A j (φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i)))))
    (z : coefficient (U.blocks n)) :
    ClassicalCech.map (𝟙 A) f (completeMap tn (specialize (U.blocks n) z)) =
      completeMap tm (specialize (U.blocks m) (U.blockMap f z)) := by
  let B := U.blocks n
  let C := U.blocks m
  have hg := B.exists_rename C (ToricPresentation.blockIndex f) (U.blockIndex_eval f)
  refine specialize_square B C hg.choose _ hg.choose_spec tn tm
    (reindex (𝟙 A) f) ?_ z
  intro i
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [B, C, ToricPresentation.blockIndex, Equiv.symm_apply_apply, hn, hm, reindex_vertex]
  rfl

end

section

variable {B T : Type} [CommRing B] [IsNoetherianRing B] [CommRing T]

private theorem fibre_adic_eval_eq (I : Ideal B)
    (f : AdicCompletion I B →+* T) (hker : I ≤ RingHom.ker (f.comp (algebraMap B _)))
    (z : AdicCompletion I B) (p : B)
    (hp : AdicCompletion.evalOneₐ I z = Ideal.Quotient.mk I p) :
    f z = f (algebraMap B _ p) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply RingHom.mem_ker.mp
  apply (Ideal.map_le_iff_le_comap.mpr hker : I.map (algebraMap B _) ≤ RingHom.ker f)
  rw [← AdicCompletion.ker_evalOneₐ_eq_map I I.fg_of_isNoetherianRing, RingHom.mem_ker,
    map_sub, sub_eq_zero]
  exact hp.trans (AdicCompletion.evalOneₐ_of I p).symm

end

section

open ToricPresentation Crystalline KaehlerDifferential SimplexCategory
open scoped TensorProduct Simplicial

section
variable {K X M N M' Y : Type} [CommRing K] [AddCommGroup X] [AddCommGroup M]
  [AddCommGroup N] [AddCommGroup M'] [AddCommGroup Y]
  [Module K M] [Module K N] [Module K M'] {ι : Type} [Fintype ι]

private def fibre_tensor_eval (f : X →ₗ[ℤ] M) (w : ι → N) :
    (ι → X) →ₗ[ℤ] M ⊗[K] N :=
  ∑ i, (((TensorProduct.mk K M N).flip (w i)).restrictScalars ℤ).comp
    (f.comp (LinearMap.proj i))

private theorem fibre_tensor_eval_apply (f : X →ₗ[ℤ] M) (w : ι → N) (x : ι → X) :
    fibre_tensor_eval f w x = ∑ i, f (x i) ⊗ₜ[K] w i := by
  simp only [fibre_tensor_eval, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.restrictScalars_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]

private theorem fibre_tensor_eval_map (f : X →ₗ[ℤ] M) (g : Y →ₗ[ℤ] M')
    (r : M →ₗ[K] M') (q : X → Y) (h : ∀ x, r (f x) = g (q x))
    (w : ι → N) (x : ι → X) :
    r.rTensor N (fibre_tensor_eval f w x) =
      fibre_tensor_eval g w (fun i => q (x i)) := by
  simp only [fibre_tensor_eval_apply, map_sum, LinearMap.rTensor_tmul, h]

end

section
variable {e : ℕ}
variable (U : ToricPresentation e R) (A : SmoothZ)
variable (φ : red(R) ≃+* A.obj)
variable (t : (n : ℕ) → (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object)

private def fibre_ev (a : ℕ) : (U.blocks a).coeff →ₗ[ℤ] slot A a :=
  (((completeMap (t a)).hom.toRingHom.comp (specialize (U.blocks a))).toAddMonoidHom :
    (U.blocks a).coeff →+ slot A a).toIntLinearMap

private def fibre_formsEval (a b : ℕ) :
    ((Fin b ↪o Fin e) → (U.blocks a).coeff) →ₗ[ℤ] rowTerm A (Vertical.forms A b) a :=
  fibre_tensor_eval (fibre_ev U A t a)
    (fun I : Fin b ↪o Fin e => (show Vertical.forms A b from
      exteriorPower.ιMulti A.obj b (fun j => D ℤ A.obj (φ (Ideal.Quotient.mk _
        (U.ε (MvPolynomial.X (I j))))))))

private def fibre_vertexFormula : Prop :=
  ∀ (n : ℕ) (j : Fin (n+1)) (i : Fin e),
      t n (algebraMap P[(n+1)*e] (U.blocks n).C (MvPolynomial.X (finProdFinEquiv (j, i)))) =
        vertex A j (φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))))

private theorem fibre_formsEval_map
    (ht : fibre_vertexFormula U A φ t)
    {a c : ℕ} (f : Fin (a+1) → Fin (c+1))
    (hf : f (Fin.last a) = Fin.last c) (b : ℕ)
    (x : (Fin b ↪o Fin e) → (U.blocks a).coeff) :
    rowMap A (Vertical.forms A b) f hf (fibre_formsEval U A φ t a b x) =
      fibre_formsEval U A φ t c b (fun I => U.blockMap f (x I)) := by
  exact fibre_tensor_eval_map (fibre_ev U A t a) (fibre_ev U A t c)
    (slotMap A f hf) (U.blockMap f)
    (fun z => fibre_evaluationPD_block U A φ a c f (t a) (t c) (ht a) (ht c) z) _ x

end

end

section

open Crystalline ToricPresentation
variable {k : ℕ}
variable (F : FramedPresentation d k R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)

-- First residues suffice in both completions. On a polynomial representative
-- the section equation identifies the two residues after evaluation.
private theorem fibre_section_evaluation
    {T : Type} [CommRing T] (g : A.obj →+* T) (ev : F.presentation.coeff →+* T)
    (he : ∀ p : P[d+k], ev (F.presentation.polynomial p) =
      g (φ (Ideal.Quotient.mk _ (F.presentation.ε p))))
    (x : hat(R)) :
    ev (F.sectionQ x) = g (φ (AdicCompletion.evalOneₐ _ x)) := by
  have : IsNoetherianRing R := isNoetherianRing_of_surjective P[d+k] R
    F.presentation.ε.toRingHom F.presentation.onto
  let f := ev.comp F.fromAdic.toRingHom
  let I : Ideal R := Ideal.span {algebraMap S R h}
  let q := Ideal.Quotient.mk I
  have hpoly (p : P[d+k]) : f (algebraMap _ _ p) = g (φ (q (F.presentation.ε p))) :=
    (congrArg ev (F.exists_fromAdic.exists.choose_spec.1 p)).trans (he p)
  have hfker : F.presentation.a ≤ RingHom.ker (f.comp (algebraMap P[d+k] _)) := by
    have hf : F.presentation.a = RingHom.ker (q.comp F.presentation.ε.toRingHom) := by
      change F.presentation.J ⊔ Ideal.span {MvPolynomial.C h} =
        RingHom.ker (q.comp F.presentation.ε.toRingHom)
      rw [← RingHom.comap_ker, Ideal.mk_ker]
      have hi : I = (Ideal.span {MvPolynomial.C h}).map F.presentation.ε.toRingHom := by
        rw [Ideal.map_span, Set.image_singleton]
        exact congrArg (fun z : R => Ideal.span {z}) (F.presentation.ε.commutes h).symm
      rw [hi, Ideal.comap_map_of_surjective F.presentation.ε.toRingHom F.presentation.onto,
        ← RingHom.ker_eq_comap_bot, sup_comm, Presentation.J]
    intro p hp
    rw [hf] at hp
    change f (algebraMap _ _ p) = 0
    have hq : q (F.presentation.ε p) = 0 := RingHom.mem_ker.mp hp
    rw [hpoly, hq, map_zero, map_zero]
  have hr (r : R) : ev (F.sectionQ (algebraMap R _ r)) = g (φ (q r)) := by
    obtain ⟨p, rfl⟩ := F.presentation.onto r
    refine (congrArg ev (F.exists_sectionQ.exists.choose_spec (F.presentation.ε p))).trans ?_
    exact (fibre_adic_eval_eq F.presentation.a f hfker (F.sectionMap (F.presentation.ε p)) p
      (F.exists_section.exists.choose_spec.2 p)).trans (hpoly p)
  let u := ev.comp F.sectionQ.toRingHom
  have hker : I ≤ RingHom.ker (u.comp (algebraMap R _)) := by
    apply Ideal.span_le.mpr
    intro r hr'
    obtain rfl := Set.mem_singleton_iff.mp hr'
    change ev (F.sectionQ (algebraMap R _ (algebraMap S R h))) = 0
    rw [hr, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero, map_zero]
  obtain ⟨r, hr'⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I x)
  exact (fibre_adic_eval_eq I u hker x r hr'.symm).trans
    ((hr r).trans (congrArg (fun a => g (φ a)) hr'))
end

/-! ### Chain rule in the distinguished block -/

section

open ClassicalCech.PDVertical Crystalline
open scoped TensorProduct Pointwise

section

variable {D E : DividedPowerRing.{0}} {N : Type}
  [AddCommGroup N] [Module (pdCompletion E) N]
  [Module.Finite (pdCompletion E) N] [Module.Projective (pdCompletion E) N]

-- Work one level higher before differentiating. Continuity identifies the
-- result at level n with the algebraic chain rule on a representative.
private theorem fibre_complete_chain_rule {ι : Type} [Fintype ι]
    {X : Type} (t : D ⟶ E) (s : X → pdCompletion D) (z : X)
    (op : ι → X → X) (δ : ι → D → D) (w : ι → N)
    (conn : pdCompletion E → N)
    (hconn : ∀ n {x y}, pdProjection E (n+1) x = pdProjection E (n+1) y →
      conn x ≡ conn y [SMOD moduleLevel E N n])
    (hδ : ∀ (i : ι) (n : ℕ) (a : D), (s z).val (n+1) = Ideal.Quotient.mk _ a →
      (s (op i z)).val n = Ideal.Quotient.mk _ (δ i a))
    (halg : ∀ a : D, conn (toPDCompletion E (t a)) =
      ∑ i, toPDCompletion E (t (δ i a)) • w i) :
    conn (completeMap t (s z)) = ∑ i, (show pdCompletion E from completeMap t (s (op i z))) • w i := by
  apply moduleLevel_ext (D := E)
  intro n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((s z).val (n+1))
  have he : pdProjection E (n+1) (completeMap t (s z)) =
      pdProjection E (n+1) (toPDCompletion E (t a)) := by
    exact (pdProjection_apply E (n+1) _).trans
      ((completeMap_val t (s z) (n+1) a ha.symm).trans (pdProjection_of E (n+1) (t a)).symm)
  refine (hconn n he).trans ?_
  rw [halg, SModEq.sub_mem, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hi : pdProjection E n (completeMap t (s (op i z))) =
      pdProjection E n (toPDCompletion E (t (δ i a))) := by
    exact (pdProjection_apply E n _).trans
      ((completeMap_val t (s (op i z)) n (δ i a) (hδ i n a ha.symm)).trans
        (pdProjection_of E n (t (δ i a))).symm)
  rw [← sub_smul]
  exact Submodule.smul_mem_smul (RingHom.mem_ker.mpr (by rw [map_sub, hi, sub_self]))
    Submodule.mem_top

end

section

variable {D E : DividedPowerRing.{0}}

private def fibre_piDerivation {ι : Type}
    (δ : ι → DividedPowerDerivation ℤ D (algebraMap ℤ D) D) :
    DividedPowerDerivation ℤ D (algebraMap ℤ D) (ι → D) where
  toDerivation := Derivation.mk' (LinearMap.pi fun i => (δ i).toDerivation.toLinearMap)
    (fun x y => funext fun i => (δ i).leibniz x y)
  map_ringHom' := fun x => funext fun i => (δ i).map_ringHom' x
  map_dpow' := fun n hn x hx => funext fun i => (δ i).map_dpow n hn x hx

private def fibre_formMap {ι : Type} [Fintype ι] {N : Type} [AddCommGroup N]
    [Module (pdCompletion E) N] (t : D ⟶ E) (w : ι → N) :
    letI := Module.compHom N (toPDCompletion E).toRingHom
    (ι → D) →ₛₗ[t.toRingHom] N :=
  letI := Module.compHom N (toPDCompletion E).toRingHom
  { toFun := fun x => ∑ i, (toPDCompletion E).toRingHom (t.toRingHom (x i)) • w i
    map_add' := fun x y => by
      simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    map_smul' := fun a x => by
      change (∑ i, (toPDCompletion E).toRingHom (t.toRingHom (a * x i)) • w i) =
        (toPDCompletion E).toRingHom (t.toRingHom a) •
          ∑ i, (toPDCompletion E).toRingHom (t.toRingHom (x i)) • w i
      simp only [map_mul, mul_smul, Finset.smul_sum] }

end

section

open ToricPresentation KaehlerDifferential
local notation "En(" U ")" => Presentation.specialEnvelope (ToricPresentation.toPresentation U)

variable {e : ℕ}
  (U : ToricPresentation e R)

private def fibre_pdPartial (i : Fin e) :
    DividedPowerDerivation ℤ (En(U)).object (algebraMap ℤ (En(U)).object) (En(U)).object :=
  let c := CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let hd := (c.jackson_specialFiber U.toric i).choose_spec
  { toDerivation := (c.jackson_specialFiber U.toric i).choose
    map_ringHom' := (c.jackson_specialFiber U.toric i).choose.map_algebraMap
    map_dpow' := fun n hn x hx => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact hd.2.2 x hx j }

private theorem fibre_pdPartial_polynomial (i : Fin e) (p : P[e]) :
    fibre_pdPartial U i (algebraMap P[e] U.C p) =
      algebraMap P[e] U.C (MvPolynomial.pderiv i p) :=
  ((CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩).jackson_specialFiber
    U.toric i).choose_spec.2.1 p

private theorem fibre_pdPartial_residue (i : Fin e) (z : coefficient U) (n : ℕ)
    (a : (En(U)).object)
    (ha : (specialize U z).val (n+1) =
      Ideal.Quotient.mk ((pdSystem (En(U)).object.dividedPowers).level (n+1)) a) :
    (specialize U (U.partialOp i z)).val n =
      Ideal.Quotient.mk ((pdSystem (En(U)).object.dividedPowers).level n)
        (fibre_pdPartial U i a) := by
  let c := CompletionPair.localPolynomial U.toPresentation ⟨e, ⟨AlgEquiv.refl⟩⟩
  let V := (pdSystem (En(U)).object.dividedPowers).limit
  have h₁ := congrArg (fun x : V => x.val (n+1)) (specialize_eq_specialFiberEquiv U z)
  have h₂ := congrArg (fun x : V => x.val n) (specialize_eq_specialFiberEquiv U (U.partialOp i z))
  exact h₂.trans (c.jackson_completedFiber U.toric i z n a (h₁.symm.trans ha))

private theorem fibre_polynomial_scalar (p : S) :
    algebraMap P[e] U.C (MvPolynomial.C p) = (p.eval 1 : ℤ) := by
  let f := (algebraMap P[e] U.C).comp MvPolynomial.C
  have h0 : f h = 0 := by
    have hz : Ideal.Quotient.mk (level (algebraMap S P[e] h) 1) (MvPolynomial.C h) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, level, pow_one]
      exact Ideal.mem_span_singleton_self _
    exact (congrArg (En(U)).algebraMap.toRingHom hz).trans (map_zero _)
  obtain ⟨w, hw⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := (1 : ℤ))
  have he := congrArg f hw
  rw [map_sub, map_mul, show f (Polynomial.X - Polynomial.C 1) = 0 from h0,
    zero_mul, sub_eq_zero] at he
  exact he.trans (map_intCast (f.comp Polynomial.C) (p.eval 1))

end

section

open ToricPresentation KaehlerDifferential
local notation "En(" U ")" => Presentation.specialEnvelope (ToricPresentation.toPresentation U)

variable {e k : ℕ}
  (U : ToricPresentation ((k+1)*e) R) (A : SmoothZ)
local notation "E0" => DividedPowerEnvelope.object (ClassicalCech.envelope A k)
local notation "V" => pdCompletion E0
local notation "M" => (V ⊗[A.obj] Ω[A.obj⁄ℤ])

-- Only the last vertex contributes to the derivative of a coordinate.
private theorem fibre_last_X {B N : Type} [CommRing B] [AddCommGroup N] [Module B N]
    (g : U.C →+* B) (w : Fin e → N) (v : Fin (k+1)) (i : Fin e) :
    (∑ j : Fin e, g (fibre_pdPartial U (finProdFinEquiv (Fin.last k, j))
      (algebraMap P[(k+1)*e] U.C (MvPolynomial.X (finProdFinEquiv (v, i))))) • w j) =
        if v = Fin.last k then w i else 0 := by
  simp only [fibre_pdPartial_polynomial, MvPolynomial.pderiv_X, Pi.single_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hv : v = Fin.last k
  · simp only [hv, true_and, ite_true, apply_ite, map_one, map_zero, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [hv, false_and, ite_false, map_zero, zero_smul, Finset.sum_const_zero]

-- Compare two PD derivations. Agreement on the polynomial generators extends
-- to the envelope by its universal property for divided power derivations.
private theorem fibre_algebraic_chain_rule
    (t : (En(U)).object ⟶ E0) (l : Fin e → A.obj)
    (ht : ∀ j i, t (algebraMap P[(k+1)*e] U.C (MvPolynomial.X (finProdFinEquiv (j, i)))) =
      vertex A j (l i)) (a : U.C) :
    letI : Algebra A.obj V := (star A k).toAlgebra
    slotEnvelopeDerivation A k (t a) =
        ∑ i : Fin e, ((toPDCompletion E0).toRingHom
          (t (fibre_pdPartial U (finProdFinEquiv (Fin.last k, i)) a))) ⊗ₜ[A.obj] D ℤ A.obj (l i) := by
  let : Algebra A.obj V := (star A k).toAlgebra
  let : Module E0 M := Module.compHom M (toPDCompletion E0).toRingHom
  let T := (En(U)).object
  let δ (i : Fin e) := fibre_pdPartial U (finProdFinEquiv (Fin.last k, i))
  let D₁ := fibre_piDerivation δ
  let D₂ := slotEnvelopeDerivation A k
  let w (i : Fin e) : M := (1 : V) ⊗ₜ[A.obj] D ℤ A.obj (l i)
  let F := fibre_formMap t w
  let p : P[(k+1)*e] →+* T := algebraMap P[(k+1)*e] U.C
  let L := F.toAddMonoidHom.comp D₁.toDerivation.toLinearMap.toAddMonoidHom
  let J := D₂.toDerivation.toLinearMap.toAddMonoidHom.comp t.toRingHom.toAddMonoidHom
  have h (b : P[(k+1)*e]) : L (p b) = J (p b) := by
    have hx (j : Fin ((k+1)*e)) : L (p (MvPolynomial.X j)) = J (p (MvPolynomial.X j)) := by
      obtain ⟨⟨v, i⟩, rfl⟩ := finProdFinEquiv.surjective j
      have hl : J (p (MvPolynomial.X (finProdFinEquiv (v, i)))) =
          if v = Fin.last k then w i else 0 := by
        change slotEnvelopeDerivation A k (t (p (MvPolynomial.X (finProdFinEquiv (v, i))))) = _
        exact (congrArg (slotEnvelopeDerivation A k) (ht v i)).trans
          (lastDerivation_vertex A k (slotBaseDerivation A k) v (l i))
      exact (fibre_last_X U ((toPDCompletion E0).toRingHom.comp t.toRingHom)
        w v i).trans hl.symm
    induction b using MvPolynomial.induction_on with
    | C c =>
      change L (algebraMap P[(k+1)*e] U.C (MvPolynomial.C c)) =
        J (algebraMap P[(k+1)*e] U.C (MvPolynomial.C c))
      rw [fibre_polynomial_scalar U]
      change F (D₁ ((c.eval 1 : ℤ) : T)) = D₂ (t.toRingHom ((c.eval 1 : ℤ) : T))
      have h₁ := D₁.map_ringHom' (c.eval 1)
      have h₂ := D₂.map_ringHom' (c.eval 1)
      rw [eq_intCast] at h₁ h₂
      exact (congrArg F h₁).trans ((map_zero F).trans
        ((congrArg D₂ (map_intCast t.toRingHom (c.eval 1))).trans h₂).symm)
    | add b c hb hc =>
      exact (congrArg L (map_add p b c)).trans ((map_add L _ _).trans
        ((congrArg₂ (· + ·) hb hc).trans ((map_add J _ _).symm.trans
          (congrArg J (map_add p b c)).symm)))
    | mul_X b j hb =>
      let x := p b
      let y := p (MvPolynomial.X j)
      have hF (a b : T) : F (a • D₁ b) = t.toRingHom a • F (D₁ b) :=
        F.map_smulₛₗ a (D₁ b)
      refine (congrArg L (map_mul p b (MvPolynomial.X j))).trans
        (Eq.trans ?_ (congrArg J (map_mul p b (MvPolynomial.X j))).symm)
      change F (D₁ (x*y)) = D₂ (t.toRingHom (x*y))
      calc
        F (D₁ (x*y)) = F (x • D₁ y + y • D₁ x) := congrArg F (D₁.leibniz x y)
        _ = F (x • D₁ y) + F (y • D₁ x) := map_add F _ _
        _ = t.toRingHom x • D₂ (t.toRingHom y) + t.toRingHom y • D₂ (t.toRingHom x) :=
          congrArg₂ (· + ·) ((hF x y).trans (congrArg (t.toRingHom x • ·) (hx j)))
            ((hF y x).trans (congrArg (t.toRingHom y • ·) hb))
        _ = D₂ (t.toRingHom (x*y)) := ((congrArg D₂ (map_mul t.toRingHom x y)).trans
          (D₂.leibniz (t.toRingHom x) (t.toRingHom y))).symm
  have he := envelopeDerivation_natural (En(U)) _ t F D₁ D₂ (fun q => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact h b) a
  refine he.symm.trans ?_
  change (∑ i : Fin e, (toPDCompletion E0).toRingHom (t.toRingHom (δ i a)) • w i) = _
  simp only [w, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

end

section

open ToricPresentation KaehlerDifferential
local notation "En(" U ")" => Presentation.specialEnvelope (ToricPresentation.toPresentation U)

variable {e : ℕ}
  (U : ToricPresentation e R) (A : SmoothZ) (a : ℕ)
local notation "B" => ToricPresentation.blocks U (a+1)
local notation "E0" => DividedPowerEnvelope.object (ClassicalCech.envelope A (a+1))
local notation "V" => pdCompletion E0
local notation "M" => (V ⊗[A.obj] Ω[A.obj⁄ℤ])

private theorem fibre_star_chain_rule
    (t : (En(B)).object ⟶ E0) (l : Fin e → A.obj)
    (ht : ∀ j i, t (algebraMap P[(a+2)*e] (ToricPresentation.blocks U (a+1)).C
      (MvPolynomial.X (finProdFinEquiv (j, i)))) =
      vertex A j (l i)) (z : coefficient B) :
    letI : Algebra A.obj V := (star A (a+1)).toAlgebra
    (slotConnection A (a+1)).toLinearMap (completeMap t (specialize B z)) =
      ∑ i : Fin e, (show V from completeMap t (specialize B (U.starPartial a i z))) ⊗ₜ[A.obj]
        D ℤ A.obj (l i) := by
  let : Algebra A.obj V := (star A (a+1)).toAlgebra
  let : Algebra.Smooth ℤ A.obj := A.property
  let conn : V → M := (slotConnection A (a+1)).toLinearMap
  let δ (i : Fin e) := fibre_pdPartial B (finProdFinEquiv (Fin.last (a+1),i))
  let w (i : Fin e) : M := (1 : V) ⊗ₜ[A.obj] D ℤ A.obj (l i)
  have hm (r : V) (i : Fin e) : r • w i = r ⊗ₜ[A.obj] D ℤ A.obj (l i) := by
    simp only [w, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h := fibre_complete_chain_rule t (specialize B) z (fun i b => U.starPartial a i b)
    (fun i b => δ i b) w conn (fun n _ _ h => slotConnection_congr A (a+1) n h)
    (fun i n b hb => fibre_pdPartial_residue B _ z n b hb) (fun b => by
      simp only [hm]
      exact (slotConnection_of A (a+1) (t b)).trans
        (fibre_algebraic_chain_rule B A t l ht b))
  exact h.trans (Finset.sum_congr rfl fun i _ => hm _ i)

end

end

/-! ### Wedge expansion of the differential -/

section

open exteriorPower
open scoped TensorProduct

section

variable {A N M : Type} [CommRing A] [AddCommGroup N] [Module A N]
    [AddCommGroup M] [Module A M]
variable {e b : ℕ}

local notation "basis" => Pi.basisFun A (Fin e)
-- The alternating expansion of the wedge with one additional differential.
private def fibre_wedgeBasis (A : Type) [CommRing A] (e n : ℕ) :
    Module.Basis (Fin n ↪o Fin e) A (⋀[A]^n (Fin e → A)) :=
  ((Pi.basisFun A (Fin e)).exteriorPower n).reindex Set.powersetCard.ofFinEmbEquiv.symm

local notation "wb" => fibre_wedgeBasis A e

private theorem fibre_wedge_basis (n : ℕ) (I : Fin n ↪o Fin e) :
    wb n I = ιMulti A n (fun j => basis (I j)) := by
  rw [fibre_wedgeBasis, Module.Basis.reindex_apply, exteriorPower.basis_apply, ιMulti_family]
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem fibre_wedge_coord (n : ℕ) (v : Fin n → Fin e) (I : Fin n ↪o Fin e) :
    (wb n).repr (ιMulti A n (fun j => basis (v j))) I =
      (Matrix.of fun j k => Module.Basis.coord basis (I k) (basis (v j))).det := by
  simp only [fibre_wedgeBasis, Module.Basis.repr_reindex_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Equiv.symm_symm, Equiv.symm_apply_apply]

open scoped Classical in
private theorem fibre_wedge_cons_coord (i : Fin e) (J : Fin b ↪o Fin e)
    (I : Fin (b+1) ↪o Fin e) :
    (wb (b+1)).repr (ιMulti A (b+1) (fun j => basis (Fin.cons (α := fun _ => Fin e) i (fun k => J k) j))) I =
      ∑ j : Fin (b+1), (-1 : A)^j.val * (if i = I j then 1 else 0) *
        (if J = j.succAboveOrderEmb.trans I then 1 else 0) := by
  classical
  rw [fibre_wedge_coord, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hminor : ((Matrix.of fun u v => Module.Basis.coord basis (I v)
      (basis (Fin.cons (α := fun _ => Fin e) i (fun k => J k) u))).submatrix
        Fin.succ j.succAbove).det =
      if J = j.succAboveOrderEmb.trans I then 1 else 0 := by
    let I' := j.succAboveOrderEmb.trans I
    calc
      _ = (wb b).repr (ιMulti A b (fun k => basis (J k))) I' := (fibre_wedge_coord b J I').symm
      _ = _ := by
        rw [← fibre_wedge_basis]
        simp only [Module.Basis.repr_self, Finsupp.single_apply, I']
  rw [hminor]
  simp only [Matrix.of_apply, Fin.cons_zero, Module.Basis.coord_apply, Module.Basis.repr_self_apply]

private theorem fibre_wedge_cons_sum (v : Fin e → N)
    (x : Fin e → (Fin b ↪o Fin e) → M) :
    (∑ J : Fin b ↪o Fin e, ∑ i : Fin e, x i J ⊗ₜ[A]
      ιMulti A (b+1) (Fin.cons (v i) (fun j => v (J j)))) =
    ∑ I : Fin (b+1) ↪o Fin e, (∑ j : Fin (b+1),
      ((-1 : ℤ)^j.val) • x (I j) (j.succAboveOrderEmb.trans I)) ⊗ₜ[A]
        ιMulti A (b+1) (fun j => v (I j)) := by
  classical
  let f := Module.Basis.constr basis A v
  have hf (i : Fin e) : f (basis i) = v i := Module.Basis.constr_basis _ _ _ i
  have hw (i : Fin e) (J : Fin b ↪o Fin e) :
      ιMulti A (b+1) (Fin.cons (v i) (fun j => v (J j))) =
        ∑ I : Fin (b+1) ↪o Fin e, (∑ j : Fin (b+1),
          (-1 : A)^j.val * (if i = I j then 1 else 0) *
            (if J = j.succAboveOrderEmb.trans I then 1 else 0)) •
          ιMulti A (b+1) (fun j => v (I j)) := by
    let z := ιMulti A (b+1) (fun j => basis (Fin.cons (α := fun _ => Fin e) i (fun k => J k) j))
    have h₁ : exteriorPower.map (b+1) f z = ιMulti A (b+1) (Fin.cons (v i) fun j => v (J j)) := by
      rw [exteriorPower.map_apply_ιMulti]
      congr 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;>
        simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hf]
    rw [← h₁, ← (wb (b+1)).sum_repr z, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_smul, fibre_wedge_basis, exteriorPower.map_apply_ιMulti,
      show (wb (b+1)).repr z I = _ from fibre_wedge_cons_coord i J I]
    congr 2
    exact funext fun j => hf (I j)
  let z (J : Fin b ↪o Fin e) (i : Fin e) (I : Fin (b+1) ↪o Fin e) (j : Fin (b+1)) :=
    (((-1 : A)^j.val * (if i = I j then 1 else 0)) *
      (if J = j.succAboveOrderEmb.trans I then 1 else 0)) •
        (x i J ⊗ₜ[A] ιMulti A (b+1) (fun k => v (I k)))
  calc
    _ = ∑ J, ∑ i, ∑ I, ∑ j, z J i I j := by
      simp only [hw, TensorProduct.tmul_sum, TensorProduct.tmul_smul, Finset.sum_smul, z]
    _ = ∑ J, ∑ I, ∑ j, ∑ i, z J i I j := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ I, ∑ j, ∑ J, ∑ i, z J i I j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (j.succAboveOrderEmb.trans I)]
      · rw [Finset.sum_eq_single (I j)]
        · simp only [z, ite_true, mul_one, ← TensorProduct.smul_tmul',
            ← Int.cast_smul_eq_zsmul A, Int.cast_pow, Int.cast_neg, Int.cast_one]
        · intro i _ hi
          simp only [z, ite_eq_right hi, mul_zero, zero_mul, zero_smul]
        · exact fun h => (h (Finset.mem_univ _)).elim
      · intro J _ hJ
        simp only [z, ite_eq_right hJ, mul_zero, zero_smul, Finset.sum_const_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim

end

section

open KaehlerDifferential
variable {A M X : Type} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup X] [Module (Polynomial ℤ) X] {e : ℕ}
variable (c : ClassicalCech.Connection A M) (v : Fin e → A) (D₀ : Fin e → X →ₗ[Polynomial ℤ] X)
  (ev : X →ₗ[ℤ] M)

private theorem fibre_eval_forms_d
    (hc : ∀ x, c.toLinearMap (ev x) = ∑ i, ev (D₀ i x) ⊗ₜ[A] D ℤ A (v i))
    (b : ℕ) (x : (Fin b ↪o Fin e) → X) :
    c.d b (∑ I : Fin b ↪o Fin e, ev (x I) ⊗ₜ[A] ιMulti A b (fun j => D ℤ A (v (I j)))) =
      ∑ I : Fin (b+1) ↪o Fin e, ev (jacksonDifferential D₀ b x I) ⊗ₜ[A]
        ιMulti A (b+1) (fun j => D ℤ A (v (I j))) := by
  classical
  calc
    _ = ∑ J : Fin b ↪o Fin e, ∑ i : Fin e, ev (D₀ i (x J)) ⊗ₜ[A]
        ιMulti A (b+1) (Fin.cons (D ℤ A (v i)) (fun j => D ℤ A (v (J j)))) := by
      simp only [map_sum, ClassicalCech.Connection.d_tmul_ιMulti_D, hc, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.flip_apply, Crystalline.leftWedge_ιMulti]
    _ = _ := by
      rw [fibre_wedge_cons_sum]
      simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul]

end

end

section

open ToricPresentation Crystalline KaehlerDifferential PDVertical
open scoped TensorProduct

variable {e : ℕ}
  (U : ToricPresentation e R) (A : smoothRings.FullSubcategory) (a : ℕ)
local notation "B" => ToricPresentation.blocks U (a+1)
local notation "E0" => DividedPowerEnvelope.object (ClassicalCech.envelope A (a+1))
local notation "V" => pdCompletion E0

private theorem fibre_star_forms_d
    (t : (Presentation.specialEnvelope (ToricPresentation.toPresentation B)).object ⟶ E0)
    (l : Fin e → A.obj)
    (ht : ∀ j i, t (algebraMap P[(a+2)*e] (ToricPresentation.blocks U (a+1)).C
      (MvPolynomial.X (finProdFinEquiv (j, i)))) = vertex A j (l i))
    (b : ℕ) (x : (Fin b ↪o Fin e) → coefficient B) :
    letI : Algebra A.obj V := (star A (a+1)).toAlgebra
    let ev : coefficient B → V := fun z => completeMap t (specialize B z)
    (slotConnection A (a+1)).d b (∑ I : Fin b ↪o Fin e,
      ev (x I) ⊗ₜ[A.obj] exteriorPower.ιMulti A.obj b (fun j => D ℤ A.obj (l (I j)))) =
      ∑ I : Fin (b+1) ↪o Fin e, ev (jacksonDifferential (U.starPartial a) b x I) ⊗ₜ[A.obj]
        exteriorPower.ιMulti A.obj (b+1) (fun j => D ℤ A.obj (l (I j))) := by
  let : Algebra A.obj V := (star A (a+1)).toAlgebra
  let ev : coefficient B →ₗ[ℤ] V :=
    ((completeMap t).hom.toRingHom.comp (specialize B)).toIntAlgHom.toLinearMap
  exact fibre_eval_forms_d (slotConnection A (a+1)) l (U.starPartial a) ev
    (fibre_star_chain_rule U A a t l ht) b x

end

/-! ### Compatibility with normalization and both differentials -/

section

open ToricPresentation Crystalline KaehlerDifferential SimplexCategory
open scoped TensorProduct Simplicial

section
variable (X : SimplexCategory ⥤ CommAlgCat.{0} S)
    (A : SmoothZ) (M : ModuleCat.{0} A.obj) {ι : Type}
    (v : ∀ a : ℕ, (ι → X.obj ⦋a⦌) →ₗ[ℤ] rowTerm A M (a+1))

-- Restriction to normalized coefficients in each horizontal degree.
private theorem fibre_norm_mem
    (hv : ∀ (a : ℕ) (i : Fin (a+1)) (x : ι → X.obj ⦋a+1⦌),
      rowDegeneracy A M i (v (a+1) x) = v a (fun j => X.map (σ i) (x j)))
    (a : ℕ) (x : ι → normalizedCoeff X a) :
    v a (fun j => (x j).val) ∈ normalizedRow A M a := by
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    simp only [normalizedRow, Submodule.mem_iInf, LinearMap.mem_ker]
    intro i
    have eq : (fun j => X.map (σ i) (x j).val) = (0 : ι → X.obj ⦋a⦌) :=
      funext fun j => (mem_normalizedCoeff X a _).mp (x j).property i
    exact (hv a i _).trans ((congrArg (v a) eq).trans (map_zero (v a)))

private def fibre_norm_map
    (hv : ∀ (a : ℕ) (i : Fin (a+1)) (x : ι → X.obj ⦋a+1⦌),
      rowDegeneracy A M i (v (a+1) x) = v a (fun j => X.map (σ i) (x j)))
    (a : ℕ) : (ι → normalizedCoeff X a) →ₗ[ℤ] normalizedRow A M a :=
  ((v a).comp (LinearMap.pi fun i : ι =>
    ((normalizedCoeff X a).subtype.restrictScalars ℤ).comp
      (LinearMap.proj i))).codRestrict ((normalizedRow A M a).restrictScalars ℤ)
        (fibre_norm_mem X A M v hv a)

private theorem fibre_horiz
    (hv : ∀ (a : ℕ) (i : Fin (a+2)) (x : ι → X.obj ⦋a⦌),
      rowMap A M i.castSucc.succAbove (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i))
        (v a x) = v (a+1) (fun j => X.map (δ i) (x j)))
    (a : ℕ) (x : ι → normalizedCoeff X a) :
    rowStep A M (a+1) (v a (fun j => (x j).val)) =
      v (a+1) (fun j => (normalizedStep X a (x j)).val) := by
  have eq : (fun j => (normalizedStep X a (x j)).val) =
      ∑ i : Fin (a+2), ((-1 : ℤ) ^ i.val) • (fun j => X.map (δ i) (x j).val) := by
    funext j
    change cofaceSum X a (x j).val = _
    simp only [cofaceSum, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply]
    rfl
  rw [eq]
  simp only [rowStep, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, hv]

private theorem fibre_jackson {e : ℕ} {N T : Type} [AddCommGroup T] [Module S T]
    [AddCommGroup N] [Module S N] (g : N →ₗ[S] T) (d : Fin e → N →ₗ[S] N) (D₀ : Fin e → T →ₗ[S] T)
    (h : ∀ i x, g (d i x) = D₀ i (g x)) (b : ℕ)
    (x : (Fin b ↪o Fin e) → N) :
    (fun I => g (jacksonDifferential d b x I)) =
      jacksonDifferential D₀ b (fun I => g (x I)) := by
  funext I
  change g (jacksonDifferential d b x I) = jacksonDifferential D₀ b (fun J => g (x J)) I
  simp only [jacksonDifferential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, map_zsmul, h]

private theorem fibre_keepStar_delta {a : ℕ} (i : Fin (a+2)) :
    keepStar (δ i).toOrderHom = i.castSucc.succAbove := by
  funext j
  refine Fin.lastCases ?_ (fun z => ?_) j
  · rw [keepStar, Fin.lastCases_last, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _)]
  · rw [keepStar, Fin.lastCases_castSucc, Fin.castSucc_succAbove_castSucc]
    rfl
end

section
variable {e : ℕ}
variable (U : ToricPresentation e R) (A : SmoothZ)
variable (φ : red(R) ≃+* A.obj)
variable (t : (n : ℕ) → (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object)

private def fibre_toBlock (a : ℕ) :
    U.starred.obj ⦋a⦌ →ₗ[S] (U.blocks (a+1)).coeff :=
  (eqToHom (show U.starred.obj ⦋a⦌ = (U.blocks (a+1)).coeff from rfl)).hom.toLinearMap

private def fibre_raw (b a : ℕ) :
    ((Fin b ↪o Fin e) → U.starred.obj ⦋a⦌) →ₗ[ℤ] rowTerm A (Vertical.forms A b) (a+1) :=
  (fibre_formsEval U A φ t (a+1) b).comp
    (LinearMap.pi fun I : Fin b ↪o Fin e =>
      ((fibre_toBlock U a).restrictScalars ℤ).comp (LinearMap.proj I))

private theorem fibre_raw_apply (b a : ℕ) (x : (Fin b ↪o Fin e) → U.starred.obj ⦋a⦌) :
    fibre_raw U A φ t b a x =
      fibre_formsEval U A φ t (a+1) b (fun j => fibre_toBlock U a (x j)) := by rfl

-- Separate tuple transport from the coefficient calculation so that the
-- completed coefficient rings stay abstract during the congruence proof.
private theorem fibre_transport {ι X Y X' Y' V W : Type}
    (f : X → X') (g : Y → Y') (r : X → Y) (s : X' → Y')
    (v : (ι → X') → V) (w : (ι → Y') → W) (m : V → W)
    (v' : (ι → X) → V) (w' : (ι → Y) → W)
    (h : ∀ x, g (r x) = s (f x))
    (hv : ∀ x, v' x = v (fun i => f (x i))) (hw : ∀ y, w' y = w (fun i => g (y i)))
    (hm : ∀ x, m (v x) = w (fun i => s (x i))) (x : ι → X) :
    m (v' x) = w' (fun i => r (x i)) := by
  rw [hv, hw, hm]
  exact congrArg w (funext fun i => (h (x i)).symm)

private theorem fibre_starMap {a c : ℕ} (f : ⦋a⦌ ⟶ ⦋c⦌)
    (g : Fin (a+2) → Fin (c+2)) (hfg : keepStar f.toOrderHom = g)
    (z : U.starred.obj ⦋a⦌) :
    fibre_toBlock U c (U.starred.map f z) =
      U.blockMap g (fibre_toBlock U a z) := by
  cases hfg
  rfl

-- Relabelling the ordinary vertices fixes the distinguished vertex.
private theorem fibre_raw_map (ht : fibre_vertexFormula U A φ t)
    (b : ℕ) {a c : ℕ} (f : ⦋a⦌ ⟶ ⦋c⦌)
    (g : Fin (a+2) → Fin (c+2)) (hg : g (Fin.last (a+1)) = Fin.last (c+1))
    (hfg : keepStar f.toOrderHom = g) (x : (Fin b ↪o Fin e) → U.starred.obj ⦋a⦌) :
    rowMap A (Vertical.forms A b) g hg (fibre_raw U A φ t b a x) =
      fibre_raw U A φ t b c (fun j => U.starred.map f (x j)) := by
  exact fibre_transport (ι := Fin b ↪o Fin e)
    (X := U.starred.obj ⦋a⦌) (Y := U.starred.obj ⦋c⦌)
    (X' := (U.blocks (a+1)).coeff) (Y' := (U.blocks (c+1)).coeff)
    (V := rowTerm A (Vertical.forms A b) (a+1)) (W := rowTerm A (Vertical.forms A b) (c+1))
    (fibre_toBlock U a) (fibre_toBlock U c) (U.starred.map f)
    (U.blockMap (a := a+1) (b := c+1) g)
    (fibre_formsEval U A φ t (a+1) b) (fibre_formsEval U A φ t (c+1) b)
    (rowMap A (Vertical.forms A b) g hg)
    (fibre_raw U A φ t b a) (fibre_raw U A φ t b c)
    (fibre_starMap U f g hfg) (fibre_raw_apply U A φ t b a) (fibre_raw_apply U A φ t b c)
    (fibre_formsEval_map U A φ t ht (a := a+1) (c := c+1) g hg b) x

private def fibre_eval (ht : fibre_vertexFormula U A φ t)
    (a b : ℕ) :
    ((Fin b ↪o Fin e) → normalizedCoeff U.starred a) →ₗ[ℤ] normalizedRow A (Vertical.forms A b) a :=
  fibre_norm_map U.starred A (Vertical.forms A b) (fibre_raw U A φ t b)
    (fun n i x => fibre_raw_map U A φ t ht b (σ i) _
      (by rw [keepStar, Fin.lastCases_last]) rfl x) a

private theorem fibre_eval_val (ht : fibre_vertexFormula U A φ t)
    (a b : ℕ) (x : (Fin b ↪o Fin e) → normalizedCoeff U.starred a) :
    (fibre_eval U A φ t ht a b x).val =
      fibre_raw U A φ t b a (fun I => (x I).val) := by rfl

private theorem fibre_horizontal (ht : fibre_vertexFormula U A φ t)
    (a b : ℕ) (x : (U.column a).X b) :
    rowStep A (Vertical.forms A b) (a+1) (fibre_eval U A φ t ht a b x).val =
      (fibre_eval U A φ t ht (a+1) b ((U.columnStep a).f b x)).val := by
  refine (congrArg (rowStep A (Vertical.forms A b) (a+1))
    (fibre_eval_val U A φ t ht a b x)).trans ?_
  refine Eq.trans ?_ (fibre_eval_val U A φ t ht (a+1) b ((U.columnStep a).f b x)).symm
  refine (fibre_horiz U.starred A (Vertical.forms A b) (fibre_raw U A φ t b)
    (fun n i y => fibre_raw_map U A φ t ht b (δ i) _
      (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)) (fibre_keepStar_delta i) y)
    a x).trans ?_
  apply congrArg (fibre_raw U A φ t b (a+1))
  exact funext fun j => congrArg Subtype.val ((U.exists_columnStep a).exists.choose_spec b x j).symm

private theorem fibre_sum (a b : ℕ) (x : (Fin b ↪o Fin e) → (U.blocks a).coeff) :
    fibre_formsEval U A φ t a b x =
      ∑ I : Fin b ↪o Fin e, fibre_ev U A t a (x I) ⊗ₜ[A.obj]
        (show Vertical.forms A b from exteriorPower.ιMulti A.obj b
          (fun j => D ℤ A.obj (φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (I j))))))) :=
  fibre_tensor_eval_apply (fibre_ev U A t a)
    (fun I : Fin b ↪o Fin e => (show Vertical.forms A b from
      exteriorPower.ιMulti A.obj b (fun j => D ℤ A.obj (φ (Ideal.Quotient.mk _
        (U.ε (MvPolynomial.X (I j)))))))) x

private theorem fibre_raw_d (ht : fibre_vertexFormula U A φ t) (a b : ℕ)
    (x : (Fin b ↪o Fin e) → (U.blocks (a+1)).coeff) :
    flatSlotConnections.termD A b (a+1) (fibre_formsEval U A φ t (a+1) b x) =
      fibre_formsEval U A φ t (a+1) (b+1) (jacksonDifferential (U.starPartial a) b x) := by
  refine (congrArg (flatSlotConnections.termD A b (a+1))
    (fibre_sum U A φ t (a+1) b x)).trans ?_
  refine Eq.trans ?_ (fibre_sum U A φ t (a+1) (b+1)
    (jacksonDifferential (U.starPartial a) b x)).symm
  exact fibre_star_forms_d U A a (t (a+1)) (fun i => φ (Ideal.Quotient.mk _
    (U.ε (MvPolynomial.X i)))) (ht (a+1)) b x

private def fibre_entry (a : ℕ) :
    normalizedCoeff U.starred a →ₗ[S] (U.blocks (a+1)).coeff :=
  (fibre_toBlock U a).comp (normalizedCoeff U.starred a).subtype

private theorem fibre_partial (a : ℕ) (i : Fin e) (z : normalizedCoeff U.starred a) :
    fibre_entry U a (U.normalizedPartial a i z) = U.starPartial a i (fibre_entry U a z) :=
  (U.exists_normalizedPartial a i).exists.choose_spec z

private theorem fibre_entry_val (ht : fibre_vertexFormula U A φ t)
    (a b : ℕ) (x : (Fin b ↪o Fin e) → normalizedCoeff U.starred a) :
    (fibre_eval U A φ t ht a b x).val =
      fibre_formsEval U A φ t (a+1) b (fun I => fibre_entry U a (x I)) :=
  (fibre_eval_val U A φ t ht a b x).trans (fibre_raw_apply U A φ t b a _)

private theorem fibre_vertical (ht : fibre_vertexFormula U A φ t)
    (a b : ℕ) (x : (U.column a).X b) :
    flatSlotConnections.termD A b (a+1) (fibre_eval U A φ t ht a b x).val =
      (fibre_eval U A φ t ht a (b+1) ((U.column a).d b (b+1) x)).val := by
  have hd : (U.column a).d b (b+1) = ModuleCat.ofHom (jacksonDifferential (U.normalizedPartial a) b) :=
    by simp only [column, jacksonComplex, CochainComplex.of_d]
  have hj := fibre_jackson (fibre_entry U a) (U.normalizedPartial a)
    (U.starPartial a) (fibre_partial U a) b x
  refine (congrArg (flatSlotConnections.termD A b (a+1))
    (fibre_entry_val U A φ t ht a b x)).trans ?_
  refine Eq.trans ?_ (fibre_entry_val U A φ t ht a (b+1) ((U.column a).d b (b+1) x)).symm
  rw [hd]
  exact (fibre_raw_d U A φ t ht a b (fun I => fibre_entry U a (x I))).trans
    (congrArg (fibre_formsEval U A φ t (a+1) (b+1)) hj.symm)

/-! ### Totalization over ℤ -/

private def fibre_hom (X Y : ModuleCat.{0} ℤ) (f : X →+ Y) : X ⟶ Y :=
  ModuleCat.ofHom (X := X) (Y := Y)
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n x => by
        have hx := Int.cast_smul_eq_zsmul ℤ n x
        have hy := Int.cast_smul_eq_zsmul ℤ n (f x)
        rw [Int.cast_id] at hx hy
        exact (congrArg f hx).trans ((map_zsmul f n x).trans hy.symm) }

private def fibre_component (ht : fibre_vertexFormula U A φ t) (a b : ℕ) :
    (resZ).obj ((U.column a).X b) ⟶ (((cls).obj A).X a).X b :=
  fibre_hom _ _ (fibre_eval U A φ t ht a b).toAddMonoidHom

private def fibre_column (ht : fibre_vertexFormula U A φ t) (a : ℕ) :
    ((resZ).mapHomologicalComplex upN).obj (U.column a) ⟶ ((cls).obj A).X a :=
  CochainComplex.ofHom (fibre_component U A φ t ht a) fun b => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (fibre_vertical U A φ t ht a b x).symm.trans
      (flatSlotConnections.column_d_apply A a b (fibre_eval U A φ t ht a b x)).symm

private theorem fibre_step (a b : ℕ) (x : (U.column a).X b) :
    (U.bicomplex.d a (a+1)).f b x = (U.columnStep a).f b x := by
  have hd : U.bicomplex.d a (a+1) = U.columnStep a := by
    simp only [bicomplex, ofColumns, CochainComplex.of_d]
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hd b) x

private theorem fibre_comm (ht : fibre_vertexFormula U A φ t) (a b : ℕ) (x : (U.column a).X b) :
    fibre_eval U A φ t ht (a+1) b ((U.bicomplex.d a (a+1)).f b x) =
      (rowComplex A (Vertical.forms A b)).d a (a+1) (fibre_eval U A φ t ht a b x) := by
  refine (congrArg (fun y : (U.column (a+1)).X b => fibre_eval U A φ t ht (a+1) b y)
    (fibre_step U a b x)).trans ?_
  apply Subtype.ext
  exact (fibre_horizontal U A φ t ht a b x).symm.trans
    (rowComplex_d A (Vertical.forms A b) a (fibre_eval U A φ t ht a b x)).symm

section
variable (K : HomologicalComplex₂ (ModuleCat.{0} S) upN upN)
  (L : HomologicalComplex₂ (ModuleCat.{0} ℤ) upN upN)
  (u : TotalMap.mapBicomplex (resZ) K ⟶ L)

private theorem fibre_total_ι (a b n : ℕ) (p : a + b = n) :
    (resZ).map (K.ιTotal upN a b n p) ≫
      ((TotalMap.totalIso (c₁₂ := upN) (resZ) K).inv ≫ total.map u upN).f n =
    (u.f a).f b ≫ L.ιTotal upN a b n p := by
  let e := TotalMap.totalIso (c₁₂ := upN) (resZ) K
  have he : (TotalMap.mapBicomplex (resZ) K).ιTotal upN a b n p ≫ e.hom.f n =
      (resZ).map (K.ιTotal upN a b n p) := TotalMap.ι_totalMapf _ _ _ _ _ _
  rw [← he, Category.assoc, ← HomologicalComplex.comp_f]
  exact (congrArg (fun m : (TotalMap.mapBicomplex (resZ) K).total upN ⟶ L.total upN =>
    (TotalMap.mapBicomplex (resZ) K).ιTotal upN a b n p ≫ m.f n)
    (e.hom_inv_id_assoc (total.map u upN))).trans (ιTotal_map _ _ u upN a b n p)

-- The total map kills h-multiples because it does so on every summand.
private theorem fibre_total_zero (hzero : ∀ a b (x : (K.X a).X b),
    (u.f a).f b (h • x) = 0) (n : ℕ) (x : (K.total upN).X n) :
    ((TotalMap.totalIso (c₁₂ := upN) (resZ) K).inv ≫ total.map u upN).f n (h • x) = 0 := by
  let v := ((TotalMap.totalIso (c₁₂ := upN) (resZ) K).inv ≫ total.map u upN).f n
  let m : (K.total upN).X n ⟶ (K.total upN).X n := h • 𝟙 _
  have hm (y : (K.total upN).X n) : m y = h • y := by rfl
  let e := TotalMap.totalIso (c₁₂ := upN) (resZ) K
  have hz : (resZ).map m ≫ v = 0 := by
    apply (cancel_epi ((HomologicalComplex.eval _ upN n).mapIso e).hom).mp
    rw [Limits.comp_zero]
    apply total.hom_ext upN
    intro a b p
    have he : (TotalMap.mapBicomplex (resZ) K).ιTotal upN a b n p ≫ e.hom.f n =
        (resZ).map (K.ιTotal upN a b n p) := TotalMap.ι_totalMapf _ _ _ _ _ _
    have he' : (TotalMap.mapBicomplex (resZ) K).ιTotal upN a b n p ≫
        ((HomologicalComplex.eval _ upN n).mapIso e).hom = (resZ).map (K.ιTotal upN a b n p) := he
    rw [Limits.comp_zero, ← Category.assoc, he']
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let y : (K.X a).X b := z
    have hy := ConcreteCategory.congr_hom (fibre_total_ι K L u a b n p) (h • y)
    exact (congrArg (fun w : (K.total upN).X n => v w)
      ((hm (K.ιTotal upN a b n p y)).trans ((K.ιTotal upN a b n p).hom.map_smul h y).symm)).trans
      (hy.trans ((congrArg (L.ιTotal upN a b n p) (hzero a b y)).trans
        ((L.ιTotal upN a b n p).hom.map_zero)))
  exact ConcreteCategory.congr_hom hz x

end

private theorem fibre_kills (ht : fibre_vertexFormula U A φ t)
    (a b : ℕ) (x : (U.column a).X b) :
    fibre_eval U A φ t ht a b (h • x) = 0 := by
  apply Subtype.ext
  refine (fibre_entry_val U A φ t ht a b (h • x)).trans ?_
  refine (fibre_sum U A φ t (a+1) b _).trans ?_
  apply Finset.sum_eq_zero
  intro I _
  let B := U.blocks (a+1)
  have hz (y : B.coeff) : fibre_ev U A t (a+1) (h • y) = 0 := by
    have hh : specialize B (algebraMap S B.coeff h) = 0 := specialize_parameter B
    have hy : specialize B (h • y) = 0 := by
      exact (congrArg (specialize B) (Algebra.smul_def h y)).trans
        ((map_mul (specialize B) (algebraMap S B.coeff h) y).trans
          ((congrArg (· * specialize B y) hh).trans (zero_mul _)))
    exact (congrArg (completeMap (t (a+1))) hy).trans (map_zero _)
  have he : fibre_entry U a ((h • x) I) = h • fibre_entry U a (x I) :=
    (fibre_entry U a).map_smul h (x I)
  rw [he, hz, TensorProduct.zero_tmul]
  rfl

private def fibre_bimap (ht : fibre_vertexFormula U A φ t) :
    TotalMap.mapBicomplex (resZ) U.bicomplex ⟶ (cls).obj A :=
  CochainComplex.ofHom (fibre_column U A φ t ht) fun a =>
    HomologicalComplex.hom_ext _ _ fun b => ModuleCat.hom_ext
      (LinearMap.ext fun x => fibre_comm U A φ t ht a b x)

private def fibre_total (ht : fibre_vertexFormula U A φ t) :
    ((resZ).mapHomologicalComplex upN).obj U.affineTotal ⟶ ((cls).obj A).total upN :=
  (TotalMap.totalIso (c₁₂ := upN) (resZ) U.bicomplex).inv ≫
    total.map (fibre_bimap U A φ t ht) upN

private theorem fibre_kills_total (ht : fibre_vertexFormula U A φ t)
    (n : ℕ) (x : U.affineTotal.X n) :
    (fibre_total U A φ t ht).f n (h • x) = 0 :=
  fibre_total_zero U.bicomplex ((cls).obj A) (fibre_bimap U A φ t ht)
    (fibre_kills U A φ t ht) n x

end

/-! ### Descent to the special fibre -/

-- Exactness of the unit for the principal quotient Ŝ → ℤ.
private def fibre_unitExact : Prop :=
  ∀ M : ModuleCat.{0} Sh, Function.Exact (fun x : M => algebraMap S Sh h • x) ((η₀).app M) ∧
    Function.Surjective ((η₀).app M)

section
local notation "U₀" => ToricPresentation.hCompletion

-- Descent through the generators of the reduction modulo h.
private def fibre_gen (M : ModuleCat.{0} S) :
    (resZ).obj M ⟶ (E₀).obj ((U₀).obj M) :=
  fibre_hom _ _ (((η₀).app ((U₀).obj M)).hom.toAddMonoidHom.comp
    (AdicCompletion.of Ih M).toAddMonoidHom)

private theorem fibre_gen_surj (hη : fibre_unitExact) (M : ModuleCat.{0} S)
    (hc : Function.Bijective (AdicCompletion.of Ih M)) :
    Function.Surjective (fibre_gen M).hom :=
  (hη ((U₀).obj M)).2.comp hc.2

private theorem fibre_gen_map {M N : ModuleCat.{0} S} (f : M ⟶ N) (x : M) :
    (E₀).map ((U₀).map f) (fibre_gen M x) = fibre_gen N (f x) :=
  (ConcreteCategory.congr_hom ((η₀).naturality ((U₀).map f)).symm
    (AdicCompletion.of Ih M x)).trans (congrArg ((η₀).app _) (AdicCompletion.map_of Ih f.hom x))

private theorem fibre_descend_term (hη : fibre_unitExact) (M : ModuleCat.{0} S) (N : ModuleCat.{0} ℤ)
    (hc : Function.Bijective (AdicCompletion.of Ih M)) (v : (resZ).obj M ⟶ N)
    (hv : ∀ x : M, v (h • x) = 0) :
    ∃ f : (E₀).obj ((U₀).obj M) ⟶ N, ∀ x : M, f (fibre_gen M x) = v x := by
  let a := AdicCompletion.of Ih M
  have hk : LinearMap.ker (fibre_gen M).hom ≤ LinearMap.ker v.hom := by
    intro x hx
    obtain ⟨z, hz⟩ := ((hη ((U₀).obj M)).1 (a x)).mp (LinearMap.mem_ker.mp hx)
    obtain ⟨y, rfl⟩ := hc.surjective z
    have hs : algebraMap S Sh h • (a y : (U₀).obj M) = a (h • y) := by
      rw [IsScalarTower.algebraMap_smul, map_smul]
    have hy := hc.injective (hs.symm.trans hz)
    exact LinearMap.mem_ker.mpr ((congrArg (fun w : M => v w) hy.symm).trans (hv y))
  have hsur := fibre_gen_surj hη M hc
  refine ⟨ModuleCat.ofHom (X := (E₀).obj ((U₀).obj M)) (Y := N)
    (LinearMap.liftOfSurjective hsur ⟨v.hom, hk⟩), fun x => ?_⟩
  exact LinearMap.equivOfSurjective_apply hsur hk

private theorem fibre_descend (hη : fibre_unitExact) (C : CochainComplex (ModuleCat.{0} S) ℕ)
    (D : CochainComplex (ModuleCat.{0} ℤ) ℕ)
    (hc : ∀ n, Function.Bijective (AdicCompletion.of Ih (C.X n)))
    (v : ((resZ).mapHomologicalComplex upN).obj C ⟶ D)
    (hv : ∀ n (x : C.X n), v.f n (h • x) = 0) :
    ∃ f : (baseChange).obj ((H).obj C) ⟶ D,
      ∀ n (x : C.X n), f.f n (fibre_gen (C.X n) x) = v.f n x := by
  choose f hf using fun n => fibre_descend_term hη (C.X n) (D.X n) (hc n) (v.f n) (hv n)
  refine ⟨CochainComplex.ofHom f (fun n => ?_), hf⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := fibre_gen_surj hη _ (hc n) y
  let d := C.d n (n+1)
  exact (congrArg (f (n+1)) (fibre_gen_map d x)).trans
    ((hf (n+1) (d x)).trans ((ConcreteCategory.congr_hom (v.comm n (n+1)) x).symm.trans
      (congrArg (D.d n (n+1)) (hf n x).symm)))

end

section
variable {e : ℕ}
variable (U : ToricPresentation e R) (A : SmoothZ)
variable (φ : red(R) ≃+* A.obj)
variable (t : (n : ℕ) → (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object)

private theorem fibre_evaluation (hη : fibre_unitExact)
    (ht : fibre_vertexFormula U A φ t) :
    ∃ v : (baseChange).obj ((H).obj U.affineTotal) ⟶ ((cls).obj A).total upN,
      ∀ (a b n : ℕ) (p : a + b = n) (x : (U.column a).X b),
        v.f n (fibre_gen (U.affineTotal.X n) (U.bicomplex.ιTotal upN a b n p x)) =
          ((cls).obj A).ιTotal upN a b n p (fibre_eval U A φ t ht a b x) := by
  obtain ⟨v, hv⟩ := fibre_descend hη U.affineTotal (((cls).obj A).total upN)
    (U.termwise_h_complete _ (Or.inr (Or.inl rfl))) (fibre_total U A φ t ht)
      (fibre_kills_total U A φ t ht)
  refine ⟨v, fun a b n p x => (hv n _).trans ?_⟩
  exact ConcreteCategory.congr_hom
    (fibre_total_ι U.bicomplex ((cls).obj A) (fibre_bimap U A φ t ht) a b n p) x

end

/-! ### The Čech augmentation -/

section

private theorem fibre_row (A : SmoothZ) (n : ℕ) :
    ((cechEdge).app A).f n = (ClassicalCech.comparison.app A).f n ≫
      (((old).app A).f n).f 0 ≫ ((cls).obj A).ιTotal upN n 0 n rfl := by
  rw [NatTrans.comp_app, HomologicalComplex.comp_f,
    fromRow_app_f, ιTotal_map]
  rfl

private theorem fibre_classical_column (A : SmoothZ) (n : ℕ) :
    ((formsEdge).app A).f n =
      (rowAugmentation A (Vertical.forms A n)).f 0 ≫
        ((cls).obj A).ιTotal upN 0 n n (Nat.zero_add n) := by
  rw [fromColumn_app_f, ιTotal_map]
  exact congrArg (fun u => u ≫ ((cls).obj A).ιTotal upN 0 n n (Nat.zero_add n))
    (HomologicalComplex.congr_hom
      (VerticalDifferential.augmentation_app_f flatSlotConnections.vertical A n) 0)

private theorem fibre_comparison (A : SmoothZ) (n : ℕ)
    (x : normalizedTerm (common A) n) :
    ((ClassicalCech.comparison.app A).f n ((η₀).app ((cochains.obj A).X n) x)).val =
      (commonEvaluation.app A).app ⦋n⦌ x.val := by
  rw [comparison_app]
  exact (congrArg Subtype.val (descend_unit (A := A) (D := common A)
    (commonEvaluation.app A) n x)).trans (normalizeMap_apply_val (commonEvaluation.app A) n x)

variable {e : ℕ}
variable (U : ToricPresentation e R) (A : SmoothZ)
variable (φ : red(R) ≃+* A.obj)
variable (t : (n : ℕ) → (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object)

-- Take the finite stage given by the values of the presentation variables.
private theorem fibre_exists :
    ∃ t : ∀ n : ℕ, (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object,
      fibre_vertexFormula U A φ t ∧
      ∀ (n : ℕ) (z : coefficient (U.blocks n)),
        (commonEvaluation.app A).app ⦋n⦌ ((liftMap U A φ).app ⦋n⦌ z) =
          completeMap (t n) (specialize (U.blocks n) z) := by
  obtain ⟨W, v, hv, -, hl, -⟩ := exists_liftStage U A φ
  choose t ht he using fibre_exists_evaluationPD U A φ W v hv
  refine ⟨t, ht, fun n z => ?_⟩
  rw [hl]
  let y := (substitution U (stage A W) _ v hv).app ⦋n⦌ z
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ι_commonEvaluation A W) ⦋n⦌) y).trans
    ((stageEvaluation_app A W ⦋n⦌ y).trans (he n z).symm)

private theorem fibre_cech_coeff
    (hc : ∀ (n : ℕ) (z : coefficient (U.blocks n)),
        (commonEvaluation.app A).app ⦋n⦌ ((liftMap U A φ).app ⦋n⦌ z) =
          completeMap (t n) (specialize (U.blocks n) z))
    (n : ℕ) (x : normalizedCoeff U.cech n) :
    ((ClassicalCech.comparison.app A).f n
      ((E₀).map ((lastArrow U A φ).f n) (fibre_gen ((normalizedCochains U.cech).X n) x))).val =
        completeMap (t n) (specialize (U.blocks n) x.val) := by
  let y := AdicCompletion.of Ih ((normalizedCochains U.cech).X n) x
  have hn := ConcreteCategory.congr_hom ((η₀).naturality ((lastArrow U A φ).f n)).symm y
  refine (congrArg (fun z : (reduced.obj A).X n => ((ClassicalCech.comparison.app A).f n z).val)
    hn).trans ?_
  exact (fibre_comparison A n ((lastArrow U A φ).f n y)).trans
    ((congrArg ((commonEvaluation.app A).app ⦋n⦌) (lastArrow_apply_val U A φ n x)).trans
      (hc n x.val))

private theorem fibre_empty (a : ℕ) (z : (U.blocks a).coeff) :
    fibre_formsEval U A φ t a 0 (fun _ => z) =
      fibre_ev U A t a z ⊗ₜ[A.obj] zeroFormEquiv A 1 := by
  classical
  let I : Fin 0 ↪o Fin e := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => Fin.elim0 i)
  let _ : Unique (Fin 0 ↪o Fin e) :=
    ⟨⟨I⟩, fun J => by ext i; exact Fin.elim0 i⟩
  refine (fibre_sum U A φ t a 0 (fun _ => z)).trans ?_
  rw [Fintype.sum_unique, zeroFormEquiv_apply A 1
    (fun i => φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X (I i))))), one_smul]
  rfl

private theorem fibre_eta_val (ht : fibre_vertexFormula U A φ t) (n : ℕ) (x : U.K.X n) :
    (fibre_eval U A φ t ht 0 n (fun J => ⟨U.includeStar (x J), Submodule.mem_top⟩)).val =
      fibre_formsEval U A φ t 1 n (fun J => U.includeStar (x J)) := by rfl

private theorem fibre_old_val (ht : fibre_vertexFormula U A φ t)
    (n : ℕ) (x : normalizedCoeff U.cech n) :
    (fibre_eval U A φ t ht n 0
      (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem n x⟩)).val =
      fibre_formsEval U A φ t (n+1) 0
        (fun _ => U.blockMap (a := n) (b := n+1) Fin.castSucc x.val) := by rfl

private theorem fibre_old_coeff (ht : fibre_vertexFormula U A φ t) (n : ℕ) (z : (U.blocks n).coeff)
    (y : (ClassicalCech.nerve A).obj ⦋n⦌)
    (hy : y = completeMap (t n) (specialize (U.blocks n) z)) :
    fibre_ev U A t (n+1) (U.blockMap (a := n) (b := n+1) Fin.castSucc z) = oldSlot A n y := by
  subst y
  exact (oldSlot_apply A n _).trans
    (fibre_evaluationPD_block U A φ n (n+1) Fin.castSucc (t n) (t (n+1)) (ht n) (ht (n+1)) z) |>.symm

private theorem fibre_old (ht : fibre_vertexFormula U A φ t)
    (n : ℕ) (x : normalizedCoeff U.cech n) (y : normalizedTerm (ClassicalCech.nerve A) n)
    (hy : y.val = completeMap (t n) (specialize (U.blocks n) x.val)) :
    fibre_eval U A φ t ht n 0 (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem n x⟩) =
      (((old).app A).f n).f 0 y := by
  apply Subtype.ext
  refine (fibre_old_val U A φ t ht n x).trans ?_
  refine (fibre_empty U A φ t (n+1)
    (U.blockMap (a := n) (b := n+1) Fin.castSucc x.val)).trans ?_
  refine Eq.trans ?_ (flatSlotConnections.oldInclude_apply slotConnection_oldSlot A n y).symm
  exact congrArg (fun z : slot A (n+1) => z ⊗ₜ[A.obj] zeroFormEquiv A 1)
    (fibre_old_coeff U A φ t ht n x.val y.val hy)

private theorem fibre_cech (hη : fibre_unitExact) (ht : fibre_vertexFormula U A φ t)
    (hc : ∀ (n : ℕ) (z : coefficient (U.blocks n)),
        (commonEvaluation.app A).app ⦋n⦌ ((liftMap U A φ).app ⦋n⦌ z) =
          completeMap (t n) (specialize (U.blocks n) z))
    (v : (baseChange).obj ((H).obj U.affineTotal) ⟶ ((cls).obj A).total upN)
    (hv : ∀ (a b n : ℕ) (p : a + b = n) (x : (U.column a).X b),
        v.f n (fibre_gen (U.affineTotal.X n) (U.bicomplex.ιTotal upN a b n p x)) =
          ((cls).obj A).ιTotal upN a b n p (fibre_eval U A φ t ht a b x)) :
    (baseChange).map ((H).map U.iota) ≫ v =
      (baseChange).map (lastArrow U A φ) ≫ (cechEdge).app A := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := fibre_gen_surj hη _ (U.termwise_h_complete _ (Or.inl rfl) n) z
  refine (congrArg (v.f n) (fibre_gen_map (U.iota.f n) x)).trans ?_
  refine (congrArg (fun y : U.affineTotal.X n => v.f n (fibre_gen (U.affineTotal.X n) y))
    (U.iota_apply n x)).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (fibre_row A n).symm
    ((E₀).map ((lastArrow U A φ).f n) (fibre_gen ((normalizedCochains U.cech).X n) x)))
  exact (hv n 0 n rfl (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem n x⟩)).trans
    (congrArg (((cls).obj A).ιTotal upN n 0 n rfl)
      (fibre_old U A φ t ht n x _ (fibre_cech_coeff U A φ t hc n x)))

end

/-! ### The augmentation by forms -/

section

-- Evaluation on the distinguished copy of the framed presentation.
private theorem fibre_poly_ext {e : ℕ} {T : Type} [CommRing T] (f g : P[e] →+* T)
    (hf : f (MvPolynomial.C h) = 0) (hg : g (MvPolynomial.C h) = 0)
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g := by
  have hq (m : S →+* T) (hm : m h = 0) : m Polynomial.X = 1 := by
    apply sub_eq_zero.mp
    exact ((congrArg (m Polynomial.X - ·) (map_one m).symm).trans
      (map_sub m Polynomial.X 1).symm).trans hm
  exact MvPolynomial.ringHom_ext' (Polynomial.ringHom_ext' (RingHom.ext_int _ _)
    ((hq _ hf).trans (hq _ hg).symm)) hx

variable {e : ℕ}
variable (U : ToricPresentation e R) (A : SmoothZ)
variable (φ : red(R) ≃+* A.obj)
variable (t : (n : ℕ) → (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object)

private def fibre_starEv : U.coeff →+* complete (envelope A 1).object :=
  ((completeMap (t 1)).hom.toRingHom.comp (specialize (U.blocks 1))).comp U.includeStar.toRingHom

private theorem fibre_star_X (ht : fibre_vertexFormula U A φ t) (i : Fin e) :
    fibre_starEv U A t (U.polynomial (MvPolynomial.X i)) =
      ClassicalCech.star A 1 (φ (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i)))) := by
  let B := U.blocks 1
  let r : Fin e → Fin ((1+1)*e) := fun i => finProdFinEquiv (1, i)
  have hr := U.exists_rename B r U.starIndex_eval
  obtain ⟨s, hs, hn⟩ := specialize_natural U B hr.choose
  have hi : s (algebraMap P[e] U.C (MvPolynomial.X i)) =
      algebraMap P[(1+1)*e] B.C (MvPolynomial.X (r i)) := by
    rw [hs, hr.choose_spec]
    exact congrArg (algebraMap _ B.C) (MvPolynomial.rename_X r i)
  let x := U.polynomial (MvPolynomial.X i)
  have h1 : specialize B (U.includeStar x) = completeMap s (specialize U x) := (hn x).symm
  have h2 := (congrArg (completeMap s) (specialize_polynomial U (MvPolynomial.X i))).trans
    (pdMap_of s.isDPMorphism _)
  refine (congrArg (completeMap (t 1)) (h1.trans h2)).trans ?_
  refine (pdMap_of (t 1).isDPMorphism _).trans ?_
  exact congrArg (pdSystem (envelope A 1).object.dividedPowers).of
    ((congrArg (t 1) hi).trans (ht 1 (Fin.last 1) i))

private theorem fibre_star_poly (ht : fibre_vertexFormula U A φ t) (p : P[e]) :
    fibre_starEv U A t (U.polynomial p) =
      ClassicalCech.star A 1 (φ (Ideal.Quotient.mk _ (U.ε p))) := by
  let g := (ClassicalCech.star A 1).comp (φ.toRingHom.comp (Ideal.Quotient.mk _))
  refine RingHom.congr_fun (fibre_poly_ext ((fibre_starEv U A t).comp U.polynomial)
    (g.comp U.ε.toRingHom) ?_ ?_ (fibre_star_X U A φ t ht)) p
  · have hz : specialize (U.blocks 1) (U.includeStar (algebraMap S U.coeff h)) = 0 :=
      (congrArg (specialize (U.blocks 1)) (U.includeStar.commutes h)).trans
        (specialize_parameter (U.blocks 1))
    exact (congrArg (completeMap (t 1)) hz).trans (map_zero _)
  · have hz : Ideal.Quotient.mk (Ideal.span {algebraMap S R h}) (U.ε (MvPolynomial.C h)) = 0 :=
      (congrArg (Ideal.Quotient.mk _) (U.ε.commutes h)).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    exact (congrArg ((ClassicalCech.star A 1).comp φ.toRingHom) hz).trans (map_zero _)

end

section

-- The framed comparison vanishes on wedges involving an auxiliary coordinate.
-- The remaining wedges are indexed by the original d coordinates.
private theorem fibre_reindex {b d k : ℕ} {M : Type} [AddCommMonoid M]
    (g : (Fin b ↪o Fin (d+k)) → M) (f : (Fin b ↪o Fin d) → M)
    (hz : ∀ J : Fin b ↪o Fin (d+k), (∃ i, d ≤ (J i).val) → g J = 0)
    (he : ∀ I, g (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) = f I) :
    ∑ J, g J = ∑ I, f I := by
  let e := Fin.castLEOrderEmb (Nat.le_add_right d k)
  symm
  refine Fintype.sum_of_injective (fun I : Fin b ↪o Fin d => I.trans e) ?_ f g ?_
    (fun I => (he I).symm)
  · intro I J hij
    apply RelEmbedding.ext
    intro i
    exact e.injective (congrArg (fun z : Fin b ↪o Fin (d+k) => z i) hij)
  · intro J hJ
    apply hz
    by_contra! hl
    let I : Fin b ↪o Fin d := OrderEmbedding.ofStrictMono (fun i => (J i).castLT (hl i))
      (fun _ _ h => OrderEmbedding.strictMono (J : Fin b ↪o Fin (d+k)) h)
    exact hJ ⟨I, by ext i; rfl⟩

private theorem fibre_tensor_sum {d k n : ℕ} {B M N : Type}
    [CommRing B] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (u : M) (c : (Fin n ↪o Fin (d+k)) → M) (v : (Fin n ↪o Fin (d+k)) → N)
    (a : (Fin n ↪o Fin d) → B) (w : (Fin n ↪o Fin d) → N)
    (hz : ∀ J, (∃ i, d ≤ (J i).val) → c J = 0)
    (hc : ∀ I, c (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) = a I • u)
    (hv : ∀ I, v (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))) = w I) :
    (∑ J, c J ⊗ₜ[B] v J) = u ⊗ₜ[B] (∑ I, a I • w I) := by
  rw [TensorProduct.tmul_sum]
  apply fibre_reindex
  · intro J hJ
    rw [hz J hJ, TensorProduct.zero_tmul]
  · intro I
    rw [hc I, hv I, TensorProduct.smul_tmul]

private theorem fibre_eta {e : ℕ}
    (U : ToricPresentation e R) (A : SmoothZ) (φ : red(R) ≃+* A.obj)
    (t : ∀ n : ℕ, (U.blocks n).specialEnvelope.object ⟶ (envelope A n).object)
    (ht : fibre_vertexFormula U A φ t)
    (v : (baseChange).obj ((H).obj U.affineTotal) ⟶ ((cls).obj A).total upN)
    (hv : ∀ (a b n : ℕ) (p : a + b = n) (x : (U.column a).X b),
        v.f n (fibre_gen (U.affineTotal.X n) (U.bicomplex.ιTotal upN a b n p x)) =
          ((cls).obj A).ιTotal upN a b n p (fibre_eval U A φ t ht a b x))
    (n : ℕ) (x : U.K.X n) (w : Vertical.forms A n)
    (he : fibre_formsEval U A φ t 1 n (fun J => U.includeStar (x J)) =
      (show slot A 1 from (1 : complete (envelope A 1).object)) ⊗ₜ[A.obj] w) :
    v.f n (fibre_gen (U.affineTotal.X n) (U.eta.f n x)) =
      ((cls).obj A).ιTotal upN 0 n n (Nat.zero_add n)
        ((rowAugmentation A (Vertical.forms A n)).f 0 w) := by
  refine (congrArg (fun y : U.affineTotal.X n => v.f n (fibre_gen (U.affineTotal.X n) y))
    (U.eta_apply n x)).trans ?_
  refine (hv 0 n n (Nat.zero_add n) (fun J => ⟨U.includeStar (x J), Submodule.mem_top⟩)).trans ?_
  apply congrArg (((cls).obj A).ιTotal upN 0 n n (Nat.zero_add n))
  apply Subtype.ext
  refine (fibre_eta_val U A φ t ht n x).trans ?_
  exact he.trans ((rowConstants_apply A (Vertical.forms A n) w).symm.trans
    (rowAugmentation_zero A (Vertical.forms A n) w).symm)

variable {k : ℕ}
variable (F : FramedPresentation d k R) (A : SmoothZ)
variable (φ : red(R) ≃+* A.obj)
local notation "π" => AdicCompletion.evalOneₐ (Ideal.span {algebraMap S R h})
private def fibre_one (A : SmoothZ) : slot A 1 := (1 : complete (envelope A 1).object)
variable (t : (n : ℕ) → (F.presentation.blocks n).specialEnvelope.object ⟶ (envelope A n).object)

private theorem fibre_star_coeff (ht : fibre_vertexFormula F.presentation A φ t)
    (n : ℕ) (x : F.L.X n) (I : Fin n ↪o Fin d) :
    fibre_ev F.presentation A t 1 (F.presentation.includeStar
      (F.comparison.f n x (I.trans (Fin.castLEOrderEmb (Nat.le_add_right d k))))) =
        φ (π (x I)) • (fibre_one A) := by
  have he := fibre_section_evaluation F A φ (ClassicalCech.star A 1)
    (fibre_starEv F.presentation A t) (fibre_star_poly F.presentation A φ t ht) (x I)
  exact (congrArg (fibre_starEv F.presentation A t) (F.comparison_coord n x I)).trans
    (he.trans (mul_one _).symm)

private theorem fibre_coord (i : Fin d) :
    φ (Ideal.Quotient.mk _ (F.presentation.ε (MvPolynomial.X (Fin.castAdd k i)))) = φ (π (F.t i)) := by
  rw [F.coord]
  exact congrArg φ (AdicCompletion.evalOneₐ_of _ (F.g (MvPolynomial.X i))).symm

private theorem fibre_forms_eval (ht : fibre_vertexFormula F.presentation A φ t)
    (n : ℕ) (x : F.L.X n) (w : Vertical.forms A n)
    (hw : (w : ⋀[A.obj]^n (KaehlerDifferential ℤ A.obj)) =
      ∑ I : Fin n ↪o Fin d, φ (π (x I)) •
        exteriorPower.ιMulti A.obj n (fun i => D ℤ A.obj (φ (π (F.t (I i)))))) :
    fibre_formsEval F.presentation A φ t 1 n (fun J => F.presentation.includeStar (F.comparison.f n x J)) =
      fibre_one A ⊗ₜ[A.obj] w := by
  refine (fibre_sum F.presentation A φ t 1 n _).trans ?_
  refine Eq.trans ?_ (congrArg (fun z : Vertical.forms A n => fibre_one A ⊗ₜ[A.obj] z) hw).symm
  let c := (fibre_ev F.presentation A t 1).toAddMonoidHom.comp
    F.presentation.includeStar.toAddMonoidHom
  refine fibre_tensor_sum (d := d) (k := k) (n := n) (B := A.obj)
    (M := slot A 1) (N := Vertical.forms A n) (fibre_one A)
    (fun J => c (F.comparison.f n x J))
    (fun J => exteriorPower.ιMulti A.obj n (fun i => D ℤ A.obj (φ (Ideal.Quotient.mk _
      (F.presentation.ε (MvPolynomial.X (J i)))))))
    (fun I => φ (π (x I)))
    (fun I => exteriorPower.ιMulti A.obj n (fun i => D ℤ A.obj (φ (π (F.t (I i))))))
    (fun J hJ => (congrArg c (F.comparison_aux n x J hJ)).trans (map_zero c))
    (fibre_star_coeff F A φ t ht n x) ?_
  intro I
  exact congrArg (exteriorPower.ιMulti A.obj n)
    (funext fun i => congrArg (D ℤ A.obj) (fibre_coord F A φ (I i)))

/-- Paper: Complete Corollary I.3.2.4.2, p. 89, (I.3.2.4.3). Given exactness of
reduction modulo `h` and the formula on framed forms, evaluation on all blocks
gives a map of total complexes intertwining both classical augmentations. -/
public theorem exists_framedEvaluation
    (hη : ∀ M : ModuleCat.{0} Sh,
      Function.Exact (fun x : M => algebraMap S Sh h • x) ((η₀).app M) ∧
        Function.Surjective ((η₀).app M))
    (r : (baseChange).obj ((H).obj F.L) ⟶ deRham.obj A)
    (hr : ∀ (n : ℕ) (x : (Fin n ↪o Fin d) → hat(R)),
      (r.f n ((η₀).app (((H).obj F.L).X n) (AdicCompletion.of Ih (F.L.X n) x)) :
          ⋀[A.obj]^n (KaehlerDifferential ℤ A.obj)) =
        ∑ I : Fin n ↪o Fin d, φ (π (x I)) •
          exteriorPower.ιMulti A.obj n (fun i => D ℤ A.obj (φ (π (F.t (I i)))))) :
    ∃ v : (baseChange).obj ((H).obj F.presentation.affineTotal) ⟶ ((cls).obj A).total upN,
      (baseChange).map ((H).map F.presentation.iota) ≫ v =
        (baseChange).map (lastArrow F.presentation A φ) ≫ (cechEdge).app A ∧
      (baseChange).map ((H).map (F.comparison ≫ F.presentation.eta)) ≫ v =
        r ≫ (formsEdge).app A := by
  obtain ⟨t, ht, hc⟩ := fibre_exists F.presentation A φ
  obtain ⟨v, hv⟩ := fibre_evaluation F.presentation A φ t hη ht
  refine ⟨v, fibre_cech F.presentation A φ t hη ht hc v hv, ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := fibre_gen_surj hη _ (F.etale_terms_complete n) z
  let w := r.f n (fibre_gen (F.L.X n) x)
  refine (congrArg (v.f n) (fibre_gen_map ((F.comparison ≫ F.presentation.eta).f n) x)).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (fibre_classical_column A n).symm w)
  exact fibre_eta F.presentation A φ t ht v hv n (F.comparison.f n x) w
    (fibre_forms_eval F A φ t ht n x w (hr n x))

end

end

end Masullo.ADII.Affine
