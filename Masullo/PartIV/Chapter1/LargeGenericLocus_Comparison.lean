module

public import Masullo.PartIV.Chapter1.LargeGenericCovers
public import Masullo.PartIV.Chapter1.LocalCharts
import Masullo.PartIV.Chapter1.LargeGenericLocus_Comparison_Imports

/-! Complete Corollary IV.1.5.2.1 (2026-12-13), p. 390.
Coefficient pullback, faithfulness, and mixed-only descent on the larger generic locus. -/

public section

open Filter

open CategoryTheory Masullo.ADIII NumberField IsDedekindDomain Opposite TauCeti
open scoped TensorProduct nonZeroDivisors

noncomputable section

namespace Masullo.PartIV.Chapter1
section

universe u

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}

local notation "B" => HorizontalField H
local notation "J" => (genericCoverBaseChange F H H)

private theorem large_self_algebraMap :
    letI := (HorizontalField.map (algebraMap H H)).toAlgebra
    ∀ b : B, algebraMap B B b = b := by
  intro b
  apply (HorizontalField.toLaurentSeries H).injective
  ext n
  exact Algebra.algebraMap_self_apply ((HorizontalField.toLaurentSeries H b).coeff n)

private theorem large_includeRight (K L R : Type u) [Field K] [Field L] [CommRing R]
    [Algebra K L] [Algebra K R] (h : Function.Bijective (algebraMap K L)) :
    ∃ e : R ≃+* L ⊗[K] R, (∀ x, e x = (1 : L) ⊗ₜ[K] x) ∧
      ∀ b t, algebraMap K L b = t → e (algebraMap K R b) = t ⊗ₜ[K] (1 : R) := by
  let i : R →ₐ[K] L ⊗[K] R := Algebra.TensorProduct.includeRight
  refine ⟨RingEquiv.ofBijective i.toRingHom (Algebra.TensorProduct.includeRight_bijective h),
    fun _ ↦ rfl, fun b t ht ↦ ?_⟩
  exact (i.commutes b).trans (congrArg (fun z ↦ z ⊗ₜ[K] (1 : R)) ht)

private def large_self_iso (E : EquivariantGenericCover F H) :
    letI := (HorizontalField.map (algebraMap H H)).toAlgebra
    {e : (J).obj E ≅ E // ∀ x : E.alg.obj, e.hom.toAlgHom x = (1 : B) ⊗ₜ[B] x} := by
  let _ := (HorizontalField.map (algebraMap H H)).toAlgebra
  have hb : Function.Bijective (algebraMap B B) :=
    ⟨(algebraMap B B).injective, fun b ↦ ⟨b, large_self_algebraMap b⟩⟩
  let data := large_includeRight B B E.alg.obj hb
  let r := data.choose
  have hu := data.choose_spec.1
  let e : E.alg.obj ≃ₐ[B] ((J).obj E).alg.obj :=
    AlgEquiv.ofCommutes r (fun b ↦ data.choose_spec.2 b b (large_self_algebraMap b))
  have he (a : Fˣ) (x : E.alg.obj) : ((J).obj E).act a (e x) = e (E.act a x) := by
    change ((J).obj E).act a (r x) = r (E.act a x)
    rw [hu x, hu (E.act a x)]
    exact (genericBaseChangeAct_tmul F (K₂ := H) E a 1 x).trans (by rw [map_one])
  refine ⟨⟨⟨e.toAlgHom, he⟩, ⟨e.symm.toAlgHom, ?_⟩, ?_, ?_⟩, hu⟩
  · intro a x
    apply e.injective
    exact (he a _).symm.trans ((congrArg (((J).obj E).act a)
      (e.apply_symm_apply x)).trans (e.apply_symm_apply _).symm)
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext e.apply_symm_apply)
  · exact EquivariantGenericCover.Hom.ext (AlgHom.ext e.symm_apply_apply)

private theorem large_baseChange_map_tmul {K L : Type u} [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {X Y : EquivariantGenericCover F K} (f : X ⟶ Y) (a : HorizontalField L) (x : Y.alg.obj) :
    letI := (HorizontalField.map (algebraMap K L)).toAlgebra
    ((genericCoverBaseChange F K L).map f).toAlgHom (a ⊗ₜ[HorizontalField K] x) =
      a ⊗ₜ[HorizontalField K] f.toAlgHom x := by
  rfl

private theorem large_self_isEquivalence : (J).IsEquivalence := by
  let e : J ≅ 𝟭 (EquivariantGenericCover F H) :=
    NatIso.ofComponents (fun E ↦ (large_self_iso E).val) (fun {X Y} f ↦ by
      apply EquivariantGenericCover.Hom.ext
      apply AlgHom.ext
      intro x
      change ((J).map f).toAlgHom ((large_self_iso Y).val.hom.toAlgHom x) =
        (large_self_iso X).val.hom.toAlgHom (f.toAlgHom x)
      exact ((congrArg (((J).map f).toAlgHom) ((large_self_iso Y).property x)).trans
        (large_baseChange_map_tmul (K := H) (L := H) f 1 x)).trans
          ((large_self_iso X).property (f.toAlgHom x)).symm)
  exact Functor.isEquivalence_of_iso e.symm

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. The logarithmic change
of coordinate and self base change are both equivalences. -/
theorem restrictLargeToGeneric_isEquivalence_iff_horizontal (M : IntegralModel c) :
    (restrictLargeToGeneric M).IsEquivalence ↔ (restrictLargeToHorizontal M).IsEquivalence := by
  let _ := large_self_isEquivalence (F := F) (H := H)
  let _ := horizontalToArithmeticGeneric_isEquivalence c
  constructor
  · intro h
    let _ : (restrictLargeToHorizontal M ⋙
        horizontalToArithmeticGeneric c ⋙ J).IsEquivalence := h
    exact Functor.isEquivalence_of_comp_right _ (horizontalToArithmeticGeneric c ⋙ J)
  · intro h
    let _ := h
    change (restrictLargeToHorizontal M ⋙ horizontalToArithmeticGeneric c ⋙ J).IsEquivalence
    infer_instance

private def large_testCoeff (S : UniformTateTest (𝓞 H))
    (h : ∀ b : 𝓞 H, b ≠ 0 → IsUnit (S.algebraMapB b)) : H →+* S.carrier :=
  IsLocalization.lift (S := H) (M := nonZeroDivisors (𝓞 H))
    (fun b ↦ h b (nonZeroDivisors.ne_zero b.property))

private def large_coeff (U : LargeGenericTest M) : H →+* U.test.carrier :=
  large_testCoeff U.test U.inverts

private theorem large_coeff_apply (U : LargeGenericTest M) (b : 𝓞 H) :
    large_coeff U (algebraMap (𝓞 H) H b) = U.test.algebraMapB b :=
  IsLocalization.lift_eq _ b

private theorem large_coeff_natural {U V : LargeGenericTest M}
    (φ : U.toTestOverX ⟶ V.toTestOverX) :
    φ.hom.toRingHom.comp (large_coeff U) = large_coeff V := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 H))
  apply RingHom.ext
  intro b
  simp only [RingHom.comp_apply]
  rw [large_coeff_apply, large_coeff_apply]
  exact RingHom.congr_fun φ.hom.commutes b

-- Adapt the tensor cancellation argument of pullbackToQuotient to H-coefficients.
private theorem large_baseChangeHom_tmul {U V : TestOverX M} (φ : U ⟶ V)
    {EU : CommAlgCat.FiniteEtale.{u} U.test.carrier}
    {EV : CommAlgCat.FiniteEtale.{u} V.test.carrier}
    (ψ : EU.obj →+* EV.obj)
    (hψ : ψ.comp (algebraMap U.test.carrier EU.obj) =
      (algebraMap V.test.carrier EV.obj).comp φ.hom.toRingHom)
    (v : V.test.carrier) (y : EU.obj) :
    letI : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
    baseChangeHom M φ ψ hψ (v ⊗ₜ[U.test.carrier] y) =
      algebraMap V.test.carrier EV.obj v * ψ y := by
  let _ : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let _ : Algebra U.test.carrier EV.obj :=
    ((algebraMap V.test.carrier EV.obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier EV.obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

/-- Base-change map for a constant cover pulled back from `Spec H` to the larger locus is bijective. -/
private theorem large_pullbackBaseChange_bijective (E : CommAlgCat.FiniteEtale.{u} H)
    {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX) :
    letI : Algebra H U.test.carrier := (large_coeff U).toAlgebra
    letI : Algebra H V.test.carrier := (large_coeff V).toAlgebra
    let φAlg : U.test.carrier →ₐ[H] V.test.carrier :=
      { φ.hom.toRingHom with commutes' := fun b ↦ RingHom.congr_fun (large_coeff_natural (U := U) (V := V) φ) b }
    let ψ : (U.test.carrier ⊗[H] E.obj) →+* (V.test.carrier ⊗[H] E.obj) :=
      (Algebra.TensorProduct.map φAlg (AlgHom.id H E.obj)).toRingHom
    Function.Bijective
      (baseChangeHom M φ
        (EU := CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[H] E.obj))
        (EV := CommAlgCat.FiniteEtale.of V.test.carrier (V.test.carrier ⊗[H] E.obj))
        ψ (by ext x; rfl)) := by
  let _ : Algebra H U.test.carrier := (large_coeff U).toAlgebra
  let _ : Algebra H V.test.carrier := (large_coeff V).toAlgebra
  let _ : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower H U.test.carrier V.test.carrier :=
    IsScalarTower.of_algebraMap_eq fun b ↦ (RingHom.congr_fun (large_coeff_natural (U := U) (V := V) φ) b).symm
  intro φAlg ψ
  let e := Algebra.TensorProduct.cancelBaseChange H U.test.carrier V.test.carrier
    V.test.carrier E.obj
  have h : ∀ z, baseChangeHom M φ
        (EU := CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[H] E.obj))
        (EV := CommAlgCat.FiniteEtale.of V.test.carrier (V.test.carrier ⊗[H] E.obj))
        ψ (by ext x; rfl) z = e z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul v y =>
      induction y using TensorProduct.inductionOn with
      | tmul u r =>
        refine (large_baseChangeHom_tmul φ _ _ _ _).trans ?_
        refine Eq.trans ?_
          (Algebra.TensorProduct.cancelBaseChange_tmul ..).symm
        change (v ⊗ₜ[H] (1 : E.obj)) * ((φ.hom.toRingHom u) ⊗ₜ[H] r) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.smul_def, mul_comm]
        rfl
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h' : (⇑(baseChangeHom M φ
        (EU := CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[H] E.obj))
        (EV := CommAlgCat.FiniteEtale.of V.test.carrier (V.test.carrier ⊗[H] E.obj))
        ψ (by ext x; rfl))) = ⇑e := funext h
  rw [h']
  exact e.bijective

private theorem large_coeff_horizontal (M : IntegralModel c) :
    large_coeff (LargeGenericTest.horizontal M) = algebraMap H (HorizontalField H) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 H))
  apply RingHom.ext
  intro b
  exact large_coeff_apply (LargeGenericTest.horizontal M) b

-- Distinct carrier parameters keep the two coefficient algebra structures explicit.
private theorem large_tensor_ringEquiv (K A A' E : Type u)
    [CommRing K] [CommRing A] [CommRing A'] [CommRing E]
    [Algebra K A] [Algebra K A'] [Algebra K E]
    (f : A ≃+* A') (hf : ∀ k, f (algebraMap K A k) = algebraMap K A' k) :
    ∃ e : A ⊗[K] E ≃+* A' ⊗[K] E,
      ∀ a r, e (a ⊗ₜ[K] r) = f a ⊗ₜ[K] r := by
  exact ⟨(Algebra.TensorProduct.congr (S := K) (AlgEquiv.ofCommutes f hf)
    (AlgEquiv.refl : E ≃ₐ[K] E)).toRingEquiv, fun _ _ ↦ rfl⟩

private def large_action (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) (a : Fˣ) :
    P.V.unop.obj ≃ₐ[H] P.V.unop.obj :=
  let E := P.V.unop
  let i := (P.ρAut a).asIso.unop
  { i.hom.hom.hom with
    invFun := i.inv.hom.hom
    left_inv := fun x ↦ congrArg (fun f : E ⟶ E ↦ f.hom x) i.hom_inv_id
    right_inv := fun x ↦ congrArg (fun f : E ⟶ E ↦ f.hom x) i.inv_hom_id }

private theorem large_action_one (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (r : P.V.unop.obj) : large_action P 1 r = r := by
  change ((P.ρ 1).asHom.unop).hom r = r
  rw [map_one]
  rfl

private theorem large_action_mul (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (a b : Fˣ) (r : P.V.unop.obj) :
    large_action P (a * b) r = large_action P b (large_action P a r) := by
  change ((P.ρ (a * b)).asHom.unop).hom r = _
  rw [map_mul, End.mul_asHom]
  rfl

@[instance_reducible] private def large_coeffAlgebra (U : LargeGenericTest M) : Algebra H U.test.carrier :=
  (large_coeff U).toAlgebra

private def large_coeffMap {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX) :
    letI := large_coeffAlgebra U
    letI := large_coeffAlgebra V
    U.test.carrier →ₐ[H] V.test.carrier :=
  letI := large_coeffAlgebra U
  letI := large_coeffAlgebra V
  { φ.hom.toRingHom with commutes' := fun b ↦ RingHom.congr_fun (large_coeff_natural (U := U) (V := V) φ) b }

private def tensorAction {K A E : Type u} [CommRing K] [CommRing A] [CommRing E]
    [Algebra K A] [Algebra K E] (α : E ≃ₐ[K] E) : A ⊗[K] E ≃ₐ[A] A ⊗[K] E :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) α

private theorem tensorAction_natural {K A A' E : Type u}
    [CommRing K] [CommRing A] [CommRing A'] [CommRing E]
    [Algebra K A] [Algebra K A'] [Algebra K E]
    (f : A →ₐ[K] A') (α : E ≃ₐ[K] E) (z : A ⊗[K] E) :
    tensorAction α (Algebra.TensorProduct.map f (AlgHom.id K E) z) =
      Algebra.TensorProduct.map f (AlgHom.id K E) (tensorAction α z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b r => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem tensorAction_one {K A E : Type u} [CommRing K] [CommRing A] [CommRing E]
    [Algebra K A] [Algebra K E] (α : E ≃ₐ[K] E) (hα : ∀ r, α r = r) (z : A ⊗[K] E) :
    tensorAction α z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul b r => exact congrArg (fun x ↦ b ⊗ₜ[K] x) (hα r)
  | add x y hx hy => rw [map_add, hx, hy]

private theorem tensorAction_mul {K A E : Type u} [CommRing K] [CommRing A] [CommRing E]
    [Algebra K A] [Algebra K E] (α β γ : E ≃ₐ[K] E) (h : ∀ r, γ r = β (α r))
    (z : A ⊗[K] E) :
    tensorAction γ z = tensorAction β (tensorAction α z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b r => exact congrArg (fun x ↦ b ⊗ₜ[K] x) (h r)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private def large_coefficientObj (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) :
    LargeGenericCover M where
  alg U :=
    letI := large_coeffAlgebra U
    CommAlgCat.FiniteEtale.of U.test.carrier (U.test.carrier ⊗[H] P.V.unop.obj)
  pull {U V} φ :=
    letI := large_coeffAlgebra U
    letI := large_coeffAlgebra V
    (Algebra.TensorProduct.map (large_coeffMap (U := U) (V := V) φ)
      (AlgHom.id H P.V.unop.obj)).toRingHom
  «over» := fun _ ↦ by ext x; rfl
  pull_id U := by
    let := large_coeffAlgebra U
    ext x <;> rfl
  pull_comp {U V W} φ ψ := by
    let := large_coeffAlgebra U
    let := large_coeffAlgebra V
    let := large_coeffAlgebra W
    ext x <;> rfl
  cartesian {U V} φ := large_pullbackBaseChange_bijective P.V.unop (U := U) (V := V) φ
  act a U := by
    letI := large_coeffAlgebra U
    exact (tensorAction (A := U.test.carrier) (large_action P a))
  natural a {U V} φ z := by
    let := large_coeffAlgebra U
    let := large_coeffAlgebra V
    exact tensorAction_natural (large_coeffMap (U := U) (V := V) φ) (large_action P a) z
  act_one U z := by
    let := large_coeffAlgebra U
    let f : U.test.carrier →ₐ[H] U.test.carrier :=
      large_coeffMap (U := U.scalar 1) (V := U) (scalarEndoOneIso M U.toTestOverX).hom
    have hf : f = AlgHom.id H U.test.carrier := AlgHom.ext fun _ ↦ rfl
    have hz : Algebra.TensorProduct.map f (AlgHom.id H P.V.unop.obj) z = z := by
      rw [hf, Algebra.TensorProduct.map_id]
      rfl
    exact (tensorAction_one (large_action P 1) (large_action_one P) z).trans hz.symm
  act_mul a b U z := by
    let := large_coeffAlgebra U
    let f : U.test.carrier →ₐ[H] U.test.carrier :=
      large_coeffMap (U := U.scalar (a * b)) (V := (U.scalar b).scalar a)
        (scalarEndoMulIso M a b U.toTestOverX).hom
    have hf : f = AlgHom.id H U.test.carrier := AlgHom.ext fun _ ↦ rfl
    have hz : Algebra.TensorProduct.map f (AlgHom.id H P.V.unop.obj) z = z := by
      rw [hf, Algebra.TensorProduct.map_id]
      rfl
    exact (tensorAction_mul (large_action P a) (large_action P b) (large_action P (a * b))
      (large_action_mul P a b) z).trans
        (congrArg (tensorAction (A := U.test.carrier) (large_action P b) ∘
          tensorAction (A := U.test.carrier) (large_action P a)) hz.symm)

private theorem ringHom_ext_tmul {K A E D : Type u} [CommRing K] [CommRing A] [CommRing E]
    [CommRing D] [Algebra K A] [Algebra K E] {f g : A ⊗[K] E →+* D}
    (h : ∀ b r, f (b ⊗ₜ[K] r) = g (b ⊗ₜ[K] r)) : f = g :=
  RingHom.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul b r => exact h b r
    | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem tensorMap_natural {K A A' E E' : Type u}
    [CommRing K] [CommRing A] [CommRing A'] [CommRing E] [CommRing E']
    [Algebra K A] [Algebra K A'] [Algebra K E] [Algebra K E']
    (f : A →ₐ[K] A') (w : E →ₐ[K] E') (z : A ⊗[K] E) :
    Algebra.TensorProduct.map (AlgHom.id A' A') w
      (Algebra.TensorProduct.map f (AlgHom.id K E) z) =
    Algebra.TensorProduct.map f (AlgHom.id K E')
      (Algebra.TensorProduct.map (AlgHom.id A A) w z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b r => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem tensorMap_action {K A E E' : Type u}
    [CommRing K] [CommRing A] [CommRing E] [CommRing E']
    [Algebra K A] [Algebra K E] [Algebra K E']
    (w : E →ₐ[K] E') (α : E ≃ₐ[K] E) (β : E' ≃ₐ[K] E')
    (h : ∀ r, β (w r) = w (α r)) (z : A ⊗[K] E) :
    tensorAction β (Algebra.TensorProduct.map (AlgHom.id A A) w z) =
      Algebra.TensorProduct.map (AlgHom.id A A) w (tensorAction α z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b r => exact congrArg (fun x ↦ b ⊗ₜ[K] x) (h r)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private def largeCoefficientPullback :
    Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ ⥤ LargeGenericCover M where
  obj := large_coefficientObj
  map {P Q} f :=
    let w : Q.V.unop.obj →ₐ[H] P.V.unop.obj := f.hom.unop.hom.hom
    { app := fun U ↦
        letI := large_coeffAlgebra U
        Algebra.TensorProduct.map (AlgHom.id U.test.carrier U.test.carrier) w
      naturality := fun {U V} φ z ↦ by
        let := large_coeffAlgebra U
        let := large_coeffAlgebra V
        exact tensorMap_natural (large_coeffMap (U := U) (V := V) φ) w z
      comm := fun a U z ↦ by
        let := large_coeffAlgebra U
        exact tensorMap_action w (large_action Q a) (large_action P a)
          (fun r ↦ congrArg (fun k ↦ k.unop.hom.hom r) (f.comm a)) z }
  map_id P := by
    apply LargeGenericCover.Hom.ext
    funext U
    let := large_coeffAlgebra U
    change Algebra.TensorProduct.map (AlgHom.id U.test.carrier U.test.carrier)
      (AlgHom.id H P.V.unop.obj) = AlgHom.id _ _
    exact Algebra.TensorProduct.map_id
  map_comp {P Q R} f g := by
    apply LargeGenericCover.Hom.ext
    funext U
    let := large_coeffAlgebra U
    let w : Q.V.unop.obj →ₐ[H] P.V.unop.obj := f.hom.unop.hom.hom
    let v : R.V.unop.obj →ₐ[H] Q.V.unop.obj := g.hom.unop.hom.hom
    change Algebra.TensorProduct.map (AlgHom.id U.test.carrier U.test.carrier) (w.comp v) =
      (Algebra.TensorProduct.map (AlgHom.id U.test.carrier U.test.carrier) w).comp
        (Algebra.TensorProduct.map (AlgHom.id U.test.carrier U.test.carrier) v)
    exact Algebra.TensorProduct.map_id_comp w v

private def horizontalTmul (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) (b : B) (r : P.V.unop.obj) :
    ((horizontalPullback c).obj P).alg.obj :=
  b ⊗ₜ[H] r

private def largeHorizontalTmul (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (b : (LargeGenericTest.horizontal M).test.carrier) (r : P.V.unop.obj) :
    ((restrictLargeToHorizontal M).obj (large_coefficientObj P)).alg.obj :=
  letI := large_coeffAlgebra (LargeGenericTest.horizontal M)
  b ⊗ₜ[H] r

private theorem large_horizontal_act_tmul (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ)
    (a : Fˣ) (b : (LargeGenericTest.horizontal M).test.carrier) (r : P.V.unop.obj) :
    ((restrictLargeToHorizontal M).obj (large_coefficientObj P)).act a
      (largeHorizontalTmul (M := M) P b r) =
      largeHorizontalTmul (M := M) P (horizontalActionEquiv c a b) (large_action P a r) := by
  let T := LargeGenericTest.horizontal M
  let := large_coeffAlgebra T
  let φ := horizontalActionTestHom M a
  let ψ : T.test.carrier →ₐ[H] T.test.carrier :=
    large_coeffMap (U := T) (V := T.scalar a) φ
  have h : ψ.toRingHom = (horizontalActionEquiv c a).toRingHom := by
    change φ.hom.toRingHom = _
    rw [horizontalActionTestHom_hom, horizontalActionHom_toRingHom]
  have he : tensorAction (A := T.test.carrier) (large_action P a)
      (Algebra.TensorProduct.map ψ (AlgHom.id H P.V.unop.obj) (b ⊗ₜ[H] r)) =
        largeHorizontalTmul (M := M) P (ψ b) (large_action P a r) := rfl
  exact he.trans (congrArg (fun x ↦ largeHorizontalTmul (M := M) P x (large_action P a r))
    (RingHom.congr_fun h b))

private theorem large_horizontalRingEquiv (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) :
    letI := large_coeffAlgebra (LargeGenericTest.horizontal M)
    ∃ e : ((large_coefficientObj (M := M) P).alg (LargeGenericTest.horizontal M)).obj ≃+*
      ((horizontalPullback c).obj P).alg.obj,
      ∀ (b : (LargeGenericTest.horizontal M).test.carrier) (r : P.V.unop.obj),
        e (b ⊗ₜ[H] r) = horizontalTmul P b r := by
  let h := large_coeffAlgebra (LargeGenericTest.horizontal M)
  have he : ∀ k : H, (RingEquiv.refl B) (@algebraMap H (LargeGenericTest.horizontal M).test.carrier _ _ h k) =
      @algebraMap H B _ _ (inferInstance : Algebra H B) k := by
    intro k
    exact RingHom.congr_fun (large_coeff_horizontal M) k
  exact @large_tensor_ringEquiv H (LargeGenericTest.horizontal M).test.carrier B P.V.unop.obj _ _ _ _
    h (inferInstance : Algebra H B) _ (RingEquiv.refl B) he

private def large_horizontalAlgEquiv (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) :
    ((restrictLargeToHorizontal M).obj (large_coefficientObj P)).alg.obj ≃ₐ[B]
      ((horizontalPullback c).obj P).alg.obj := by
  let data := large_horizontalRingEquiv (M := M) P
  refine AlgEquiv.ofCommutes data.choose fun b ↦ ?_
  exact data.choose_spec b 1

private theorem large_horizontalAlgEquiv_tmul (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) (b : (LargeGenericTest.horizontal M).test.carrier) (r : P.V.unop.obj) :
    large_horizontalAlgEquiv (M := M) P (largeHorizontalTmul (M := M) P b r) = horizontalTmul P b r :=
  (large_horizontalRingEquiv (M := M) P).choose_spec b r

private theorem horizontalComparison_comm (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) (a : Fˣ)
    (x : ((large_coefficientObj (M := M) P).alg (LargeGenericTest.horizontal M)).obj) :
    ((horizontalPullback c).obj P).act a (large_horizontalAlgEquiv (M := M) P x) =
      large_horizontalAlgEquiv (M := M) P
        (((restrictLargeToHorizontal M).obj (large_coefficientObj P)).act a x) := by
  let := large_coeffAlgebra (LargeGenericTest.horizontal M)
  let e := large_horizontalAlgEquiv (M := M) P
  let α := ((horizontalPullback c).obj P).act a
  let β := ((restrictLargeToHorizontal M).obj (large_coefficientObj P)).act a
  have h : α.toRingHom.comp e.toRingHom = e.toRingHom.comp β.toRingHom := by
    apply ringHom_ext_tmul
    intro b r
    change α (large_horizontalAlgEquiv (M := M) P (largeHorizontalTmul (M := M) P b r)) =
      large_horizontalAlgEquiv (M := M) P (β (largeHorizontalTmul (M := M) P b r))
    refine (congrArg α (large_horizontalAlgEquiv_tmul (M := M) P b r)).trans ?_
    refine (horizontalTensorAct_tmul c P a b r).trans ?_
    exact ((congrArg (large_horizontalAlgEquiv (M := M) P)
      (large_horizontal_act_tmul (M := M) P a b r)).trans
        (large_horizontalAlgEquiv_tmul (M := M) P (horizontalActionEquiv c a b)
          (large_action P a r))).symm
  exact RingHom.congr_fun h x

private def large_horizontalIso (P : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ) :
    (horizontalPullback c).obj P ≅ (restrictLargeToHorizontal M).obj (large_coefficientObj P) := by
  let e := large_horizontalAlgEquiv (M := M) P
  refine ⟨⟨e.toAlgHom, horizontalComparison_comm P⟩, ⟨e.symm.toAlgHom, ?_⟩, ?_, ?_⟩
  · intro a x
    apply e.injective
    exact ((horizontalComparison_comm P a (e.symm x)).symm.trans
      (congrArg (((horizontalPullback c).obj P).act a) (e.apply_symm_apply x))).trans
        (e.apply_symm_apply _).symm
  · exact EquivariantHorizontalCover.Hom.ext (AlgHom.ext e.apply_symm_apply)
  · exact EquivariantHorizontalCover.Hom.ext (AlgHom.ext e.symm_apply_apply)

private theorem large_horizontalIso_natural {P Q : Action (CommAlgCat.FiniteEtale.{u} H)ᵒᵖ Fˣ} (f : P ⟶ Q) :
    (horizontalPullback c).map f ≫ (large_horizontalIso (M := M) Q).hom =
      (large_horizontalIso (M := M) P).hom ≫
        (restrictLargeToHorizontal M).map ((largeCoefficientPullback (M := M)).map f) := by
  apply EquivariantHorizontalCover.Hom.ext
  apply AlgHom.toRingHom_injective
  let := large_coeffAlgebra (LargeGenericTest.horizontal M)
  apply ringHom_ext_tmul
  intro b r
  let w : Q.V.unop.obj →ₐ[H] P.V.unop.obj := f.hom.unop.hom.hom
  change ((horizontalPullback c).map f).toAlgHom
    (large_horizontalAlgEquiv (M := M) Q (b ⊗ₜ[H] r)) =
      large_horizontalAlgEquiv (M := M) P
        (Algebra.TensorProduct.map (AlgHom.id (LargeGenericTest.horizontal M).test.carrier (LargeGenericTest.horizontal M).test.carrier) w (b ⊗ₜ[H] r))
  have h : Algebra.TensorProduct.map (AlgHom.id (LargeGenericTest.horizontal M).test.carrier
      (LargeGenericTest.horizontal M).test.carrier) w (b ⊗ₜ[H] r) =
        largeHorizontalTmul (M := M) P b (w r) := rfl
  change ((horizontalPullback c).map f).toAlgHom
    (large_horizontalAlgEquiv (M := M) Q (largeHorizontalTmul (M := M) Q b r)) = _
  refine (congrArg ((horizontalPullback c).map f).toAlgHom
    (large_horizontalAlgEquiv_tmul (M := M) Q b r)).trans ?_
  refine (show ((horizontalPullback c).map f).toAlgHom (horizontalTmul Q b r) =
    horizontalTmul P b (w r) from rfl).trans ?_
  exact ((congrArg (large_horizontalAlgEquiv (M := M) P) h).trans
    (large_horizontalAlgEquiv_tmul (M := M) P b (w r))).symm

private def large_horizontalPullbackIso :
    horizontalPullback c ≅ largeCoefficientPullback (M := M) ⋙ restrictLargeToHorizontal M :=
  NatIso.ofComponents (large_horizontalIso (M := M)) (fun f ↦ large_horizontalIso_natural f)

/-- Paper: Complete IV.1.5.2, p. 390. A map from a test on the larger
locus preserves invertibility of the nonzero constants. -/
@[expose] def largeTestOfMap (U : LargeGenericTest M) (V : TestOverX M)
    (φ : U.toTestOverX ⟶ V) : LargeGenericTest M where
  toTestOverX := V
  inverts b hb := (RingHom.congr_fun φ.hom.commutes b) ▸ (U.inverts b hb).map φ.hom.toRingHom

/-- Paper: Complete IV.1.4.2 and IV.1.5.2, pp. 387, 390. The completed
rank-one residue field of a larger-locus test is again on the locus. -/
@[expose] def largeResidueTest (U : LargeGenericTest M) {t : U.test.carrier} {ρ : ℝ}
    (x : RankOneSpectrum U.test t ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) : LargeGenericTest M :=
  largeTestOfMap U (U.toTestOverX.atRankOne x hρ hρ') (U.toTestOverX.toRankOne x hρ hρ')

private theorem large_pull_tmul {U V : LargeGenericTest M} (Y : LargeGenericCover M)
    (φ : U.toTestOverX ⟶ V.toTestOverX) (v : V.test.carrier) (e : (Y.alg U).obj) :
    letI := φ.hom.toRingHom.toAlgebra
    baseChangeHom M φ (Y.pull φ) (Y.over φ) (v ⊗ₜ[U.test.carrier] e) =
      algebraMap V.test.carrier (Y.alg V).obj v * Y.pull φ e := by
  let := φ.hom.toRingHom.toAlgebra
  let : Algebra U.test.carrier (Y.alg V).obj :=
    ((algebraMap V.test.carrier (Y.alg V).obj).comp φ.hom.toRingHom).toAlgebra
  have : IsScalarTower U.test.carrier V.test.carrier (Y.alg V).obj :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _

private theorem large_pull_one_tmul {U V : LargeGenericTest M} (Y : LargeGenericCover M)
    (φ : U.toTestOverX ⟶ V.toTestOverX) (e : (Y.alg U).obj) :
    letI := φ.hom.toRingHom.toAlgebra
    baseChangeHom M φ (Y.pull φ) (Y.over φ) (1 ⊗ₜ[U.test.carrier] e) = Y.pull φ e := by
  rw [large_pull_tmul, map_one, one_mul]

private theorem coord_eval_eq {R S E : Type u} [CommRing R] [CommRing S] [CommRing E]
    [Algebra R S] [Algebra R E] (ℓ : E →ₗ[R] R) {a b : E}
    (h : (1 : S) ⊗ₜ[R] a = 1 ⊗ₜ[R] b) :
    algebraMap R S (ℓ a) = algebraMap R S (ℓ b) := by
  have he := congrArg (fun q ↦ TensorProduct.rid R S ((ℓ.lTensor S) q)) h
  simpa only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_one] using he

private theorem large_pull_coord_eq {U V : LargeGenericTest M} (Y : LargeGenericCover M)
    (φ : U.toTestOverX ⟶ V.toTestOverX) (ℓ : (Y.alg U).obj →ₗ[U.test.carrier] U.test.carrier)
    {a b : (Y.alg U).obj} (h : Y.pull φ a = Y.pull φ b) :
    φ.hom.toRingHom (ℓ a) = φ.hom.toRingHom (ℓ b) := by
  let := φ.hom.toRingHom.toAlgebra
  have he : (1 : V.test.carrier) ⊗ₜ[U.test.carrier] a = 1 ⊗ₜ[U.test.carrier] b := by
    apply (Y.cartesian φ).1
    rw [large_pull_one_tmul, large_pull_one_tmul, h]
  exact coord_eval_eq ℓ he

private theorem large_pull_separates_on_dense (Y : LargeGenericCover M) (U : LargeGenericTest M)
    {t : U.test.carrier} (ht : Huber.IsPseudoUniformizer t) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) {D : Set (RankOneSpectrum U.test t ρ)} (hD : Dense D)
    {a b : (Y.alg U).obj}
    (h : ∀ x ∈ D, Y.pull (V := largeResidueTest U x hρ hρ')
      (U.toTestOverX.toRankOne x hρ hρ') a =
      Y.pull (V := largeResidueTest U x hρ hρ') (U.toTestOverX.toRankOne x hρ hρ') b) : a = b := by
  obtain ⟨frame⟩ := LocalChart.frame_nonempty U.test.carrier (Y.alg U).obj
  have hcoord (i : Fin frame.n) : frame.coord i a = frame.coord i b := by
    let d := frame.coord i a - frame.coord i b
    have hz (x : RankOneSpectrum U.test t ρ) (hx : x ∈ D) : x.seminorm d = 0 := by
      let V := largeResidueTest U x hρ hρ'
      let φ : U.toTestOverX ⟶ V.toTestOverX := U.toTestOverX.toRankOne x hρ hρ'
      have hc := large_pull_coord_eq Y (U := U) (V := V) φ (frame.coord i) (h x hx)
      change (x.residueFieldTestHom hρ hρ').toRingHom _ =
        (x.residueFieldTestHom hρ hρ').toRingHom _ at hc
      rw [x.residueFieldTestHom_toRingHom hρ hρ'] at hc
      rw [← x.norm_residueMap, map_sub]
      exact (congrArg (fun y : x.CompletedResidueField ↦ ‖y‖) (sub_eq_zero.mpr hc)).trans norm_zero
    have hclosed : IsClosed {x : RankOneSpectrum U.test t ρ | x.seminorm d = 0} :=
      isClosed_eq ((continuous_apply d).comp continuous_induced_dom) continuous_const
    have heval (x : RankOneSpectrum U.test t ρ) : x.seminorm d = 0 :=
      closure_minimal (fun y hy ↦ hz y hy) hclosed (hD x)
    have hs := normalizedSpectralNorm_spec U.test t ht.isUnit ht.isTopologicallyNilpotent ρ hρ hρ'
    exact sub_eq_zero.mp ((hs.2.2.2.2.2.2.1 d).mp
      (le_antisymm (Real.iSup_le (fun x ↦ (heval x).le) le_rfl) (hs.2.1 d)))
  exact (frame.reconstruct a).symm.trans
    ((Finset.sum_congr rfl fun i _ ↦ congrArg (· • frame.vec i) (hcoord i)).trans
      (frame.reconstruct b))

private theorem large_pull_separates (Y : LargeGenericCover M) (U : LargeGenericTest M)
    {a b : (Y.alg U).obj}
    (h : ∀ (V : LargeGenericTest M), RankOneFieldTest V.toTestOverX →
      ∀ φ : U.toTestOverX ⟶ V.toTestOverX, Y.pull φ a = Y.pull φ b) : a = b := by
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := U.test.carrier)
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  exact large_pull_separates_on_dense Y U ht hρ hρ' dense_univ fun x _ ↦
    h (largeResidueTest U x hρ hρ') (U.toTestOverX.atRankOne_isFieldTest x hρ hρ') (U.toTestOverX.toRankOne x hρ hρ')

private theorem idempotent_annihilator {R E K : Type u} [CommRing R] [CommRing E] [CommRing K]
    [Algebra R E] [Module.Finite R E] [Algebra.Etale R E] [Algebra R K]
    (e : E) (he : IsIdempotentElem e) (hz : (1 : K) ⊗ₜ[R] e = 0) :
    ∃ r : R, algebraMap R K r = 1 ∧ r • e = 0 := by
  let I := RingHom.ker (algebraMap R K)
  let N := (LinearMap.mulLeft R e).range
  obtain ⟨P⟩ := LocalChart.frame_nonempty R E
  have hc (i : Fin P.n) : P.coord i e ∈ I := by
    have h := coord_eval_eq (S := K) (P.coord i)
      (b := 0) (hz.trans (TensorProduct.tmul_zero _ _).symm)
    simpa only [map_zero, RingHom.mem_ker, I] using h
  have hin : N ≤ I • N := by
    rintro _ ⟨x, rfl⟩
    change e * x ∈ I • N
    have h : e * x = ∑ i, P.coord i e • (e * (x * P.vec i)) := by
      calc
        e * x = (e * x) * e := by rw [mul_right_comm, he.eq]
        _ = (e * x) * (∑ i, P.coord i e • P.vec i) := by rw [P.reconstruct]
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, mul_assoc]
    rw [h]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hc i) ⟨_, rfl⟩
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I N (Submodule.fg_range _) hin
  refine ⟨r, ?_, hr' e ⟨1, mul_one e⟩⟩
  exact sub_eq_zero.mp (by simpa only [RingHom.mem_ker, map_sub, map_one, I] using hr)

private theorem large_family_inverts {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (b : 𝓞 H) (hb : b ≠ 0) : IsUnit ((familyTestObj A).test.algebraMapB b) := by
  let q := Ideal.Quotient.mk (vanishingIdeal A)
  let i := familyBoundaryMap A
  let x := algebraMap H (HorizontalField H) (algebraMap (𝓞 H) H b)
  have hx : x ≠ 0 := by
    intro hz
    apply hb
    apply IsFractionRing.injective (𝓞 H) H
    apply (algebraMap H (HorizontalField H)).injective
    rw [map_zero, map_zero]
    exact hz
  let v (n : ℕ) := Ring.inverse ((A.member n).test.algebraMapB b)
  have hv : ∃ C : ℝ, ∀ n, A.memberNorm n (v n) ≤ C := by
    have ht : Tendsto (fun n ↦ A.memberNorm n (v n)) cofinite (nhds 1) :=
      (A.cond_a b hb).2.2
    have hbounded := ht.bddAbove_range_of_cofinite
    exact ⟨sSup (Set.range (fun n ↦ A.memberNorm n (v n))),
      fun n ↦ le_csSup hbounded ⟨n, rfl⟩⟩
  let v' : BoundedProduct A := ⟨v, hv⟩
  have hm : v' * BoundedProduct.algebraMapB A b = 1 :=
    Subtype.ext (funext fun n ↦ Ring.inverse_mul_cancel _ (hA n b hb))
  have hi : i x = q (BoundedProduct.algebraMapB A b) := (familyBoundaryMap_spec A).2.1 b
  have hinv : i x⁻¹ = q v' := by
    apply (hx.isUnit.map i).mul_right_cancel
    rw [← map_mul, inv_mul_cancel₀ hx, map_one, hi, ← map_mul, hm, map_one]
  let r : FamilyTestRing A := ⟨v', ⟨x⁻¹, hinv⟩⟩
  refine ⟨Units.mkOfMulEqOne _ r ?_, rfl⟩
  exact Subtype.ext (mul_comm _ _ |>.trans hm)

/-- Paper: Complete IV.1.5.2, p. 390. Invertibility of the nonzero
constants on the family test is equivalent to invertibility on every member. -/
theorem largeFamily_inverts_iff {ρ : ℝ} (A : AdmissibleFamily M ρ) :
    (∀ b, b ≠ 0 → IsUnit ((familyTestObj A).test.algebraMapB b)) ↔
      (∀ n b, b ≠ 0 → IsUnit ((A.member n).test.algebraMapB b)) := by
  constructor
  · intro h n b hb
    have e := RingHom.congr_fun (familyTestProj A n).commutes b
    exact e ▸ (h b hb).map (familyTestProj A n).toRingHom
  · exact fun h b hb ↦ large_family_inverts A h b hb

/-- Paper: Complete IV.1.5.2, p. 390. A member of an admissible family
whose nonzero constants are units lies on the larger generic locus. -/
@[expose] def largeFamilyMember {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b)) (i : ℕ) :
    LargeGenericTest M := ⟨A.member i, hA i⟩

/-- Paper: Complete IV.1.5.2, p. 390. If all members of an admissible
family invert the nonzero constants, the family test does also. -/
@[expose] def largeFamilyTest {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b)) : LargeGenericTest M :=
  ⟨familyTestObj A, (largeFamily_inverts_iff A).mpr hA⟩

private theorem family_eventual_unit {ρ : ℝ} (A : AdmissibleFamily M ρ) (r : FamilyTestRing A)
    (hr : (familyTestToHorizontal A).toRingHom r = 1) :
    ∀ᶠ j in cofinite, IsUnit ((familyTestProj A j).toRingHom r) := by
  let f : Bool → FamilyTestRing A := fun b ↦ if b then 1 else r
  have hgen : Ideal.span (Set.range f) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨true, rfl⟩) isUnit_one
  let π : FamilyTestRing A →+* HorizontalField H := (familyTestToHorizontal A).toRingHom
  have hr' : π r = 1 := hr
  have hnonzero : π (f false) ≠ 0 := by
    change π r ≠ 0
    rw [hr']
    exact one_ne_zero
  have hconst (j : Bool) : π (f j) = 1 := by
    cases j
    · exact hr'
    · exact map_one π
  obtain ⟨N, hN⟩ := (familyTest_leastOrder_eventually_unit A f hgen).2 false hnonzero
    (fun j _ ↦ by
      change (HorizontalField.toLaurentSeries H (π (f false))).order ≤
        (HorizontalField.toLaurentSeries H (π (f j))).order
      rw [hconst, hconst])
  rw [Nat.cofinite_eq_atTop]
  refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hu := hN.map (familyTestProj (A.tail N) i).toRingHom
  have hp : (familyTestProj (A.tail N) i).toRingHom (tailRingHom A N r) =
      (familyTestProj A (i + N)).toRingHom r :=
    (subfamilyRingHom_spec A (fun i ↦ i + N) _).1 r i
  exact hp ▸ hu

private theorem family_pull_idempotent_eventually_zero {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (Y : LargeGenericCover M) (e : (Y.alg (largeFamilyTest A hA)).obj)
    (he : IsIdempotentElem e)
    (hz : Y.pull (U := largeFamilyTest A hA) (V := LargeGenericTest.horizontal M)
      (familyTestToHorizontalHom A) e = 0) :
    ∀ᶠ j in cofinite, Y.pull (U := largeFamilyTest A hA) (V := largeFamilyMember A hA j)
      (familyTestProjHom A j) e = 0 := by
  let U := largeFamilyTest A hA
  let V := LargeGenericTest.horizontal M
  let π : U.toTestOverX ⟶ V.toTestOverX := familyTestToHorizontalHom A
  let := π.hom.toRingHom.toAlgebra
  have hzero : (1 : V.test.carrier) ⊗ₜ[U.test.carrier] e = 0 := by
    apply (Y.cartesian (U := U) (V := V) π).1
    rw [large_pull_one_tmul, map_zero]
    exact hz
  obtain ⟨r, hr, hre⟩ := idempotent_annihilator e he hzero
  have hr' : (familyTestToHorizontal A).toRingHom r = 1 := hr
  filter_upwards [family_eventual_unit A r hr'] with j hj
  let W := largeFamilyMember A hA j
  let φ : U.toTestOverX ⟶ W.toTestOverX := familyTestProjHom A j
  let p := Y.pull (U := U) (V := W) φ
  rw [Algebra.smul_def] at hre
  have hmul := congrArg p hre
  have hcomp := RingHom.congr_fun (Y.over (U := U) (V := W) φ) r
  change p (algebraMap U.test.carrier (Y.alg U).obj r * e) = p 0 at hmul
  rw [map_mul, map_zero, show p (algebraMap U.test.carrier (Y.alg U).obj r) =
    algebraMap W.test.carrier (Y.alg W).obj (φ.hom.toRingHom r) from hcomp] at hmul
  exact ((hj.map (algebraMap W.test.carrier (Y.alg W).obj)).mul_left_cancel
    (hmul.trans (mul_zero _).symm))

private theorem large_tensor_map_ext {R S A D : Type u} [CommRing R] [CommRing S]
    [CommRing A] [CommRing D] [Algebra R S] [Algebra R A] [Algebra S D]
    {f g : S ⊗[R] A →ₐ[S] D} (h : ∀ a, f (1 ⊗ₜ[R] a) = g (1 ⊗ₜ[R] a)) : f = g := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul b a =>
    have hb : b ⊗ₜ[R] a = b • ((1 : S) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, map_smul f, map_smul g, h]

private theorem large_app_ext {Y Z : LargeGenericCover M} (f g' : Y ⟶ Z)
    {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (h : ∀ r : (Z.alg U).obj, f.app V (Z.pull φ r) = g'.app V (Z.pull φ r)) :
    f.app V = g'.app V := by
  let := φ.hom.toRingHom.toAlgebra
  let k := baseChangeHom M φ (Z.pull φ) (Z.over φ)
  have he : (f.app V).comp k = (g'.app V).comp k := by
    apply large_tensor_map_ext
    intro r
    exact (congrArg (f.app V) (large_pull_one_tmul Z φ r)).trans
      ((h r).trans (congrArg (g'.app V) (large_pull_one_tmul Z φ r)).symm)
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨r, rfl⟩ := (Z.cartesian φ).2 x
  exact DFunLike.congr_fun he r

private theorem family_maps_eventually_agree {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    {Y Z : LargeGenericCover M} (f g' : Y ⟶ Z)
    (h : (restrictLargeToHorizontal M).map f = (restrictLargeToHorizontal M).map g') :
    ∀ᶠ j in cofinite, f.app (largeFamilyMember A hA j) = g'.app (largeFamilyMember A hA j) := by
  let U := largeFamilyTest A hA
  let V := LargeGenericTest.horizontal M
  let π : U.toTestOverX ⟶ V.toTestOverX := familyTestToHorizontalHom A
  let d := Algebra.FormallyUnramified.equalizerIdempotent (f.app U) (g'.app U)
  let := ((algebraMap V.test.carrier (Y.alg V).obj).comp π.hom.toRingHom).toAlgebra
  let q : (Y.alg U).obj →ₐ[U.test.carrier] (Y.alg V).obj :=
    { Y.pull (U := U) (V := V) π with commutes' := fun r ↦ RingHom.congr_fun (Y.over π) r }
  have hq : q.comp (f.app U) = q.comp (g'.app U) := by
    apply AlgHom.ext
    intro r
    have hv : f.app V = g'.app V := congrArg EquivariantHorizontalCover.Hom.toAlgHom h
    exact (f.naturality π r).symm.trans
      ((DFunLike.congr_fun hv _).trans (g'.naturality π r))
  have hd : q d = 1 := by
    rw [Algebra.FormallyUnramified.map_equalizerIdempotent, hq,
      Algebra.FormallyUnramified.equalizerIdempotent_self]
  have hz : q (1 - d) = 0 := by rw [map_sub, map_one, hd, sub_self]
  filter_upwards [family_pull_idempotent_eventually_zero A hA Y (1 - d)
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent _ _).one_sub hz] with j hj
  let W := largeFamilyMember A hA j
  let φ : U.toTestOverX ⟶ W.toTestOverX := familyTestProjHom A j
  let p := Y.pull (U := U) (V := W) φ
  have he : p d = 1 := by
    change p (1 - d) = 0 at hj
    rw [map_sub, map_one, sub_eq_zero] at hj
    exact hj.symm
  apply large_app_ext f g' φ
  intro r
  have hm := congrArg p (Algebra.FormallyUnramified.apply_mul_equalizerIdempotent
    (f := f.app U) (g := g'.app U) r)
  rw [map_mul, map_mul, he, mul_one, mul_one] at hm
  exact (f.naturality φ r).trans (hm.trans (g'.naturality φ r).symm)

private theorem large_app_eq_of_map {Y Z : LargeGenericCover M} (f g' : Y ⟶ Z)
    {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (h : f.app U = g'.app U) : f.app V = g'.app V :=
  large_app_ext f g' φ fun r ↦ (f.naturality φ r).trans
    ((congrArg (Y.pull φ) (DFunLike.congr_fun h r)).trans (g'.naturality φ r).symm)

private theorem large_eq_of_base_eq {U V : LargeGenericTest M}
    (h : U.toTestOverX = V.toTestOverX) : U = V := by
  cases U
  cases V
  cases h
  rfl

private theorem large_maps_on_log {Y Z : LargeGenericCover M} (f g' : Y ⟶ Z)
    (h : (restrictLargeToHorizontal M).map f = (restrictLargeToHorizontal M).map g')
    (v : ChartPlace H) (W : InvertibleLogTest M v.w) :
    f.app (LargeGenericTest.ofLocal W.toLocalTestOverX) =
      g'.app (LargeGenericTest.ofLocal W.toLocalTestOverX) := by
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let A := pIterationFamily M v.w v.p v.prime v.above W (1 / 2) h₀ h₁
  let U := LargeGenericTest.ofLocal W.toLocalTestOverX
  have hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b) :=
    fun _ b hb ↦ U.inverts b hb
  obtain ⟨j, hj⟩ := (family_maps_eventually_agree A hA f g' h).exists
  let a := pUnit F v.p v.prime ^ j
  have he : f.app (U.scalar a) = g'.app (U.scalar a) := hj
  refine AlgHom.ext fun e ↦ ?_
  obtain ⟨r, rfl⟩ := (Z.act a U).surjective e
  exact (f.comm a U r).symm.trans
    ((congrArg (Y.act a U) (DFunLike.congr_fun he r)).trans (g'.comm a U r))

private theorem integral_pi_isUnit (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    (h : IsUnit (W.test.algebraMapB (v.p : 𝓞 H))) : IsUnit (W.toV v.π) := by
  let p := algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) (v.p : 𝓞 H)
  have hp : Valued.v (p : v.w.adicCompletion H) < 1 := by
    change Valued.v (algebraMap (𝓞 H) (v.w.adicCompletion H) (v.p : 𝓞 H)) < 1
    exact lt_of_eq_of_lt (v.w.valuedAdicCompletion_eq_valuation (K := H) (v.p : 𝓞 H))
      ((v.w.valuation_lt_one_iff_mem (K := H) _).mpr v.above)
  have hle : Valued.v (p : v.w.adicCompletion H) ≤ Valued.v (v.π : v.w.adicCompletion H) := by
    rw [v.uniformizer]
    rcases eq_or_ne (Valued.v (p : v.w.adicCompletion H)) 0 with hz | hn
    · rw [hz]; exact zero_le
    · have hl := (WithZero.log_lt_iff_lt_exp hn).mpr
        (show Valued.v (p : v.w.adicCompletion H) < WithZero.exp (0 : ℤ) by
          rw [WithZero.exp_zero]; exact hp)
      exact (WithZero.log_le_iff_le_exp hn).mp (by omega)
  have hd : v.π ∣ p := (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers
    (K := H) v.w).dvd_of_le hle
  obtain ⟨a, ha⟩ := hd
  have he : W.toV p = W.test.algebraMapB (v.p : 𝓞 H) := RingHom.congr_fun W.commutes _
  rw [← he, ha, map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem large_mixed_ratio {R : Type u} [CommRing R] (S : UniformTateTest R)
    (a b : S.carrier) (ha : IsTopologicallyNilpotent a) (hb : IsUnit b) :
    ∀ᶠ n : ℕ in atTop, ∃ c ∈ S.plus, a ^ n = b * c := by
  obtain ⟨u, hu⟩ := hb.exists_right_inv
  have h : Tendsto (fun n : ℕ ↦ u * a ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using! (tendsto_const_nhds (x := u)).mul ha
  filter_upwards [h.eventually_mem (S.isOpen_plus.mem_nhds S.plus.zero_mem)] with n hn
  exact ⟨_, hn, by rw [← mul_assoc, hu, one_mul]⟩

private def large_mixedBand (n : ℕ) (hn : 1 < n) : LocalChart.Band :=
  let h : (1 : ℚ) < n := by exact_mod_cast hn
  .mixed (n : ℚ)⁻¹ n (inv_pos.mpr (zero_lt_one.trans h)) ((inv_lt_one_of_one_lt₀ h).trans h)

private theorem large_factors_mixed {v : ChartPlace H} (T : TowerParameter v M)
    (W : IntegralLocalTest M v.w) (hp : IsUnit (W.toV v.π)) :
    ∃ (n : ℕ) (hn : 1 < n), LocalChart.Factors T W (large_mixedBand n hn) := by
  have hπV : IsTopologicallyNilpotent (v.π : v.w.adicCompletion H) :=
    Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le
  have hπ₀ : IsTopologicallyNilpotent (v.π : v.w.adicCompletionIntegers H) :=
    tendsto_subtype_rng.mpr hπV
  have hπ : IsTopologicallyNilpotent (W.toV v.π) := hπ₀.map W.continuous_toV
  have ht := T.punctured W
  obtain ⟨n, hn, h₁, h₂⟩ := ((eventually_gt_atTop 1).and
    ((large_mixed_ratio W.test _ _ hπ ht.isUnit).and
      (large_mixed_ratio W.test _ _ ht.isTopologicallyNilpotent hp))).exists
  refine ⟨n, hn, ?_⟩
  have hn' := Nat.zero_lt_of_lt hn
  simp only [large_mixedBand, LocalChart.Factors, Rat.inv_natCast_num_of_pos hn',
    Rat.inv_natCast_den_of_pos hn', Int.toNat_one, Rat.den_natCast, Rat.num_natCast,
    Int.toNat_natCast, pow_one]
  exact ⟨hp, h₁, h₂⟩

open LocalChart in
private def large_mixedChart {v : ChartPlace H} {T : TowerParameter v M}
    {a b : ℚ} {ha : 0 < a} {hab : a < b}
    {L : LaurentChart (baseField v) (.mixed a b ha hab)} (x : ChartPoint T L) :
    LargeGenericTest M where
  toTestOverX := x.testOverV.toTestOverX
  inverts := by
    obtain ⟨W, hW, _⟩ := x.mixed
    exact (congrArg IntegralLocalTest.toTestOverX hW) ▸ (LargeGenericTest.ofLocal W).inverts

open LocalChart in
private theorem large_maps_on_mixed_chart {Y Z : LargeGenericCover M} (f g' : Y ⟶ Z)
    (h : (restrictLargeToHorizontal M).map f = (restrictLargeToHorizontal M).map g')
    {v : ChartPlace H} {T : TowerParameter v M} {a b : ℚ} {ha : 0 < a} {hab : a < b}
    {L : LaurentChart (baseField v) (.mixed a b ha hab)} (x : ChartPoint T L) :
    f.app (large_mixedChart x) = g'.app (large_mixedChart x) := by
  let U := large_mixedChart x
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine AlgHom.ext fun r ↦ large_pull_separates_on_dense Y U (T.punctured x.testOverV)
    h₀ h₁ (log_dense_in_chart x h₀ h₁) ?_
  rintro z ⟨W, hW⟩
  let V := largeResidueTest U z h₀ h₁
  let φ : U.toTestOverX ⟶ V.toTestOverX := U.toTestOverX.toRankOne z h₀ h₁
  have hv : LargeGenericTest.ofLocal W.toLocalTestOverX = V := large_eq_of_base_eq hW
  have he : f.app V = g'.app V := hv ▸ large_maps_on_log f g' h v W
  exact (f.naturality φ r).symm.trans ((DFunLike.congr_fun he _).trans (g'.naturality φ r))

open LocalChart in
private theorem large_maps_on_integral {Y Z : LargeGenericCover M} (f g' : Y ⟶ Z)
    (h : (restrictLargeToHorizontal M).map f = (restrictLargeToHorizontal M).map g')
    (U : LargeGenericTest M) (v : ChartPlace H) (W : IntegralLocalTest M v.w)
    (hW : W.toTestOverX = U.toTestOverX) : f.app U = g'.app U := by
  obtain ⟨T⟩ := towerParameter_nonempty v M
  have hp : IsUnit (W.test.algebraMapB (v.p : 𝓞 H)) := by
    have hu := U.inverts (v.p : 𝓞 H) (Nat.cast_ne_zero.mpr v.prime.ne_zero)
    exact hW.symm ▸ hu
  obtain ⟨n, hn, hf⟩ := large_factors_mixed T W (integral_pi_isUnit v W hp)
  obtain ⟨L⟩ := laurentChart_nonempty (baseField v) (large_mixedBand n hn)
  obtain ⟨x⟩ := chartPoint_nonempty T L
  obtain ⟨φ⟩ := (x.factor_iff W).mp hf
  let V := large_mixedChart x
  have φ' : V.toTestOverX ⟶ U.toTestOverX := hW ▸ φ.toHom
  exact large_app_eq_of_map f g' (U := V) (V := U) φ' (large_maps_on_mixed_chart f g' h x)

private theorem large_maps_unique {Y Z : LargeGenericCover M} (f g' : Y ⟶ Z)
    (h : (restrictLargeToHorizontal M).map f = (restrictLargeToHorizontal M).map g') : f = g' := by
  apply LargeGenericCover.Hom.ext
  funext U
  apply AlgHom.ext
  intro r
  apply large_pull_separates Y U
  intro V hV φ
  have he : f.app V = g'.app V := by
    rcases hV.cases with hθ | ⟨v, W, hW⟩
    · obtain ⟨θ⟩ := hθ
      exact large_app_eq_of_map f g' (U := LargeGenericTest.horizontal M) (V := V) θ
        (congrArg EquivariantHorizontalCover.Hom.toAlgHom h)
    · exact large_maps_on_integral f g' h V v W hW
  exact (f.naturality φ r).symm.trans ((DFunLike.congr_fun he _).trans (g'.naturality φ r))

section FamilyBaseChange

private def large_baseIso {Y Z : LargeGenericCover M} {U V : LargeGenericTest M}
    (φ : U.toTestOverX ⟶ V.toTestOverX)
    (k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj) :
    (Z.alg V).obj ≃ₐ[V.test.carrier] (Y.alg V).obj :=
  letI := φ.hom.toRingHom.toAlgebra
  (AlgEquiv.ofBijective (baseChangeHom M φ (Z.pull φ) (Z.over φ)) (Z.cartesian φ)).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl k).trans
      (AlgEquiv.ofBijective (baseChangeHom M φ (Y.pull φ) (Y.over φ)) (Y.cartesian φ)))

private theorem large_baseIso_apply {Y Z : LargeGenericCover M} {U V : LargeGenericTest M}
    (φ : U.toTestOverX ⟶ V.toTestOverX)
    (k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj) (r : (Z.alg U).obj) :
    large_baseIso φ k (Z.pull φ r) = Y.pull φ (k r) := by
  let := φ.hom.toRingHom.toAlgebra
  let e := AlgEquiv.ofBijective (baseChangeHom M φ (Z.pull φ) (Z.over φ)) (Z.cartesian φ)
  have he : e (1 ⊗ₜ[U.test.carrier] r) = Z.pull φ r := large_pull_one_tmul Z φ r
  change baseChangeHom M φ (Y.pull φ) (Y.over φ)
    (Algebra.TensorProduct.congr AlgEquiv.refl k (e.symm (Z.pull φ r))) = _
  rw [← he, e.symm_apply_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, map_one, large_pull_one_tmul]
  rfl

private theorem large_pull_injective {U V : LargeGenericTest M} (Y : LargeGenericCover M)
    (φ : U.toTestOverX ⟶ V.toTestOverX) (hφ : Function.Injective φ.hom.toRingHom) :
    Function.Injective (Y.pull φ) := by
  let := φ.hom.toRingHom.toAlgebra
  let E : Type u := (Y.alg U).obj
  let f := Algebra.ofId U.test.carrier V.test.carrier
  have hf : Function.Injective f := hφ
  intro a b h
  have h₁ : (1 : V.test.carrier) ⊗ₜ[U.test.carrier] a = 1 ⊗ₜ[U.test.carrier] b := by
    apply (Y.cartesian φ).1
    rw [large_pull_one_tmul, large_pull_one_tmul, h]
  have h₂ : (1 : U.test.carrier) ⊗ₜ[U.test.carrier] a = 1 ⊗ₜ[U.test.carrier] b :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := E) f.toLinearMap hf
      (by simpa only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] using h₁)
  simpa only [TensorProduct.lid_tmul, one_smul] using
    congrArg (TensorProduct.lid U.test.carrier E) h₂

private theorem large_baseIso_injective {Y Z : LargeGenericCover M} {U V : LargeGenericTest M}
    (φ : U.toTestOverX ⟶ V.toTestOverX) (hφ : Function.Injective φ.hom.toRingHom) :
    Function.Injective (large_baseIso (Y := Y) (Z := Z) φ) := by
  intro k l h
  apply AlgEquiv.ext
  intro r
  exact large_pull_injective Y φ hφ ((large_baseIso_apply φ k r).symm.trans
    ((DFunLike.congr_fun h _).trans (large_baseIso_apply φ l r)))

private theorem large_iso_ext {Z : LargeGenericCover M} {U V : LargeGenericTest M}
    (φ : U.toTestOverX ⟶ V.toTestOverX)
    {E : Type u} [CommRing E] [Algebra V.test.carrier E]
    {k l : (Z.alg V).obj ≃ₐ[V.test.carrier] E}
    (h : ∀ r, k (Z.pull φ r) = l (Z.pull φ r)) : k = l := by
  let := φ.hom.toRingHom.toAlgebra
  let q := baseChangeHom M φ (Z.pull φ) (Z.over φ)
  have he : k.toAlgHom.comp q = l.toAlgHom.comp q := by
    apply large_tensor_map_ext
    intro r
    exact (congrArg k (large_pull_one_tmul Z φ r)).trans
      ((h r).trans (congrArg l (large_pull_one_tmul Z φ r)).symm)
  refine AlgEquiv.ext fun x ↦ ?_
  obtain ⟨r, rfl⟩ := (Z.cartesian φ).2 x
  exact DFunLike.congr_fun he r

private theorem large_baseIso_comp {Y Z : LargeGenericCover M} {U V W : LargeGenericTest M}
    (φ : U.toTestOverX ⟶ V.toTestOverX) (ψ : V.toTestOverX ⟶ W.toTestOverX)
    (k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj) :
    large_baseIso ψ (large_baseIso φ k) = large_baseIso (φ ≫ ψ) k := by
  apply large_iso_ext (φ ≫ ψ)
  intro r
  rw [large_baseIso_apply (φ ≫ ψ) k, Z.pull_comp φ ψ, RingHom.comp_apply,
    large_baseIso_apply, large_baseIso_apply, ← RingHom.comp_apply, ← Y.pull_comp φ ψ]

private def large_horizontalValue {Y Z : LargeGenericCover M}
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z) :
    (Z.alg (LargeGenericTest.horizontal M)).obj ≃ₐ[(LargeGenericTest.horizontal M).test.carrier]
      (Y.alg (LargeGenericTest.horizontal M)).obj :=
  AlgEquiv.ofAlgHom e.hom.toAlgHom e.inv.toAlgHom
    (congrArg (fun f : (restrictLargeToHorizontal M).obj Y ⟶ _ ↦ f.toAlgHom) e.hom_inv_id)
    (congrArg (fun f : (restrictLargeToHorizontal M).obj Z ⟶ _ ↦ f.toAlgHom) e.inv_hom_id)

private theorem large_baseChange_comp {U V W : LargeGenericTest M}
    (Y : LargeGenericCover M) (φ : U.toTestOverX ⟶ V.toTestOverX)
    (ψ : V.toTestOverX ⟶ W.toTestOverX) (θ : U.toTestOverX ⟶ W.toTestOverX)
    (hθ : φ ≫ ψ = θ) :
    letI := φ.hom.toRingHom.toAlgebra
    letI := θ.hom.toRingHom.toAlgebra
    let p : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
      { ψ.hom.toRingHom with commutes' := fun r ↦ RingHom.congr_fun (congrArg (fun f ↦ f.hom.toRingHom) hθ) r }
    ∀ w : V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj,
      Y.pull ψ (baseChangeHom M φ (Y.pull φ) (Y.over φ) w) =
        baseChangeHom M θ (Y.pull θ) (Y.over θ)
          (Algebra.TensorProduct.map p (AlgHom.id _ (Y.alg U).obj) w) := by
  subst θ
  let := φ.hom.toRingHom.toAlgebra
  let := (φ ≫ ψ).hom.toRingHom.toAlgebra
  let p : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
    { ψ.hom.toRingHom with commutes' := fun _ ↦ rfl }
  dsimp only
  intro w
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul b r =>
    rw [large_pull_tmul, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      large_pull_tmul, Y.pull_comp φ ψ, RingHom.comp_apply]
    exact congrArg (· * Y.pull ψ (Y.pull φ r)) (RingHom.congr_fun (Y.over ψ) b)

/-- Paper: Complete Lemma IV.1.3.1.1, p. 384, and Corollary IV.1.5.2.1, p. 390.
Extend the horizontal identification of the two covers over a family tail,
using the finite étale algebra representing isomorphisms. -/
private theorem large_family_boundary_exists {Y Z : LargeGenericCover M}
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z)
    {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b)) :
    ∃ N : ℕ,
      let T := A.tail N
      let hT : ∀ i b, b ≠ 0 → IsUnit ((T.member i).test.algebraMapB b) := fun i ↦ hA (i + N)
      let V := largeFamilyTest T hT
      ∃ k : (Z.alg V).obj ≃ₐ[V.test.carrier] (Y.alg V).obj,
        large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom T) k =
          large_horizontalValue e := by
  let U := largeFamilyTest A hA
  let W := LargeGenericTest.horizontal M
  let π : U.toTestOverX ⟶ W.toTestOverX := familyTestToHorizontalHom A
  let _ : Algebra U.test.carrier W.test.carrier := π.hom.toRingHom.toAlgebra
  let bZ := AlgEquiv.ofBijective (baseChangeHom M π (Z.pull π) (Z.over π)) (Z.cartesian π)
  let bY := AlgEquiv.ofBijective (baseChangeHom M π (Y.pull π) (Y.over π)) (Y.cartesian π)
  let j := bZ.trans ((large_horizontalValue e).trans bY.symm)
  let EZ : CommAlgCat.FiniteEtale.{u} (FamilyTestRing A) := Z.alg U
  let EY : CommAlgCat.FiniteEtale.{u} (FamilyTestRing A) := Y.alg U
  obtain ⟨N, l, hl⟩ := large_family_tensor_iso A EZ.obj EY.obj j
  let T := A.tail N
  let V := largeFamilyTest T (fun i ↦ hA (i + N))
  let d := large_subfamilyMap A (fun i ↦ i + N) (Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat N)
  let φ : U.toTestOverX ⟶ V.toTestOverX := d.val
  let ψ : V.toTestOverX ⟶ W.toTestOverX := familyTestToHorizontalHom T
  have hπ : φ ≫ ψ = π := d.property.2.2
  let _ : Algebra U.test.carrier V.test.carrier := φ.hom.toRingHom.toAlgebra
  let cZ := AlgEquiv.ofBijective (baseChangeHom M φ (Z.pull φ) (Z.over φ)) (Z.cartesian φ)
  let cY := AlgEquiv.ofBijective (baseChangeHom M φ (Y.pull φ) (Y.over φ)) (Y.cartesian φ)
  let l' : V.test.carrier ⊗[U.test.carrier] (Z.alg U).obj ≃ₐ[V.test.carrier]
      V.test.carrier ⊗[U.test.carrier] (Y.alg U).obj := l
  let k := cZ.symm.trans (l'.trans cY)
  refine ⟨N, k, ?_⟩
  apply large_iso_ext (φ ≫ ψ)
  intro r
  have hZ : Z.pull (φ ≫ ψ) r = Z.pull ψ (Z.pull φ r) := RingHom.congr_fun (Z.pull_comp φ ψ) r
  have hk : k (Z.pull φ r) = cY (l' (1 ⊗ₜ[U.test.carrier] r)) := by
    change cY (l' (cZ.symm (Z.pull φ r))) = _
    have hc : cZ (1 ⊗ₜ[U.test.carrier] r) = Z.pull φ r := large_pull_one_tmul Z φ r
    rw [← hc, cZ.symm_apply_apply]
  have hcomp := large_baseChange_comp Y φ ψ π hπ (l' (1 ⊗ₜ[U.test.carrier] r))
  change large_baseIso ψ k (Z.pull (φ ≫ ψ) r) = _
  calc
    _ = large_baseIso ψ k (Z.pull ψ (Z.pull φ r)) := congrArg (large_baseIso ψ k) hZ
    _ = Y.pull ψ (k (Z.pull φ r)) := large_baseIso_apply ψ k _
    _ = Y.pull ψ (cY (l' (1 ⊗ₜ[U.test.carrier] r))) := congrArg (Y.pull ψ) hk
    _ = bY (j (1 ⊗ₜ[U.test.carrier] r)) := hcomp.trans
      (congrArg bY (hl r))
    _ = large_horizontalValue e (bZ (1 ⊗ₜ[U.test.carrier] r)) := bY.apply_symm_apply _
    _ = large_horizontalValue e (Z.pull (φ ≫ ψ) r) := congrArg (large_horizontalValue e)
      ((large_pull_one_tmul Z π r).trans (congrArg (fun z ↦ Z.pull (U := U) (V := W) z r) hπ.symm))

end FamilyBaseChange

section MixedFieldTests

private theorem large_integral_to_local {U : LargeGenericTest M} (v : ChartPlace H)
    (W : IntegralLocalTest M v.w) (hW : W.toTestOverX = U.toTestOverX) :
    ∃ W' : LocalTestOverX M v.w, W'.toTestOverX = U.toTestOverX := by
  have hp : IsUnit (W.test.algebraMapB (v.p : 𝓞 H)) :=
    hW.symm ▸ U.inverts (v.p : 𝓞 H) (Nat.cast_ne_zero.mpr v.prime.ne_zero)
  have hπ := integral_pi_isUnit v W hp
  let V := (v.w.adicCompletionIntegers H).toSubring
  let : Algebra V (v.w.adicCompletion H) := Algebra.ofSubsemiring V
  have hV : IsOpen (V : Set (v.w.adicCompletion H)) := Valued.isOpen_valuationSubring _
  have hv : (v.π : v.w.adicCompletion H) ≠ 0 := by
    intro h
    have ht := v.uniformizer
    rw [h, map_zero] at ht
    exact WithZero.exp_ne_zero ht.symm
  have : IsLocalization.Away (v.π : V) (v.w.adicCompletion H) :=
    V.isLocalizationAway_of_isOpen hV _ (Valued.tendsto_zero_pow_of_le_exp_neg_one v.uniformizer.le)
      hv.isUnit
  let f : v.w.adicCompletion H →+* W.test.carrier :=
    IsLocalization.Away.lift (S := v.w.adicCompletion H) (v.π : V) hπ
  have he (b : V) : f b = W.toV b := IsLocalization.Away.lift_eq v.π hπ b
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f
    have hm : Filter.map (fun b : V ↦ (b : v.w.adicCompletion H)) (nhds 0) = nhds 0 :=
      hV.isOpenEmbedding_subtypeVal.map_nhds_eq (0 : V)
    rw [ContinuousAt, ← hm, Filter.tendsto_map'_iff]
    simpa only [Function.comp_def, he, map_zero] using W.continuous_toV.tendsto 0
  refine ⟨⟨W.toTestOverX, f, hcont, fun b hb ↦ ?_, RingHom.ext fun b ↦ ?_⟩, hW⟩
  · rw [he (⟨b, hb⟩ : V)]
    exact W.map_plus _
  · exact (he (algebraMap (𝓞 H) (v.w.adicCompletionIntegers H) b)).trans
      (RingHom.congr_fun W.commutes b)

private theorem large_field_local {U : LargeGenericTest M} (hU : RankOneFieldTest U.toTestOverX) :
    Nonempty (horizontalTestObj M ⟶ U.toTestOverX) ∨
      ∃ (v : ChartPlace H) (W : LocalTestOverX M v.w), W.toTestOverX = U.toTestOverX := by
  rcases hU.cases with h | ⟨v, W, hW⟩
  · exact Or.inl h
  · obtain ⟨W', hW'⟩ := large_integral_to_local v W hW
    exact Or.inr ⟨v, W', hW'⟩

private theorem large_field_point {U : TestOverX M} (hU : RankOneFieldTest U) :
    ∃ t : U.test.carrier, Huber.IsPseudoUniformizer t ∧
      Nonempty (RankOneSpectrum U.test t (1 / 2)) := by
  let := hU.1.toField
  obtain ⟨t, ht⟩ := Huber.IsTateRing.exists_isPseudoUniformizer (A := U.test.carrier)
  refine ⟨t, ht, ?_⟩
  by_contra! h
  have hz := (normalizedSpectralNorm_spec U.test t ht.isUnit ht.isTopologicallyNilpotent
    (1 / 2) (by norm_num) (by norm_num)).2.2.2.2.2.2.1 1
  exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))

private theorem large_horizontal_point {U : TestOverX M} (φ : horizontalTestObj M ⟶ U)
    {t : U.test.carrier} {ρ : ℝ} (x : RankOneSpectrum U.test t ρ) : IsHorizontal x := by
  intro b hb
  let a := algebraMap (𝓞 H) H b
  have ha : a ≠ 0 := (IsFractionRing.injective (𝓞 H) H).ne hb
  let k : H →+* (horizontalTestObj M).test.carrier := algebraMap H (HorizontalField H)
  have hm : k a⁻¹ ∈ (horizontalTestObj M).test.plus := ⟨PowerSeries.C a⁻¹, trivial, rfl⟩
  have he : φ.hom.toRingHom (k a) = U.test.algebraMapB b := RingHom.congr_fun φ.hom.commutes b
  refine (x.le_one_on_plus _ (U.test.map_mem_plus b)).antisymm ?_
  rw [← he]
  have h := mul_le_of_le_one_right (apply_nonneg x.seminorm (φ.hom.toRingHom (k a)))
    (x.le_one_on_plus _ (φ.hom.map_mem_plus _ hm))
  rwa [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one, map_one] at h

private theorem large_horizontal_unique {U : TestOverX M} (hU : RankOneFieldTest U)
    (φ ψ : horizontalTestObj M ⟶ U) : φ = ψ := by
  let := hU.1.toField
  obtain ⟨t, ht, ⟨x⟩⟩ := large_field_point hU
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ' : (1 / 2 : ℝ) < 1 := by norm_num
  let f := x.residueFieldTestHom hρ hρ'
  have hm (θ : horizontalTestObj M ⟶ U) :
      (horizontalPoint M).map (θ.hom ≫ f) = U.pt.map f :=
    (PuncturedTowerPoint.map_comp _ _ _).trans (congrArg (PuncturedTowerPoint.map f) θ.map_pt)
  have he := (horizontal_factors_through_horizontalTest M U ht hρ hρ' x
    (large_horizontal_point φ x)).2.unique (hm φ) (hm ψ)
  have hi : Function.Injective f.toRingHom := by
    rw [show f = x.residueFieldTestHom hρ hρ' from rfl, x.residueFieldTestHom_toRingHom]
    exact x.residueMap.injective
  exact TestOverX.Hom.ext (UniformTateTest.Hom.ext (RingHom.ext fun a ↦
    hi (congrArg (fun θ ↦ θ.toRingHom a) he)))

private theorem large_local_disjoint {w : HeightOneSpectrum (𝓞 H)} (W : LocalTestOverX M w)
    (hW : RankOneFieldTest W.toTestOverX) (φ : horizontalTestObj M ⟶ W.toTestOverX) : False := by
  obtain ⟨t, _, ⟨x⟩⟩ := large_field_point hW
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  let i := algebraMap (𝓞 H) (w.adicCompletionIntegers H)
  have ha : i b ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers H) := by
    rw [← w.under_maximalIdeal_adicCompletionIntegers (K := H)] at hb
    exact hb
  have ht : IsTopologicallyNilpotent (i b) := by
    intro S hS
    obtain ⟨n, hn⟩ := w.exists_maximalIdeal_pow_subset_of_mem_nhds (K := H) hS
    exact Filter.mem_map.mpr ((Filter.eventually_ge_atTop n).mono fun k hk ↦
      hn (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow ha k)))
  have hnil : IsTopologicallyNilpotent (W.test.algebraMapB b) :=
    (RingHom.congr_fun W.integral.commutes b) ▸ ht.map W.integral.continuous_toV
  have h : Tendsto (fun n : ℕ ↦ x.seminorm (W.test.algebraMapB b) ^ n) atTop (nhds 0) := by
    simpa only [Function.comp_def, map_zero, map_pow] using (x.continuous_seminorm.tendsto 0).comp hnil
  rw [large_horizontal_point φ x b hb0] at h
  exact zero_ne_one (tendsto_nhds_unique h (by simpa only [one_pow] using tendsto_const_nhds))

private def largeIsMixed (U : LargeGenericTest M) : Prop :=
  ∃ (w : HeightOneSpectrum (𝓞 H)) (W : LocalTestOverX M w), W.toTestOverX = U.toTestOverX

private theorem largeIsMixed_map {U V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (hU : largeIsMixed U) : largeIsMixed V := by
  obtain ⟨w, W, hW⟩ := hU
  let φ' : W.toTestOverX ⟶ V.toTestOverX := hW.symm ▸ φ
  refine ⟨w, ⟨V.toTestOverX, φ'.hom.toRingHom.comp W.toK,
    φ'.hom.continuous_toRingHom.comp W.continuous_toK,
    fun b hb ↦ φ'.hom.map_mem_plus _ (W.toK_map_plus b hb), ?_⟩, rfl⟩
  rw [RingHom.comp_assoc, W.toK_comp_algebraMapB, φ'.hom.commutes]

private theorem largeIsMixed_scalar {U : LargeGenericTest M} (a : Fˣ)
    (hU : largeIsMixed U) : largeIsMixed (U.scalar a) := by
  obtain ⟨w, W, hW⟩ := hU
  exact ⟨w, W.scalarAct a, congrArg (fun T ↦ (scalarEndo M a).obj T) hW⟩

private theorem largeIsMixed_disjoint {U : LargeGenericTest M} (hU : RankOneFieldTest U.toTestOverX)
    (h : largeIsMixed U) (φ : horizontalTestObj M ⟶ U.toTestOverX) : False := by
  obtain ⟨w, W, hW⟩ := h
  exact large_local_disjoint W (hW.symm ▸ hU) (hW.symm ▸ φ)

end MixedFieldTests

/-- Paper: Complete IV.1.4.2 and IV.1.5.2, pp. 387, 390. The prescribed
identification on rank-one fields, with the horizontal value and scalar
equivariance. The algebra maps have geometric variance. -/
structure LargeFieldComparison {Y Z : LargeGenericCover M}
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z) where
  iso : ∀ (U : LargeGenericTest M), RankOneFieldTest U.toTestOverX →
    (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj
  naturality : ∀ {U V : LargeGenericTest M} (hU : RankOneFieldTest U.toTestOverX)
    (hV : RankOneFieldTest V.toTestOverX) (φ : U.toTestOverX ⟶ V.toTestOverX) (r : (Z.alg U).obj),
      Y.pull φ (iso U hU r) = iso V hV (Z.pull φ r)
  equivariant : ∀ (U : LargeGenericTest M) (hU : RankOneFieldTest U.toTestOverX) (a : Fˣ)
    (r : (Z.alg (U.scalar a)).obj), Y.act a U (iso (U.scalar a) hU r) = iso U hU (Z.act a U r)
  horizontal : ∀ (V : LargeGenericTest M) (hV : RankOneFieldTest V.toTestOverX)
    (φ : (LargeGenericTest.horizontal M).toTestOverX ⟶ V.toTestOverX)
    (r : (Z.alg (LargeGenericTest.horizontal M)).obj),
      Y.pull φ (e.hom.toAlgHom r) = iso V hV (Z.pull φ r)

namespace LargeFieldComparison
variable {Y Z : LargeGenericCover M}
  {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
  (D : LargeFieldComparison e)

/-- Paper: Complete IV.1.5.1, p. 389. Agreement of a testwise isomorphism
with the prescribed isomorphism after every map to a rank-one field test. -/
@[expose] def AgreesOn (U : LargeGenericTest M)
    (k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj) : Prop :=
  ∀ (V : LargeGenericTest M) (hV : RankOneFieldTest V.toTestOverX)
    (φ : U.toTestOverX ⟶ V.toTestOverX) (r : (Z.alg U).obj),
      Y.pull φ (k r) = D.iso V hV (Z.pull φ r)

/-- Paper: Complete Lemma IV.1.4.2.1 and Corollary IV.1.5.2.1, pp. 386, 390.
The prescription comes from an isomorphism on each mixed-characteristic
local test, including those at zeros of the logarithm. -/
@[expose] def LocalAgreement : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 H)) (W : LocalTestOverX M w),
    let U := LargeGenericTest.ofLocal W
    ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj, D.AgreesOn U k

/-- Paper: Complete Lemma IV.1.5.1.1 and Corollary IV.1.5.2.1, pp. 388–390.
On a cofinite family tail there is an isomorphism inducing both the fixed
horizontal identification and the prescribed identification at each member. -/
@[expose] def FamilyAgreement {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (hfield : ∀ i, RankOneFieldTest (A.member i)) : Prop :=
  ∃ N : ℕ,
    let Fam := A.tail N
    let hB : ∀ i b, b ≠ 0 → IsUnit ((Fam.member i).test.algebraMapB b) :=
      fun i ↦ hA (i + N)
    let U := largeFamilyTest Fam hB
    ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj,
      (∀ r : (Z.alg U).obj,
        Y.pull (U := U) (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom Fam) (k r) =
          e.hom.toAlgHom (Z.pull (U := U) (V := LargeGenericTest.horizontal M)
            (familyTestToHorizontalHom Fam) r)) ∧
      ∀ (i : ℕ) (r : (Z.alg U).obj),
        Y.pull (U := U) (V := largeFamilyMember Fam hB i) (familyTestProjHom Fam i) (k r) =
          D.iso (largeFamilyMember Fam hB i) (hfield (i + N))
            (Z.pull (U := U) (V := largeFamilyMember Fam hB i) (familyTestProjHom Fam i) r)

/-- Paper: Complete IV.1.3.2, pp. 384–385. The normalization of a field
identification is the horizontal specialization along successive p-multiples
when the logarithm is invertible. -/
@[expose] def IterationAgreement : Prop :=
  ∀ (v : ChartPlace H) (W : InvertibleLogTest M v.w) (hW : RankOneFieldTest W.toTestOverX)
    (ρ : ℝ) (h₀ : 0 < ρ) (h₁ : ρ < 1),
    D.FamilyAgreement (pIterationFamily M v.w v.p v.prime v.above W ρ h₀ h₁)
      (fun _ b hb ↦ (LargeGenericTest.ofLocal W.toLocalTestOverX).inverts b hb) (fun _ ↦ hW)

end LargeFieldComparison

/-- Paper: Complete IV.1.5.1, pp. 387–389, and IV.1.5.2, p. 390. The
finite étale scheme of isomorphisms on a larger-locus test. -/
structure LargeIsoRepresentation (Y Z : LargeGenericCover M) (U : LargeGenericTest M) where
  alg : CommAlgCat.FiniteEtale.{u} U.test.carrier
  classify : ∀ (S : Type u) [CommRing S] [Algebra U.test.carrier S],
    (alg.obj →ₐ[U.test.carrier] S) ≃
      ((S ⊗[U.test.carrier] (Z.alg U).obj) ≃ₐ[S] (S ⊗[U.test.carrier] (Y.alg U).obj))
  natural : ∀ {S T : Type u} [CommRing S] [CommRing T]
    [Algebra U.test.carrier S] [Algebra U.test.carrier T]
    (φ : S →ₐ[U.test.carrier] T) (x : alg.obj →ₐ[U.test.carrier] S) (r : (Z.alg U).obj),
      Algebra.TensorProduct.map φ (AlgHom.id _ (Y.alg U).obj)
        (classify S x (1 ⊗ₜ[U.test.carrier] r)) =
          classify T (φ.comp x) (1 ⊗ₜ[U.test.carrier] r)

private theorem large_isoRepresentation_nonempty (Y Z : LargeGenericCover M) (U : LargeGenericTest M) :
    Nonempty (LargeIsoRepresentation Y Z U) := by
  obtain ⟨I, _, _, _, _, rep, hrep⟩ :=
    finiteEtale_isom_representable (R := U.test.carrier) (Z.alg U).obj (Y.alg U).obj
  exact ⟨⟨CommAlgCat.FiniteEtale.of U.test.carrier I, rep, fun φ x r ↦ hrep φ x r⟩⟩

namespace LargeIsoRepresentation

variable {Y Z : LargeGenericCover M} {U : LargeGenericTest M} (rep : LargeIsoRepresentation Y Z U)

/-- Paper: Complete IV.1.5.1, p. 387. Decode a point of the scheme of
isomorphisms using the cartesian comparison of both covers. -/
@[expose] def points {V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX) :
    letI := φ.hom.toRingHom.toAlgebra
    (rep.alg.obj →ₐ[U.test.carrier] V.test.carrier) ≃ ((Z.alg V).obj ≃ₐ[V.test.carrier] (Y.alg V).obj) :=
  letI := φ.hom.toRingHom.toAlgebra
  (rep.classify V.test.carrier).trans (AlgEquiv.equivCongr
    (AlgEquiv.ofBijective (baseChangeHom M φ (Z.pull φ) (Z.over φ)) (Z.cartesian φ))
    (AlgEquiv.ofBijective (baseChangeHom M φ (Y.pull φ) (Y.over φ)) (Y.cartesian φ)))

private theorem points_apply_pull {V : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX) :
    letI := φ.hom.toRingHom.toAlgebra
    ∀ (s : rep.alg.obj →ₐ[U.test.carrier] V.test.carrier) (r : (Z.alg U).obj),
      rep.points φ s (Z.pull φ r) =
        baseChangeHom M φ (Y.pull φ) (Y.over φ) (rep.classify V.test.carrier s (1 ⊗ₜ[U.test.carrier] r)) := by
  let := φ.hom.toRingHom.toAlgebra
  intro s r
  let e := AlgEquiv.ofBijective (baseChangeHom M φ (Z.pull φ) (Z.over φ)) (Z.cartesian φ)
  have he : e (1 ⊗ₜ[U.test.carrier] r) = Z.pull φ r := large_pull_one_tmul Z φ r
  have h : e.symm (Z.pull φ r) = 1 ⊗ₜ[U.test.carrier] r := (congrArg e.symm he).symm.trans (e.symm_apply_apply _)
  exact congrArg (fun q ↦ baseChangeHom M φ (Y.pull φ) (Y.over φ) (rep.classify V.test.carrier s q)) h

private theorem points_comp {V W : LargeGenericTest M} (φ : U.toTestOverX ⟶ V.toTestOverX)
    (ψ : V.toTestOverX ⟶ W.toTestOverX) (θ : U.toTestOverX ⟶ W.toTestOverX) (hθ : φ ≫ ψ = θ) :
    letI := φ.hom.toRingHom.toAlgebra
    letI := θ.hom.toRingHom.toAlgebra
    let q : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
      { ψ.hom.toRingHom with commutes' := fun r ↦ RingHom.congr_fun (congrArg (fun f ↦ f.hom.toRingHom) hθ) r }
    ∀ s : rep.alg.obj →ₐ[U.test.carrier] V.test.carrier,
      rep.points θ (q.comp s) = large_baseIso ψ (rep.points φ s) := by
  let _ := φ.hom.toRingHom.toAlgebra
  let _ := θ.hom.toRingHom.toAlgebra
  let q : V.test.carrier →ₐ[U.test.carrier] W.test.carrier :=
    { ψ.hom.toRingHom with commutes' := fun r ↦ RingHom.congr_fun (congrArg (fun f ↦ f.hom.toRingHom) hθ) r }
  dsimp only
  intro s
  apply large_iso_ext θ
  intro r
  have hz : Z.pull θ r = Z.pull ψ (Z.pull φ r) :=
    (congrArg (fun p ↦ Z.pull (U := U) (V := W) p r) hθ.symm).trans (RingHom.congr_fun (Z.pull_comp φ ψ) r)
  have hcomp := large_baseChange_comp Y φ ψ θ hθ (rep.classify V.test.carrier s (1 ⊗ₜ[U.test.carrier] r))
  calc
    rep.points θ (q.comp s) (Z.pull θ r) = _ := rep.points_apply_pull θ _ r
    _ = baseChangeHom M θ (Y.pull θ) (Y.over θ)
        (Algebra.TensorProduct.map q (AlgHom.id _ (Y.alg U).obj)
          (rep.classify V.test.carrier s (1 ⊗ₜ[U.test.carrier] r))) :=
      congrArg (baseChangeHom M θ (Y.pull θ) (Y.over θ)) (rep.natural q s r).symm
    _ = Y.pull ψ (baseChangeHom M φ (Y.pull φ) (Y.over φ)
        (rep.classify V.test.carrier s (1 ⊗ₜ[U.test.carrier] r))) := hcomp.symm
    _ = Y.pull ψ (rep.points φ s (Z.pull φ r)) := congrArg (Y.pull ψ) (rep.points_apply_pull φ s r).symm
    _ = large_baseIso ψ (rep.points φ s) (Z.pull ψ (Z.pull φ r)) := (large_baseIso_apply ψ _ _).symm
    _ = large_baseIso ψ (rep.points φ s) (Z.pull θ r) := congrArg (large_baseIso ψ (rep.points φ s)) hz.symm

end LargeIsoRepresentation

private theorem large_family_eventual_eq {Y Z : LargeGenericCover M}
    {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (k l : (Z.alg (largeFamilyTest A hA)).obj ≃ₐ[(largeFamilyTest A hA).test.carrier]
      (Y.alg (largeFamilyTest A hA)).obj)
    (h : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) k =
      large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) l) :
    ∀ᶠ i in cofinite, large_baseIso (V := largeFamilyMember A hA i) (familyTestProjHom A i) k =
      large_baseIso (V := largeFamilyMember A hA i) (familyTestProjHom A i) l := by
  let U := largeFamilyTest A hA
  let V := LargeGenericTest.horizontal M
  let π : U.toTestOverX ⟶ V.toTestOverX := familyTestToHorizontalHom A
  let d := Algebra.FormallyUnramified.equalizerIdempotent k.toAlgHom l.toAlgHom
  let := ((algebraMap V.test.carrier (Y.alg V).obj).comp π.hom.toRingHom).toAlgebra
  let q : (Y.alg U).obj →ₐ[U.test.carrier] (Y.alg V).obj :=
    { Y.pull (U := U) (V := V) π with commutes' := fun r ↦ RingHom.congr_fun (Y.over π) r }
  have hq : q.comp k.toAlgHom = q.comp l.toAlgHom := by
    apply AlgHom.ext
    intro r
    exact (large_baseIso_apply π k r).symm.trans
      ((DFunLike.congr_fun h _).trans (large_baseIso_apply π l r))
  have hd : q d = 1 := by
    rw [Algebra.FormallyUnramified.map_equalizerIdempotent, hq,
      Algebra.FormallyUnramified.equalizerIdempotent_self]
  have hz : q (1 - d) = 0 := by rw [map_sub, map_one, hd, sub_self]
  filter_upwards [family_pull_idempotent_eventually_zero A hA Y (1 - d)
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent _ _).one_sub hz] with i hi
  let W := largeFamilyMember A hA i
  let φ : U.toTestOverX ⟶ W.toTestOverX := familyTestProjHom A i
  let p := Y.pull (U := U) (V := W) φ
  have he : p d = 1 := by
    change p (1 - d) = 0 at hi
    rwa [map_sub, map_one, sub_eq_zero, eq_comm] at hi
  apply large_iso_ext φ
  intro r
  have hmul := congrArg p (Algebra.FormallyUnramified.apply_mul_equalizerIdempotent
    (f := k.toAlgHom) (g := l.toAlgHom) r)
  rw [map_mul, map_mul, he, mul_one, mul_one] at hmul
  exact (large_baseIso_apply φ k r).trans (hmul.trans (large_baseIso_apply φ l r).symm)

section ConstructFieldComparison

private def largeIsLog (U : LargeGenericTest M) : Prop :=
  ∃ (w : HeightOneSpectrum (𝓞 H)) (W : InvertibleLogTest M w), W.toTestOverX = U.toTestOverX

private theorem largeIsLog_mixed {U : LargeGenericTest M} (h : largeIsLog U) : largeIsMixed U := by
  obtain ⟨w, W, hW⟩ := h
  exact ⟨w, W.toLocalTestOverX, hW⟩

private theorem large_log_member (v : ChartPlace H) (W : InvertibleLogTest M v.w)
    (ρ : ℝ) (h₀ : 0 < ρ) (h₁ : ρ < 1) (i : ℕ) :
    largeIsLog (largeFamilyMember (pIterationFamily M v.w v.p v.prime v.above W ρ h₀ h₁)
      (fun _ b hb ↦ (LargeGenericTest.ofLocal W.toLocalTestOverX).inverts b hb) i) :=
  ⟨v.w, W.scalarAct (pUnit F v.p v.prime ^ i), rfl⟩

private structure LargeLocalIsoFamily (Y Z : LargeGenericCover M)
    (P : LargeGenericTest M → Prop) where
  iso : ∀ U, P U → (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj
  natural : ∀ {U V} (hU : P U) (hV : P V) (φ : U.toTestOverX ⟶ V.toTestOverX)
    (r : (Z.alg U).obj), Y.pull φ (iso U hU r) = iso V hV (Z.pull φ r)
  equivariant : ∀ U (a : Fˣ) (hU : P U) (hV : P (U.scalar a)) (r : (Z.alg (U.scalar a)).obj),
    Y.act a U (iso (U.scalar a) hV r) = iso U hU (Z.act a U r)

section IsomorphismTransport

open LargeComparison

variable {Y Z : LargeGenericCover M}

private def large_translate (Y Z : LargeGenericCover M) (U : LargeGenericTest M) (a : Fˣ) :
    ((Z.alg (U.scalar a)).obj ≃ₐ[U.test.carrier] (Y.alg (U.scalar a)).obj) ≃
      ((Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj) :=
  AlgEquiv.equivCongr (Z.act a U) (Y.act a U)

private theorem large_translate_act (U : LargeGenericTest M) (a : Fˣ)
    (k : (Z.alg (U.scalar a)).obj ≃ₐ[U.test.carrier] (Y.alg (U.scalar a)).obj)
    (r : (Z.alg (U.scalar a)).obj) :
    large_translate Y Z U a k (Z.act a U r) = Y.act a U (k r) :=
  congrArg (fun x ↦ Y.act a U (k x)) ((Z.act a U).symm_apply_apply r)

private theorem large_translate_natural {U V : LargeGenericTest M}
    (p : U.toTestOverX ⟶ V.toTestOverX) (a : Fˣ)
    (k : (Z.alg (U.scalar a)).obj ≃ₐ[U.test.carrier] (Y.alg (U.scalar a)).obj) :
    large_baseIso p (large_translate Y Z U a k) =
      large_translate Y Z V a (large_baseIso (U := U.scalar a) (V := V.scalar a) (scalarEndoMap M a p) k) := by
  apply large_iso_ext p
  intro r
  obtain ⟨z, rfl⟩ := (Z.act a U).surjective r
  rw [large_baseIso_apply, large_translate_act, ← Z.natural a p, large_translate_act,
    large_baseIso_apply, Y.natural a p]

private theorem large_translate_mul (U : LargeGenericTest M) (a b : Fˣ)
    (k : (Z.alg (U.scalar (a*b))).obj ≃ₐ[U.test.carrier] (Y.alg (U.scalar (a*b))).obj) :
    large_translate Y Z U (a*b) k = large_translate Y Z U b (large_translate Y Z (U.scalar b) a
      (large_baseIso (U := U.scalar (a*b)) (V := (U.scalar b).scalar a) (scalarEndoMulIso M a b U.toTestOverX).hom k)) := by
  apply AlgEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := (Z.act (a*b) U).surjective z
  rw [large_translate_act, Z.act_mul, large_translate_act, large_translate_act,
    large_baseIso_apply, Y.act_mul]

private def large_transport (Y Z : LargeGenericCover M) : Transport M where
  I U := (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj
  pull := large_baseIso
  id {U} x := by
    apply large_iso_ext (Z := Z) (𝟙 U.toTestOverX)
    intro r
    rw [large_baseIso_apply, Y.pull_id, Z.pull_id]
    rfl
  comp := large_baseIso_comp
  act := large_translate Y Z
  natural := large_translate_natural
  mul := large_translate_mul
  injective := large_baseIso_injective

private theorem large_represented (Y Z : LargeGenericCover M) (U : LargeGenericTest M) :
    Nonempty (Rep (large_transport Y Z) U) := by
  obtain ⟨rep⟩ := large_isoRepresentation_nonempty Y Z U
  exact ⟨⟨rep.alg, rep.points, rep.points_comp⟩⟩

private def large_boundary
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z) :
    Boundary (large_transport Y Z) where
  inv A := (largeFamily_inverts_iff A).mpr
  value := large_horizontalValue e
  lift := large_family_boundary_exists e
  unique := large_family_eventual_eq
  scalar a := by
    let U := LargeGenericTest.horizontal M
    let p : U.toTestOverX ⟶ (U.scalar a).toTestOverX := horizontalActionTestHom M a
    let k := large_baseIso (V := U.scalar a) p (large_horizontalValue e)
    have h : k.trans (Y.act a U) = (Z.act a U).trans (large_horizontalValue e) := by
      apply large_iso_ext (Z := Z) p
      intro r
      simp only [k, AlgEquiv.trans_apply, large_baseIso_apply]
      exact e.hom.comm a r
    change large_translate Y Z U a k = large_horizontalValue e
    refine AlgEquiv.ext fun r ↦ ?_
    obtain ⟨x, rfl⟩ := (Z.act a U).surjective r
    exact (large_translate_act U a k x).trans (DFunLike.congr_fun h x)

private def large_localFamily {P : LargeGenericTest M → Prop}
    (s : Section (large_transport Y Z) P) : LargeLocalIsoFamily Y Z P where
  iso := s.val
  natural {U V} hU hV p r :=
    (large_baseIso_apply (Y := Y) (Z := Z) (U := U) (V := V) p (s.val U hU) r).symm.trans
      (DFunLike.congr_fun (show large_baseIso p (Y := Y) (Z := Z) (U := U) (V := V) (s.val U hU) =
        s.val V hV from s.natural hU hV p) _)
  equivariant U a hU hV r := by
    let x : (Z.alg (U.scalar a)).obj ≃ₐ[U.test.carrier] (Y.alg (U.scalar a)).obj :=
      s.val _ hV
    have eq : large_translate Y Z U a x = s.val U hU := s.scalar U a hU hV
    exact (large_translate_act U a x r).symm.trans (DFunLike.congr_fun eq _)

private def large_section {P : LargeGenericTest M → Prop}
    (f : LargeLocalIsoFamily Y Z P) : Section (large_transport Y Z) P where
  val := f.iso
  natural {U V} hu hv p := by
    change large_baseIso p (f.iso U hu) = f.iso V hv
    apply large_iso_ext p
    exact fun r ↦ (large_baseIso_apply p _ r).trans (f.natural hu hv p r)
  scalar U a hu hv := by
    change large_translate Y Z U a (f.iso _ hv) = f.iso U hu
    refine AlgEquiv.ext fun r ↦ ?_
    obtain ⟨x, rfl⟩ := (Z.act a U).surjective r
    exact (large_translate_act U a _ x).trans (f.equivariant U a hu hv x)

end IsomorphismTransport

/-- Paper: Complete IV.1.3.2, pp. 384–385, in the larger locus of IV.1.5.2.
Construct the canonical comparison on invertible-log tests, by stabilizing the
isomorphism of two covers along the iteration families and comparing their shifts. -/
private theorem large_logIso_exists {Y Z : LargeGenericCover M}
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z) :
    ∃ f : LargeLocalIsoFamily Y Z largeIsLog,
      ∀ (v : ChartPlace H) (W : InvertibleLogTest M v.w) (ρ : ℝ) (h₀ : 0 < ρ) (h₁ : ρ < 1),
        let A := pIterationFamily M v.w v.p v.prime v.above W ρ h₀ h₁
        let hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b) :=
          fun _ b hb ↦ (LargeGenericTest.ofLocal W.toLocalTestOverX).inverts b hb
        ∃ N : ℕ,
          let T := A.tail N
          let hT : ∀ i b, b ≠ 0 → IsUnit ((T.member i).test.algebraMapB b) := fun i ↦ hA (i + N)
          let U := largeFamilyTest T hT
          ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj,
            large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom T) k =
              large_horizontalValue e ∧
            ∀ i, large_baseIso (V := largeFamilyMember T hT i) (familyTestProjHom T i) k =
              f.iso (largeFamilyMember A hA (i + N)) (large_log_member v W ρ h₀ h₁ (i + N)) := by
  let E := large_boundary e
  obtain ⟨s, hs⟩ := E.specialize (large_represented Y Z)
  refine ⟨large_localFamily s, fun v W ρ h₀ h₁ ↦ ?_⟩
  let A := pIterationFamily M v.w v.p v.prime v.above W ρ h₀ h₁
  let h : LargeComparison.Inverts A := fun _ ↦ (LargeGenericTest.ofLocal W.toLocalTestOverX).inverts
  exact E.realize h (fun i ↦ s.val _ (large_log_member v W ρ h₀ h₁ i)) (hs v W ρ h₀ h₁)

/-- Paper: Complete Lemma IV.1.4.2.1, pp. 386–387. Extend the natural
invertible-log comparison over mixed charts at the zeros of the logarithm.
The extension is a natural comparison of the two covers on the local mixed tests. -/
private theorem large_logIso_extend {Y Z : LargeGenericCover M}
    (f : LargeLocalIsoFamily Y Z largeIsLog) :
    ∃ k : LargeLocalIsoFamily Y Z largeIsMixed,
      ∀ (U : LargeGenericTest M) (h : largeIsLog U), k.iso U (largeIsLog_mixed h) = f.iso U h := by
  obtain ⟨s, hs⟩ := LargeComparison.extend (large_represented Y Z) (large_section f)
  exact ⟨large_localFamily s, fun U h ↦ hs U h (largeIsLog_mixed h)⟩

private theorem large_horizontal_scalar {Y Z : LargeGenericCover M}
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z)
    {U : LargeGenericTest M} (θ : horizontalTestObj M ⟶ U.toTestOverX) (a : Fˣ)
    (r : (Z.alg (U.scalar a)).obj) :
    let V := LargeGenericTest.horizontal M
    let θa : V.toTestOverX ⟶ (U.scalar a).toTestOverX :=
      horizontalActionTestHom M a ≫ scalarEndoMap M a θ
    Y.act a U (large_baseIso θa (large_horizontalValue e) r) =
      large_baseIso θ (large_horizontalValue e) (Z.act a U r) := by
  let V := LargeGenericTest.horizontal M
  let θa : V.toTestOverX ⟶ (U.scalar a).toTestOverX :=
    horizontalActionTestHom M a ≫ scalarEndoMap M a θ
  dsimp only
  have he : (large_baseIso θa (large_horizontalValue e)).trans (Y.act a U) =
      (Z.act a U).trans (large_baseIso θ (large_horizontalValue e)) := by
    apply large_iso_ext (Z := Z) θa
    intro s
    -- Both sides are evaluated using the horizontal scalar substitution.
    simp only [AlgEquiv.trans_apply, large_baseIso_apply]
    have hp (X : LargeGenericCover M) (z : (X.alg V).obj) :
        X.act a U (X.pull θa z) = X.pull θ (X.horizontalAct a z) := by
      rw [show θa = horizontalActionTestHom M a ≫ scalarEndoMap M a θ from rfl,
        X.pull_comp (U := V) (V := V.scalar a) (W := U.scalar a), RingHom.comp_apply,
        X.natural (U := V) (V := U)]
      rfl
    rw [hp Y, hp Z, large_baseIso_apply]
    exact congrArg (Y.pull θ) (e.hom.comm a s)
  exact DFunLike.congr_fun he r

end ConstructFieldComparison

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390, invoking IV.1.3.2 and
Lemma IV.1.4.2.1. The local mixed identification of two covers with a
specified horizontal identification, including the logarithm-zero locus.
The choice on the invertible-log locus is normalized by the p-iteration
families. -/
theorem largeFieldComparison_exists {Y Z : LargeGenericCover M}
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z) :
    ∃ D : LargeFieldComparison e, D.LocalAgreement ∧ D.IterationAgreement := by
  classical
  obtain ⟨f, hf⟩ := large_logIso_exists e
  obtain ⟨k, hk⟩ := large_logIso_extend f
  have hcase (U : LargeGenericTest M) (hU : RankOneFieldTest U.toTestOverX)
      (hn : ¬ largeIsMixed U) : Nonempty (horizontalTestObj M ⟶ U.toTestOverX) := by
    rcases large_field_local hU with h | ⟨v, W, hW⟩
    · exact h
    · exact (hn ⟨v.w, W, hW⟩).elim
  let Fiso (U : LargeGenericTest M) (hU : RankOneFieldTest U.toTestOverX) :
      (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj :=
    if h : largeIsMixed U then k.iso U h else large_baseIso (hcase U hU h).some (large_horizontalValue e)
  have hm (U : LargeGenericTest M) (hU : RankOneFieldTest U.toTestOverX) (h : largeIsMixed U) :
      Fiso U hU = k.iso U h := dite_eq_left h
  have hh (U : LargeGenericTest M) (hU : RankOneFieldTest U.toTestOverX)
      (φ : horizontalTestObj M ⟶ U.toTestOverX) :
      Fiso U hU = large_baseIso φ (large_horizontalValue e) := by
    have hn : ¬ largeIsMixed U := fun h ↦ largeIsMixed_disjoint hU h φ
    exact (dite_eq_right hn).trans (congrArg (fun ψ ↦ large_baseIso ψ (large_horizontalValue e))
      (large_horizontal_unique hU (hcase U hU hn).some φ))
  let D : LargeFieldComparison e := {
    iso := Fiso
    naturality := by
      intro U V hU hV φ r
      rcases large_field_local hU with hθ | ⟨v, W, hW⟩
      · obtain ⟨θ⟩ := hθ
        rw [hh U hU θ, hh V hV (θ ≫ φ), ← large_baseIso_comp (U := LargeGenericTest.horizontal M) θ φ, large_baseIso_apply]
      · have h := show largeIsMixed U from ⟨v.w, W, hW⟩
        rw [hm U hU h, hm V hV (largeIsMixed_map φ h)]
        exact k.natural h (largeIsMixed_map φ h) φ r
    equivariant := by
      intro U hU a r
      rcases large_field_local hU with hθ | ⟨v, W, hW⟩
      · obtain ⟨θ⟩ := hθ
        rw [hh U hU θ, hh (U.scalar a) hU (horizontalActionTestHom M a ≫ scalarEndoMap M a θ)]
        exact large_horizontal_scalar e θ a r
      · have h := show largeIsMixed U from ⟨v.w, W, hW⟩
        rw [hm U hU h, hm (U.scalar a) hU (largeIsMixed_scalar a h)]
        exact k.equivariant U a h (largeIsMixed_scalar a h) r
    horizontal := by
      intro U hU φ r
      rw [hh U hU φ, large_baseIso_apply]
      rfl }
  refine ⟨D, ?_, ?_⟩
  · intro w W U
    have h : largeIsMixed U := ⟨w, W, rfl⟩
    refine ⟨k.iso U h, fun V hV φ r ↦ ?_⟩
    exact (k.natural h (largeIsMixed_map φ h) φ r).trans
      (congrArg (fun f ↦ f (Z.pull φ r)) (hm V hV (largeIsMixed_map φ h)).symm)
  · intro v W hW ρ h₀ h₁
    obtain ⟨N, l, hl, hi⟩ := hf v W ρ h₀ h₁
    refine ⟨N, l, ?_, ?_⟩
    · intro r
      exact (large_baseIso_apply _ l r).symm.trans (DFunLike.congr_fun hl _)
    · intro i r
      have h := large_log_member v W ρ h₀ h₁ (i + N)
      exact (large_baseIso_apply _ l r).symm.trans ((DFunLike.congr_fun (hi i) _).trans
        (DFunLike.congr_fun ((hk _ h).symm.trans (hm _ hW (largeIsLog_mixed h)).symm) _))

section FamilyComparison

section FieldValues

open LargeComparison

variable {Y Z : LargeGenericCover M}
  {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}

private theorem large_baseIso_eq_of {U V : LargeGenericTest M}
    (p : U.toTestOverX ⟶ V.toTestOverX)
    (k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj)
    (l : (Z.alg V).obj ≃ₐ[V.test.carrier] (Y.alg V).obj)
    (h : ∀ r, Y.pull p (k r) = l (Z.pull p r)) : large_baseIso p k = l :=
  large_iso_ext (Z := Z) p fun r ↦ (large_baseIso_apply p k r).trans (h r)

private theorem large_prescribed_local (D : LargeFieldComparison e) (hlocal : D.LocalAgreement)
    (w : HeightOneSpectrum (𝓞 H)) (W : LocalTestOverX M w) :
    let U := LargeGenericTest.ofLocal W
    ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj,
      ∀ (V : LargeGenericTest M) (hv : RankOneFieldTest V.toTestOverX)
        (p : W.toTestOverX ⟶ V.toTestOverX), large_baseIso (U := U) p k = D.iso V hv :=
  (hlocal w W).imp fun k hk V hv p ↦
    large_baseIso_eq_of (U := LargeGenericTest.ofLocal W) (V := V) p k (D.iso V hv) (hk V hv p)

private theorem large_prescribed_tail (D : LargeFieldComparison e)
    {ρ : ℝ} (A : AdmissibleFamily M ρ) (h : Inverts A)
    (hf : ∀ i, RankOneFieldTest (A.member i)) (hiter : D.FamilyAgreement A h hf) :
    ∀ᶠ i in cofinite, (large_boundary e).At A h i (D.iso (largeFamilyMember A h i) (hf i)) := by
  obtain ⟨n, k, hk, hi⟩ := hiter
  let T := A.tail n
  let ht : Inverts T := fun i ↦ h (i+n)
  have hx : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom T) k =
      large_horizontalValue e := by
    exact large_baseIso_eq_of (U := largeFamilyTest T ht) (V := LargeGenericTest.horizontal M)
      (familyTestToHorizontalHom T) k (large_horizontalValue e) hk
  apply (Boundary.shift_iff _ n).mp
  filter_upwards [(large_boundary e).from_tail h n k hx] with i hval
  have he : large_baseIso (V := largeFamilyMember T ht i) (familyTestProjHom T i) k =
      D.iso (largeFamilyMember T ht i) (hf (i+n)) := by
    exact large_baseIso_eq_of (U := largeFamilyTest T ht) (V := largeFamilyMember T ht i)
      (familyTestProjHom T i) k (D.iso (largeFamilyMember T ht i) (hf (i+n))) (hi i)
  exact he ▸ hval

private def large_prescription
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement) (hiter : D.IterationAgreement) :
    Prescription (large_boundary e) where
  val := D.iso
  natural {U V} hu hv p := by
    change large_baseIso p (D.iso U hu) = D.iso V hv
    apply large_iso_ext p
    exact fun r ↦ (large_baseIso_apply p _ r).trans (D.naturality hu hv p r)
  scalar U a hu := by
    change large_translate Y Z U a (D.iso (U.scalar a) hu) = D.iso U hu
    refine AlgEquiv.ext fun r ↦ ?_
    obtain ⟨x, rfl⟩ := (Z.act a U).surjective r
    exact (large_translate_act U a _ x).trans (D.equivariant U hu a x)
  localValue := large_prescribed_local D hlocal
  iterate v W hf ρ h₀ h₁ := large_prescribed_tail D _ _ _ (hiter v W hf ρ h₀ h₁)

end FieldValues

private theorem large_family_horizontal_compare {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (hfield : ∀ i, RankOneFieldTest (A.member i))
    (h : ∀ i, Nonempty (horizontalTestObj M ⟶ A.member i))
    (k : (Z.alg (largeFamilyTest A hA)).obj ≃ₐ[(largeFamilyTest A hA).test.carrier]
      (Y.alg (largeFamilyTest A hA)).obj)
    (hk : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) k =
      large_horizontalValue e) :
    ∀ᶠ i in cofinite, large_baseIso (V := largeFamilyMember A hA i) (familyTestProjHom A i) k =
      D.iso (largeFamilyMember A hA i) (hfield i) := by
  obtain ⟨θ, hθ⟩ := large_family_horizontal_factor A h
  let T := LargeGenericTest.horizontal M
  let U := largeFamilyTest A hA
  let l := large_baseIso (U := T) (V := U) θ (large_horizontalValue e)
  have hl : large_baseIso (V := T) (familyTestToHorizontalHom A) l = large_horizontalValue e := by
    have hid : large_baseIso (U := T) (V := T) (𝟙 T.toTestOverX) (large_horizontalValue e) =
        large_horizontalValue e := by
      apply large_iso_ext (U := T) (V := T) (𝟙 T.toTestOverX)
      intro r
      exact (large_baseIso_apply _ _ r).trans
        ((RingHom.congr_fun (Y.pull_id T) _).trans
          (congrArg (large_horizontalValue e) (RingHom.congr_fun (Z.pull_id T) r)).symm)
    exact (large_baseIso_comp (U := T) (V := U) (W := T) θ (familyTestToHorizontalHom A) _).trans
      ((congrArg (fun φ ↦ large_baseIso (U := T) (V := T) φ (large_horizontalValue e)) hθ).trans hid)

  filter_upwards [large_family_eventual_eq A hA k l (hk.trans hl.symm)] with i hi
  rw [hi, large_baseIso_comp (U := T) (V := U) (W := largeFamilyMember A hA i) θ (familyTestProjHom A i)]
  apply large_iso_ext (U := T) (θ ≫ familyTestProjHom A i)
  intro r
  exact (large_baseIso_apply _ _ r).trans (D.horizontal (largeFamilyMember A hA i) (hfield i) _ r)

/-- Paper: Complete Lemma IV.1.5.1.1, p. 388, fixed-place branch. Starting from
an isomorphism already defined over a family with the correct boundary,
compare it with the field prescription using the double iteration array. -/
private theorem large_family_fixed_compare {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement) (hiter : D.IterationAgreement)
    {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (hfield : ∀ i, RankOneFieldTest (A.member i)) (v : ChartPlace H)
    (hW : ∀ i, ∃ W : LocalTestOverX M v.w, W.toTestOverX = A.member i)
    (k : (Z.alg (largeFamilyTest A hA)).obj ≃ₐ[(largeFamilyTest A hA).test.carrier]
      (Y.alg (largeFamilyTest A hA)).obj)
    (hk : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) k =
      large_horizontalValue e) :
    ∀ᶠ i in cofinite, large_baseIso (V := largeFamilyMember A hA i) (familyTestProjHom A i) k =
      D.iso (largeFamilyMember A hA i) (hfield i) := by
  let P := large_prescription D hlocal hiter
  exact P.compare hA hfield k hk (P.fixed hA hfield v hW)

/-- Paper: Complete Lemma IV.1.5.1.1, pp. 388–389, distinct-prime branch.
Compare a family isomorphism having the prescribed boundary with the local
prescriptions by iteration in each row followed by mixed-characteristic arcs. -/
private theorem large_family_distinct_compare {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement) (hiter : D.IterationAgreement)
    {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (hfield : ∀ i, RankOneFieldTest (A.member i)) (v : ℕ → ChartPlace H)
    (hv : Function.Injective (fun i ↦ (v i).p))
    (hW : ∀ i, ∃ W : LocalTestOverX M (v i).w, W.toTestOverX = A.member i)
    (k : (Z.alg (largeFamilyTest A hA)).obj ≃ₐ[(largeFamilyTest A hA).test.carrier]
      (Y.alg (largeFamilyTest A hA)).obj)
    (hk : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) k =
      large_horizontalValue e) :
    ∀ᶠ i in cofinite, large_baseIso (V := largeFamilyMember A hA i) (familyTestProjHom A i) k =
      D.iso (largeFamilyMember A hA i) (hfield i) := by
  let P := large_prescription D hlocal hiter
  exact P.compare hA hfield k hk (P.distinct (large_represented Y Z) hA hfield v hv hW)

private theorem large_family_compare {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement) (hiter : D.IterationAgreement)
    {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (hfield : ∀ i, RankOneFieldTest (A.member i))
    (k : (Z.alg (largeFamilyTest A hA)).obj ≃ₐ[(largeFamilyTest A hA).test.carrier]
      (Y.alg (largeFamilyTest A hA)).obj)
    (hk : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) k =
      large_horizontalValue e) :
    ∀ᶠ i in cofinite, large_baseIso (V := largeFamilyMember A hA i) (familyTestProjHom A i) k =
      D.iso (largeFamilyMember A hA i) (hfield i) := by
  classical
  let good (i : ℕ) := large_baseIso (V := largeFamilyMember A hA i) (familyTestProjHom A i) k =
    D.iso (largeFamilyMember A hA i) (hfield i)
  have subfamily (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      let Fam := A.subfamily σ hσ.injective.tendsto_cofinite
      let hB := fun i ↦ hA (σ i)
      ∃ l : (Z.alg (largeFamilyTest Fam hB)).obj ≃ₐ[(largeFamilyTest Fam hB).test.carrier]
        (Y.alg (largeFamilyTest Fam hB)).obj,
        large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom Fam) l =
          large_horizontalValue e ∧
        ∀ i, good (σ i) ↔ large_baseIso (V := largeFamilyMember Fam hB i) (familyTestProjHom Fam i) l =
          D.iso (largeFamilyMember Fam hB i) (hfield (σ i)) := by
    let hco := hσ.injective.tendsto_cofinite
    let Fam := A.subfamily σ hco
    let hB := fun i ↦ hA (σ i)
    obtain ⟨φ, _, hp, hπ⟩ := large_subfamily_map A σ hco
    let l := large_baseIso (U := largeFamilyTest A hA) (V := largeFamilyTest Fam hB) φ k
    refine ⟨l, ?_, fun i ↦ ?_⟩
    · change large_baseIso _ l = _
      exact (large_baseIso_comp (U := largeFamilyTest A hA) (V := largeFamilyTest Fam hB)
        (W := LargeGenericTest.horizontal M) φ (familyTestToHorizontalHom Fam) k).trans
        ((congrArg (fun ψ ↦ large_baseIso (U := largeFamilyTest A hA) (V := LargeGenericTest.horizontal M) ψ k) hπ).trans hk)
    · change good (σ i) ↔ large_baseIso _ l = _
      have he := (large_baseIso_comp (U := largeFamilyTest A hA) (V := largeFamilyTest Fam hB)
        (W := largeFamilyMember Fam hB i) φ (familyTestProjHom Fam i) k).trans
        (congrArg (fun ψ ↦ large_baseIso (U := largeFamilyTest A hA) (V := largeFamilyMember Fam hB i) ψ k) (hp i))
      exact ⟨fun h ↦ he.trans h, fun h ↦ he.symm.trans h⟩
  apply cofinite_two_kinds (fun i ↦ Nonempty (horizontalTestObj M ⟶ A.member i)) good
  · intro σ hσ hs
    obtain ⟨l, hl, hi⟩ := subfamily σ hσ
    exact (large_family_horizontal_compare D (A.subfamily σ hσ.injective.tendsto_cofinite)
      (fun i ↦ hA (σ i)) (fun i ↦ hfield (σ i)) hs l hl).mono fun i h ↦ (hi i).mpr h
  · intro σ hσ hs
    by_contra hn
    have hbad : {i | ¬ good (σ i)}.Infinite := fun h ↦ hn (eventually_cofinite.mpr h)
    let τ := Nat.nth (fun i ↦ ¬ good (σ i))
    have hτ : StrictMono τ := Nat.nth_strictMono hbad
    have ht (i : ℕ) : ¬ good (σ (τ i)) := Nat.nth_mem_of_infinite hbad i
    have hplace (i : ℕ) : ∃ (v : ChartPlace H) (W : LocalTestOverX M v.w),
        W.toTestOverX = A.member (σ (τ i)) :=
      (large_field_local (U := largeFamilyMember A hA (σ (τ i))) (hfield (σ (τ i)))).resolve_left
        (hs (τ i))
    choose v W hW using hplace
    obtain ⟨κ, hκ, hc⟩ := large_family_place_dichotomy v
    let μ := σ ∘ τ ∘ κ
    have hμ : StrictMono μ := hσ.comp (hτ.comp hκ)
    obtain ⟨l, hl, hi⟩ := subfamily μ hμ
    have he : ∀ᶠ i in cofinite, good (μ i) := by
      rcases hc with ⟨w, hw⟩ | hp
      · let v₀ := v (κ 0)
        have hlocal' (i : ℕ) : ∃ Q : LocalTestOverX M v₀.w, Q.toTestOverX = A.member (μ i) := by
          have h : (v (κ i)).w = v₀.w := (hw i).trans (hw 0).symm
          have h' : ∃ Q : LocalTestOverX M (v (κ i)).w, Q.toTestOverX = A.member (μ i) :=
            ⟨W (κ i), hW (κ i)⟩
          exact h ▸ h'
        exact (large_family_fixed_compare D hlocal hiter (A.subfamily μ hμ.injective.tendsto_cofinite)
          (fun i ↦ hA (μ i)) (fun i ↦ hfield (μ i)) v₀ hlocal' l hl).mono fun i h ↦ (hi i).mpr h
      · exact (large_family_distinct_compare D hlocal hiter (A.subfamily μ hμ.injective.tendsto_cofinite)
          (fun i ↦ hA (μ i)) (fun i ↦ hfield (μ i)) (v ∘ κ) hp
          (fun i ↦ ⟨W (κ i), hW (κ i)⟩) l hl).mono fun i h ↦ (hi i).mpr h
    obtain ⟨i, h⟩ := he.exists
    exact ht (κ i) h

end FamilyComparison

/-- Paper: Complete Lemma IV.1.5.1.1, pp. 388–389, as used in Corollary
IV.1.5.2.1. The compatibility across fixed-place and distinct-prime
families of rank-one fields, using only the mixed-characteristic charts. -/
theorem largeFieldComparison_familyAgreement {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement) (hiter : D.IterationAgreement)
    {ρ : ℝ} (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (hfield : ∀ i, RankOneFieldTest (A.member i)) : D.FamilyAgreement A hA hfield := by
  obtain ⟨N, k, hk⟩ := large_family_boundary_exists e A hA
  let T := A.tail N
  let hT := fun i ↦ hA (i + N)
  have he := large_family_compare D hlocal hiter T hT (fun i ↦ hfield (i + N)) k hk
  rw [Nat.cofinite_eq_atTop] at he
  obtain ⟨K, hK⟩ := eventually_atTop.mp he
  let σ (i : ℕ) := i + K
  have hσ : Tendsto σ cofinite cofinite := Nat.cofinite_eq_atTop ▸ tendsto_add_atTop_nat K
  obtain ⟨φ, _, hp, hπ⟩ := large_subfamily_map T σ hσ
  let S := T.tail K
  let hS := fun i ↦ hT (i + K)
  let V := largeFamilyTest S hS
  let l := large_baseIso (U := largeFamilyTest T hT) (V := V) φ k
  have hl : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom S) l =
      large_horizontalValue e := by
    exact (large_baseIso_comp (U := largeFamilyTest T hT) (V := V)
      (W := LargeGenericTest.horizontal M) φ (familyTestToHorizontalHom S) k).trans
      ((congrArg (fun ψ ↦ large_baseIso (U := largeFamilyTest T hT) (V := LargeGenericTest.horizontal M) ψ k) hπ).trans hk)
  have hi (i : ℕ) : large_baseIso (V := largeFamilyMember S hS i) (familyTestProjHom S i) l =
      D.iso (largeFamilyMember S hS i) (hfield (i + K + N)) := by
    exact (large_baseIso_comp (U := largeFamilyTest T hT) (V := V)
      (W := largeFamilyMember S hS i) φ (familyTestProjHom S i) k).trans
      ((congrArg (fun ψ ↦ large_baseIso (U := largeFamilyTest T hT) (V := largeFamilyMember S hS i) ψ k)
        (hp i)).trans (hK (i + K) (Nat.le_add_left _ _)))
  have htail : S = A.tail (K + N) := by
    have hm : S.member = (A.tail (K + N)).member := by
      funext i
      change A.member (i + K + N) = A.member (i + (K + N))
      rw [Nat.add_assoc]
    generalize S = Fam at hm ⊢
    generalize A.tail (K + N) = C at hm ⊢
    cases Fam
    cases C
    cases hm
    rfl
  let P (Fam : AdmissibleFamily M ρ) :=
    ∀ (hB : ∀ i b, b ≠ 0 → IsUnit ((Fam.member i).test.algebraMapB b))
      (hf : ∀ i, RankOneFieldTest (Fam.member i)),
      ∃ m : (Z.alg (largeFamilyTest Fam hB)).obj ≃ₐ[(largeFamilyTest Fam hB).test.carrier]
          (Y.alg (largeFamilyTest Fam hB)).obj,
        (∀ r, Y.pull (U := largeFamilyTest Fam hB) (V := LargeGenericTest.horizontal M)
          (familyTestToHorizontalHom Fam) (m r) = e.hom.toAlgHom
            (Z.pull (U := largeFamilyTest Fam hB) (V := LargeGenericTest.horizontal M)
              (familyTestToHorizontalHom Fam) r)) ∧
        ∀ i r, Y.pull (U := largeFamilyTest Fam hB) (V := largeFamilyMember Fam hB i)
          (familyTestProjHom Fam i) (m r) = D.iso (largeFamilyMember Fam hB i) (hf i)
            (Z.pull (U := largeFamilyTest Fam hB) (V := largeFamilyMember Fam hB i) (familyTestProjHom Fam i) r)
  have hP : P S := by
    intro hB hf
    refine ⟨l, fun r ↦ ?_, fun i r ↦ ?_⟩
    · exact (large_baseIso_apply _ l r).symm.trans (DFunLike.congr_fun hl _)
    · exact (large_baseIso_apply _ l r).symm.trans (DFunLike.congr_fun (hi i) _)
  exact ⟨K + N, (htail ▸ hP : P (A.tail (K + N))) (fun i ↦ hA (i + (K + N)))
    (fun i ↦ hfield (i + (K + N)))⟩

namespace LargeIsoRepresentation

variable {Y Z : LargeGenericCover M} {U : LargeGenericTest M} (rep : LargeIsoRepresentation Y Z U)
variable {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}

/-- Paper: Complete IV.1.5.1, p. 387. The point of the representing algebra
determined by the prescribed isomorphism at a completed residue field. -/
@[expose] def prescribedPoint (D : LargeFieldComparison e)
    {t : U.test.carrier} {ρ : ℝ} (x : RankOneSpectrum U.test t ρ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    letI := x.residueMap.toAlgebra
    rep.alg.obj →ₐ[U.test.carrier] x.CompletedResidueField := by
  let V := largeResidueTest U x hρ hρ'
  let φ : U.toTestOverX ⟶ V.toTestOverX := U.toTestOverX.toRankOne x hρ hρ'
  let := φ.hom.toRingHom.toAlgebra
  let z := (rep.points (V := V) φ).symm (D.iso V (U.toTestOverX.atRankOne_isFieldTest x hρ hρ'))
  let := x.residueMap.toAlgebra
  refine { z.toRingHom with commutes' := ?_ }
  intro a
  exact (z.commutes a).trans (RingHom.congr_fun (x.residueFieldTestHom_toRingHom hρ hρ') a)

private theorem prescribedPoint_apply (D : LargeFieldComparison e)
    {t : U.test.carrier} {ρ : ℝ} (x : RankOneSpectrum U.test t ρ) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (r : rep.alg.obj) :
    let V := largeResidueTest U x hρ hρ'
    let φ : U.toTestOverX ⟶ V.toTestOverX := U.toTestOverX.toRankOne x hρ hρ'
    letI := φ.hom.toRingHom.toAlgebra
    rep.prescribedPoint D x hρ hρ' r =
      (rep.points (V := V) φ).symm (D.iso V (U.toTestOverX.atRankOne_isFieldTest x hρ hρ')) r := rfl

end LargeIsoRepresentation

section LargeGraphClosedness

private def large_graph {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (U : LargeGenericTest M) (rep : LargeIsoRepresentation Y Z U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj) :=
  RankOneSpectrum.sectionGraph (fun x ↦ rep.prescribedPoint D x hρ hρ')

private theorem large_graph_ringMaps {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (U : LargeGenericTest M) (rep : LargeIsoRepresentation Y Z U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj)
    {K : Type u} [NormedField K] (f : rep.alg.obj →+* K)
    (i : z.basePoint.CompletedResidueField →+* K) (hi : Isometry i)
    (hf : ∀ a, f (algebraMap U.test.carrier rep.alg.obj a) = i (z.basePoint.residueMap a))
    (hn : ∀ a, ‖f a‖ = z.seminorm a) :
    z ∈ large_graph D U rep hρ hρ' ↔ ∀ a, f a = i (rep.prescribedPoint D z.basePoint hρ hρ' a) := by
  let x := z.basePoint
  let _ := x.residueMap.toAlgebra
  let σ := rep.prescribedPoint D x hρ hρ'
  constructor
  · rintro ⟨w, hw⟩
    have hb : (w.liftPoint (rep.prescribedPoint D w hρ hρ')).basePoint = w :=
      RankOneSpectrum.ext (MulRingSeminorm.ext fun a ↦ Torsion.over_lift w (rep.prescribedPoint D w hρ hρ') a)
    have he : w = x := hb.symm.trans (congrArg RankOneSpectrumOver.basePoint hw)
    subst w
    exact Torsion.ringMaps_eq_of_norms x f σ.toRingHom i (hi.norm_map_of_map_zero (map_zero i))
      hf σ.commutes (fun a ↦ (hn a).trans ((congrArg (fun y ↦ y.seminorm a) hw).symm.trans
        (x.liftPoint_seminorm σ a)))
  · intro h
    exact ⟨x, RankOneSpectrumOver.ext (MulRingSeminorm.ext fun a ↦
      (x.liftPoint_seminorm σ a).trans ((hi.norm_map_of_map_zero (map_zero i) (σ a)).symm.trans
        ((congrArg norm (h a)).symm.trans (hn a))))⟩

private theorem large_prescribed_at_baseChange {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) {U V : LargeGenericTest M} (rep : LargeIsoRepresentation Y Z U)
    (p : U.toTestOverX ⟶ V.toTestOverX) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (q : RankOneSpectrum V.test (V.pt.coord 1) ρ)
    (j : x.CompletedResidueField →+* q.CompletedResidueField) (hj : Isometry j)
    (hbase : ∀ a, j (x.residueMap a) = q.residueMap (p.hom.toRingHom a)) :
    letI := p.hom.toRingHom.toAlgebra
    ∀ (s : rep.alg.obj →ₐ[U.test.carrier] V.test.carrier),
      large_baseIso (V := largeResidueTest V q hρ hρ') (V.toTestOverX.toRankOne q hρ hρ') (rep.points p s) =
        D.iso (largeResidueTest V q hρ hρ') (V.toTestOverX.atRankOne_isFieldTest q hρ hρ') →
      ∀ a, q.residueMap (s a) = j (rep.prescribedPoint D x hρ hρ' a) := by
  let _ := p.hom.toRingHom.toAlgebra
  intro s hs
  let U' := largeResidueTest U x hρ hρ'
  let V' := largeResidueTest V q hρ hρ'
  let u : U.toTestOverX ⟶ U'.toTestOverX := U.toTestOverX.toRankOne x hρ hρ'
  let v : V.toTestOverX ⟶ V'.toTestOverX := V.toTestOverX.toRankOne q hρ hρ'
  obtain ⟨ψ, hψ, hc⟩ := large_residue_test_map p hρ hρ' x q j hj hbase
  let t : U'.toTestOverX ⟶ V'.toTestOverX := ψ
  let _ := u.hom.toRingHom.toAlgebra
  let _ := (p ≫ v).hom.toRingHom.toAlgebra
  let s₀ := (rep.points u).symm (D.iso U' (U.toTestOverX.atRankOne_isFieldTest x hρ hρ'))
  let g : V.test.carrier →ₐ[U.test.carrier] V'.test.carrier :=
    { v.hom.toRingHom with commutes' := fun _ ↦ rfl }
  let j' : U'.test.carrier →ₐ[U.test.carrier] V'.test.carrier :=
    { t.hom.toRingHom with commutes' := fun a ↦ RingHom.congr_fun (congrArg (fun f ↦ f.hom.toRingHom) hc) a }
  have ht : large_baseIso t (D.iso U' (U.toTestOverX.atRankOne_isFieldTest x hρ hρ')) =
      D.iso V' (V.toTestOverX.atRankOne_isFieldTest q hρ hρ') := by
    apply large_iso_ext t
    intro r
    exact (large_baseIso_apply t _ r).trans (D.naturality _ _ t r)
  have he : rep.points (p ≫ v) (g.comp s) = rep.points (p ≫ v) (j'.comp s₀) := by
    refine (rep.points_comp p v (p ≫ v) rfl s).trans (hs.trans ?_)
    exact (ht.symm.trans (congrArg (large_baseIso t) ((rep.points u).apply_symm_apply _).symm)).trans
      (rep.points_comp u t (p ≫ v) hc s₀).symm
  have hv := (rep.points (p ≫ v)).injective he
  intro a
  have ha := DFunLike.congr_fun hv a
  change v.hom.toRingHom (s a) = t.hom.toRingHom (s₀ a) at ha
  rw [show t.hom.toRingHom = j from hψ, show v.hom.toRingHom = q.residueMap from
    q.residueFieldTestHom_toRingHom hρ hρ'] at ha
  exact ha.trans (congrArg j (rep.prescribedPoint_apply D x hρ hρ' a).symm)

-- The diagonal in the base-changed isomorphism algebra measures agreement with a section.
private def large_graph_idempotent {Y Z : LargeGenericCover M}
    {U V : LargeGenericTest M} (rep : LargeIsoRepresentation Y Z U)
    (p : U.toTestOverX ⟶ V.toTestOverX) :
    letI := p.hom.toRingHom.toAlgebra
    (rep.alg.obj →ₐ[U.test.carrier] V.test.carrier) → V.test.carrier ⊗[U.test.carrier] rep.alg.obj :=
  letI := p.hom.toRingHom.toAlgebra
  fun s ↦ Algebra.FormallyUnramified.equalizerIdempotent
    (Algebra.TensorProduct.includeLeft.comp s) Algebra.TensorProduct.includeRight

private theorem large_graph_baseChange_criterion {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) {U V : LargeGenericTest M} (rep : LargeIsoRepresentation Y Z U)
    (p : U.toTestOverX ⟶ V.toTestOverX) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    letI := p.hom.toRingHom.toAlgebra
    ∀ (s : rep.alg.obj →ₐ[U.test.carrier] V.test.carrier)
      (y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ (V.test.carrier ⊗[U.test.carrier] rep.alg.obj)),
      let q := y.basePoint
      large_baseIso (V := largeResidueTest V q hρ hρ') (V.toTestOverX.toRankOne q hρ hρ') (rep.points p s) =
        D.iso (largeResidueTest V q hρ hρ') (V.toTestOverX.atRankOne_isFieldTest q hρ hρ') →
      (large_spectrumPull p rep.alg.obj y ∈ large_graph D U rep hρ hρ' ↔
        y.seminorm (large_graph_idempotent rep p s) = 1) := by
  let _ := p.hom.toRingHom.toAlgebra
  dsimp only
  intro s y hs
  let E := rep.alg.obj
  let I := V.test.carrier ⊗[U.test.carrier] E
  let z := large_spectrumPull p E y
  let x := z.basePoint
  let q := y.basePoint
  let i : E →ₐ[U.test.carrier] I := Algebra.TensorProduct.includeRight
  let b : V.test.carrier →ₐ[U.test.carrier] I := Algebra.TensorProduct.includeLeft
  have hcomm (a : U.test.carrier) : i (algebraMap U.test.carrier E a) = b (p.hom.toRingHom a) := by
    rw [i.commutes, Algebra.TensorProduct.algebraMap_apply]
    rfl
  obtain ⟨j, hj, hjbase⟩ := Torsion.extendResidue x (q.residueMap.comp p.hom.toRingHom) fun a ↦
    (q.norm_residueMap _).trans (congrArg y.seminorm (hcomm a).symm)
  have hval := large_prescribed_at_baseChange D rep p hρ hρ' x q j hj hjbase s hs
  obtain ⟨K, _, _, f, hf⟩ := large_complete_realization y.seminorm
  obtain ⟨l, hl, hlbase⟩ := Torsion.extendResidue q (f.comp (algebraMap V.test.carrier I))
    (fun a ↦ hf (algebraMap V.test.carrier I a))
  let m := l.comp j
  have hm (a : U.test.carrier) : (f.comp i.toRingHom) (algebraMap U.test.carrier E a) = m (x.residueMap a) :=
    (congrArg f (hcomm a)).trans ((hlbase _).symm.trans (congrArg l (hjbase a).symm))
  have he := large_graph_ringMaps D U rep hρ hρ' z (f.comp i.toRingHom) m (hl.comp hj) hm
    (fun a ↦ hf (i a))
  let _ : Algebra U.test.carrier K := (f.comp (algebraMap U.test.carrier I)).toAlgebra
  let f' : I →ₐ[U.test.carrier] K := { f with commutes' := fun _ ↦ rfl }
  let d := large_graph_idempotent rep p s
  have hd : IsIdempotentElem d := Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent _ _
  have hδ : f' d = 1 ↔ f'.comp (b.comp s) = f'.comp i := by
    rw [show d = Algebra.FormallyUnramified.equalizerIdempotent (b.comp s) i from rfl,
      Algebra.FormallyUnramified.map_equalizerIdempotent, Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff]
  have htest : (∀ a, f (i a) = m (rep.prescribedPoint D x hρ hρ' a)) ↔ f' d = 1 := by
    rw [hδ]
    refine ⟨fun h ↦ AlgHom.ext fun a ↦ ?_, fun h a ↦ ?_⟩
    · exact (hlbase _).symm.trans ((congrArg l (hval a)).trans (h a).symm)
    · exact (DFunLike.congr_fun h a).symm.trans ((hlbase _).symm.trans (congrArg l (hval a)))
  have hnorm : f' d = 1 ↔ y.seminorm d = 1 := by
    rw [← hf d]
    change f' d = 1 ↔ ‖f' d‖ = 1
    rcases (hd.map f').eq_zero_or_one with h0 | h1
    · simp only [h0, norm_zero, zero_ne_one]
    · simp only [h1, norm_one]
  exact he.trans (htest.trans hnorm)

private theorem large_graph_idem_clopen {Y Z : LargeGenericCover M}
    {U V : LargeGenericTest M} (rep : LargeIsoRepresentation Y Z U)
    (p : U.toTestOverX ⟶ V.toTestOverX) {ρ : ℝ} :
    letI := p.hom.toRingHom.toAlgebra
    ∀ s : rep.alg.obj →ₐ[U.test.carrier] V.test.carrier,
      IsClopen {y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ (V.test.carrier ⊗[U.test.carrier] rep.alg.obj) |
        y.seminorm (large_graph_idempotent rep p s) = 1} := by
  let _ := p.hom.toRingHom.toAlgebra
  intro s
  let I := V.test.carrier ⊗[U.test.carrier] rep.alg.obj
  let d := large_graph_idempotent rep p s
  have hd : IsIdempotentElem d := Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent _ _
  have hc : Continuous (fun y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ I ↦ y.seminorm d) :=
    (continuous_apply d).comp continuous_induced_dom
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  have he : {y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ I | y.seminorm d = 1} =
      {y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ I | y.seminorm d = 0}ᶜ := by
    ext y
    exact ⟨fun h h0 ↦ one_ne_zero ((h : y.seminorm d = 1).symm.trans h0),
      fun h ↦ (hd.map y.seminorm).eq_zero_or_one.resolve_left h⟩
  rw [he]
  exact (isClosed_eq hc continuous_const).isOpen_compl

private theorem large_horizontal_agrees {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) {V : LargeGenericTest M}
    (θ : horizontalTestObj M ⟶ V.toTestOverX) :
    D.AgreesOn V (large_baseIso (U := LargeGenericTest.horizontal M) θ (large_horizontalValue e)) := by
  intro W hW φ r
  have he : large_baseIso φ (large_baseIso (U := LargeGenericTest.horizontal M) θ (large_horizontalValue e)) =
      D.iso W hW := by
    refine (large_baseIso_comp (U := LargeGenericTest.horizontal M) θ φ _).trans ?_
    apply large_iso_ext (U := LargeGenericTest.horizontal M) (θ ≫ φ)
    intro a
    exact (large_baseIso_apply _ _ a).trans (D.horizontal W hW _ a)
  exact (large_baseIso_apply φ _ r).symm.trans (DFunLike.congr_fun he _)

private theorem large_graph_pullback_clopen {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) {U V : LargeGenericTest M} (rep : LargeIsoRepresentation Y Z U)
    (p : U.toTestOverX ⟶ V.toTestOverX) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (k : (Z.alg V).obj ≃ₐ[V.test.carrier] (Y.alg V).obj) (hk : D.AgreesOn V k) :
    IsClopen (large_spectrumPull p rep.alg.obj ⁻¹' large_graph D U rep hρ hρ') := by
  let _ := p.hom.toRingHom.toAlgebra
  let s := (rep.points p).symm k
  have hs : rep.points p s = k := (rep.points p).apply_symm_apply k
  have hc := large_graph_idem_clopen (ρ := ρ) rep p s
  refine (show large_spectrumPull p rep.alg.obj ⁻¹' large_graph D U rep hρ hρ' = _ from ?_).symm ▸ hc
  ext y
  refine large_graph_baseChange_criterion D rep p hρ hρ' s y ?_
  let q := y.basePoint
  let W := largeResidueTest V q hρ hρ'
  let φ : V.toTestOverX ⟶ W.toTestOverX := V.toTestOverX.toRankOne q hρ hρ'
  have he : large_baseIso φ k = D.iso W (V.toTestOverX.atRankOne_isFieldTest q hρ hρ') := by
    apply large_iso_ext φ
    intro r
    exact (large_baseIso_apply _ k r).trans (hk W _ φ r)
  exact (congrArg (large_baseIso φ) hs).trans he

/-- Paper: Complete IV.1.5.1, p. 389. At a nonhorizontal point choose a
neighbourhood in a mixed local chart and use the testwise local isomorphism. -/
private theorem large_graph_local {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement)
    (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1)) (rep : LargeIsoRepresentation Y Z U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (y : RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj)
    (hy : ¬ IsHorizontal y.basePoint) :
    ∃ V : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj),
      IsOpen V ∧ y ∈ V ∧ ∀ z ∈ V, z ∈ large_graph D U rep hρ hρ' ↔ y ∈ large_graph D U rep hρ hρ' := by
  obtain ⟨v, δ, O, _, hδ, hO, hyO, hsmall⟩ := large_centre_neighbourhood_of_nonhorizontal y hy
  obtain ⟨Q⟩ := PointProduct.exists_product hu hρ hρ' (fun i : O ↦ i.val.basePoint)
  let V := largeTestOfMap U Q.obj Q.eval
  let p : U.toTestOverX ⟶ V.toTestOverX := Q.eval
  let _ := p.hom.toRingHom.toAlgebra
  obtain ⟨W, hW⟩ := large_product_integralLocal Q v hδ (fun i ↦ hsmall i.val i.property)
  obtain ⟨W', hW'⟩ := large_integral_to_local (U := V) v W hW
  have hV : LargeGenericTest.ofLocal W' = V := large_eq_of_base_eq hW'
  have hex : ∃ k : (Z.alg V).obj ≃ₐ[V.test.carrier] (Y.alg V).obj, D.AgreesOn V k :=
    hV ▸ hlocal v.w W'
  obtain ⟨k, hk⟩ := hex
  have hcl := large_graph_pullback_clopen D rep p hρ hρ' k hk
  let I := V.test.carrier ⊗[U.test.carrier] rep.alg.obj
  have hunit : IsUnit (V.pt.coord 1) := congrArg (fun p ↦ p.coord 1) Q.eval.map_pt ▸ hu.map Q.eval.hom.toRingHom
  have : CompactSpace (RankOneSpectrum V.test (V.pt.coord 1) ρ) :=
    RankOneSpectrum.compactSpace_rankOneSpectrum
      (Huber.isPseudoUniformizer_iff.mpr ⟨hunit, V.pt.isTopologicallyNilpotent 1⟩) hρ hρ'
  have : CompactSpace (RankOneSpectrumOver V.test (V.pt.coord 1) ρ I) := Torsion.compactSpace_spectrumOver
  have : T2Space (RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj) := by
    let ev : RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj → rep.alg.obj → ℝ := fun x a ↦ x.seminorm a
    have hi : Topology.IsInducing ev := ⟨rfl⟩
    have hinj : Function.Injective ev := fun x y h ↦ RankOneSpectrumOver.ext (DFunLike.coe_injective h)
    exact (⟨hi, hinj⟩ : Topology.IsEmbedding ev).t2Space
  have hcov : O ⊆ Set.range (large_spectrumPull p rep.alg.obj (ρ := ρ)) := by
    intro z hz
    let i : O := ⟨z, hz⟩
    obtain ⟨x, hx, _⟩ := large_spectrumLift p rep.alg.obj hρ hρ' i.val (Q.proj i) (Q.eval_proj i)
    exact ⟨x, hx⟩
  obtain ⟨hopen, hopen'⟩ := large_open_on_image (large_spectrumPull_continuous p rep.alg.obj) hO hcov hcl
  by_cases hy' : y ∈ large_graph D U rep hρ hρ'
  · exact ⟨O ∩ large_graph D U rep hρ hρ', hopen, ⟨hyO, hy'⟩, fun z hz ↦ ⟨fun _ ↦ hy', fun _ ↦ hz.2⟩⟩
  · exact ⟨O \ large_graph D U rep hρ hρ', hopen', ⟨hyO, hy'⟩,
      fun z hz ↦ ⟨fun h ↦ (hz.2 h).elim, fun h ↦ (hy' h).elim⟩⟩

/-- Paper: Complete IV.1.5.1, p. 389. For a family of horizontal points,
the bounded product factors through the horizontal test. The equality
locus with the horizontal section is clopen and is preserved by ultralimits. -/
private theorem large_graph_horizontal_limit {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1))
    (rep : LargeIsoRepresentation Y Z U) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    {ι : Type u} (z : ι → RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj)
    (hz : ∀ i, IsHorizontal (z i).basePoint) (l : Ultrafilter ι) :
    ∃ y, Tendsto z l.toFilter (nhds y) ∧ IsHorizontal y.basePoint ∧
      (y ∈ large_graph D U rep hρ hρ' ↔ ∀ᶠ i in l.toFilter, z i ∈ large_graph D U rep hρ hρ') := by
  obtain ⟨Q⟩ := PointProduct.exists_product hu hρ hρ' (fun i ↦ (z i).basePoint)
  let V := largeTestOfMap U Q.obj Q.eval
  let p : U.toTestOverX ⟶ V.toTestOverX := Q.eval
  let _ := p.hom.toRingHom.toAlgebra
  obtain ⟨θ⟩ := Q.horizontal hz
  let k := large_baseIso (U := LargeGenericTest.horizontal M) (V := V) θ (large_horizontalValue e)
  have hk := large_horizontal_agrees D (V := V) θ
  let s := (rep.points p).symm k
  have hs : rep.points p s = k := (rep.points p).apply_symm_apply k
  let I := V.test.carrier ⊗[U.test.carrier] rep.alg.obj
  let d := large_graph_idempotent rep p s
  let A := {y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ I | y.seminorm d = 1}
  have hc : IsClopen A := large_graph_idem_clopen rep p s
  have hmem (y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ I) :
      large_spectrumPull p rep.alg.obj y ∈ large_graph D U rep hρ hρ' ↔ y ∈ A := by
    refine large_graph_baseChange_criterion D rep p hρ hρ' s y ?_
    have he : large_baseIso (V := largeResidueTest V y.basePoint hρ hρ')
        (V.toTestOverX.toRankOne y.basePoint hρ hρ') k =
      D.iso (largeResidueTest V y.basePoint hρ hρ')
        (V.toTestOverX.atRankOne_isFieldTest y.basePoint hρ hρ') := by
      apply large_iso_ext (V.toTestOverX.toRankOne y.basePoint hρ hρ')
      intro r
      exact (large_baseIso_apply _ k r).trans
        (hk _ (V.toTestOverX.atRankOne_isFieldTest y.basePoint hρ hρ') _ r)
    exact (congrArg (large_baseIso (V := largeResidueTest V y.basePoint hρ hρ')
      (V.toTestOverX.toRankOne y.basePoint hρ hρ')) hs).trans he
  obtain ⟨w, y, hw, _, hy, _⟩ := large_product_lift_limit rep.alg.obj z Q l
  let y' := large_spectrumPull p rep.alg.obj y
  have hy' : Tendsto z l.toFilter (nhds y') :=
    (((large_spectrumPull_continuous p rep.alg.obj).tendsto y).comp hy).congr hw
  refine ⟨y', hy', ?_, (hmem y).trans ?_⟩
  · intro b hb
    have he : Continuous (fun t : RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj ↦
        t.basePoint.seminorm (U.test.algebraMapB b)) :=
      (continuous_apply (algebraMap U.test.carrier rep.alg.obj (U.test.algebraMapB b))).comp continuous_induced_dom
    exact tendsto_nhds_unique ((he.tendsto y').comp hy') (tendsto_const_nhds.congr fun i ↦ (hz i b hb).symm)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [hy.eventually (hc.isOpen.mem_nhds h)] with i hi
      exact (hw i) ▸ (hmem (w i)).mpr hi
    · apply hc.isClosed.mem_of_tendsto hy
      exact h.mono fun i hi ↦ (hmem (w i)).mp ((hw i).symm ▸ hi)

private theorem large_baseIso_descend_agreement {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) {S V W W' : LargeGenericTest M}
    (t : S.toTestOverX ⟶ V.toTestOverX) (v : V.toTestOverX ⟶ W.toTestOverX)
    (w : W.toTestOverX ⟶ W'.toTestOverX) (hW : RankOneFieldTest W.toTestOverX)
    (hW' : RankOneFieldTest W'.toTestOverX) (hw : Function.Injective w.hom.toRingHom)
    (k : (Z.alg S).obj ≃ₐ[S.test.carrier] (Y.alg S).obj)
    (h : large_baseIso ((t ≫ v) ≫ w) k = D.iso W' hW') :
    large_baseIso v (large_baseIso t k) = D.iso W hW := by
  apply large_baseIso_injective w hw
  have he : large_baseIso w (D.iso W hW) = D.iso W' hW' := by
    apply large_iso_ext w
    intro r
    exact (large_baseIso_apply w _ r).trans (D.naturality hW hW' w r)
  exact (congrArg (large_baseIso w) (large_baseIso_comp t v k)).trans
    ((large_baseIso_comp (t ≫ v) w k).trans (h.trans he.symm))

private theorem large_baseIso_boundary_agreement {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) {S V W : LargeGenericTest M}
    (t : S.toTestOverX ⟶ V.toTestOverX) (v : V.toTestOverX ⟶ W.toTestOverX)
    (π : S.toTestOverX ⟶ (LargeGenericTest.horizontal M).toTestOverX)
    (θ : (LargeGenericTest.horizontal M).toTestOverX ⟶ W.toTestOverX)
    (hpath : t ≫ v = π ≫ θ) (hW : RankOneFieldTest W.toTestOverX)
    (k : (Z.alg S).obj ≃ₐ[S.test.carrier] (Y.alg S).obj)
    (hk : large_baseIso π k = large_horizontalValue e) :
    large_baseIso v (large_baseIso t k) = D.iso W hW := by
  have h : large_baseIso θ (large_horizontalValue e) = D.iso W hW := by
    apply large_iso_ext (U := LargeGenericTest.horizontal M) θ
    intro r
    exact (large_baseIso_apply _ _ r).trans (D.horizontal W hW θ r)
  exact (large_baseIso_comp t v k).trans
    ((congrArg (fun m ↦ large_baseIso (U := S) (V := W) m k) hpath).trans
      ((large_baseIso_comp π θ k).symm.trans ((congrArg (large_baseIso θ) hk).trans h)))

private theorem large_graph_tail_limit {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1))
    (rep : LargeIsoRepresentation Y Z U) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : ℕ → RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj)
    (A : AdmissibleFamily M ρ)
    (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
    (φ : ∀ i, A.member i ⟶ U.toTestOverX.atRankOne (z i).basePoint hρ hρ')
    (k : (Z.alg (largeFamilyTest A hA)).obj ≃ₐ[(largeFamilyTest A hA).test.carrier]
      (Y.alg (largeFamilyTest A hA)).obj)
    (hk : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom A) k =
      large_horizontalValue e)
    (hi : ∀ i, large_baseIso (V := largeResidueTest U (z i).basePoint hρ hρ') (familyTestProjHom A i ≫ φ i) k =
      D.iso (largeResidueTest U (z i).basePoint hρ hρ')
        (U.toTestOverX.atRankOne_isFieldTest (z i).basePoint hρ hρ'))
    (l : Ultrafilter ℕ) (hl : l.toFilter ≤ cofinite) :
    ∃ y, Tendsto z l.toFilter (nhds y) ∧
      (y ∈ large_graph D U rep hρ hρ' ↔ ∀ᶠ i in l.toFilter, z i ∈ large_graph D U rep hρ hρ') := by
  obtain ⟨Q⟩ := PointProduct.exists_product hu hρ hρ' (fun i ↦ (z i).basePoint)
  let V := largeTestOfMap U Q.obj Q.eval
  let S := largeFamilyTest A hA
  let p : U.toTestOverX ⟶ V.toTestOverX := Q.eval
  let _ := p.hom.toRingHom.toAlgebra
  obtain ⟨incl, hproj⟩ := large_prod_lift A Q φ
  let t : S.toTestOverX ⟶ V.toTestOverX := incl
  let kV := large_baseIso t k
  let s := (rep.points p).symm kV
  have hs : rep.points p s = kV := (rep.points p).apply_symm_apply kV
  have hcoordinate (i : ℕ) :
      large_baseIso (V := largeResidueTest V (Q.point (pure i)) hρ hρ')
        (V.toTestOverX.toRankOne (Q.point (pure i)) hρ hρ') kV =
        D.iso (largeResidueTest V (Q.point (pure i)) hρ hρ')
          (V.toTestOverX.atRankOne_isFieldTest (Q.point (pure i)) hρ hρ') := by
    let q := Q.point (pure i)
    let W := largeResidueTest V q hρ hρ'
    let W' := largeResidueTest U (z i).basePoint hρ hρ'
    let v : V.toTestOverX ⟶ W.toTestOverX := V.toTestOverX.toRankOne q hρ hρ'
    obtain ⟨ψ, hψ, hι⟩ := large_product_coordinate_factor Q i
    let w : W.toTestOverX ⟶ W'.toTestOverX := ψ
    have hcomp : (t ≫ v) ≫ w = familyTestProjHom A i ≫ φ i :=
      (Category.assoc t v w).trans ((congrArg (fun m ↦ t ≫ m) hψ).trans (hproj i).symm)
    exact large_baseIso_descend_agreement D t v w _ _ hι k
      ((congrArg (fun m ↦ large_baseIso (U := S) (V := W') m k) hcomp).trans (hi i))
  have hlimit : large_baseIso (V := largeResidueTest V (Q.point l) hρ hρ')
      (V.toTestOverX.toRankOne (Q.point l) hρ hρ') kV =
      D.iso (largeResidueTest V (Q.point l) hρ hρ')
        (V.toTestOverX.atRankOne_isFieldTest (Q.point l) hρ hρ') := by
    let W := largeResidueTest V (Q.point l) hρ hρ'
    let v : V.toTestOverX ⟶ W.toTestOverX := V.toTestOverX.toRankOne (Q.point l) hρ hρ'
    let T := LargeGenericTest.horizontal M
    let π : S.toTestOverX ⟶ T.toTestOverX := familyTestToHorizontalHom A
    obtain ⟨θ, hθ⟩ := large_free_boundary A Q incl φ hproj l hl
    exact large_baseIso_boundary_agreement D t v π θ hθ _ k hk
  let I := V.test.carrier ⊗[U.test.carrier] rep.alg.obj
  let d := large_graph_idempotent rep p s
  let C := {y : RankOneSpectrumOver V.test (V.pt.coord 1) ρ I | y.seminorm d = 1}
  have hc : IsClopen C := large_graph_idem_clopen rep p s
  obtain ⟨w, y, hw, hq, hy, hyq⟩ := large_product_lift_limit rep.alg.obj z Q l
  have hmem (x : RankOneSpectrumOver V.test (V.pt.coord 1) ρ I)
      (hx : large_baseIso (V := largeResidueTest V x.basePoint hρ hρ')
        (V.toTestOverX.toRankOne x.basePoint hρ hρ') kV =
        D.iso (largeResidueTest V x.basePoint hρ hρ')
          (V.toTestOverX.atRankOne_isFieldTest x.basePoint hρ hρ')) :
      large_spectrumPull p rep.alg.obj x ∈ large_graph D U rep hρ hρ' ↔ x ∈ C :=
    large_graph_baseChange_criterion D rep p hρ hρ' s x
      ((congrArg (large_baseIso (V := largeResidueTest V x.basePoint hρ hρ')
        (V.toTestOverX.toRankOne x.basePoint hρ hρ')) hs).trans hx)
  have hmi (i : ℕ) : z i ∈ large_graph D U rep hρ hρ' ↔ w i ∈ C :=
    (congrArg (· ∈ large_graph D U rep hρ hρ') (hw i)).symm.to_iff.trans
      (hmem (w i) ((hq i).symm ▸ hcoordinate i))
  let y' := large_spectrumPull p rep.alg.obj y
  have hy' : Tendsto z l.toFilter (nhds y') :=
    (((large_spectrumPull_continuous p rep.alg.obj).tendsto y).comp hy).congr hw
  refine ⟨y', hy', (hmem y (hyq.symm ▸ hlimit)).trans ?_⟩
  exact ⟨fun h ↦ (hy.eventually (hc.isOpen.mem_nhds h)).mono fun i hi ↦ (hmi i).mpr hi,
    fun h ↦ hc.isClosed.mem_of_tendsto hy (h.mono fun i hi ↦ (hmi i).mp hi)⟩

/-- Paper: Complete IV.1.5.1, p. 389. For a sequence of nonhorizontal points
with constants tending to norm one, use the isomorphism over the family
tail and its horizontal boundary value at a free ultrafilter. -/
private theorem large_graph_family_limit {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e)
    (hfam : ∀ {ρ : ℝ} (A : AdmissibleFamily M ρ)
      (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
      (hfield : ∀ i, RankOneFieldTest (A.member i)), D.FamilyAgreement A hA hfield)
    (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1)) (rep : LargeIsoRepresentation Y Z U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (z : ℕ → RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj)
    (hz : ∀ i, ¬ IsHorizontal (z i).basePoint)
    (hc : ∀ b : 𝓞 H, b ≠ 0 → Tendsto (fun i ↦ (z i).basePoint.seminorm (U.test.algebraMapB b))
      cofinite (nhds 1)) (l : Ultrafilter ℕ) (hl : l.toFilter ≤ cofinite) :
    ∃ y, Tendsto z l.toFilter (nhds y) ∧
      (y ∈ large_graph D U rep hρ hρ' ↔ ∀ᶠ i in l.toFilter, z i ∈ large_graph D U rep hρ hρ') := by
  let X : Approach U.toTestOverX ρ := ⟨hρ, hρ', hu, fun i ↦ (z i).basePoint, hz, hc⟩
  let A := X.family
  have hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b) :=
    fun i ↦ (largeResidueTest U (z i).basePoint hρ hρ').inverts
  have hfield (i : ℕ) : RankOneFieldTest (A.member i) :=
    U.toTestOverX.atRankOne_isFieldTest (z i).basePoint hρ hρ'
  obtain ⟨N, k, hb, hi⟩ := hfam A hA hfield
  let Fam := A.tail N
  let hB := fun i ↦ hA (i + N)
  have hb' : large_baseIso (V := LargeGenericTest.horizontal M) (familyTestToHorizontalHom Fam) k =
      large_horizontalValue e := by
    apply large_iso_ext (U := largeFamilyTest Fam hB) (V := LargeGenericTest.horizontal M)
      (familyTestToHorizontalHom Fam)
    intro r
    exact (large_baseIso_apply _ k r).trans (hb r)
  let z' (i : ℕ) := z (i + N)
  let φ (i : ℕ) : Fam.member i ⟶ U.toTestOverX.atRankOne (z' i).basePoint hρ hρ' := 𝟙 _
  have hi' (i : ℕ) : large_baseIso (V := largeResidueTest U (z' i).basePoint hρ hρ')
      (familyTestProjHom Fam i ≫ φ i) k = D.iso (largeResidueTest U (z' i).basePoint hρ hρ')
        (U.toTestOverX.atRankOne_isFieldTest (z' i).basePoint hρ hρ') := by
    have h : familyTestProjHom Fam i ≫ φ i = familyTestProjHom Fam i := Category.comp_id _
    refine (congrArg (fun m ↦ large_baseIso (U := largeFamilyTest Fam hB)
      (V := largeResidueTest U (z' i).basePoint hρ hρ') m k) h).trans ?_
    apply large_iso_ext (U := largeFamilyTest Fam hB) (V := largeResidueTest U (z' i).basePoint hρ hρ')
      (familyTestProjHom Fam i)
    intro r
    exact (large_baseIso_apply _ k r).trans (hi i r)
  let l' := l.map (fun i ↦ i - N)
  have hl' : l'.toFilter ≤ cofinite := by
    rw [Ultrafilter.coe_map]
    exact (Nat.cofinite_eq_atTop ▸ tendsto_sub_atTop_nat N).mono_left hl
  have hlate : ∀ᶠ i in l.toFilter, N ≤ i := hl (Nat.cofinite_eq_atTop.symm ▸ eventually_ge_atTop N)
  have hmap : Filter.map (fun i ↦ i + N) l'.toFilter = l.toFilter := by
    rw [Ultrafilter.coe_map, Filter.map_map,
      Filter.map_congr (show (fun i ↦ i + N) ∘ (fun i ↦ i - N) =ᶠ[l.toFilter] id from
        hlate.mono fun i hi ↦ Nat.sub_add_cancel hi), Filter.map_id]
  obtain ⟨y, hy, hm⟩ := large_graph_tail_limit D U hu rep hρ hρ' z' Fam hB φ k hb' hi' l' hl'
  have hy' : Tendsto z (Filter.map (fun i ↦ i + N) l'.toFilter) (nhds y) := tendsto_map' hy
  refine ⟨y, hmap ▸ hy', hm.trans ?_⟩
  have he := (Filter.eventually_map (P := fun i ↦ z i ∈ large_graph D U rep hρ hρ')
    (m := fun i ↦ i + N) (f := l'.toFilter)).symm
  rw [hmap] at he
  exact he

private theorem large_graph_side_closed {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement)
    (hfam : ∀ {ρ : ℝ} (A : AdmissibleFamily M ρ)
      (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
      (hfield : ∀ i, RankOneFieldTest (A.member i)), D.FamilyAgreement A hA hfield)
    (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1)) (rep : LargeIsoRepresentation Y Z U)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (A : Set (RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj))
    (hA : A = large_graph D U rep hρ hρ' ∨ A = (large_graph D U rep hρ hρ')ᶜ) : IsClosed A := by
  classical
  let X := RankOneSpectrumOver U.test (U.pt.coord 1) ρ rep.alg.obj
  let G := large_graph D U rep hρ hρ'
  have : CompactSpace (RankOneSpectrum U.test (U.pt.coord 1) ρ) :=
    RankOneSpectrum.compactSpace_rankOneSpectrum
      (Huber.isPseudoUniformizer_iff.mpr ⟨hu, U.pt.isTopologicallyNilpotent 1⟩) hρ hρ'
  have : CompactSpace X := Torsion.compactSpace_spectrumOver
  have : T2Space X := by
    let ev : X → rep.alg.obj → ℝ := fun x a ↦ x.seminorm a
    have hi : Topology.IsInducing ev := ⟨rfl⟩
    have hinj : Function.Injective ev := fun x y h ↦ RankOneSpectrumOver.ext (DFunLike.coe_injective h)
    exact (⟨hi, hinj⟩ : Topology.IsEmbedding ev).t2Space
  have hmem {ι : Type u} (z : ι → X) (l : Ultrafilter ι) (y : X)
      (hm : y ∈ G ↔ ∀ᶠ i in l.toFilter, z i ∈ G) :
      (∀ i, z i ∈ A) → y ∈ A := by
    intro hz
    rcases hA with rfl | rfl
    · exact hm.mpr (Eventually.of_forall hz)
    · intro hy
      obtain ⟨i, hi⟩ := (hm.mp hy).exists
      exact hz i hi
  have hc : IsCompact {z : X | z ∈ A ∧ IsHorizontal z.basePoint} := by
    rw [isCompact_iff_compactSpace]
    refine ⟨isCompact_iff_ultrafilter_le_nhds'.mpr fun l _ ↦ ?_⟩
    obtain ⟨y, hy, hyh, hym⟩ := large_graph_horizontal_limit D U hu rep hρ hρ'
      Subtype.val (fun i ↦ i.2.2) l
    exact ⟨⟨y, hmem Subtype.val l y hym (fun i ↦ i.2.1), hyh⟩, Set.mem_univ _,
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hy⟩
  have : Countable H := Countable.of_moduleFinite (R := ℚ)
  have : Countable (𝓞 H) := (RingOfIntegers.coe_injective (K := H)).countable
  have : Nonempty {b : 𝓞 H // b ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨b, hb⟩ := exists_surjective_nat {b : 𝓞 H // b ≠ 0}
  let test (n : ℕ) (z : X) := z.basePoint.seminorm (U.test.algebraMapB (b n))
  have ht (n : ℕ) : Continuous (test n) :=
    (continuous_apply (algebraMap U.test.carrier rep.alg.obj (U.test.algebraMapB (b n)))).comp
      continuous_induced_dom
  have hh (z : X) : (∀ n, test n z = 1) ↔ IsHorizontal z.basePoint := by
    refine ⟨fun h a ha ↦ ?_, fun h n ↦ h (b n) (b n).property⟩
    obtain ⟨n, hn⟩ := hb ⟨a, ha⟩
    exact (congrArg (fun a : {a : 𝓞 H // a ≠ 0} ↦ z.basePoint.seminorm (U.test.algebraMapB a)) hn) ▸ h n
  apply closed_of_free_limits A test ht
  · have he : A ∩ {z | ∀ n, test n z = 1} = {z : X | z ∈ A ∧ IsHorizontal z.basePoint} :=
      Set.ext fun z ↦ and_congr_right' (hh z)
    exact he.symm ▸ hc
  · intro y hy hv
    by_contra hn
    have hnh : ¬ IsHorizontal y.basePoint := fun h ↦ by
      obtain ⟨n, hn⟩ := hv
      exact hn ((hh y).mpr h n)
    obtain ⟨V, hV, hyV, hVU⟩ := large_graph_local D hlocal U hu rep hρ hρ' y hnh
    obtain ⟨z, hzV, hzA⟩ := mem_closure_iff_nhds.mp hy V (hV.mem_nhds hyV)
    apply hn
    rcases hA with rfl | rfl
    · exact (hVU z hzV).mp hzA
    · exact fun hy' ↦ hzA ((hVU z hzV).mpr hy')
  · intro z hz hv hc l hl
    have hnh (i : ℕ) : ¬ IsHorizontal (z i).basePoint := fun h ↦ by
      obtain ⟨n, hn⟩ := hv i
      exact hn ((hh (z i)).mpr h n)
    have hconst (a : 𝓞 H) (ha : a ≠ 0) :
        Tendsto (fun i ↦ (z i).basePoint.seminorm (U.test.algebraMapB a)) cofinite (nhds 1) := by
      obtain ⟨n, hn⟩ := hb ⟨a, ha⟩
      exact (hc n).congr fun i ↦ congrArg (fun a : {a : 𝓞 H // a ≠ 0} ↦
        (z i).basePoint.seminorm (U.test.algebraMapB a)) hn
    obtain ⟨y, hy, hm⟩ := large_graph_family_limit D hfam U hu rep hρ hρ' z hnh hconst l hl
    refine ⟨y, ?_, hy⟩
    rcases hA with rfl | rfl
    · exact hm.mpr (Eventually.of_forall hz)
    · intro hy'
      obtain ⟨i, hi⟩ := (hm.mp hy').exists
      exact hz i hi

end LargeGraphClosedness

/-- Paper: Complete IV.1.5.1, p. 389, as used in Corollary IV.1.5.2.1.
The graph of the prescribed rank-one section of the isomorphism scheme
is clopen on every test with unit first coordinate. This is the
local-to-global graph argument using the mixed-only family comparisons. -/
theorem largeFieldComparison_graph_clopen {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement)
    (hfam : ∀ {ρ : ℝ} (A : AdmissibleFamily M ρ)
      (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
      (hfield : ∀ i, RankOneFieldTest (A.member i)), D.FamilyAgreement A hA hfield)
    (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1))
    (rep : LargeIsoRepresentation Y Z U) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    IsClopen (RankOneSpectrum.sectionGraph (fun x : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦
      rep.prescribedPoint D x hρ hρ')) := by
  exact ⟨large_graph_side_closed D hlocal hfam U hu rep hρ hρ' _ (Or.inl rfl),
    isClosed_compl_iff.mp (large_graph_side_closed D hlocal hfam U hu rep hρ hρ' _ (Or.inr rfl))⟩

private theorem large_lid_pull {Y : LargeGenericCover M} {U V : LargeGenericTest M}
    (φ : U.toTestOverX ⟶ V.toTestOverX)
    (w : U.test.carrier ⊗[U.test.carrier] (Y.alg U).obj) :
    letI := φ.hom.toRingHom.toAlgebra
    Y.pull φ (Algebra.TensorProduct.lid U.test.carrier (Y.alg U).obj w) =
      baseChangeHom M φ (Y.pull φ) (Y.over φ)
        (Algebra.TensorProduct.map (Algebra.ofId U.test.carrier V.test.carrier)
          (AlgHom.id U.test.carrier (Y.alg U).obj) w) := by
  let := φ.hom.toRingHom.toAlgebra
  induction w using TensorProduct.inductionOn with
  | tmul a r =>
    rw [Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_mul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, large_pull_tmul]
    exact congrArg (· * Y.pull φ r) (RingHom.congr_fun (Y.over φ) a)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem large_unitIso_residue {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1))
    (rep : LargeIsoRepresentation Y Z U) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hg : IsClopen (RankOneSpectrum.sectionGraph (fun x : RankOneSpectrum U.test (U.pt.coord 1) ρ ↦
      rep.prescribedPoint D x hρ hρ'))) :
    ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj,
      ∀ (x : RankOneSpectrum U.test (U.pt.coord 1) ρ) (r : (Z.alg U).obj),
        let V := largeResidueTest U x hρ hρ'
        let φ : U.toTestOverX ⟶ V.toTestOverX := U.toTestOverX.toRankOne x hρ hρ'
        Y.pull φ (k r) =
          D.iso V (U.toTestOverX.atRankOne_isFieldTest x hρ hρ') (Z.pull φ r) := by
  obtain ⟨s, hs, _⟩ := RankOneSpectrum.existsUnique_section_of_isClopen_graph
    (S := U.test) (Huber.isPseudoUniformizer_iff.mpr ⟨hu, U.pt.isTopologicallyNilpotent 1⟩)
    hρ hρ' (fun x ↦ rep.prescribedPoint D x hρ hρ') hg
  let L := Algebra.TensorProduct.lid U.test.carrier (Z.alg U).obj
  let R := Algebra.TensorProduct.lid U.test.carrier (Y.alg U).obj
  let k := L.symm.trans ((rep.classify U.test.carrier s).trans R)
  refine ⟨k, fun x r ↦ ?_⟩
  dsimp only
  let V := largeResidueTest U x hρ hρ'
  let φ : U.toTestOverX ⟶ V.toTestOverX := U.toTestOverX.toRankOne x hρ hρ'
  let := φ.hom.toRingHom.toAlgebra
  let p := Algebra.ofId U.test.carrier V.test.carrier
  have he : p.comp s = (rep.points (V := V) φ).symm
      (D.iso V (U.toTestOverX.atRankOne_isFieldTest x hρ hρ')) := by
    apply AlgHom.ext
    intro a
    exact (RingHom.congr_fun (x.residueFieldTestHom_toRingHom hρ hρ') (s a)).trans
      ((hs x a).trans (rep.prescribedPoint_apply D x hρ hρ' a))
  have hp := rep.points_apply_pull (V := V) φ (p.comp s) r
  have hq := congrArg (fun z ↦ z (Z.pull φ r)) ((congrArg (rep.points φ) he).trans
    ((rep.points φ).apply_symm_apply _))
  have hk : k r = R (rep.classify U.test.carrier s (1 ⊗ₜ[U.test.carrier] r)) := rfl
  exact (congrArg (Y.pull φ) hk).trans
    ((large_lid_pull φ _).trans
      ((congrArg (baseChangeHom M φ (Y.pull φ) (Y.over φ)) (rep.natural p s r)).trans
        (hp.symm.trans hq)))

private theorem large_fieldTest_factor {U V : TestOverX M} (φ : U ⟶ V)
    (hV : RankOneFieldTest V) (hu : IsUnit (U.pt.coord 1)) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (z : RankOneSpectrum V.test (φ.hom.toRingHom (U.pt.coord 1)) ρ)
      (x : RankOneSpectrum U.test (U.pt.coord 1) ρ)
      (ψ : U.atRankOne x hρ hρ' ⟶ V.atRankOne z hρ hρ'),
      U.toRankOne x hρ hρ' ≫ ψ = φ ≫ V.toRankOne z hρ hρ' := by
  let _ := hV.1.toField
  let t := φ.hom.toRingHom (U.pt.coord 1)
  have ht : IsUnit t := hu.map φ.hom.toRingHom
  have htn : IsTopologicallyNilpotent t :=
    (U.pt.isTopologicallyNilpotent 1).map φ.hom.continuous_toRingHom
  have hn : Nonempty (RankOneSpectrum V.test t ρ) := by
    by_contra! he
    have hz := (normalizedSpectralNorm_spec V.test t ht htn ρ hρ hρ').2.2.2.2.2.2.1 1
    exact one_ne_zero (hz.mp (by rw [normalizedSpectralNorm, Set.range_eq_empty, Real.sSup_empty]))
  obtain ⟨z⟩ := hn
  let x : RankOneSpectrum U.test (U.pt.coord 1) ρ :=
    { seminorm :=
        { toFun := fun a ↦ z.seminorm (φ.hom.toRingHom a)
          map_zero' := by rw [map_zero, map_zero]
          add_le' := fun a b ↦ by rw [map_add]; exact map_add_le_add _ _ _
          neg' := fun a ↦ by rw [map_neg]; exact map_neg_eq_map _ _
          map_one' := by rw [map_one, map_one]
          map_mul' := fun a b ↦ by rw [map_mul, map_mul] }
      continuous_seminorm := z.continuous_seminorm.comp φ.hom.continuous_toRingHom
      le_one_on_plus := fun a ha ↦ z.le_one_on_plus _ (φ.hom.map_mem_plus a ha)
      normalized := z.normalized }
  obtain ⟨j, hj, hcomp⟩ := Torsion.extendResidue x (z.residueMap.comp φ.hom.toRingHom)
    (fun a ↦ z.norm_residueMap (φ.hom.toRingHom a))
  have hjnorm (a : x.CompletedResidueField) : ‖j a‖ = ‖a‖ := by
    simpa only [map_zero, dist_zero_right] using hj.dist_eq a 0
  let ψ : (U.atRankOne x hρ hρ').test ⟶ (V.atRankOne z hρ hρ').test :=
    { toRingHom := j
      continuous_toRingHom := hj.continuous
      map_mem_plus := fun a ha ↦ (hjnorm a).trans_le ha
      commutes := RingHom.ext fun b ↦ (hcomp (U.test.algebraMapB b)).trans
          (congrArg z.residueMap (RingHom.congr_fun φ.hom.commutes b)) }
  have hψ : (U.toRankOne x hρ hρ').hom ≫ ψ = φ.hom ≫ (V.toRankOne z hρ hρ').hom := by
    apply UniformTateTest.Hom.ext
    show j.comp (x.residueFieldTestHom hρ hρ').toRingHom =
      (z.residueFieldTestHom hρ hρ').toRingHom.comp φ.hom.toRingHom
    rw [x.residueFieldTestHom_toRingHom, z.residueFieldTestHom_toRingHom]
    exact RingHom.ext hcomp
  refine ⟨z, x, ⟨ψ, ?_⟩, TestOverX.Hom.ext hψ⟩
  calc
    _ = U.pt.map ((U.toRankOne x hρ hρ').hom ≫ ψ) := (PuncturedTowerPoint.map_comp _ _ _).symm
    _ = U.pt.map (φ.hom ≫ (V.toRankOne z hρ hρ').hom) := congrArg (U.pt.map ·) hψ
    _ = _ := by rw [PuncturedTowerPoint.map_comp, φ.map_pt]; rfl

/-- Paper: Complete IV.1.5.1, p. 389. The graph criterion produces the
isomorphism on a test with unit first coordinate. -/
theorem largeFieldComparison_unitIso {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e) (hlocal : D.LocalAgreement)
    (hfam : ∀ {ρ : ℝ} (A : AdmissibleFamily M ρ)
      (hA : ∀ i b, b ≠ 0 → IsUnit ((A.member i).test.algebraMapB b))
      (hfield : ∀ i, RankOneFieldTest (A.member i)), D.FamilyAgreement A hA hfield)
    (U : LargeGenericTest M) (hu : IsUnit (U.pt.coord 1)) :
    ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj, D.AgreesOn U k := by
  obtain ⟨rep⟩ := large_isoRepresentation_nonempty Y Z U
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨k, hk⟩ := large_unitIso_residue D U hu rep h₀ h₁
    (largeFieldComparison_graph_clopen D hlocal hfam U hu rep h₀ h₁)
  refine ⟨k, ?_⟩
  intro V hV φ r
  obtain ⟨z, x, ψ, hψ⟩ := large_fieldTest_factor φ hV hu h₀ h₁
  let _ := hV.1.toField
  let W := largeResidueTest V z h₀ h₁
  let W' := largeResidueTest U x h₀ h₁
  let ξ : V.toTestOverX ⟶ W.toTestOverX := V.toTestOverX.toRankOne z h₀ h₁
  let η : U.toTestOverX ⟶ W'.toTestOverX := U.toTestOverX.toRankOne x h₀ h₁
  have hξ : Function.Injective ξ.hom.toRingHom := by
    rw [show ξ.hom.toRingHom = z.residueMap from z.residueFieldTestHom_toRingHom h₀ h₁]
    exact RingHom.injective z.residueMap
  have hW := V.toTestOverX.atRankOne_isFieldTest z h₀ h₁
  have hW' := U.toTestOverX.atRankOne_isFieldTest x h₀ h₁
  apply large_pull_injective Y ξ hξ
  calc
    Y.pull ξ (Y.pull φ (k r)) = Y.pull (φ ≫ ξ) (k r) :=
      (RingHom.congr_fun (Y.pull_comp φ ξ) _).symm
    _ = Y.pull (U := U) (V := W) (η ≫ ψ) (k r) := congrArg (fun χ ↦ Y.pull (U := U) (V := W) χ (k r)) hψ.symm
    _ = Y.pull (U := W') (V := W) ψ (Y.pull η (k r)) := RingHom.congr_fun (Y.pull_comp (U := U) (V := W') (W := W) η ψ) _
    _ = Y.pull (U := W') (V := W) ψ (D.iso W' hW' (Z.pull η r)) :=
      congrArg (Y.pull (U := W') (V := W) ψ) (hk x r)
    _ = D.iso W hW (Z.pull (U := W') (V := W) ψ (Z.pull η r)) := D.naturality (U := W') (V := W) hW' hW ψ _
    _ = D.iso W hW (Z.pull (U := U) (V := W) (η ≫ ψ) r) :=
      congrArg (D.iso W hW) (RingHom.congr_fun (Z.pull_comp (U := U) (V := W') (W := W) η ψ) r).symm
    _ = D.iso W hW (Z.pull (φ ≫ ξ) r) :=
      congrArg (fun χ ↦ D.iso W hW (Z.pull (U := U) (V := W) χ r)) hψ
    _ = D.iso W hW (Z.pull ξ (Z.pull φ r)) :=
      congrArg (D.iso W hW) (RingHom.congr_fun (Z.pull_comp φ ξ) r)
    _ = Y.pull ξ (D.iso V hV (Z.pull φ r)) := (D.naturality hV hW ξ _).symm

private theorem large_comparison_testIso {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e)
    (hunit : ∀ (U : LargeGenericTest M), IsUnit (U.pt.coord 1) →
      ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj, D.AgreesOn U k)
    (U : LargeGenericTest M) :
    ∃! k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj, D.AgreesOn U k := by
  obtain ⟨n, a, _, hn, hc⟩ := unit_translate U.toTestOverX
  let V := U.scalar a
  have hu : IsUnit (V.pt.coord 1) := hc ▸ hn
  obtain ⟨k, hk⟩ := hunit V hu
  let l : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj :=
    (Z.act a U).symm.trans (k.trans (Y.act a U))
  have hl : D.AgreesOn U l := by
    intro W hW φ r
    obtain ⟨s, rfl⟩ := (Z.act a U).surjective r
    have hls : l (Z.act a U s) = Y.act a U (k s) :=
      congrArg (fun r ↦ Y.act a U (k r)) ((Z.act a U).symm_apply_apply s)
    calc
      Y.pull φ (l (Z.act a U s)) = Y.pull φ (Y.act a U (k s)) := congrArg (Y.pull φ) hls
      _ = Y.act a W (Y.pull (U := V) (V := W.scalar a) (scalarEndoMap M a φ) (k s)) :=
        (Y.natural a φ (k s)).symm
      _ = Y.act a W (D.iso (W.scalar a) hW
          (Z.pull (U := V) (V := W.scalar a) (scalarEndoMap M a φ) s)) :=
        congrArg (Y.act a W) (hk (W.scalar a) hW (scalarEndoMap M a φ) s)
      _ = D.iso W hW (Z.act a W
          (Z.pull (U := V) (V := W.scalar a) (scalarEndoMap M a φ) s)) :=
        D.equivariant W hW a _
      _ = D.iso W hW (Z.pull φ (Z.act a U s)) := congrArg (D.iso W hW) (Z.natural a φ s)
  refine ⟨l, hl, fun k' hk' ↦ AlgEquiv.ext fun r ↦ ?_⟩
  exact large_pull_separates Y U fun W hW φ ↦ (hk' W hW φ r).trans (hl W hW φ r).symm

private theorem large_comparison_globalIso {Y Z : LargeGenericCover M}
    {e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z}
    (D : LargeFieldComparison e)
    (hunit : ∀ (U : LargeGenericTest M), IsUnit (U.pt.coord 1) →
      ∃ k : (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj, D.AgreesOn U k) :
    ∃ i : Y ≅ Z, (restrictLargeToHorizontal M).map i.hom = e.hom := by
  let G (U : LargeGenericTest M) := (large_comparison_testIso D hunit U).exists.choose
  have hG (U : LargeGenericTest M) : D.AgreesOn U (G U) :=
    (large_comparison_testIso D hunit U).exists.choose_spec
  let f : Y ⟶ Z :=
    { app := fun U ↦ (G U).toAlgHom
      naturality := fun {U V} φ r ↦ by
        apply large_pull_separates Y V
        intro W hW ψ
        calc
          Y.pull ψ (G V (Z.pull φ r)) = D.iso W hW (Z.pull ψ (Z.pull φ r)) :=
            hG V W hW ψ _
          _ = D.iso W hW (Z.pull (φ ≫ ψ) r) :=
            congrArg (D.iso W hW) (RingHom.congr_fun (Z.pull_comp φ ψ) r).symm
          _ = Y.pull (φ ≫ ψ) (G U r) := (hG U W hW (φ ≫ ψ) r).symm
          _ = Y.pull ψ (Y.pull φ (G U r)) := RingHom.congr_fun (Y.pull_comp φ ψ) _
      comm := fun a U r ↦ by
        apply large_pull_separates Y U
        intro W hW ψ
        calc
          Y.pull ψ (Y.act a U (G (U.scalar a) r)) =
              Y.act a W (Y.pull (scalarEndoMap M a ψ) (G (U.scalar a) r)) :=
            (Y.natural a ψ _).symm
          _ = Y.act a W (D.iso (W.scalar a) hW (Z.pull (scalarEndoMap M a ψ) r)) :=
            congrArg (Y.act a W) (hG (U.scalar a) (W.scalar a) hW (scalarEndoMap M a ψ) r)
          _ = D.iso W hW (Z.act a W (Z.pull (scalarEndoMap M a ψ) r)) :=
            D.equivariant W hW a _
          _ = D.iso W hW (Z.pull ψ (Z.act a U r)) := congrArg (D.iso W hW) (Z.natural a ψ r)
          _ = Y.pull ψ (G U (Z.act a U r)) := (hG U W hW ψ _).symm }
  let g' : Z ⟶ Y :=
    { app := fun U ↦ (G U).symm.toAlgHom
      naturality := fun {U V} φ r ↦ by
        apply (G V).injective
        exact ((G V).apply_symm_apply _).trans
          ((congrArg (Y.pull φ) ((G U).apply_symm_apply r)).symm.trans
            (f.naturality φ ((G U).symm r)).symm)
      comm := fun a U r ↦ by
        apply (G U).injective
        exact (f.comm a U ((G (U.scalar a)).symm r)).symm.trans
          ((congrArg (Y.act a U) ((G (U.scalar a)).apply_symm_apply r)).trans
            ((G U).apply_symm_apply _).symm) }
  refine ⟨⟨f, g', ?_, ?_⟩, ?_⟩
  · exact LargeGenericCover.Hom.ext (funext fun U ↦ AlgHom.ext (G U).apply_symm_apply)
  · exact LargeGenericCover.Hom.ext (funext fun U ↦ AlgHom.ext (G U).symm_apply_apply)
  · apply EquivariantHorizontalCover.Hom.ext
    apply AlgHom.ext
    intro r
    let T := LargeGenericTest.horizontal M
    exact large_pull_separates Y T fun W hW φ ↦
      (hG T W hW φ r).trans (D.horizontal W hW φ r).symm

private theorem large_horizontal_iso_extends {Y Z : LargeGenericCover M}
    (e : (restrictLargeToHorizontal M).obj Y ≅ (restrictLargeToHorizontal M).obj Z) :
    ∃ i : Y ≅ Z, (restrictLargeToHorizontal M).map i.hom = e.hom := by
  obtain ⟨D, hlocal, hiter⟩ := largeFieldComparison_exists e
  exact large_comparison_globalIso D (largeFieldComparison_unitIso D hlocal
    (largeFieldComparison_familyAgreement D hlocal hiter))

private theorem largeCoefficientPullback_essSurj : (largeCoefficientPullback (M := M)).EssSurj := by
  let := horizontalPullback_isEquivalence c
  refine ⟨fun Y ↦ ?_⟩
  let R := restrictLargeToHorizontal M
  let P := (horizontalPullback c).objPreimage (R.obj Y)
  let e : R.obj Y ≅ R.obj ((largeCoefficientPullback (M := M)).obj P) :=
    ((horizontalPullback c).objObjPreimageIso (R.obj Y)).symm ≪≫ large_horizontalIso (M := M) P
  obtain ⟨i, _⟩ := large_horizontal_iso_extends e
  exact ⟨P, ⟨i.symm⟩⟩

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. Every equivariant
horizontal cover is the restriction of the coefficient pullback to the
larger locus. -/
theorem restrictLargeToHorizontal_essSurj (M : IntegralModel c) :
    (restrictLargeToHorizontal M).EssSurj := by
  let := horizontalPullback_isEquivalence c
  refine ⟨fun Y ↦ ?_⟩
  let P := (horizontalPullback c).objPreimage Y
  exact ⟨(largeCoefficientPullback (M := M)).obj P,
    ⟨(large_horizontalIso (M := M) P).symm ≪≫ (horizontalPullback c).objObjPreimageIso Y⟩⟩

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390, by IV.1.5.1.
Equality on the horizontal restriction detects equality of maps of
covers on the larger locus. -/
theorem restrictLargeToHorizontal_faithful (M : IntegralModel c) :
    (restrictLargeToHorizontal M).Faithful :=
  ⟨fun h ↦ large_maps_unique _ _ h⟩

/-- Paper: Complete Corollary IV.1.5.2.1, p. 390. Recover the coefficient
cover, use the mixed-only comparison and graph gluing, and transport
morphisms along the horizontal equivalence. -/
theorem restrictLargeToHorizontal_isEquivalence (M : IntegralModel c) :
    (restrictLargeToHorizontal M).IsEquivalence := by
  let K := largeCoefficientPullback (M := M)
  let R := restrictLargeToHorizontal M
  let : (horizontalPullback c).IsEquivalence := horizontalPullback_isEquivalence c
  let : (K ⋙ R).IsEquivalence := Functor.isEquivalence_of_iso (large_horizontalPullbackIso (M := M))
  let : R.Faithful := restrictLargeToHorizontal_faithful M
  let : K.EssSurj := largeCoefficientPullback_essSurj
  let : K.Faithful := Functor.Faithful.of_comp K R
  let : K.Full := Functor.Full.of_comp_faithful K R
  let : K.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact Functor.isEquivalence_of_comp_left K R

end
end Masullo.PartIV.Chapter1
