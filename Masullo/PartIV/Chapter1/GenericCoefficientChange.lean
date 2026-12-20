module

public import Masullo.PartIV.Chapter1.GeometricGenericAction
import Masullo.PartIV.Chapter1.GenericCoefficientChange_Imports

/-! Complete IV.1.2.4, p. 382. Coefficient extension and descent. -/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1

open Masullo.ADIII NumberField IsDedekindDomain TauCeti CategoryTheory Opposite FintypeCatDiscrete
open scoped nonZeroDivisors TensorProduct LaurentSeries

universe u

/-! ### IV.1.2.4: Change of coefficients and Corollary IV.1.2.4.1 (p. 382) -/

section CoefficientComparison

-- Evaluation identifies the sheets of a split cover, including the empty cover.
private theorem sheetEval_bijective (A B I : Type*) [Field A] [Field B] [Algebra A B]
    [Finite I] : Function.Bijective (fun i : I ↦ (Algebra.ofId A B).comp (Pi.evalAlgHom A _ i)) := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · intro i j h
    by_contra hij
    have he := DFunLike.congr_fun h (Function.update (0 : I → A) i 1)
    apply one_ne_zero (α := B)
    simpa only [AlgHom.comp_apply, Pi.evalAlgHom_apply, Function.update_self,
      Function.update_of_ne (Ne.symm hij), Pi.zero_apply, map_zero, map_one] using he
  · intro f
    let e (i : I) := Function.update (1 : I → A) i 0
    have he : ∏ i, e i = 0 := by
      funext j
      rw [Finset.prod_apply, Pi.zero_apply, Finset.prod_eq_zero (Finset.mem_univ j)]
      exact Function.update_self j 0 1
    have hf : ∏ i, f (e i) = 0 := by rw [← map_prod, he, map_zero]
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hf
    refine ⟨i, AlgHom.ext fun x ↦ ?_⟩
    let c := algebraMap A (I → A) (x i)
    have hx : e i * (x - c) = x - c := by
      funext j
      by_cases hj : j = i
      · subst j
        change e i i * (x i - x i) = x i - x i
        rw [sub_self, mul_zero]
      · change e i j * (x j - c j) = x j - c j
        simp only [e, Function.update_of_ne hj, Pi.one_apply, one_mul]
    have hx' := congrArg f hx
    rw [map_mul, hi, zero_mul, map_sub, f.commutes, eq_comm, sub_eq_zero] at hx'
    exact hx'.symm

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {K J : Type u} [Field K] [Field J] [Algebra F K] [Algebra F J]
    [Algebra K J] [IsScalarTower F K J]

-- Extend the equivariant ring map by scalars, then use naturality on geometric points.
private theorem extendCoverMap (E : EquivariantGenericCover F K) (C : EquivariantGenericCover F J)
    (u : E.alg.obj →+* C.alg.obj)
    (hu : ∀ x, u (algebraMap (HorizontalField K) _ x) =
      algebraMap (HorizontalField J) _ (HorizontalField.map (algebraMap K J) x))
    (ha : ∀ a x, C.act a (u x) = u (E.act a x)) :
    letI : Algebra (HorizontalField K) (HorizontalField J) :=
      (HorizontalField.map (algebraMap K J)).toAlgebra
    ∃ v : C ⟶ (genericCoverBaseChange F K J).obj E, ∀ x,
      v.toAlgHom (1 ⊗ₜ[HorizontalField K] x) = u x := by
  let _ := (HorizontalField.map (algebraMap K J)).toAlgebra
  let _ := ((algebraMap (HorizontalField J) C.alg.obj).comp
    (HorizontalField.map (algebraMap K J))).toAlgebra
  have : IsScalarTower (HorizontalField K) (HorizontalField J) C.alg.obj :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let w : E.alg.obj →ₐ[HorizontalField K] C.alg.obj := { u with commutes' := hu }
  let f := Algebra.TensorProduct.liftEquivRight (HorizontalField K) (HorizontalField J)
    E.alg.obj C.alg.obj w
  have hf (r x) : f (r ⊗ₜ[HorizontalField K] x) = algebraMap (HorizontalField J) C.alg.obj r * u x :=
    Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _
  refine ⟨⟨f, fun a x ↦ ?_⟩, fun x ↦ (hf 1 x).trans (by rw [map_one, one_mul])⟩
  change C.act a (f x) = f (genericBaseChangeAct F E a x)
  induction x using TensorProduct.inductionOn with
  | tmul r x => rw [genericBaseChangeAct_tmul, hf, hf, map_mul, C.act_algebraMap, ha]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

local notation "k" => AlgebraicClosure H
local notation "R" => HorizontalField (AlgebraicClosure H)

variable [Algebra K (AlgebraicClosure H)] [Algebra J (AlgebraicClosure H)]
    [IsScalarTower K J (AlgebraicClosure H)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

/-- A compatible pair of points evaluates the transported automorphism on the original
algebra by evaluating the new automorphism on its image in the second cover. -/
private theorem baseChange_eval (γ : Aut (genericFiberFunctor F H J Ω))
    (E : EquivariantGenericCover F K) (C : EquivariantGenericCover F J)
    (u : E.alg.obj →+* C.alg.obj)
    (hu : ∀ x, u (algebraMap (HorizontalField K) _ x) =
      algebraMap (HorizontalField J) _ (HorizontalField.map (algebraMap K J) x))
    (ha : ∀ a x, C.act a (u x) = u (E.act a x)) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap R Ω).comp (HorizontalField.map (algebraMap K k))).toAlgebra
    letI : Algebra (HorizontalField J) Ω :=
      ((algebraMap R Ω).comp (HorizontalField.map (algebraMap J k))).toAlgebra
    ∀ (φ : E.alg.obj →ₐ[HorizontalField K] Ω) (ψ : C.alg.obj →ₐ[HorizontalField J] Ω),
      (∀ x, ψ (u x) = φ x) → ∀ x,
        (show E.alg.obj →ₐ[HorizontalField K] Ω from
          (genericPiMap F H K J Ω γ).asIso.hom.app E φ) x =
        (show C.alg.obj →ₐ[HorizontalField J] Ω from γ.asIso.hom.app C ψ) (u x) := by
  let _ := (HorizontalField.map (algebraMap K J)).toAlgebra
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap K k))).toAlgebra
  let _ : Algebra (HorizontalField J) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap J k))).toAlgebra
  intro φ ψ h x
  obtain ⟨v, hv⟩ := extendCoverMap F E C u hu ha
  let α := genericFiberBaseChangeIso F H K J Ω
  let T := genericFiberFunctor F H J Ω
  have hφ : α.hom.app E φ = T.map v ψ := by
    refine (FintypeCat.equivEquivIso.symm (α.app E)).eq_symm_apply.mp ?_
    exact AlgHom.ext fun y ↦ ((congrArg ψ (hv y)).trans (h y)).symm
  let D := (genericCoverBaseChange F K J).obj E
  change (show D.alg.obj →ₐ[HorizontalField J] Ω from γ.asIso.hom.app D (α.hom.app E φ))
    (1 ⊗ₜ[HorizontalField K] x) = _
  rw [hφ]
  have hn := ConcreteCategory.congr_hom (γ.asIso.hom.naturality v) ψ
  exact (AlgHom.congr_fun hn (1 ⊗ₜ[HorizontalField K] x)).trans
    (congrArg (show C.alg.obj →ₐ[HorizontalField J] Ω from γ.asIso.hom.app C ψ) (hv x))

private theorem scale_coefficients (a : Fˣ) (x : HorizontalField K) :
    zScaleEquiv (Units.map (algebraMap F J).toMonoidHom a)
        (HorizontalField.map (algebraMap K J) x) =
      HorizontalField.map (algebraMap K J) (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a) x) := by
  have h : Units.map (algebraMap F J).toMonoidHom a =
      Units.map (algebraMap K J).toMonoidHom (Units.map (algebraMap F K).toMonoidHom a) :=
    Units.ext (IsScalarTower.algebraMap_apply F K J _)
  rw [h]
  apply (HorizontalField.toLaurentSeries J).injective
  ext n
  rw [zScaleEquiv_coeff]
  let i := algebraMap K J
  let b := Units.map (algebraMap F K).toMonoidHom a
  change ((Units.map i.toMonoidHom b ^ n : Jˣ) : J) *
      i ((HorizontalField.toLaurentSeries K x).coeff n) =
    i ((HorizontalField.toLaurentSeries K (zScaleEquiv b x)).coeff n)
  rw [zScaleEquiv_coeff, map_mul, ← map_zpow, Units.coe_map]
  rfl

-- The coefficient map on functions preserves evaluation at every quotient sheet.
private theorem baseChange_scalar (γ : Aut (genericFiberFunctor F H J Ω)) :
    genericPiToScalar F H K Ω (genericPiMap F H K J Ω γ) = genericPiToScalar F H J Ω γ := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap K k))).toAlgebra
  let _ : Algebra (HorizontalField J) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap J k))).toAlgebra
  apply Subtype.ext
  funext N
  let Q := (GrpCat.of Fˣ) ⧸ N.toSubgroup
  let E := scalarQuotientCover F K N
  let C := scalarQuotientCover F J N
  let i := HorizontalField.map (algebraMap K J)
  let u : E.alg.obj →+* C.alg.obj :=
    RingHom.pi fun q : Q ↦ i.comp (Pi.evalRingHom _ q)
  let φ : E.alg.obj →ₐ[HorizontalField K] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (1 : Q))
  let ψ : C.alg.obj →ₐ[HorizontalField J] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (1 : Q))
  have hi (x) : algebraMap (HorizontalField J) Ω (i x) = algebraMap (HorizontalField K) Ω x := by
    apply congrArg (algebraMap R Ω)
    apply (HorizontalField.toLaurentSeries _).injective
    ext n
    exact (IsScalarTower.algebraMap_apply K J k _).symm
  have h := baseChange_eval F H γ E C u (fun _ ↦ rfl)
    (fun a x ↦ funext fun q ↦ scale_coefficients F (J := J) a (x (QuotientGroup.mk a * q))) φ ψ
    (fun x ↦ hi (x 1))
  apply (sheetEval_bijective (HorizontalField K) Ω Q).1
  refine (genericPiToScalar_spec F H K Ω _ N).symm.trans (AlgHom.ext fun x ↦ ?_)
  exact (h x).trans ((AlgHom.congr_fun (genericPiToScalar_spec F H J Ω γ N) (u x)).trans
    (hi (x ((genericPiToScalar F H J Ω γ).val N))))

private theorem coeffCover_act_tmul
    (L : FiniteGaloisIntermediateField J k) (a : Fˣ) (x : HorizontalField J)
    (y : L) :
    (coeffGaloisCover F H J L).act a (x ⊗ₜ[J] y) =
      zScaleEquiv (Units.map (algebraMap F J).toMonoidHom a) x ⊗ₜ[J] y := by
  have : Algebra.Etale J L := (coeffGaloisCover_finiteEtale H J L).2
  exact genericTensorAct_tmul F J ⟨op (CommAlgCat.FiniteEtale.of J L), 1⟩ a x y

variable [IsScalarTower F K (AlgebraicClosure H)]

private theorem map_self_apply (x : R) : HorizontalField.map (algebraMap k k) x = x := by
  apply (HorizontalField.toLaurentSeries k).injective
  ext n
  rfl

-- A point factoring equivariantly through the one-sheet cover over k is fixed.
private theorem geometric_fixes_point (γ : Aut (genericFiberFunctor F H k Ω))
    (E : EquivariantGenericCover F K) (p : E.alg.obj →+* R)
    (hp : ∀ t, p (algebraMap (HorizontalField K) _ t) = HorizontalField.map (algebraMap K k) t)
    (ha : ∀ a x, zScaleEquiv (Units.map (algebraMap F k).toMonoidHom a) (p x) = p (E.act a x)) :
    letI : Algebra (HorizontalField K) Ω :=
      ((algebraMap R Ω).comp (HorizontalField.map (algebraMap K k))).toAlgebra
    ∀ φ : E.alg.obj →ₐ[HorizontalField K] Ω, (∀ x, algebraMap R Ω (p x) = φ x) →
      (genericPiMap F H K k Ω γ).asIso.hom.app E φ = φ := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap K k))).toAlgebra
  intro φ hφ
  let j := (algebraMap R Ω).comp (HorizontalField.map (algebraMap k k))
  have hj (x) : j (p x) = φ x := (congrArg (algebraMap R Ω) (map_self_apply H (p x))).trans (hφ x)
  let N : FiniteIndexNormalSubgroup (GrpCat.of Fˣ) := .ofSubgroup ⊤
  let C := scalarQuotientCover F k N
  let u := (algebraMap R C.alg.obj).comp p
  have hbase := baseChange_eval F H γ E C u
    (fun t ↦ congrArg (algebraMap R C.alg.obj) (hp t))
    (fun a x ↦ (C.act_algebraMap a (p x)).trans (congrArg (algebraMap R C.alg.obj) (ha a x)))
  let _ : Algebra R Ω := j.toAlgebra
  let ψ : C.alg.obj →ₐ[R] Ω :=
    (Algebra.ofId _ _).comp (Pi.evalAlgHom _ _ (1 : (GrpCat.of Fˣ) ⧸ N.toSubgroup))
  have h := hbase φ ψ hj
  let ψ' : C.alg.obj →ₐ[R] Ω := γ.asIso.hom.app C ψ
  exact AlgHom.ext fun x ↦ (h x).trans ((ψ'.commutes (p x)).trans (hj x))

private theorem map_constant (i : K →+* k) (x : K) :
    algebraMap k R (i x) = HorizontalField.map i (algebraMap K (HorizontalField K) x) := by
  apply (HorizontalField.toLaurentSeries k).injective
  change HahnSeries.ofPowerSeries ℤ k (PowerSeries.C (i x)) =
    (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C x)).map i
  rw [HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C, HahnSeries.map_C]

-- The inclusion L ↪ k defines a section of the coefficient cover after base change.
private theorem coefficient_section (L : FiniteGaloisIntermediateField K k) :
    let E := coeffGaloisCover F H K L
    ∃ p : E.alg.obj →+* R,
      (∀ (t : HorizontalField K) (y : L), p (t ⊗ₜ[K] y) =
        HorizontalField.map (algebraMap K k) t * algebraMap k R y.val) ∧
      ∀ a x, zScaleEquiv (Units.map (algebraMap F k).toMonoidHom a) (p x) = p (E.act a x) := by
  intro E
  let _ := (HorizontalField.map (algebraMap K k)).toAlgebra
  let _ := ((algebraMap k R).comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (HorizontalField K) R :=
    IsScalarTower.of_algebraMap_eq (map_constant H (algebraMap K k))
  let p := Algebra.TensorProduct.lift (Algebra.ofId (HorizontalField K) R)
    ((IsScalarTower.toAlgHom K k R).comp L.toIntermediateField.val) (fun _ _ ↦ Commute.all _ _)
  have hp (t : HorizontalField K) (y : L) : p (t ⊗ₜ[K] y) =
      HorizontalField.map (algebraMap K k) t * algebraMap k R y.val :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  refine ⟨p.toRingHom, hp, fun a x ↦ ?_⟩
  change zScaleEquiv _ (p x) = p ((coeffGaloisCover F H K L).act a x)
  induction x using TensorProduct.inductionOn with
  | tmul t y =>
    rw [coeffCover_act_tmul, hp, hp, map_mul, AlgEquiv.commutes, scale_coefficients]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact (map_add p _ _).symm.trans (congrArg p (map_add (E.act a) x y).symm)

private theorem geometric_fixes_coefficients (γ : Aut (genericFiberFunctor F H k Ω))
    (L : FiniteGaloisIntermediateField K k) (y : L) :
    arithPiToGal F H K Ω (genericPiMap F H K k Ω γ) y.val = y.val := by
  let _ : Algebra (HorizontalField K) Ω :=
    ((algebraMap R Ω).comp (HorizontalField.map (algebraMap K k))).toAlgebra
  let _ := ((algebraMap R Ω).comp (algebraMap k R)).toAlgebra
  let _ := ((algebraMap k Ω).comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (HorizontalField K) Ω := IsScalarTower.of_algebraMap_eq fun x ↦
    congrArg (algebraMap R Ω) (map_constant H (algebraMap K k) x)
  let E := coeffGaloisCover F H K L
  obtain ⟨p, hp, ha⟩ := coefficient_section F H L
  let φ := Algebra.TensorProduct.lift (Algebra.ofId (HorizontalField K) Ω)
    ((IsScalarTower.toAlgHom K k Ω).comp L.toIntermediateField.val) (fun _ _ ↦ Commute.all _ _)
  have hφ (x : HorizontalField K ⊗[K] L) : algebraMap R Ω (p x) = φ x := by
    induction x using TensorProduct.inductionOn with
    | tmul t z =>
      rw [hp, map_mul, Algebra.TensorProduct.lift_tmul]
      rfl
    | add x y hx hy =>
      refine (congrArg (algebraMap R Ω) (map_add p x y)).trans ?_
      exact (map_add (algebraMap R Ω) _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add φ x y).symm)
  have h := geometric_fixes_point F H γ E p
    (fun t ↦ (hp t 1).trans (by rw [OneMemClass.coe_one, map_one, mul_one])) ha φ hφ
  apply (algebraMap k Ω).injective
  refine (arithPiToGal_spec F H K Ω _ L y).symm.trans ?_
  refine (AlgHom.congr_fun h (1 ⊗ₜ[K] y)).trans ?_
  exact (hφ (1 ⊗ₜ[K] y)).symm.trans
    (congrArg (algebraMap R Ω) ((hp 1 y).trans (by rw [map_one, one_mul])))

-- Work with a general coefficient field so the same comparison also applies to H itself.
private theorem geometric_coordinates (γ : Aut (genericFiberFunctor F H k Ω)) :
    arithPiToProd F H K Ω (genericPiMap F H K k Ω γ) = (1, genericPiToScalar F H k Ω γ) := by
  refine Prod.ext ?_ (baseChange_scalar F H (K := K) γ)
  have : CharZero K := RingHom.charZero (algebraMap K k)
  have : Algebra.IsAlgebraic ℚ k := Algebra.IsAlgebraic.trans ℚ H _
  have : IsAlgClosure K k := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) _⟩
  have : IsGalois K k := ⟨⟩
  apply AlgEquiv.ext
  intro x
  exact geometric_fixes_coefficients F H γ (FiniteGaloisIntermediateField.adjoin K {x})
    ⟨x, FiniteGaloisIntermediateField.subset_adjoin _ _ rfl⟩

end CoefficientComparison

section ArithmeticImages

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]

private theorem arith_range_iff_fixes_coefficients
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (γ : Aut (genericFiberFunctor F H H Ω)) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    γ ∈ (genericPiMap F H H H' Ω).toMonoidHom.range ↔
      arithPiToGal F H H Ω γ ∈ H'.fixingSubgroup := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f := genericPiMap F H H H' Ω
  let e := IntermediateField.fixingSubgroupEquiv H'
  let p := arithPiToProd F H H Ω
  let p' := arithPiToProd F H H' Ω
  have hp : Function.Injective p := (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1.injective
  have hp' : Function.Surjective p' :=
    (arithGenericPi_isHomeomorph_and_bijective F H H' Ω).1.surjective
  have hmap (δ) : p (f δ) = (↑(e.symm (p' δ).1), (p' δ).2) :=
    arithGenericPi_map_to_H F H H' Ω δ
  change (∃ δ, f δ = γ) ↔ (p γ).1 ∈ H'.fixingSubgroup
  constructor
  · rintro ⟨δ, rfl⟩
    rw [hmap]
    exact (e.symm (p' δ).1).property
  · intro hγ
    obtain ⟨δ, hδ⟩ := hp' (e ⟨(p γ).1, hγ⟩, (p γ).2)
    refine ⟨δ, hp ?_⟩
    rw [hmap, hδ]
    simp only [MulEquiv.symm_apply_apply, Prod.eta]

end ArithmeticImages

section ScalarDescent

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

local notation "k" => AlgebraicClosure H
local notation "R" => HorizontalField (AlgebraicClosure H)

-- Give the finite scalar set the trivial coefficient Galois action.
private def splitScalarCover (K : Type u) [Field K] [Algebra F K]
    (X : FintypeCat.{u}) (σ : Fˣ →* Aut X) : EquivariantGenericCover F K where
  alg := CommAlgCat.FiniteEtale.of (HorizontalField K) (X → HorizontalField K)
  act a :=
    { toFun := fun f x ↦ zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)
        (f ((σ a).asIso.hom x))
      invFun := fun f x ↦ (zScaleEquiv (Units.map (algebraMap F K).toMonoidHom a)).symm
        (f ((σ a).asIso.inv x))
      left_inv := fun f ↦ funext fun x ↦ by
        simp only [← FintypeCat.comp_apply, Iso.inv_hom_id, FintypeCat.id_apply,
          AlgEquiv.symm_apply_apply]
      right_inv := fun f ↦ funext fun x ↦ by
        simp only [← FintypeCat.comp_apply, Iso.hom_inv_id, FintypeCat.id_apply,
          AlgEquiv.apply_symm_apply]
      map_mul' := fun f g ↦ funext fun x ↦ map_mul _ _ _
      map_add' := fun f g ↦ funext fun x ↦ map_add _ _ _ }
  act_algebraMap _ _ := rfl
  act_one f := by
    funext x
    change zScaleEquiv (Units.map (algebraMap F K).toMonoidHom 1) (f ((σ 1).asIso.hom x)) = f x
    rw [map_one, map_one]
    apply (HorizontalField.toLaurentSeries K).injective
    ext n
    rw [zScaleEquiv_coeff, one_zpow, Units.val_one, one_mul]
    rfl
  act_mul a b f := by
    funext x
    let s := Units.map (algebraMap F K).toMonoidHom
    change zScaleEquiv (s (a * b)) (f ((σ (a * b)).asIso.hom x)) =
      zScaleEquiv (s b) (zScaleEquiv (s a) (f ((σ a).asIso.hom ((σ b).asIso.hom x))))
    rw [map_mul, map_mul]
    apply (HorizontalField.toLaurentSeries K).injective
    ext n
    rw [zScaleEquiv_coeff, zScaleEquiv_coeff, zScaleEquiv_coeff, mul_zpow, Units.val_mul,
      mul_comm (↑(s a ^ n) : K), mul_assoc]
    rfl

variable (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)

-- Factor the action on the finite fibre before taking profinite completions.
private theorem fiber_scalar_action (E : EquivariantGenericCover F k)
    (h : ∀ (ζ : ParameterInertia H) (x : (genericFiberFunctor F H k Ω).obj E),
      (inertiaToGeomPi F H Ω r ζ).asIso.hom.app E x = x) :
    ∃ σ : Fˣ →* Aut ((genericFiberFunctor F H k Ω).obj E),
      ∀ (γ : ScalarLift F H) (x : (genericFiberFunctor F H k Ω).obj E),
        (σ γ.scalar).asIso.hom x = geomGenericPointAct F H r E γ x := by
  let a := ((geomGenericFiberAction F H Ω r).obj E).obj.ρAut
  let π := ScalarLift.proj F H
  have hle : π.ker ≤ a.ker := by
    rw [← (ParameterInertia.toScalarLift_spec F H).2.1]
    rintro _ ⟨ζ, rfl⟩
    ext x
    exact h ζ x
  let e := QuotientGroup.quotientKerEquivOfSurjective π (ScalarLift.proj_surjective F H)
  refine ⟨(QuotientGroup.lift π.ker a hle).comp e.symm.toMonoidHom, fun γ x ↦ ?_⟩
  have he : e.symm γ.scalar = QuotientGroup.mk γ := e.symm_apply_eq.mpr rfl
  change (QuotientGroup.lift π.ker a hle (e.symm γ.scalar)).asIso.hom x = _
  rw [he]
  rfl

-- On a value in the base field, the inverse Puiseux automorphism cancels the scaling.
private theorem lift_eval_scaled (D : EquivariantGenericCover F k) (γ : ScalarLift F H)
    (x : (genericFiberFunctor F H k Ω).obj D) (y : D.alg.obj) (t : R) :
    let j := (algebraMap R Ω).comp (HorizontalField.map (algebraMap k k))
    algHomWith_toRingHom j.toAlgebra x (D.act γ.scalar y) =
      algebraMap R Ω (zScaleEquiv (Units.map (algebraMap F k).toMonoidHom γ.scalar) t) →
    algHomWith_toRingHom j.toAlgebra (geomGenericPointAct F H r D γ x) y = algebraMap R Ω t := by
  intro j hx
  let z : puiseuxField r := ⟨algHomWith_toRingHom j.toAlgebra x (D.act γ.scalar y),
    finiteEtale_algHom_mem_puiseuxField H r D.alg x _⟩
  have hz : z = algebraMap R (puiseuxField r)
      (zScaleEquiv (Units.map (groundToAlgClosure F H).toMonoidHom γ.scalar) t) := by
    have halg : groundToAlgClosure F H = algebraMap F k :=
      RingHom.ext fun a ↦ (IsScalarTower.algebraMap_apply F H k a).symm
    rw [halg]
    exact Subtype.ext hx
  change ((puiseuxAut F H r γ).symm z : Ω) = _
  rw [hz, puiseuxAut_symm_zScale, map_self_apply]

variable (K : Type u) [Field K] [Algebra F K] [Algebra K (AlgebraicClosure H)]
    [IsScalarTower F K (AlgebraicClosure H)]

-- Transport evaluation along the fibre isomorphism. On 1 ⊗ f the only remaining
-- action is the permutation of sheets.
private theorem splitScalar_points (X : FintypeCat.{u}) (σ : Fˣ →* Aut X) :
    let D := (genericCoverBaseChange F K k).obj (splitScalarCover F K X σ)
    ∃ i : X ≃ (genericFiberFunctor F H k Ω).obj D, ∀ (γ : ScalarLift F H) (x : X),
      i ((σ γ.scalar).asIso.hom x) = geomGenericPointAct F H r D γ (i x) := by
  intro D
  let C := splitScalarCover F K X σ
  let ι := HorizontalField.map (algebraMap K k)
  let _ : Algebra (HorizontalField K) R := ι.toAlgebra
  let _ : Algebra (HorizontalField K) Ω := ((algebraMap R Ω).comp ι).toAlgebra
  let j := (algebraMap R Ω).comp (HorizontalField.map (algebraMap k k))
  let e : X ≃ (genericFiberFunctor F H K Ω).obj C :=
    Equiv.ofBijective _ (sheetEval_bijective (HorizontalField K) Ω X)
  let b := FintypeCat.equivEquivIso.symm ((genericFiberBaseChangeIso F H K k Ω).app C)
  let i := e.trans b
  have hi (x : X) (f : C.alg.obj) : algHomWith_toRingHom j.toAlgebra (i x)
      (1 ⊗ₜ[HorizontalField K] f) = algebraMap R Ω (ι (f x)) :=
    AlgHom.congr_fun (b.symm_apply_apply (e x)) f
  refine ⟨i, fun γ x ↦ ?_⟩
  apply b.symm.injective
  refine AlgHom.ext fun f ↦ (hi _ f).trans (Eq.symm ?_)
  refine lift_eval_scaled F H Ω r D γ (i x) (1 ⊗ₜ[HorizontalField K] f)
    (ι (f ((σ γ.scalar).asIso.hom x))) ?_
  have hact : D.act γ.scalar (1 ⊗ₜ[HorizontalField K] f) =
      1 ⊗ₜ[HorizontalField K] C.act γ.scalar f :=
    (genericBaseChangeAct_tmul F C γ.scalar (1 : R) f).trans (by rw [map_one])
  refine (congrArg (algHomWith_toRingHom j.toAlgebra (i x)) hact).trans ?_
  exact (hi x (C.act γ.scalar f)).trans (congrArg (algebraMap R Ω)
    (scale_coefficients F (J := k) γ.scalar (f ((σ γ.scalar).asIso.hom x))).symm)

private theorem descent_of_inertia_trivial (E : EquivariantGenericCover F k)
    (h : ∀ (ζ : ParameterInertia H) (x : (genericFiberFunctor F H k Ω).obj E),
      (inertiaToGeomPi F H Ω r ζ).asIso.hom.app E x = x) :
    ∃ C : EquivariantGenericCover F K, Nonempty ((genericCoverBaseChange F K k).obj C ≅ E) := by
  let U := geomGenericFiberAction F H Ω r
  have : U.IsEquivalence := geomGenericFiberAction_isEquivalence F H Ω r
  let X := (genericFiberFunctor F H k Ω).obj E
  obtain ⟨σ, hσ⟩ := fiber_scalar_action F H Ω r E h
  let C := splitScalarCover F K X σ
  let D := (genericCoverBaseChange F K k).obj C
  obtain ⟨i, hi⟩ := splitScalar_points F H Ω r K X σ
  refine ⟨C, ⟨(U.preimageIso (X := E) (Y := D) ?_).symm⟩⟩
  refine ObjectProperty.isoMk _ (Action.mkIso (M := (U.obj E).obj) (N := (U.obj D).obj)
    (FintypeCat.equivEquivIso i) ?_)
  intro γ
  ext x
  exact (congrArg i (hσ γ x).symm).trans (hi γ x)

end ScalarDescent

section ChangeOfCoefficients

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Corollary IV.1.2.4.1 (`iv:genimage`), eq. (IV.1.2.4.1) (`iv:genmap`), p. 382
("Image and kernel of the geometric homomorphism"). For every finite extension `H'/H` in `k = H̄`,
the natural homomorphism `Π_{\overline H} → Π_{H'} = Gal(k / H') × \widehat{D}` sends
`γ ↦ (1, ρ(γ))`.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem geomToArithPi_formula
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω)) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H' (AlgebraicClosure H) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
    arithPiToProd F H H' Ω (genericPiMap F H H' (AlgebraicClosure H) Ω γ) =
      (1, genericPiToScalar F H (AlgebraicClosure H) Ω γ) := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  have : IsScalarTower F H' (AlgebraicClosure H) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
  exact geometric_coordinates F H (K := H') γ

/-- Paper: Complete Corollary IV.1.2.4.1 (`iv:genimage`), p. 382. The kernel of
`Π_{\overline H} → Π_{H'}` is `I_z`, and its image is the entire kernel of the projection
`Π_{H'} → Gal(k / H')`.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem geomToArithPi_ker_and_range
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H' (AlgebraicClosure H) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
    (genericPiMap F H H' (AlgebraicClosure H) Ω).toMonoidHom.ker =
      (inertiaToGeomPi F H Ω r).toMonoidHom.range ∧
    (genericPiMap F H H' (AlgebraicClosure H) Ω).toMonoidHom.range =
      (arithPiToGal F H H' Ω).toMonoidHom.ker := by
  let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
  let _ : IsScalarTower F H' (AlgebraicClosure H) :=
    IsScalarTower.of_algebraMap_eq fun a ↦
      (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
  let f := genericPiMap F H H' (AlgebraicClosure H) Ω
  let p := arithPiToProd F H H' Ω
  let ρ := genericPiToScalar F H (AlgebraicClosure H) Ω
  have hp : Function.Injective p :=
    (arithGenericPi_isHomeomorph_and_bijective F H H' Ω).1.injective
  obtain ⟨_, _, hρ, hinertia⟩ := geomGenericPi_exact_seq F H Ω r
  have hformula (γ) : p (f γ) = (1, ρ γ) := geomToArithPi_formula F H H' Ω γ
  constructor
  · rw [hinertia]
    ext γ
    change f γ = 1 ↔ ρ γ = 1
    constructor
    · intro h
      have h' := congrArg Prod.snd (hformula γ)
      rw [h, map_one] at h'
      exact h'.symm
    · intro h
      apply hp
      rw [hformula, h, map_one]
      rfl
  · ext δ
    change (∃ γ, f γ = δ) ↔ arithPiToGal F H H' Ω δ = 1
    constructor
    · rintro ⟨γ, rfl⟩
      exact congrArg Prod.fst (hformula γ)
    · intro hδ
      obtain ⟨γ, hγ⟩ := hρ (p δ).2
      refine ⟨γ, hp ?_⟩
      rw [hformula, hγ]
      exact Prod.ext hδ.symm rfl

/-- Paper: Complete Corollary IV.1.2.4.1 (`iv:genimage`), p. 382. A finite étale cover of `𝒳_k`
descends to some finite extension `H'/H` in `k` if and only if `I_z` acts trivially on its
geometric fibre; in that case it already admits a descent to `H`.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem geomCover_descends_iff_inertia_trivial
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)
    (E : EquivariantGenericCover F (AlgebraicClosure H)) :
    ((∃ (H' : IntermediateField H (AlgebraicClosure H)) (_ : FiniteDimensional H H'),
        letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
        haveI : IsScalarTower F H' (AlgebraicClosure H) :=
          IsScalarTower.of_algebraMap_eq fun a ↦
            (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
        ∃ E' : EquivariantGenericCover F H',
          Nonempty ((genericCoverBaseChange F H' (AlgebraicClosure H)).obj E' ≅ E)) ↔
      (∀ (ζ : ParameterInertia H)
          (x : (genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E),
        (inertiaToGeomPi F H Ω r ζ).asIso.hom.app E x = x)) ∧
    ((∀ (ζ : ParameterInertia H)
        (x : (genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E),
      (inertiaToGeomPi F H Ω r ζ).asIso.hom.app E x = x) →
      ∃ E₀ : EquivariantGenericCover F H,
        Nonempty ((genericCoverBaseChange F H (AlgebraicClosure H)).obj E₀ ≅ E)) := by
  refine ⟨⟨?_, ?_⟩, descent_of_inertia_trivial F H Ω r H E⟩
  · intro h
    obtain ⟨H', hfin, E', ⟨i⟩⟩ := h
    have : FiniteDimensional H H' := hfin
    let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    have : IsScalarTower F H' (AlgebraicClosure H) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
    intro ζ x
    let T := genericFiberFunctor F H (AlgebraicClosure H) Ω
    let α := genericFiberBaseChangeIso F H H' (AlgebraicClosure H) Ω
    let γ := inertiaToGeomPi F H Ω r ζ
    let f := genericPiMap F H H' (AlgebraicClosure H) Ω
    have hγ : γ ∈ f.toMonoidHom.ker := by
      rw [(geomToArithPi_ker_and_range F H H' Ω r).1]
      exact ⟨ζ, rfl⟩
    have hf : f γ = 1 := hγ
    have hc : γ.asIso.hom.app ((genericCoverBaseChange F H' (AlgebraicClosure H)).obj E') = 𝟙 _ := by
      let B : FintypeCat := (genericCoverBaseChange F H' (AlgebraicClosure H) ⋙ T).obj E'
      let β : B ⟶ B := γ.asIso.hom.app ((genericCoverBaseChange F H' (AlgebraicClosure H)).obj E')
      let b : (genericFiberFunctor F H H' Ω).obj E' ≅ B := α.app E'
      have hcomp : b.hom ≫ β ≫ b.inv = 𝟙 _ := congrArg (fun g ↦ g.asIso.hom.app E') hf
      have hconj := congrArg (fun u ↦ b.inv ≫ u ≫ b.hom) hcomp
      change β = 𝟙 B
      simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id] using hconj
    have hnat := ConcreteCategory.congr_hom (γ.asIso.hom.naturality i.inv) x
    change (T.map i.inv ≫ γ.asIso.hom.app _) x = (γ.asIso.hom.app E ≫ T.map i.inv) x at hnat
    rw [hc, Category.comp_id, comp_apply] at hnat
    exact (FintypeCat.equivEquivIso.symm (T.mapIso i).symm).injective hnat.symm
  · intro h
    let H' : IntermediateField H (AlgebraicClosure H) := ⊥
    let _ : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    have : IsScalarTower F H' (AlgebraicClosure H) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
    exact ⟨H', inferInstance, descent_of_inertia_trivial F H Ω r H' E h⟩

/-- Paper: Complete IV.1.2.4, p. 382 (remark following Corollary IV.1.2.4.1). The intersection in
`Π_H` of the images of `Π_{H'}` over all finite extensions `H'/H` in `k` equals `{1} × \widehat{D}`
(the kernel of `Π_H → Gal(k / H)`), which coincides with the image of `Π_{\overline H} → Π_H`.
Generalization: This form allows any extension of number fields `F → H`.
 -/
theorem iInf_arithPi_range_eq
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω] :
    (⨅ (H' : IntermediateField H (AlgebraicClosure H)) (_ : FiniteDimensional H H'),
      letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
      haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      (genericPiMap F H H H' Ω).toMonoidHom.range) =
      (arithPiToGal F H H Ω).toMonoidHom.ker ∧
    (genericPiMap F H H (AlgebraicClosure H) Ω).toMonoidHom.range =
      (arithPiToGal F H H Ω).toMonoidHom.ker := by
  constructor
  · ext γ
    simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
    constructor
    · intro hγ
      ext x
      let L := FiniteGaloisIntermediateField.adjoin H ({x} : Set (AlgebraicClosure H))
      have hL := (arith_range_iff_fixes_coefficients F H Ω L.toIntermediateField γ).1
        (hγ L.toIntermediateField inferInstance)
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hL x
        (FiniteGaloisIntermediateField.subset_adjoin H {x} (Set.mem_singleton x))
    · intro hγ L hfin
      have : FiniteDimensional H L := hfin
      apply (arith_range_iff_fixes_coefficients F H Ω L γ).2
      have hγ' : arithPiToGal F H H Ω γ = 1 := hγ
      rw [hγ']
      exact L.fixingSubgroup.one_mem
  · let p := arithPiToProd F H H Ω
    let f := genericPiMap F H H (AlgebraicClosure H) Ω
    have hp : Function.Injective p := (arithGenericPi_H_isHomeomorph_and_bijective F H Ω).1.injective
    obtain ⟨r⟩ := exists_compatibleZRoots (AlgebraicClosure H) Ω
    obtain ⟨_, _, hρ, _⟩ := geomGenericPi_exact_seq F H Ω r
    have hformula := geometric_coordinates F H (K := H) (Ω := Ω)
    ext δ
    change (∃ γ, f γ = δ) ↔ arithPiToGal F H H Ω δ = 1
    constructor
    · rintro ⟨γ, rfl⟩
      exact congrArg Prod.fst (hformula γ)
    · intro hδ
      obtain ⟨γ, hγ⟩ := hρ (p δ).2
      refine ⟨γ, hp ?_⟩
      rw [hformula, hγ]
      exact Prod.ext hδ.symm rfl

end ChangeOfCoefficients

section CoefficientChangePaperSpecializations

variable (F H : Type u) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete Corollary IV.1.2.4.1, p. 382. The geometric map keeps the scalar coordinate and has trivial Galois coordinate.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem geomToArithPi_formula_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω]
    (γ : Aut (genericFiberFunctor F H (AlgebraicClosure H) Ω)) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H' (AlgebraicClosure H) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
    arithPiToProd F H H' Ω (genericPiMap F H H' (AlgebraicClosure H) Ω γ) =
      (1, genericPiToScalar F H (AlgebraicClosure H) Ω γ) :=
  geomToArithPi_formula F H H' Ω γ

/-- Paper: Complete Corollary IV.1.2.4.1, p. 382. The geometric map has parameter inertia as kernel and the scalar factor as image.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem geomToArithPi_ker_and_range_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (H' : IntermediateField H (AlgebraicClosure H)) [FiniteDimensional H H']
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω) :
    letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
    haveI : IsScalarTower F H' (AlgebraicClosure H) :=
      IsScalarTower.of_algebraMap_eq fun a ↦
        (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
    (genericPiMap F H H' (AlgebraicClosure H) Ω).toMonoidHom.ker =
      (inertiaToGeomPi F H Ω r).toMonoidHom.range ∧
    (genericPiMap F H H' (AlgebraicClosure H) Ω).toMonoidHom.range =
      (arithPiToGal F H H' Ω).toMonoidHom.ker :=
  geomToArithPi_ker_and_range F H H' Ω r

/-- Paper: Complete Corollary IV.1.2.4.1, p. 382. Trivial parameter inertia is equivalent to descent to a finite extension, and already gives descent to H.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem geomCover_descends_iff_inertia_trivial_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω]
    (r : CompatibleZRoots (AlgebraicClosure H) Ω)
    (E : EquivariantGenericCover F (AlgebraicClosure H)) :
    ((∃ (H' : IntermediateField H (AlgebraicClosure H)) (_ : FiniteDimensional H H'),
        letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
        haveI : IsScalarTower F H' (AlgebraicClosure H) :=
          IsScalarTower.of_algebraMap_eq fun a ↦
            (IsScalarTower.algebraMap_apply F H (AlgebraicClosure H) a).symm
        ∃ E' : EquivariantGenericCover F H',
          Nonempty ((genericCoverBaseChange F H' (AlgebraicClosure H)).obj E' ≅ E)) ↔
      (∀ (ζ : ParameterInertia H)
          (x : (genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E),
        (inertiaToGeomPi F H Ω r ζ).asIso.hom.app E x = x)) ∧
    ((∀ (ζ : ParameterInertia H)
        (x : (genericFiberFunctor F H (AlgebraicClosure H) Ω).obj E),
      (inertiaToGeomPi F H Ω r ζ).asIso.hom.app E x = x) →
      ∃ E₀ : EquivariantGenericCover F H,
        Nonempty ((genericCoverBaseChange F H (AlgebraicClosure H)).obj E₀ ≅ E)) :=
  geomCover_descends_iff_inertia_trivial F H Ω r E

/-- Paper: Complete §IV.1.2.4 (remark after Corollary IV.1.2.4.1), p. 382. The geometric image is the intersection of the images from all finite coefficient extensions.
Here `H` is the Hilbert class field and `M` fixes the integral formal module. -/
theorem iInf_arithPi_range_eq_paper {g : Ground F H} {c : CoherentGenerators g}
    (_M : IntegralModel c)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [Algebra (HorizontalField (AlgebraicClosure H)) Ω]
    [Algebra.IsAlgebraic (HorizontalField (AlgebraicClosure H)) Ω] :
    (⨅ (H' : IntermediateField H (AlgebraicClosure H)) (_ : FiniteDimensional H H'),
      letI : Algebra F H' := ((algebraMap H H').comp (algebraMap F H)).toAlgebra
      haveI : IsScalarTower F H H' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      (genericPiMap F H H H' Ω).toMonoidHom.range) =
      (arithPiToGal F H H Ω).toMonoidHom.ker ∧
    (genericPiMap F H H (AlgebraicClosure H) Ω).toMonoidHom.range =
      (arithPiToGal F H H Ω).toMonoidHom.ker :=
  iInf_arithPi_range_eq F H Ω

end CoefficientChangePaperSpecializations

end Masullo.PartIV.Chapter1
