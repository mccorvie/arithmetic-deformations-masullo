module

public import Masullo.PartIV.Chapter2.StrataGrassmannian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Masullo.PartIV.Chapter2.BoundedFormalStack_JetGeometry_Imports

/-! Complete IV.2.4.4. Smooth finite coefficient spaces for the jet group. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory AlgebraicGeometry
open scoped Polynomial TensorProduct Matrix

section SmoothCoordinates
variable {O D : Type*} [CommRing O] [AddCommGroup D] [Module O D]
  [Module.Finite O D] [Module.Projective O D]

private theorem polynomial_retract_finitePresentation {A : Type*} [CommRing A] [Algebra O A]
    (m : ℕ) (a : MvPolynomial (Fin m) O →ₐ[O] A) (b : A →ₐ[O] MvPolynomial (Fin m) O)
    (h : a.comp b = AlgHom.id O A) : Algebra.FinitePresentation O A := by
  classical
  have hab (z : A) : a (b z) = z := DFunLike.congr_fun h z
  have ha : Function.Surjective a := fun z => ⟨b z, hab z⟩
  let d : Fin m → MvPolynomial (Fin m) O := fun i => MvPolynomial.X i - b (a (MvPolynomial.X i))
  let I : Ideal (MvPolynomial (Fin m) O) := Ideal.span (Set.range d)
  have hle : I ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change a (MvPolynomial.X i - b (a (MvPolynomial.X i))) = 0
    rw [map_sub, hab, sub_self]
  let q := Ideal.Quotient.mkₐ O I
  have hq : q.comp (b.comp a) = q := by
    apply MvPolynomial.algHom_ext
    intro i
    have hd : q (d i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    change q (MvPolynomial.X i - b (a (MvPolynomial.X i))) = 0 at hd
    rw [map_sub, sub_eq_zero] at hd
    exact hd.symm
  have hker : RingHom.ker a.toRingHom = I := by
    refine le_antisymm ?_ hle
    intro z hz
    change a z = 0 at hz
    have hz' : q (b (a z)) = q z := DFunLike.congr_fun hq z
    rw [hz, map_zero, map_zero] at hz'
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz'.symm
  exact Algebra.FinitePresentation.of_surjective ha
    (hker.symm ▸ Submodule.fg_span (Set.finite_range d))

private theorem symmetric_smooth : Algebra.Smooth O (SymmetricAlgebra O D) := by
  obtain ⟨m, p, s, hp, hs, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective O D
  let A := SymmetricAlgebra O D
  let b₀ := Pi.basisFun O (Fin m)
  let a : MvPolynomial (Fin m) O →ₐ[O] A :=
    MvPolynomial.aeval (fun i => SymmetricAlgebra.ι O D (p (b₀ i)))
  let b : A →ₐ[O] MvPolynomial (Fin m) O :=
    SymmetricAlgebra.lift ((b₀.constr O MvPolynomial.X).comp s)
  have hab : a.comp b = AlgHom.id O A := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    change a (b (SymmetricAlgebra.ι O D x)) = SymmetricAlgebra.ι O D x
    rw [SymmetricAlgebra.lift_ι_apply]
    have hlin : a.toLinearMap.comp (b₀.constr O MvPolynomial.X) =
        (SymmetricAlgebra.ι O D).comp p := by
      apply b₀.ext
      intro i
      simp [a]
    have hh := DFunLike.congr_fun hlin (s x)
    change a ((b₀.constr O MvPolynomial.X) (s x)) = SymmetricAlgebra.ι O D (p (s x)) at hh
    have hpx : p (s x) = x := DFunLike.congr_fun hps x
    rw [hpx] at hh
    exact hh
  have : Algebra.FinitePresentation O A := polynomial_retract_finitePresentation m a b hab
  have : Algebra.FormallySmooth O A := by
    apply Algebra.FormallySmooth.iff_comp_surjective.mpr
    intro R _ _ I hI f
    obtain ⟨g, hg⟩ := Module.projective_lifting_property
      (Ideal.Quotient.mkₐ O I).toLinearMap (f.toLinearMap.comp (SymmetricAlgebra.ι O D))
      (Ideal.Quotient.mk_surjective (I := I))
    refine ⟨SymmetricAlgebra.lift g, ?_⟩
    apply SymmetricAlgebra.algHom_ext
    ext x
    change Ideal.Quotient.mk I (SymmetricAlgebra.lift g (SymmetricAlgebra.ι O D x)) =
      f (SymmetricAlgebra.ι O D x)
    rw [SymmetricAlgebra.lift_ι_apply]
    exact DFunLike.congr_fun hg x
  exact ⟨inferInstance, inferInstance⟩

end SmoothCoordinates

section Coefficients
universe u
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]
  [Module.Finite O V] [Module.Projective O V]
variable (ι : Type) [Fintype ι] [DecidableEq ι]

local notation "Coor" => SymmetricAlgebra O (Module.Dual O (ι → V))

private def coefficientAlgEquiv (R : Type u) [CommRing R] [Algebra O R] :
    (ι → R ⊗[O] V) ≃ (Coor →ₐ[O] R) :=
  (TensorProduct.piRight O O R (fun _ : ι => V)).symm.toEquiv.trans <|
    (TensorProduct.comm O R (ι → V)).toEquiv.trans <|
    (TensorProduct.congr (Module.evalEquiv O (ι → V)) (LinearEquiv.refl O R)).toEquiv.trans <|
    (dualTensorHomEquiv O (Module.Dual O (ι → V)) R).toEquiv.trans SymmetricAlgebra.lift

private theorem coefficientAlgEquiv_natural {R S : Type u}
    [CommRing R] [Algebra O R] [CommRing S] [Algebra O S] (f : R →ₐ[O] S)
    (v : ι → R ⊗[O] V) :
    coefficientAlgEquiv (O := O) (V := V) ι S
      (fun i => Algebra.TensorProduct.map f (AlgHom.id O V) (v i)) =
      f.comp (coefficientAlgEquiv (O := O) (V := V) ι R v) := by
  apply SymmetricAlgebra.algHom_ext
  ext l
  let e := TensorProduct.piRight O O R (fun _ : ι => V)
  obtain ⟨z, rfl⟩ := e.surjective v
  let m := Algebra.TensorProduct.map f (AlgHom.id O V)
  have he : ∀ w : R ⊗[O] (ι → V), (fun i => m (e w i)) =
      TensorProduct.piRight O O S (fun _ : ι => V)
        (TensorProduct.map f.toLinearMap LinearMap.id w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [e, m, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply, LinearMap.id_apply]
    | add w z hw hz =>
      funext i
      simp only [map_add, Pi.add_apply]
      exact congrArg₂ (· + ·) (congrFun hw i) (congrFun hz i)
  change coefficientAlgEquiv (O := O) (V := V) ι S (fun i => m (e z i))
      (SymmetricAlgebra.ι O _ l) =
      f (coefficientAlgEquiv (O := O) (V := V) ι R (e z) (SymmetricAlgebra.ι O _ l))
  rw [he]
  simp only [coefficientAlgEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    e, LinearEquiv.symm_apply_apply, SymmetricAlgebra.lift_ι_apply]
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      TensorProduct.comm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      dualTensorHomEquiv_tmul, map_smul]
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
end Coefficients

section Norm
universe u
variable {O V R S : Type u} [CommRing O] [CommRing V] [Algebra O V]
    [Module.Finite O V] [Module.Projective O V]
    [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]

private def coefficientNorm (z : R ⊗[O] V) : R :=
  LinearMap.projectiveDet (LinearMap.mulLeft R z)

private theorem coefficientNorm_unit (z : R ⊗[O] V) :
    IsUnit (coefficientNorm z) ↔ IsUnit z := by
  rw [coefficientNorm, ← LinearMap.isUnit_iff_isUnit_projectiveDet, Module.End.isUnit_iff]
  exact IsUnit.isUnit_iff_mulLeft_bijective.symm

private theorem coefficientNorm_map (f : R →ₐ[O] S) (z : R ⊗[O] V) :
    coefficientNorm (Algebra.TensorProduct.map f (AlgHom.id O V) z) =
      f (coefficientNorm z) := by
  let : Algebra R S := f.toRingHom.toAlgebra
  let : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let e := Algebra.TensorProduct.cancelBaseChange O R S S V
  let g := Algebra.TensorProduct.map f (AlgHom.id O V)
  have he (x : R ⊗[O] V) : e (1 ⊗ₜ[R] x) = g x := by
    induction x using TensorProduct.inductionOn with
    | tmul r v =>
      simp only [e, Algebra.TensorProduct.cancelBaseChange_tmul, g, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  let d := LinearMap.mulLeft R z
  have hcomm : e.toLinearEquiv.toLinearMap ∘ₗ d.baseChange S =
      LinearMap.mulLeft S (g z) ∘ₗ e.toLinearEquiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s x
    change e (d.baseChange S (s ⊗ₜ[R] x)) = g z * e (s ⊗ₜ[R] x)
    rw [LinearMap.baseChange_tmul]
    change e (s ⊗ₜ[R] (z * x)) = g z * e (s ⊗ₜ[R] x)
    have ht : ∀ y : R ⊗[O] V, e (s ⊗ₜ[R] y) = e (s ⊗ₜ[R] (1 : R ⊗[O] V)) * g y := by
      intro y
      rw [← he y, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [ht (z * x), ht x, map_mul]
    ac_rfl
  have hconj : e.toLinearEquiv.toLinearMap ∘ₗ d.baseChange S ∘ₗ e.toLinearEquiv.symm.toLinearMap =
      LinearMap.mulLeft S (g z) := by
    apply LinearMap.ext
    intro x
    have hh := DFunLike.congr_fun hcomm (e.symm x)
    change e (d.baseChange S (e.symm x)) = g z * e (e.symm x) at hh
    change e (d.baseChange S (e.symm x)) = g z * x
    rw [e.apply_symm_apply] at hh
    exact hh
  change LinearMap.projectiveDet (LinearMap.mulLeft S (g z)) = algebraMap R S (LinearMap.projectiveDet d)
  rw [← hconj, LinearMap.projectiveDet_conj, LinearMap.projectiveDet_baseChange]
end Norm

section AffineCoordinates
universe u
variable {O A R S : Type u} [CommRing O] [CommRing A] [Algebra O A]
  [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]

private def localizationPointsEquiv (d : A) :
    {a : A →ₐ[O] R // IsUnit (a d)} ≃ (Localization.Away d →ₐ[O] R) where
  toFun a := IsLocalization.Away.liftAlgHom d a.property
  invFun a := ⟨a.comp (IsScalarTower.toAlgHom O A (Localization.Away d)), by
    exact (IsLocalization.Away.algebraMap_isUnit d).map a⟩
  left_inv a := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    exact IsLocalization.Away.lift_eq d a.property x
  right_inv a := by
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    apply AlgHom.ext
    intro x
    have h : IsUnit ((a.comp (IsScalarTower.toAlgHom O A (Localization.Away d))) d) :=
      (IsLocalization.Away.algebraMap_isUnit d).map a
    exact IsLocalization.Away.lift_eq d h x

private theorem localizationPointsEquiv_apply (d : A)
    (a : {a : A →ₐ[O] R // IsUnit (a d)}) (x : A) :
    localizationPointsEquiv d a (algebraMap A (Localization.Away d) x) = a.val x :=
  IsLocalization.Away.lift_eq d a.property x

private theorem localizationPointsEquiv_natural (d : A) (f : R →ₐ[O] S)
    (a : {a : A →ₐ[O] R // IsUnit (a d)}) (b : {a : A →ₐ[O] S // IsUnit (a d)}) :
    localizationPointsEquiv d b = f.comp (localizationPointsEquiv d a) ↔ b.val = f.comp a.val := by
  constructor
  · intro h
    apply AlgHom.ext
    intro x
    have hx := DFunLike.congr_fun h (algebraMap A (Localization.Away d) x)
    change localizationPointsEquiv d b (algebraMap A (Localization.Away d) x) =
      f (localizationPointsEquiv d a (algebraMap A (Localization.Away d) x)) at hx
    change b.val x = f (a.val x)
    simpa only [localizationPointsEquiv_apply] using hx
  · intro h
    apply IsLocalization.algHom_ext (Submonoid.powers d)
    apply AlgHom.ext
    intro x
    change localizationPointsEquiv d b (algebraMap A (Localization.Away d) x) =
      f (localizationPointsEquiv d a (algebraMap A (Localization.Away d) x))
    rw [localizationPointsEquiv_apply, localizationPointsEquiv_apply]
    exact DFunLike.congr_fun h x

private def specPointEquiv :
    (A →ₐ[O] R) ≃ strataPoints (Spec.map (CommRingCat.ofHom (algebraMap O A))) R :=
  Spec.homEquivAlgHom.symm

private theorem specPointEquiv_val (a : A →ₐ[O] R) :
    (specPointEquiv a).val = Spec.map (CommRingCat.ofHom a.toRingHom) := rfl

private theorem specPointEquiv_natural (f : R →ₐ[O] S) (a : A →ₐ[O] R) (b : A →ₐ[O] S) :
    (specPointEquiv b).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (specPointEquiv a).val ↔
      b = f.comp a := by
  rw [specPointEquiv_val, specPointEquiv_val, ← Spec.map_comp]
  constructor
  · intro h
    have hh := Spec.map_injective h
    exact AlgHom.ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hh) x
  · rintro rfl
    rfl
end AffineCoordinates

section SmoothMatrixSpace
universe u
variable {O V : Type u} [CommRing O] [CommRing V] [Algebra O V]
  [Module.Finite O V] [Module.Projective O V]
local notation "Idx" n:max r:max => (Fin r × Fin r × Fin (n+1))
local notation "Coor" n:max r:max => SymmetricAlgebra O (Module.Dual O (Idx n r → V))

private def universalCoefficients (n r : ℕ) : Idx n r → (Coor n r) ⊗[O] V :=
  (coefficientAlgEquiv (O := O) (V := V) (Idx n r) (Coor n r)).symm (AlgHom.id O _)

private def invertibilityElement (n r : ℕ) : Coor n r :=
  coefficientNorm (Matrix.of (fun i j : Fin r => universalCoefficients (O := O) (V := V) n r (i,j,0))).det

private theorem invertibilityElement_unit (n r : ℕ) {R : Type u} [CommRing R] [Algebra O R]
    (v : Idx n r → R ⊗[O] V) :
    IsUnit (coefficientAlgEquiv (O := O) (V := V) (Idx n r) R v (invertibilityElement (O := O) (V := V) n r)) ↔
      IsUnit (Matrix.of fun i j : Fin r => v (i,j,0)) := by
  let f := coefficientAlgEquiv (O := O) (V := V) (Idx n r) R v
  let a := universalCoefficients (O := O) (V := V) n r
  let g := Algebra.TensorProduct.map f (AlgHom.id O V)
  have hu : (fun i => g (a i)) = v := by
    apply (coefficientAlgEquiv (O := O) (V := V) (Idx n r) R).injective
    rw [coefficientAlgEquiv_natural]
    have h : coefficientAlgEquiv (O := O) (V := V) (Idx n r) (Coor n r) a = AlgHom.id O _ :=
      (coefficientAlgEquiv (O := O) (V := V) (Idx n r) (Coor n r)).apply_symm_apply _
    rw [h, AlgHom.comp_id]
  change IsUnit (f (coefficientNorm (Matrix.of (fun i j : Fin r => a (i,j,0))).det)) ↔ _
  rw [← coefficientNorm_map, coefficientNorm_unit]
  have hm : (Matrix.of (fun i j : Fin r => a (i,j,0))).map g =
      Matrix.of (fun i j : Fin r => v (i,j,0)) :=
    Matrix.ext fun i j => congrFun hu (i,j,0)
  have hdet : g (Matrix.of (fun i j : Fin r => a (i,j,0))).det =
      (Matrix.of (fun i j : Fin r => v (i,j,0))).det :=
    (RingHom.map_det g.toRingHom _).trans (congrArg Matrix.det hm)
  rw [hdet, Matrix.isUnit_iff_isUnit_det]

private def matrixCoordinateEquiv (n r : ℕ) (R : Type u) [CommRing R] [Algebra O R] :
    {v : Idx n r → R ⊗[O] V // IsUnit (Matrix.of fun i j : Fin r => v (i,j,0))} ≃
      (Localization.Away (invertibilityElement (O := O) (V := V) n r) →ₐ[O] R) :=
  ((coefficientAlgEquiv (O := O) (V := V) (Idx n r) R).subtypeEquiv
    (fun v => (invertibilityElement_unit n r v).symm)).trans (localizationPointsEquiv _)

private theorem matrixCoordinateEquiv_natural
    (n r : ℕ) {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
    (f : R →ₐ[O] S)
    (v : {v : Idx n r → R ⊗[O] V // IsUnit (Matrix.of fun i j : Fin r => v (i,j,0))})
    (w : {v : Idx n r → S ⊗[O] V // IsUnit (Matrix.of fun i j : Fin r => v (i,j,0))}) :
    matrixCoordinateEquiv n r S w = f.comp (matrixCoordinateEquiv n r R v) ↔
      w.val = fun i => Algebra.TensorProduct.map f (AlgHom.id O V) (v.val i) := by
  rw [matrixCoordinateEquiv, matrixCoordinateEquiv, Equiv.trans_apply, Equiv.trans_apply,
    localizationPointsEquiv_natural]
  change coefficientAlgEquiv (O := O) (V := V) (Idx n r) S w.val =
    f.comp (coefficientAlgEquiv (O := O) (V := V) (Idx n r) R v.val) ↔ _
  rw [← coefficientAlgEquiv_natural, (coefficientAlgEquiv (O := O) (V := V) (Idx n r) S).injective.eq_iff]

/-- Finite projective coefficient spaces with an invertible constant matrix are represented
by a smooth affine scheme. The determinant norm cuts out the desired principal open. -/
theorem matrix_coefficient_model (n r : ℕ) :
    ∃ J : FiniteModel O (fun R _ _ =>
      {v : Idx n r → R ⊗[O] V // IsUnit (Matrix.of fun i j : Fin r => v (i,j,0))}),
      Smooth J.π ∧ IsAffineHom J.π ∧
      ∀ {R S : Type u} [CommRing R] [Algebra O R] [CommRing S] [Algebra O S]
        (f : R →ₐ[O] S) v w,
        (J.pt S w).val = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (J.pt R v).val ↔
          w.val = fun i => Algebra.TensorProduct.map f (AlgHom.id O V) (v.val i) := by
  let A := Coor n r
  let d := invertibilityElement (O := O) (V := V) n r
  let L := Localization.Away d
  let π := Spec.map (CommRingCat.ofHom (algebraMap O L))
  have : Algebra.Smooth O A := symmetric_smooth
  have : Algebra.Smooth A L := Algebra.Smooth.of_isLocalization_Away d
  have : Algebra.Smooth O L := Algebra.Smooth.comp O A L
  have hs : Smooth π := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  have hft : LocallyOfFiniteType π := inferInstance
  have ha : IsAffineHom π := inferInstance
  have hqc : QuasiCompact π := inferInstance
  let J : FiniteModel O (fun R _ _ =>
      {v : Idx n r → R ⊗[O] V // IsUnit (Matrix.of fun i j : Fin r => v (i,j,0))}) :=
    ⟨Spec (.of L), π, hft, hqc, fun R _ _ => (matrixCoordinateEquiv n r R).trans specPointEquiv⟩
  refine ⟨J, hs, ha, ?_⟩
  intro R S _ _ _ _ f v w
  exact (specPointEquiv_natural f (matrixCoordinateEquiv n r R v) (matrixCoordinateEquiv n r S w)).trans
    (matrixCoordinateEquiv_natural n r f v w)

end SmoothMatrixSpace

end Masullo.PartIV.Shtukas
