module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_IntegralEtale
public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Singular
public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Coefficients
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.FieldTransfer
import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBetti_Imports

/-!
# Integral étale–Betti comparison

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Given the natural finite Artin
comparison on the complex fibre, pass to the actual inverse limit over ℂₚ.
The field comparison can be supplied independently or obtained from the fixed
embeddings. Under `ProperRestriction` the latter is the specified composite via ℚ̄.

We work on singular chains so every pullback is defined on the same complexes.
`Coefficients.compare` uses finiteness in the next degree to kill the compatible
Bockstein boundaries in the limit. Finite-level reduction of integral cohomology
need not be surjective.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison

open CategoryTheory Limits AlgebraicGeometry HomologicalComplex
open Masullo.ADI.Scholze
open IntegralEtale (actualPi actualPi_reduce actualPi_smul actualPi_ext etalePullback
  actualPi_etalePullback padicFiberMap)
open scoped TensorProduct

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "Sing" => CategoryTheory.Functor.obj
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)) (ModuleCat.of ℤ ℤ)

section Singular

variable {N : ℕ+} {Z : Scheme.{0}} {X Y : Over Base(N)}

/-- Integral singular chains of the complex points, as used by `bettiCoh`. -/
@[expose] def singularChains (g : Z ⟶ Base(N)) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (Sing).obj (complexPoints g)

/-- Pullback of cochains with finite coefficients along the map of complex points. -/
@[expose] def singularFinitePullback (p : Nat.Primes) (f : X ⟶ Y) (k : ℕ) :
    Coefficients.cochains (singularChains Y.hom) (ZMod (p.val ^ k)) ⟶
      Coefficients.cochains (singularChains X.hom) (ZMod (p.val ^ k)) :=
  CochainComplex.ofHom (fun j => ModuleCat.ofHom {
    toFun := fun q => q.comp (((Sing).map (complexPointsMap f)).f j).hom
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }) (by
      intro j
      dsimp only [Coefficients.cochains, CochainComplex.of]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun q => LinearMap.ext fun x => ?_)
      exact congrArg q (congrArg (fun m => m.hom x)
        (((Sing).map (complexPointsMap f)).comm (j + 1) j)))

/-- Reducing values commutes with precomposition on integral singular chains. -/
theorem singularFinitePullback_reduction (p : Nat.Primes) (f : X ⟶ Y) (k : ℕ) :
    singularPullback (complexPointsMap f) ≫ Coefficients.reduction (singularChains X.hom) p k =
      Coefficients.reduction (singularChains Y.hom) p k ≫ singularFinitePullback p f k := by
  exact HomologicalComplex.Hom.ext (funext fun _ => ModuleCat.hom_ext
    (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl))

private theorem homologyMap_square {C D E G : CochainComplex (ModuleCat.{0} ℤ) ℕ}
    (a : C ⟶ D) (b : D ⟶ G) (c : C ⟶ E) (d : E ⟶ G) (h : a ≫ b = c ≫ d) (n : ℕ)
    (x : C.homology n) :
    homologyMap b n (homologyMap a n x) = homologyMap d n (homologyMap c n x) := by
  have he : homologyMap a n ≫ homologyMap b n = homologyMap c n ≫ homologyMap d n := by
    rw [← homologyMap_comp, ← homologyMap_comp, h]
  exact ConcreteCategory.congr_hom he x

/-- Reduction of the integral Betti pullback agrees with finite-coefficient pullback. -/
theorem reduction_bettiPullback (p : Nat.Primes) (f : X ⟶ Y) (k n : ℕ)
    (x : bettiCoh Y.hom n) :
    homologyMap (Coefficients.reduction (singularChains X.hom) p k) n (bettiPullback n f x) =
      homologyMap (singularFinitePullback p f k) n
        (homologyMap (Coefficients.reduction (singularChains Y.hom) p k) n x) :=
  homologyMap_square (singularPullback (complexPointsMap f)) _ _ _
    (singularFinitePullback_reduction p f k) n x

end Singular

/-- Paper: Complete proof of Theorem I.3.5.3.2, pp. 103–104. The finite Artin
comparison on smooth proper complex fibres, as a hypothesis. It compares the
full finite cohomology groups and commutes with reduction and pullback. -/
structure ArtinFiniteComparison (p : Nat.Primes) where
  artinFinite : ∀ {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}, Smooth g → IsProper g →
    ∀ k n : ℕ, FinEtC p g k n ≃+
      (Coefficients.cochains (singularChains g) (ZMod (p.val ^ k))).homology n
  artinFinite_reduce : ∀ {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}
    (hg : Smooth g) (hp : IsProper g) (k n : ℕ) (x : FinEtC p g (k + 1) n),
    artinFinite hg hp k n
        ((finiteEtaleFunctor (pullback g (complexSpec N)) n).map (reduce p k) x) =
      homologyMap (Coefficients.transition (singularChains g) p k) n
        (artinFinite hg hp (k + 1) n x)
  artinFinite_pullback : ∀ {N : ℕ+} {X Y : Over Base(N)}
    (s : Smooth X.hom) (t : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (k n : ℕ) (x : FinEtC p Y.hom k n),
    artinFinite s hX k n
        ((finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k) x) =
      homologyMap (singularFinitePullback p f k) n (artinFinite t hY k n x)

/-- A change of closed field for finite coefficients on smooth proper schemes,
natural in the scheme and compatible with the coefficient tower. -/
structure FiniteFieldComparison (p : Nat.Primes) where
  iso : ∀ {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}, Smooth g → IsProper g →
    ∀ k n : ℕ, FinEtCp p g k n ≃+ FinEtC p g k n
  iso_reduce : ∀ {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}
    (hg : Smooth g) (hp : IsProper g) (k n : ℕ) (x : FinEtCp p g (k + 1) n),
    iso hg hp k n ((finiteEtaleFunctor (pullback g (padicSpec p N)) n).map (reduce p k) x) =
      (finiteEtaleFunctor (pullback g (complexSpec N)) n).map (reduce p k)
        (iso hg hp (k + 1) n x)
  iso_pullback : ∀ {N : ℕ+} {X Y : Over Base(N)}
    (s : Smooth X.hom) (t : Smooth Y.hom) (hX : IsProper X.hom) (hY : IsProper Y.hom)
    (f : X ⟶ Y) (k n : ℕ) (x : FinEtCp p Y.hom k n),
    iso s hX k n
        ((finiteEtaleMap ((Over.pullback (padicSpec p N)).map f).left n).app (coeff p k) x) =
      (finiteEtaleMap ((Over.pullback (complexSpec N)).map f).left n).app (coeff p k)
        (iso t hY k n x)

section Field

variable {p : Nat.Primes} {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}

/-- The finite field comparison induced by one extension of the two fixed embeddings. -/
@[expose] def FiniteFieldComparison.ofEmbeddings (e : Embeddings p) : FiniteFieldComparison p where
  iso _ hp := changeClosed e hp
  iso_reduce _ hp := changeClosed_reduce e hp
  iso_pullback _ _ hX hY := changeClosed_pullback e hX hY

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Under proper base change,
go back to ℚ̄ along the p-adic embedding and restrict along the complex embedding. -/
@[expose] def specifiedChangeClosed (bc : ProperRestriction) (e : Embeddings p)
    (hp : IsProper g) (k n : ℕ) : FinEtCp p g k n ≃+ FinEtC p g k n :=
  (AddEquiv.ofBijective _ (restrictPadic_bijective bc e hp k n)).symm.trans
    (AddEquiv.ofBijective _ (restrictComplex_bijective bc e hp k n))

/-- The extension gives the specified two restrictions whenever proper base change holds. -/
theorem changeClosed_eq_specifiedChangeClosed (bc : ProperRestriction) (e : Embeddings p)
    (hp : IsProper g) (k n : ℕ) : changeClosed e hp k n = specifiedChangeClosed bc e hp k n :=
  changeClosed_eq_of_properRestriction bc e hp k n

end Field

section Coordinates

variable {p : Nat.Primes} [Fact p.val.Prime] {N : ℕ+} {Z : Scheme.{0}}
  (g : Z ⟶ Base(N)) (n : ℕ)

private theorem actualPi_kill (k : ℕ) (y : etaleCohomology p g n) :
    actualPi p g n k ((p.val : ℤ_[p.val]) ^ k • y) = 0 := by
  have he : IntegralEtale.scale p k ((p.val : ℤ_[p.val]) ^ k) = 0 := by
    apply AddCommGrpCat.ext
    intro a
    apply ULift.ext
    change PadicInt.toZModPow k ((p.val : ℤ_[p.val]) ^ k) * a.down = 0
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  rw [actualPi_smul, he, Functor.map_zero]
  rfl

/-- Lift an additive family by assembling compatible coordinates pointwise. -/
private theorem actualPi_liftAdd {H : Type} [AddCommGroup H]
    (a : ∀ k, H →+ FinEtCp p g k n)
    (ha : ∀ k x, (finiteEtaleFunctor (pullback g (padicSpec p N)) n).map (reduce p k)
      (a (k + 1) x) = a k x) :
    ∃ b : H →+ etaleCohomology p g n, ∀ k x, actualPi p g n k (b x) = a k x := by
  let b (x : H) := IntegralEtale.ofCompatible p g n (fun k => a k x) (fun k => ha k x)
  have hb (k : ℕ) (x : H) : actualPi p g n k (b x) = a k x :=
    IntegralEtale.actualPi_ofCompatible p g n _ _ k
  refine ⟨⟨⟨b, ?_⟩, ?_⟩, hb⟩
  · apply actualPi_ext p g n
    intro k
    rw [hb, map_zero, map_zero]
    rfl
  · intro x y
    apply actualPi_ext p g n
    intro k
    rw [map_add, hb, hb, hb, map_add]
    rfl

/-- The two definitions of finite pullback use the same map of Ext groups. -/
private theorem actualPi_pullback {X Y : Over Base(N)} (f : X ⟶ Y) (k : ℕ)
    (x : etaleCohomology p Y.hom n) :
    actualPi p X.hom n k (etalePullback p n f x) =
      (finiteEtaleMap ((Over.pullback (padicSpec p N)).map f).left n).app (coeff p k)
        (actualPi p Y.hom n k x) := by
  rw [actualPi_etalePullback]
  exact (IntegralEtale.finiteEtaleMap_apply (padicFiberMap p f) n (coeff p k) _).trans
    (finiteEtaleMap_eq_pullback (padicFiberMap p f) n (coeff p k) _).symm

end Coordinates

section Finiteness

variable {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}

open scoped Simplicial in
private theorem chains_projective (g : Z ⟶ Base(N)) (j : ℕ) :
    Module.Projective ℤ ((singularChains g).X j) := by
  have : Projective ((singularChains g).X j) :=
    inferInstanceAs (Projective (∐ fun _ : (TopCat.toSSet.obj (complexPoints g)) _⦋j⦌ =>
      ModuleCat.of ℤ ℤ))
  exact ModuleCat.projective_of_module_projective _

private theorem finite_betti (R : Type) [CommRing R] (hg : Smooth g) (hp : IsProper g) (n : ℕ) :
    Module.Finite R (R ⊗[ℤ] bettiCoh g n) := by
  have := bettiCoh_finite_int g hg hp n
  infer_instance

-- The localization in `Coefficients.compare` serves only to detect p-primary torsion.
-- With integral finiteness available, inverting 1 works simultaneously for every p.
local notation "L₁" => LaurentSeries B(1)

private theorem noetherian_betti (hg : Smooth g) (hp : IsProper g) (n : ℕ) :
    IsNoetherian L₁ (L₁ ⊗[ℤ] bettiCoh g n) := by
  obtain ⟨_, _⟩ := bettiL_pid 1
  have := finite_betti L₁ hg hp n
  exact isNoetherian_of_isNoetherianRing_of_finite _ _

end Finiteness

section Finite

variable {p : Nat.Primes} {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}
  {X Y : Over Base(N)} (F : FiniteFieldComparison p) (A : ArtinFiniteComparison p)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The finite comparison from the
p-adic fibre to singular cohomology, with the field comparison left as a parameter. -/
@[expose] def finiteEtaleBetti (hg : Smooth g) (hp : IsProper g) (k n : ℕ) :
    FinEtCp p g k n ≃+ (Coefficients.cochains (singularChains g) (ZMod (p.val ^ k))).homology n :=
  (F.iso hg hp k n).trans (A.artinFinite hg hp k n)

/-- The composite finite comparison commutes with reduction. -/
theorem finiteEtaleBetti_reduce (hg : Smooth g) (hp : IsProper g) (k n : ℕ)
    (x : FinEtCp p g (k + 1) n) :
    finiteEtaleBetti F A hg hp k n
        ((finiteEtaleFunctor (pullback g (padicSpec p N)) n).map (reduce p k) x) =
      homologyMap (Coefficients.transition (singularChains g) p k) n
        (finiteEtaleBetti F A hg hp (k + 1) n x) :=
  (congrArg (A.artinFinite hg hp k n) (F.iso_reduce hg hp k n x)).trans
    (A.artinFinite_reduce hg hp k n _)

/-- The composite finite comparison commutes with pullback. -/
theorem finiteEtaleBetti_pullback (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (k n : ℕ)
    (x : FinEtCp p Y.hom k n) :
    finiteEtaleBetti F A s hX k n
        ((finiteEtaleMap ((Over.pullback (padicSpec p N)).map f).left n).app (coeff p k) x) =
      homologyMap (singularFinitePullback p f k) n (finiteEtaleBetti F A t hY k n x) :=
  (congrArg (A.artinFinite s hX k n) (F.iso_pullback s t hX hY f k n x)).trans
    (A.artinFinite_pullback s t hX hY f k n _)

end Finite

section BettiCoordinates

variable (p : Nat.Primes) [Fact p.val.Prime]

/-- Extend an integral map killed by `p^k` by first reducing the p-adic scalar. -/
private def extendReduction {H K : Type} [AddCommGroup H] [Module ℤ H]
    [AddCommGroup K] (k : ℕ) (r : H →+ K) (hr : p.val ^ k • r = 0) :
    (ℤ_[p.val] ⊗[ℤ] H) →+ K :=
  let a := ZMod.lift (p.val ^ k) ⟨zmultiplesHom _ r, by
    rw [zmultiplesHom_apply, natCast_zsmul, hr]⟩
  let b := a.comp (PadicInt.toZModPow k).toAddMonoidHom
  TensorProduct.liftAddHom b (by
    intro z a x
    exact (DFunLike.congr_fun (map_zsmul b z a) x).trans
      ((congrArg (b a) (int_smul_eq_zsmul (inferInstance : Module ℤ H) z x)).trans
        (map_zsmul (b a) z x)).symm)

private theorem extendReduction_tmul {H K : Type} [AddCommGroup H] [Module ℤ H]
    [AddCommGroup K] (k : ℕ) (r : H →+ K) (hr : p.val ^ k • r = 0)
    (a : ℤ_[p.val]) (x : H) :
    extendReduction p k r hr (a ⊗ₜ[ℤ] x) = (PadicInt.toZModPow k a).val • r x := by
  let u : {f : ℤ →+ (H →+ K) // f (p.val ^ k : ℕ) = 0} :=
    ⟨zmultiplesHom _ r, by rw [zmultiplesHom_apply, natCast_zsmul, hr]⟩
  have h := ZMod.lift_coe (p.val ^ k) u ((PadicInt.toZModPow k a).val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  change ZMod.lift _ u (PadicInt.toZModPow k a) = (_ : ℤ) • r at h
  rw [natCast_zsmul] at h
  exact DFunLike.congr_fun h x

private theorem reduction_killed (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n k : ℕ) :
    p.val ^ k • (homologyMap (Coefficients.reduction C p k) n).hom.toAddMonoidHom = 0 := by
  have h : p.val ^ k • Coefficients.reduction C p k = 0 := by
    refine HomologicalComplex.Hom.ext (funext fun j => ModuleCat.hom_ext
      (LinearMap.ext fun (f : C.X j →ₗ[ℤ] ℤ) => LinearMap.ext fun x => ?_))
    change p.val ^ k • (((f : C.X j →ₗ[ℤ] ℤ) x : ℤ) : ZMod (p.val ^ k)) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have he := congrArg (fun u => (homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) n).map u) h
  rw [Functor.map_nsmul, Functor.map_zero] at he
  exact congrArg (fun f => f.hom.toAddMonoidHom) he

variable {N : ℕ+} {Z : Scheme.{0}} (g : Z ⟶ Base(N)) (n k : ℕ)

/-- The Betti coordinate at level `k`. Reduce the scalar and the integral
cochain values modulo `p^k` before passing to finite-coefficient cohomology. -/
def bettiPi : (ℤ_[p.val] ⊗[ℤ] bettiCoh g n) →+
    (Coefficients.cochains (singularChains g) (ZMod (p.val ^ k))).homology n :=
  extendReduction p k _ (reduction_killed p (singularChains g) n k)

/-- Formula for a Betti coordinate on pure tensors. -/
theorem bettiPi_tmul (a : ℤ_[p.val]) (x : bettiCoh g n) :
    bettiPi p g n k (a ⊗ₜ[ℤ] x) = (PadicInt.toZModPow k a).val •
      homologyMap (Coefficients.reduction (singularChains g) p k) n x :=
  extendReduction_tmul p k _ (reduction_killed p (singularChains g) n k) a x

private theorem actualPi_scalar (a : ℤ_[p.val]) (y : etaleCohomology p g n) :
    actualPi p g n k (a • y) = (PadicInt.toZModPow k a).val • actualPi p g n k y := by
  let m := (PadicInt.toZModPow k a).val
  have h : IntegralEtale.scale p k a = IntegralEtale.scale p k (m : ℤ_[p.val]) := by
    unfold IntegralEtale.scale
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [actualPi_smul, h, ← actualPi_smul, Nat.cast_smul_eq_nsmul, map_nsmul]

end BettiCoordinates

section Limit

variable {p : Nat.Primes} [Fact p.val.Prime] {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}
  (F : FiniteFieldComparison p) (A : ArtinFiniteComparison p)

private theorem exists_inverse (hg : Smooth g) (hp : IsProper g) (n : ℕ) :
    ∃ b : (ℤ_[p.val] ⊗[ℤ] bettiCoh g n) ≃ₗ[ℤ_[p.val]] etaleCohomology p g n,
      ∀ (k : ℕ) (x : bettiCoh g n), actualPi p g n k (b (1 ⊗ₜ[ℤ] x)) =
        (finiteEtaleBetti F A hg hp k n).symm
          (homologyMap (Coefficients.reduction (singularChains g) p k) n x) := by
  let C := singularChains g
  let H (j : ℕ) := (Coefficients.cochains C ℤ).homology j
  let L := LaurentSeries B(1)
  have : IsNoetherian L (L ⊗[ℤ] H (n + 1)) := noetherian_betti hg hp (n + 1)
  have : Module.Finite ℤ_[p.val] (ℤ_[p.val] ⊗[ℤ] H n) := finite_betti _ hg hp n
  refine Coefficients.compare C p n (N := 1) p.property.not_dvd_one (chains_projective g)
    (A := fun k => FinEtCp p g k n) (actualPi p g n)
    (fun k => ((finiteEtaleFunctor (pullback g (padicSpec p N)) n).map (reduce p k)).hom)
    (actualPi_reduce p g n) (fun _ _ => actualPi_ext p g n) (actualPi_kill g n)
    (actualPi_liftAdd g n) (fun k => (finiteEtaleBetti F A hg hp k n).symm) ?_
  intro k y
  apply (finiteEtaleBetti F A hg hp k n).eq_symm_apply.mpr
  exact (finiteEtaleBetti_reduce F A hg hp k n _).trans
    (congrArg (homologyMap (Coefficients.transition C p k) n)
      ((finiteEtaleBetti F A hg hp (k + 1) n).apply_symm_apply y))

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The integral comparison
for any compatible field and Artin comparisons. Integral Betti finiteness in
degrees `n` and `n + 1` follows from smoothness and properness. -/
def etaleBettiOfFinite (hg : Smooth g) (hp : IsProper g) (n : ℕ) :
    etaleCohomology p g n ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g n) :=
  (exists_inverse F A hg hp n).choose.symm

/-- Every coordinate of the inverse on an integral generator is obtained by
reducing the cochains and applying the inverse finite comparison. -/
theorem actualPi_etaleBettiOfFinite_symm (hg : Smooth g) (hp : IsProper g) (k n : ℕ)
    (x : bettiCoh g n) :
    actualPi p g n k ((etaleBettiOfFinite F A hg hp n).symm (1 ⊗ₜ[ℤ] x)) =
      (finiteEtaleBetti F A hg hp k n).symm
        (homologyMap (Coefficients.reduction (singularChains g) p k) n x) :=
  (exists_inverse F A hg hp n).choose_spec k x

/-- The integral comparison induces the given comparison at each actual
coordinate, for arbitrary integral étale classes. -/
theorem bettiPi_etaleBettiOfFinite (hg : Smooth g) (hp : IsProper g) (k n : ℕ)
    (y : etaleCohomology p g n) :
    bettiPi p g n k (etaleBettiOfFinite F A hg hp n y) =
      finiteEtaleBetti F A hg hp k n (actualPi p g n k y) := by
  obtain ⟨z, rfl⟩ := (etaleBettiOfFinite F A hg hp n).symm.surjective y
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    rw [map_add, map_add, map_add, hz, hw]
    exact (map_add (finiteEtaleBetti F A hg hp k n) _ _).symm
  | tmul a x =>
    have ha : a ⊗ₜ[ℤ] x = a • ((1 : ℤ_[p.val]) ⊗ₜ[ℤ] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [bettiPi_tmul, ha, map_smul, actualPi_scalar, actualPi_etaleBettiOfFinite_symm]
    symm
    refine (map_nsmul (finiteEtaleBetti F A hg hp k n) _ _).trans ?_
    rw [AddEquiv.apply_symm_apply]

/-- The inverse coordinate equations on integral generators determine the
comparison uniquely, independently of the choice in `Coefficients.compare`. -/
theorem etaleBettiOfFinite_unique (hg : Smooth g) (hp : IsProper g) (n : ℕ)
    (b : etaleCohomology p g n ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g n))
    (hb : ∀ (k : ℕ) (x : bettiCoh g n), actualPi p g n k (b.symm (1 ⊗ₜ[ℤ] x)) =
      (finiteEtaleBetti F A hg hp k n).symm
        (homologyMap (Coefficients.reduction (singularChains g) p k) n x)) :
    b = etaleBettiOfFinite F A hg hp n := by
  have h : b.symm.toLinearMap = (etaleBettiOfFinite F A hg hp n).symm.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    apply LinearMap.ext_ring
    apply LinearMap.ext
    intro x
    apply actualPi_ext p g n
    exact fun k => (hb k x).trans (actualPi_etaleBettiOfFinite_symm F A hg hp k n x).symm
  exact congrArg LinearEquiv.symm (LinearEquiv.toLinearMap_injective h)

end Limit

section Naturality

variable {p : Nat.Primes} [Fact p.val.Prime] {N : ℕ+} {X Y : Over Base(N)}
  (F : FiniteFieldComparison p) (A : ArtinFiniteComparison p)

private theorem inverse_pullback (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (n : ℕ) (x : bettiCoh Y.hom n) :
    (etaleBettiOfFinite F A s hX n).symm (1 ⊗ₜ[ℤ] bettiPullback n f x) =
      etalePullback p n f ((etaleBettiOfFinite F A t hY n).symm (1 ⊗ₜ[ℤ] x)) := by
  apply actualPi_ext p X.hom n
  intro k
  rw [actualPi_etaleBettiOfFinite_symm, actualPi_pullback, actualPi_etaleBettiOfFinite_symm]
  apply (finiteEtaleBetti F A s hX k n).symm_apply_eq.mpr
  rw [finiteEtaleBetti_pullback F A s t hX hY f, AddEquiv.apply_symm_apply]
  exact reduction_bettiPullback p f k n x

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 104. The integral comparison
intertwines the actual étale pullback and scalar extension of the Betti pullback.
It suffices to compare the inverse maps on the integral generators. -/
theorem etaleBettiOfFinite_naturality (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (n : ℕ) :
    (etaleBettiOfFinite F A s hX n).toLinearMap ∘ₗ etalePullback p n f =
      (bettiPullback n f).baseChange ℤ_[p.val] ∘ₗ (etaleBettiOfFinite F A t hY n).toLinearMap := by
  let a := etaleBettiOfFinite F A s hX n
  let b := etaleBettiOfFinite F A t hY n
  have h : a.symm.toLinearMap ∘ₗ (bettiPullback n f).baseChange ℤ_[p.val] =
      etalePullback p n f ∘ₗ b.symm.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    apply LinearMap.ext_ring
    exact LinearMap.ext (inverse_pullback F A s t hX hY f n)
  apply LinearMap.ext
  intro y
  apply a.symm.injective
  have hy := LinearMap.congr_fun h (b y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at hy
  exact (a.symm_apply_apply _).trans hy.symm

end Naturality

section Embeddings

variable {p : Nat.Primes} [Fact p.val.Prime] {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)}
  {X Y : Over Base(N)} (e : Embeddings p) (A : ArtinFiniteComparison p)

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. The ℤₚ-linear comparison
for fixed embeddings and a natural finite Artin comparison. -/
def etaleBetti (hg : Smooth g) (hp : IsProper g) (n : ℕ) :
    etaleCohomology p g n ≃ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] bettiCoh g n) :=
  etaleBettiOfFinite (.ofEmbeddings e) A hg hp n

/-- The Betti coordinate of an integral étale class is obtained by applying
the field and Artin comparisons to its actual coordinate. -/
theorem bettiPi_etaleBetti (hg : Smooth g) (hp : IsProper g) (k n : ℕ)
    (y : etaleCohomology p g n) :
    bettiPi p g n k (etaleBetti e A hg hp n y) =
      A.artinFinite hg hp k n (changeClosed e hp k n (actualPi p g n k y)) :=
  bettiPi_etaleBettiOfFinite (.ofEmbeddings e) A hg hp k n y

/-- Under proper base change the forward comparison uses the specified
restrictions through ℚ̄ at every level. -/
theorem bettiPi_etaleBetti_of_properRestriction (bc : ProperRestriction)
    (hg : Smooth g) (hp : IsProper g) (k n : ℕ) (y : etaleCohomology p g n) :
    bettiPi p g n k (etaleBetti e A hg hp n y) =
      A.artinFinite hg hp k n (specifiedChangeClosed bc e hp k n (actualPi p g n k y)) := by
  rw [bettiPi_etaleBetti, changeClosed_eq_specifiedChangeClosed bc]

/-- The inverse on integral generators recovers the original finite comparisons
in every coordinate of the defining inverse limit. -/
theorem actualPi_etaleBetti_symm (hg : Smooth g) (hp : IsProper g) (k n : ℕ)
    (x : bettiCoh g n) :
    actualPi p g n k ((etaleBetti e A hg hp n).symm (1 ⊗ₜ[ℤ] x)) =
      (changeClosed e hp k n).symm ((A.artinFinite hg hp k n).symm
        (homologyMap (Coefficients.reduction (singularChains g) p k) n x)) :=
  actualPi_etaleBettiOfFinite_symm (.ofEmbeddings e) A hg hp k n x

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Under proper base change,
the inverse uses exactly the two specified restrictions through ℚ̄. -/
theorem actualPi_etaleBetti_symm_of_properRestriction (bc : ProperRestriction)
    (hg : Smooth g) (hp : IsProper g) (k n : ℕ) (x : bettiCoh g n) :
    actualPi p g n k ((etaleBetti e A hg hp n).symm (1 ⊗ₜ[ℤ] x)) =
      (specifiedChangeClosed bc e hp k n).symm ((A.artinFinite hg hp k n).symm
        (homologyMap (Coefficients.reduction (singularChains g) p k) n x)) := by
  rw [actualPi_etaleBetti_symm, changeClosed_eq_specifiedChangeClosed bc]

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 104. The same embeddings and
finite Artin comparison give a commuting square for every morphism over the base. -/
theorem etaleBetti_naturality (s : Smooth X.hom) (t : Smooth Y.hom)
    (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (n : ℕ) :
    (etaleBetti e A s hX n).toLinearMap ∘ₗ etalePullback p n f =
      (bettiPullback n f).baseChange ℤ_[p.val] ∘ₗ (etaleBetti e A t hY n).toLinearMap :=
  etaleBettiOfFinite_naturality (.ofEmbeddings e) A s t hX hY f n

end Embeddings

end Masullo.Complete.BettiLattices.EtaleComparison
