module

public import Masullo.PartIV.Chapter2.ModuliDescent

/-! Complete Part IV, Chapter 2, §IV.2.2.4 ("Families with the arithmetic discs fixed",
`sht:fixedfamily`, pp. 415–416), ring constructions:
* Vanishing of `V_{w,R}` in the first convention whenever `R` is an `F`-algebra (p. 415).
* The fixed-arithmetic-disc rings (IV.2.2.4.1):
  `S(R) = S ⊗_A R` (`FixedGlobalDisc`),
  `P^+_{w,j}(R) = lim_m ((P^+_{w,j,A} / z_j^m) ⊗_A R)` (`FixedDivisionDisc`),
  `P_{w,j}(R) = P^+_{w,j}(R)[1/z_j]` (`FixedPuncturedDisc`),
  where `z_0 = h` and `z_j = d_{v,j}` for `j > 0`.
* Extended restriction maps `S(R) → P^+_{w,j}(R) → P_{w,j}(R)`, extended Frobenius transition
  maps `f_{j+1}^* : P^+_{w,j}(R) → P^+_{w,j+1}(R)` and `P_{w,j}(R) → P_{w,j+1}(R)`, and
  scalar-extension comparison maps to the rings of (IV.2.1.1.2) and (IV.2.1.1.5). -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

section FixedDiscRings

variable {F H : Type*} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- Paper: Complete IV.2.2.4, p. 415. In the first convention (IV.2.1.1.2), if `R` is an
`F`-algebra then every `V_{w,R}` vanishes. -/
theorem localCoeffRing_subsingleton_of_fieldAlgebra {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (R : Type*) [CommRing R]
    [Algebra (𝓞 F) R] [Algebra F R] [IsScalarTower (𝓞 F) F R] :
    Subsingleton (LocalCoeffRing F H w R) := by
  apply LocalCoeffRing.subsingleton_of_ideal_map_top hw R
  have htop : v.asIdeal.map (algebraMap (𝓞 F) F) = ⊤ :=
    (Ideal.eq_bot_or_top _).resolve_left (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
  rw [IsScalarTower.algebraMap_eq (𝓞 F) F R, ← Ideal.map_map, htop, Ideal.map_top]

/-! ### Global fixed-disc ring `S(R) = S ⊗_A R` (`sht:fixedfamily`) -/

section FixedGlobal
variable (F H) (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.2.4, (IV.2.2.4.1) (`sht:fixedfamily`), p. 415. The algebraic tensor
product `S(R) = S ⊗_A R = B⟦h⟧ ⊗_A R`. -/
@[expose] def FixedGlobalDisc : Type _ :=
  PowerSeries (𝓞 H) ⊗[𝓞 F] R

instance instCommRingFixedGlobalDisc : CommRing (FixedGlobalDisc F H R) :=
  inferInstanceAs (CommRing (PowerSeries (𝓞 H) ⊗[𝓞 F] R))

instance instAlgebraFixedGlobalDisc : Algebra (𝓞 F) (FixedGlobalDisc F H R) :=
  inferInstanceAs (Algebra (𝓞 F) (PowerSeries (𝓞 H) ⊗[𝓞 F] R))

/-- Functoriality `S(R) →+* S(R')` induced by `f : R →ₐ[A] R'`. -/
@[expose] def FixedGlobalDisc.baseChange {R R' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') :
    FixedGlobalDisc F H R →+* FixedGlobalDisc F H R' :=
  (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (PowerSeries (𝓞 H))) f).toRingHom

/-- Functoriality of `FixedGlobalDisc.baseChange` on compositions. -/
theorem FixedGlobalDisc.baseChange_comp {R R' R'' : Type*} [CommRing R] [Algebra (𝓞 F) R]
    [CommRing R'] [Algebra (𝓞 F) R'] [CommRing R''] [Algebra (𝓞 F) R'']
    (g' : R' →ₐ[𝓞 F] R'') (f : R →ₐ[𝓞 F] R') :
    FixedGlobalDisc.baseChange F H (g'.comp f) =
      (FixedGlobalDisc.baseChange F H g').comp (FixedGlobalDisc.baseChange F H f) := by
  have h : Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (PowerSeries (𝓞 H))) (g'.comp f) =
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (PowerSeries (𝓞 H))) g').comp
        (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (PowerSeries (𝓞 H))) f) :=
    Algebra.TensorProduct.ext' (fun _ _ => rfl)
  exact congrArg AlgHom.toRingHom h

/-- Paper: Complete IV.2.2.4, p. 415. Canonical scalar-extension ring homomorphism
`S(R) = S ⊗_A R →+* S_R = (B ⊗_A R)⟦h⟧` from (IV.2.2.4.1) to (IV.2.1.1.2). -/
def fixedToGlobalDisc : FixedGlobalDisc F H R →+* GlobalDisc F H R :=
  let fromS : PowerSeries (𝓞 H) →ₐ[𝓞 F] GlobalDisc F H R :=
    { toRingHom := GlobalDisc.fromBase F H R
      commutes' := fun a => by
        change PowerSeries.map Algebra.TensorProduct.includeLeftRingHom
            (algebraMap (𝓞 F) (PowerSeries (𝓞 H)) a) =
          algebraMap (𝓞 F) (PowerSeries ((𝓞 H) ⊗[𝓞 F] R)) a
        rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, PowerSeries.map_C]
        rfl }
  let fromR : R →ₐ[𝓞 F] GlobalDisc F H R :=
    { toRingHom := GlobalDisc.fromParam F H R
      commutes' := fun a => by
        change PowerSeries.C ((1 : 𝓞 H) ⊗ₜ[𝓞 F] (algebraMap (𝓞 F) R a)) =
          algebraMap (𝓞 F) (PowerSeries ((𝓞 H) ⊗[𝓞 F] R)) a
        rw [PowerSeries.algebraMap_apply]
        congr 1
        change (1 : 𝓞 H) ⊗ₜ[𝓞 F] (algebraMap (𝓞 F) R a) =
          (algebraMap (𝓞 F) (𝓞 H) a) ⊗ₜ[𝓞 F] (1 : R)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          ← Algebra.algebraMap_eq_smul_one] }
  (Algebra.TensorProduct.lift fromS fromR (fun _ _ => mul_comm _ _)).toRingHom

/-- Characterizing equation for `fixedToGlobalDisc` on pure tensors `s ⊗ₜ r`. -/
@[simp] theorem fixedToGlobalDisc_tmul (s : PowerSeries (𝓞 H)) (r : R) :
    fixedToGlobalDisc F H R (s ⊗ₜ[𝓞 F] r) =
      GlobalDisc.fromBase F H R s * GlobalDisc.fromParam F H R r := by
  rfl

end FixedGlobal

/-! ### Local fixed-disc rings `P^+_{w,j}(R)` and `P_{w,j}(R)` (`sht:fixedfamily`) -/

section FixedLocal

variable {g : Ground F H} {c : CoherentGenerators g}
variable (G : IntegralModel c) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))

section FixedQuot
variable (j m : ℕ)

/-- Paper: Complete IV.2.2.4, (IV.2.2.4.1), p. 415. The truncation `P^+_{w,j,A} / z_j^m`,
where `z_0 = h` and `z_j = d_{v,j}` for `j > 0`. -/
@[expose] def FixedDivisionQuot : Type _ :=
  DivisionDisc G v w (𝓞 F) j ⧸ (Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ m

instance instCommRingFixedDivisionQuot : CommRing (FixedDivisionQuot G v w j m) :=
  inferInstanceAs (CommRing (DivisionDisc G v w (𝓞 F) j ⧸
    (Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ m))

instance instAlgebraBaseFixedDivisionQuot : Algebra (𝓞 F) (FixedDivisionQuot G v w j m) :=
  (((Ideal.Quotient.mk ((Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ m)).comp
    (toDivisionDisc G v w (𝓞 F) j)).comp
    (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)))).toAlgebra

/-- Canonical quotient map `P^+_{w,j,A} →+* P^+_{w,j,A} / z_j^m` valued in `FixedDivisionQuot`. -/
@[expose] def FixedDivisionQuot.mk :
    DivisionDisc G v w (𝓞 F) j →+* FixedDivisionQuot G v w j m :=
  Ideal.Quotient.mk ((Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ m)

end FixedQuot

section FixedDiscDefs
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R] (j : ℕ)

/-- Transition ring map `((P^+_{w,j,A} / z_j^{m+1}) ⊗_A R) →+* ((P^+_{w,j,A} / z_j^m) ⊗_A R)`
in the inverse system (IV.2.2.4.1). -/
@[expose] def fixedDivisionTowerStep (m : ℕ) :
    (FixedDivisionQuot G v w j (m + 1) ⊗[𝓞 F] R) →+* (FixedDivisionQuot G v w j m ⊗[𝓞 F] R) :=
  let tr : FixedDivisionQuot G v w j (m + 1) →ₐ[𝓞 F] FixedDivisionQuot G v w j m :=
    { toRingHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
      commutes' := fun _ => rfl }
  (Algebra.TensorProduct.map tr (AlgHom.id (𝓞 F) R)).toRingHom

/-- Paper: Complete IV.2.2.4, (IV.2.2.4.1) (`sht:fixedfamily`), p. 415. The fixed-arithmetic-disc
formal neighbourhood `P^+_{w,j}(R) = lim_m ((P^+_{w,j,A} / z_j^m) ⊗_A R)`. -/
@[expose] def FixedDivisionDisc : Type _ :=
  TauCeti.ringTowerLimit (A := fun m => FixedDivisionQuot G v w j m ⊗[𝓞 F] R)
    (fixedDivisionTowerStep G v w R j)

instance instCommRingFixedDivisionDisc : CommRing (FixedDivisionDisc G v w R j) :=
  inferInstanceAs (CommRing (TauCeti.ringTowerLimit
    (A := fun m => FixedDivisionQuot G v w j m ⊗[𝓞 F] R)
    (fixedDivisionTowerStep G v w R j)))

/-- Canonical projection `P^+_{w,j}(R) →+* (P^+_{w,j,A} / z_j^m) ⊗_A R`. -/
def FixedDivisionDisc.π (m : ℕ) :
    FixedDivisionDisc G v w R j →+* (FixedDivisionQuot G v w j m ⊗[𝓞 F] R) :=
  TauCeti.ringTowerLimit.π (A := fun k => FixedDivisionQuot G v w j k ⊗[𝓞 F] R)
    (fixedDivisionTowerStep G v w R j) m

/-- Universal property of `P^+_{w,j}(R)` as a tower limit. -/
theorem FixedDivisionDisc.isRingTowerLimit :
    TauCeti.IsRingTowerLimit (A := fun k => FixedDivisionQuot G v w j k ⊗[𝓞 F] R)
      (fixedDivisionTowerStep G v w R j) (FixedDivisionDisc.π G v w R j) := by
  exact TauCeti.isRingTowerLimit_ringTowerLimit (A := fun k => FixedDivisionQuot G v w j k ⊗[𝓞 F] R)
    (fixedDivisionTowerStep G v w R j)

/-- Canonical base-ring map `P^+_{w,j,A} →+* P^+_{w,j}(R)`. -/
def FixedDivisionDisc.fromBase : DivisionDisc G v w (𝓞 F) j →+* FixedDivisionDisc G v w R j :=
  (FixedDivisionDisc.isRingTowerLimit G v w R j).liftRingHom
    (fun m => Algebra.TensorProduct.includeLeftRingHom.comp (FixedDivisionQuot.mk G v w j m))
    (fun _ => by ext x; rfl)

/-- Characterizing equation for `FixedDivisionDisc.fromBase` at level `m`. -/
@[simp] theorem FixedDivisionDisc.π_fromBase (m : ℕ) (x : DivisionDisc G v w (𝓞 F) j) :
    FixedDivisionDisc.π G v w R j m (FixedDivisionDisc.fromBase G v w R j x) =
      FixedDivisionQuot.mk G v w j m x ⊗ₜ[𝓞 F] (1 : R) := by
  exact (FixedDivisionDisc.isRingTowerLimit G v w R j).π_liftRingHom _ _ m x

/-- Canonical parameter map `R →+* P^+_{w,j}(R)`. -/
def FixedDivisionDisc.fromParam : R →+* FixedDivisionDisc G v w R j :=
  (FixedDivisionDisc.isRingTowerLimit G v w R j).liftRingHom
    (fun m => (Algebra.TensorProduct.includeRight (R := 𝓞 F)
      (A := FixedDivisionQuot G v w j m) (B := R)).toRingHom)
    (fun _ => by ext r; rfl)

/-- Characterizing equation for `FixedDivisionDisc.fromParam` at level `m`. -/
@[simp] theorem FixedDivisionDisc.π_fromParam (m : ℕ) (r : R) :
    FixedDivisionDisc.π G v w R j m (FixedDivisionDisc.fromParam G v w R j r) =
      (1 : FixedDivisionQuot G v w j m) ⊗ₜ[𝓞 F] r := by
  exact (FixedDivisionDisc.isRingTowerLimit G v w R j).π_liftRingHom _ _ m r

/-- Functoriality `P^+_{w,j}(R) →+* P^+_{w,j}(R')` induced by `f : R →ₐ[A] R'`. -/
def FixedDivisionDisc.baseChange {R' : Type*} [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    FixedDivisionDisc G v w R j →+* FixedDivisionDisc G v w R' j :=
  (FixedDivisionDisc.isRingTowerLimit G v w R' j).liftRingHom
    (fun m =>
      (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (FixedDivisionQuot G v w j m)) f).toRingHom.comp
        (FixedDivisionDisc.π G v w R j m))
    (fun m => by
      have hsq :
          (fixedDivisionTowerStep G v w R' j m).comp
              (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (FixedDivisionQuot G v w j (m + 1))) f).toRingHom =
            (Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (FixedDivisionQuot G v w j m)) f).toRingHom.comp
              (fixedDivisionTowerStep G v w R j m) := by
        apply RingHom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a r => rfl
        | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
      rw [← RingHom.comp_assoc, hsq, RingHom.comp_assoc,
        (FixedDivisionDisc.isRingTowerLimit G v w R j).comp_eq m])

/-- Characterizing equation for `FixedDivisionDisc.baseChange` at level `m`. -/
@[simp] theorem FixedDivisionDisc.π_baseChange {R' : Type*} [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') (m : ℕ) (x : FixedDivisionDisc G v w R j) :
    FixedDivisionDisc.π G v w R' j m (FixedDivisionDisc.baseChange G v w R j f x) =
      Algebra.TensorProduct.map (AlgHom.id (𝓞 F) (FixedDivisionQuot G v w j m)) f
        (FixedDivisionDisc.π G v w R j m x) := by
  exact (FixedDivisionDisc.isRingTowerLimit G v w R' j).π_liftRingHom _ _ m x

/-- The uniformizer parameter `z_j` (image of `d_{v,j}` with `z_0 = h`) inside `P^+_{w,j}(R)`. -/
@[expose] def fixedDivisionFactor : FixedDivisionDisc G v w R j :=
  FixedDivisionDisc.fromBase G v w R j (divisionFactorDisc G v w (𝓞 F) j)

/-- Paper: Complete IV.2.2.4, (IV.2.2.4.1) (`sht:fixedfamily`), p. 415. The punctured
fixed-arithmetic-disc ring `P_{w,j}(R) = P^+_{w,j}(R)[1 / z_j]`. -/
@[expose] def FixedPuncturedDisc : Type _ :=
  Localization.Away (fixedDivisionFactor G v w R j)

instance instCommRingFixedPuncturedDisc : CommRing (FixedPuncturedDisc G v w R j) :=
  inferInstanceAs (CommRing (Localization.Away (fixedDivisionFactor G v w R j)))

instance instAlgebraFixedPuncturedDisc :
    Algebra (FixedDivisionDisc G v w R j) (FixedPuncturedDisc G v w R j) :=
  inferInstanceAs (Algebra (FixedDivisionDisc G v w R j)
    (Localization.Away (fixedDivisionFactor G v w R j)))

instance instIsLocalizationFixedPuncturedDisc :
    IsLocalization.Away (fixedDivisionFactor G v w R j) (FixedPuncturedDisc G v w R j) :=
  inferInstanceAs (IsLocalization.Away (fixedDivisionFactor G v w R j)
    (Localization.Away (fixedDivisionFactor G v w R j)))

/-- Functoriality `P_{w,j}(R) →+* P_{w,j}(R')` induced by `f : R →ₐ[A] R'`. -/
def FixedPuncturedDisc.baseChange {R' : Type*} [CommRing R'] [Algebra (𝓞 F) R']
    (f : R →ₐ[𝓞 F] R') :
    FixedPuncturedDisc G v w R j →+* FixedPuncturedDisc G v w R' j :=
  IsLocalization.Away.lift (fixedDivisionFactor G v w R j)
    (g := (algebraMap (FixedDivisionDisc G v w R' j) (FixedPuncturedDisc G v w R' j)).comp
      (FixedDivisionDisc.baseChange G v w R j f))
    (by
      rw [RingHom.comp_apply]
      have h : FixedDivisionDisc.baseChange G v w R j f (fixedDivisionFactor G v w R j) =
          fixedDivisionFactor G v w R' j := by
        apply (FixedDivisionDisc.isRingTowerLimit G v w R' j).ext
        intro m
        rw [fixedDivisionFactor, fixedDivisionFactor, FixedDivisionDisc.π_baseChange,
          FixedDivisionDisc.π_fromBase, FixedDivisionDisc.π_fromBase]
        simp
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit (fixedDivisionFactor G v w R' j))

/-- Characterizing equation for `FixedPuncturedDisc.baseChange` on elements of `P^+_{w,j}(R)`. -/
@[simp] theorem FixedPuncturedDisc.baseChange_algebraMap {R' : Type*} [CommRing R']
    [Algebra (𝓞 F) R'] (f : R →ₐ[𝓞 F] R') (x : FixedDivisionDisc G v w R j) :
    FixedPuncturedDisc.baseChange G v w R j f
        (algebraMap (FixedDivisionDisc G v w R j) (FixedPuncturedDisc G v w R j) x) =
      algebraMap (FixedDivisionDisc G v w R' j) (FixedPuncturedDisc G v w R' j)
        (FixedDivisionDisc.baseChange G v w R j f x) := by
  exact IsLocalization.Away.lift_eq (fixedDivisionFactor G v w R j) _ x

private def fixedGlobalToQuot (m : ℕ) : PowerSeries (𝓞 H) →ₐ[𝓞 F] FixedDivisionQuot G v w j m where
  toRingHom :=
    (FixedDivisionQuot.mk G v w j m).comp
      ((globalToDivisionDisc G v w (𝓞 F) j).comp (GlobalDisc.fromBase F H (𝓞 F)))
  commutes' a := by
    change FixedDivisionQuot.mk G v w j m
        (toDivisionDisc G v w (𝓞 F) j
          (localFamilyDiscMap F H w (𝓞 F)
            (GlobalDisc.fromBase F H (𝓞 F) (algebraMap (𝓞 F) (PowerSeries (𝓞 H)) a)))) =
      FixedDivisionQuot.mk G v w j m
        (toDivisionDisc G v w (𝓞 F) j (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a))
    congr 2
    change PowerSeries.map (LocalCoeffRing.fromBaseTensor F H w (𝓞 F))
        (PowerSeries.map Algebra.TensorProduct.includeLeftRingHom
          (algebraMap (𝓞 F) (PowerSeries (𝓞 H)) a)) =
      algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w (𝓞 F))) a
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply,
      PowerSeries.map_C, PowerSeries.map_C]
    congr 1
    apply (LocalCoeffRing.isRingTowerLimit F H w (𝓞 F)).ext
    intro k
    change LocalCoeffRing.π F H w (𝓞 F) k
        (LocalCoeffRing.fromBaseTensor F H w (𝓞 F)
          (algebraMap (𝓞 F) (𝓞 H) a ⊗ₜ[𝓞 F] (1 : 𝓞 F))) =
      LocalCoeffRing.π F H w (𝓞 F) k (LocalCoeffRing.fromParam F H w (𝓞 F) a)
    rw [LocalCoeffRing.π_fromBaseTensor, LocalCoeffRing.π_fromParam]
    have h1 : algebraMap (w.adicCompletionIntegers H) (LocalCoeffQuot H w k)
        (algebraMap (𝓞 H) (w.adicCompletionIntegers H) (algebraMap (𝓞 F) (𝓞 H) a)) =
      algebraMap (𝓞 F) (LocalCoeffQuot H w k) a := rfl
    rw [h1, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- Paper: Complete IV.2.2.4, p. 415. Extended restriction map `S(R) = S ⊗_A R →+* P^+_{w,j}(R)`. -/
def fixedGlobalToDivisionDisc : FixedGlobalDisc F H R →+* FixedDivisionDisc G v w R j :=
  (FixedDivisionDisc.isRingTowerLimit G v w R j).liftRingHom
    (fun m =>
      (Algebra.TensorProduct.map (fixedGlobalToQuot G v w j m) (AlgHom.id (𝓞 F) R)).toRingHom)
    (fun m => by
      let tr : FixedDivisionQuot G v w j (m + 1) →ₐ[𝓞 F] FixedDivisionQuot G v w j m :=
        { toRingHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
          commutes' := fun _ => rfl }
      have h : (Algebra.TensorProduct.map tr (AlgHom.id (𝓞 F) R)).comp
            (Algebra.TensorProduct.map (fixedGlobalToQuot G v w j (m + 1)) (AlgHom.id (𝓞 F) R)) =
          Algebra.TensorProduct.map (fixedGlobalToQuot G v w j m) (AlgHom.id (𝓞 F) R) :=
        Algebra.TensorProduct.ext' (fun _ _ => rfl)
      exact congrArg AlgHom.toRingHom h)

/-- Characterizing equation for `fixedGlobalToDivisionDisc` at level `m` on pure tensors. -/
@[simp] theorem π_fixedGlobalToDivisionDisc_tmul (m : ℕ) (s : PowerSeries (𝓞 H)) (r : R) :
    FixedDivisionDisc.π G v w R j m (fixedGlobalToDivisionDisc G v w R j (s ⊗ₜ[𝓞 F] r)) =
      FixedDivisionQuot.mk G v w j m
        (globalToDivisionDisc G v w (𝓞 F) j (GlobalDisc.fromBase F H (𝓞 F) s)) ⊗ₜ[𝓞 F] r := by
  exact (FixedDivisionDisc.isRingTowerLimit G v w R j).π_liftRingHom _ _ m (s ⊗ₜ[𝓞 F] r)

/-- Paper: Complete IV.2.2.4, p. 415. Extended restriction map `S(R) →+* P_{w,j}(R)`. -/
@[expose] def fixedGlobalToPuncturedDisc : FixedGlobalDisc F H R →+* FixedPuncturedDisc G v w R j :=
  (algebraMap (FixedDivisionDisc G v w R j) (FixedPuncturedDisc G v w R j)).comp
    (fixedGlobalToDivisionDisc G v w R j)

end FixedDiscDefs

/-! ### Frobenius transition maps and scalar extension on fixed discs (p. 415) -/

section FixedTransitions
variable (R : Type*) [CommRing R] [Algebra (𝓞 F) R]

/-- Paper: Complete IV.2.2.4, p. 415. Because `f_{j+1}^*(z_j)` has order one in `z_{j+1}`,
`divisionDiscFrob` maps `(z_j)^m` into `(z_{j+1})^m` over `R = A`. -/
theorem divisionDiscFrob_base_maps_pow (s : LocalGround g v w) (j m : ℕ) :
    (Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ m ≤
      ((Ideal.span {divisionFactorDisc G v w (𝓞 F) (j + 1)}) ^ m).comap
        (divisionDiscFrob G (𝓞 F) s j) := by
  have hdvd : divisionFactorInv G v w (𝓞 F) (j + 1) ∣
      localDiscInvFrobenius G s (𝓞 F) (divisionFactorInv G v w (𝓞 F) j) :=
    Ideal.mem_span_singleton.mp
      (localDiscInvFrobenius_divisionFactor_mem_span G (𝓞 F) s j
        (Ideal.mem_span_singleton_self _))
  simp only [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow,
    Ideal.mem_span_singleton, divisionFactorDisc, divisionDiscFrob_algebraMap]
  exact pow_dvd_pow_of_dvd (map_dvd _ hdvd) m

private def fixedDivisionQuotFrob (s : LocalGround g v w) (j m : ℕ) :
    FixedDivisionQuot G v w j m →ₐ[𝓞 F] FixedDivisionQuot G v w (j + 1) m where
  toRingHom := Ideal.quotientMap _ (divisionDiscFrob G (𝓞 F) s j)
    (divisionDiscFrob_base_maps_pow G v w s j m)
  commutes' a := by
    change Ideal.Quotient.mk ((Ideal.span {divisionFactorDisc G v w (𝓞 F) (j + 1)}) ^ m)
        (divisionDiscFrob G (𝓞 F) s j
          (toDivisionDisc G v w (𝓞 F) j (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a))) =
      Ideal.Quotient.mk ((Ideal.span {divisionFactorDisc G v w (𝓞 F) (j + 1)}) ^ m)
        (toDivisionDisc G v w (𝓞 F) (j + 1) (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a))
    congr 1
    rw [← RingHom.comp_apply, divisionDiscFrob_comp_toDivisionDisc, RingHom.comp_apply]
    congr 1
    change familyLocalFrobenius G s (𝓞 F)
        (algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w (𝓞 F))) a) =
      algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w (𝓞 F))) a
    rw [PowerSeries.algebraMap_apply]
    exact familyLocalFrobenius_fromParam G s (𝓞 F) a

/-- Paper: Complete IV.2.2.4, p. 415. Extended Frobenius transition map
`f_{j+1}^* : P^+_{w,j}(R) →+* P^+_{w,j+1}(R)` on the fixed-arithmetic-disc neighbourhoods. -/
def fixedDivisionDiscFrob (s : LocalGround g v w) (j : ℕ) :
    FixedDivisionDisc G v w R j →+* FixedDivisionDisc G v w R (j + 1) :=
  (FixedDivisionDisc.isRingTowerLimit G v w R (j + 1)).liftRingHom
    (fun m =>
      (Algebra.TensorProduct.map (fixedDivisionQuotFrob G v w s j m) (AlgHom.id (𝓞 F) R)).toRingHom.comp
        (FixedDivisionDisc.π G v w R j m))
    (fun m => by
      have hsq :
          (fixedDivisionTowerStep G v w R (j + 1) m).comp
              (Algebra.TensorProduct.map (fixedDivisionQuotFrob G v w s j (m + 1))
                (AlgHom.id (𝓞 F) R)).toRingHom =
            (Algebra.TensorProduct.map (fixedDivisionQuotFrob G v w s j m)
              (AlgHom.id (𝓞 F) R)).toRingHom.comp
              (fixedDivisionTowerStep G v w R j m) := by
        apply RingHom.ext
        intro x
        induction x using TensorProduct.inductionOn with
        | tmul a r =>
          have htr :
              Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
                (fixedDivisionQuotFrob G v w s j (m + 1) a) =
              fixedDivisionQuotFrob G v w s j m
                (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m)) a) := by
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
            change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
                (Ideal.quotientMap ((Ideal.span {divisionFactorDisc G v w (𝓞 F) (j + 1)}) ^ (m + 1))
                  (divisionDiscFrob G (𝓞 F) s j) (divisionDiscFrob_base_maps_pow G v w s j (m + 1))
                  (Ideal.Quotient.mk ((Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ (m + 1)) b)) =
              Ideal.quotientMap ((Ideal.span {divisionFactorDisc G v w (𝓞 F) (j + 1)}) ^ m)
                (divisionDiscFrob G (𝓞 F) s j) (divisionDiscFrob_base_maps_pow G v w s j m)
                (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
                  (Ideal.Quotient.mk ((Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ (m + 1)) b))
            simp only [Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
          exact congrArg (· ⊗ₜ[𝓞 F] r) htr
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      rw [← RingHom.comp_assoc, hsq, RingHom.comp_assoc,
        (FixedDivisionDisc.isRingTowerLimit G v w R j).comp_eq m])

/-- Characterizing equation for `fixedDivisionDiscFrob` on `fromBase` and `fromParam`. -/
theorem fixedDivisionDiscFrob_characterize (s : LocalGround g v w) (j : ℕ)
    (x : DivisionDisc G v w (𝓞 F) j) (r : R) :
    fixedDivisionDiscFrob G v w R s j (FixedDivisionDisc.fromBase G v w R j x) =
        FixedDivisionDisc.fromBase G v w R (j + 1) (divisionDiscFrob G (𝓞 F) s j x) ∧
      fixedDivisionDiscFrob G v w R s j (FixedDivisionDisc.fromParam G v w R j r) =
        FixedDivisionDisc.fromParam G v w R (j + 1) r := by
  constructor
  · apply (FixedDivisionDisc.isRingTowerLimit G v w R (j + 1)).ext
    intro m
    rw [fixedDivisionDiscFrob, (FixedDivisionDisc.isRingTowerLimit G v w R (j + 1)).π_liftRingHom,
      RingHom.comp_apply, FixedDivisionDisc.π_fromBase, FixedDivisionDisc.π_fromBase]
    rfl
  · apply (FixedDivisionDisc.isRingTowerLimit G v w R (j + 1)).ext
    intro m
    rw [fixedDivisionDiscFrob, (FixedDivisionDisc.isRingTowerLimit G v w R (j + 1)).π_liftRingHom,
      RingHom.comp_apply, FixedDivisionDisc.π_fromParam, FixedDivisionDisc.π_fromParam]
    change (fixedDivisionQuotFrob G v w s j m 1) ⊗ₜ[𝓞 F] r =
      (1 : FixedDivisionQuot G v w (j + 1) m) ⊗ₜ[𝓞 F] r
    rw [map_one]

/-- Paper: Complete IV.2.2.4, p. 415. Because `f_{j+1}^*(z_j)` has order one in `z_{j+1}`, it
becomes a unit in `P_{w,j+1}(R) = P^+_{w,j+1}(R)[1 / z_{j+1}]`. -/
theorem fixedDivisionDiscFrob_map_z_isUnit (s : LocalGround g v w) (j : ℕ) :
    IsUnit ((algebraMap (FixedDivisionDisc G v w R (j + 1)) (FixedPuncturedDisc G v w R (j + 1)))
      (fixedDivisionDiscFrob G v w R s j (fixedDivisionFactor G v w R j))) := by
  let f := (algebraMap (FixedDivisionDisc G v w R (j + 1))
    (FixedPuncturedDisc G v w R (j + 1))).comp (FixedDivisionDisc.fromBase G v w R (j + 1))
  have hz : IsUnit (f (divisionFactorDisc G v w (𝓞 F) (j + 1))) :=
    IsLocalization.Away.algebraMap_isUnit (fixedDivisionFactor G v w R (j + 1))
  have hu := (divisionDiscFrob_map_d_isUnit G (𝓞 F) s j).map
    (IsLocalization.Away.lift (divisionFactorDisc G v w (𝓞 F) (j + 1)) hz)
  rw [IsLocalization.Away.lift_eq] at hu
  rw [fixedDivisionFactor, (fixedDivisionDiscFrob_characterize G v w R s j _ (0 : R)).1]
  exact hu

/-- Paper: Complete IV.2.2.4, p. 415. Extended Frobenius transition map
`f_{j+1}^* : P_{w,j}(R) →+* P_{w,j+1}(R)` between punctured fixed-arithmetic discs. -/
def fixedPuncturedDiscFrob (s : LocalGround g v w) (j : ℕ) :
    FixedPuncturedDisc G v w R j →+* FixedPuncturedDisc G v w R (j + 1) :=
  IsLocalization.Away.lift (fixedDivisionFactor G v w R j)
    (g := (algebraMap (FixedDivisionDisc G v w R (j + 1)) (FixedPuncturedDisc G v w R (j + 1))).comp
      (fixedDivisionDiscFrob G v w R s j))
    (fixedDivisionDiscFrob_map_z_isUnit G v w R s j)

/-- Characterizing equation for `fixedPuncturedDiscFrob` on elements of `P^+_{w,j}(R)`. -/
@[simp] theorem fixedPuncturedDiscFrob_algebraMap (s : LocalGround g v w) (j : ℕ)
    (x : FixedDivisionDisc G v w R j) :
    fixedPuncturedDiscFrob G v w R s j
        (algebraMap (FixedDivisionDisc G v w R j) (FixedPuncturedDisc G v w R j) x) =
      algebraMap (FixedDivisionDisc G v w R (j + 1)) (FixedPuncturedDisc G v w R (j + 1))
        (fixedDivisionDiscFrob G v w R s j x) := by
  exact IsLocalization.Away.lift_eq (fixedDivisionFactor G v w R j) _ x

private def fixedToQuotLevel (j m : ℕ) :
    (FixedDivisionQuot G v w j m ⊗[𝓞 F] R) →+*
      LocalDiscInv F H v w R ⧸ (Ideal.span {divisionFactorInv G v w R j}) ^ m :=
  letI : Algebra (𝓞 F) (LocalDiscInv F H v w R) :=
    ((algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)).comp
      (algebraMap (𝓞 F) (LocalDisc F H w R))).toAlgebra
  let evalMap : DivisionDisc G v w R j →+*
      LocalDiscInv F H v w R ⧸ (Ideal.span {divisionFactorInv G v w R j}) ^ m :=
    (AdicCompletion.evalₐ (Ideal.span {divisionFactorInv G v w R j}) m).toRingHom
  let fromQuot : FixedDivisionQuot G v w j m →ₐ[𝓞 F]
      LocalDiscInv F H v w R ⧸ (Ideal.span {divisionFactorInv G v w R j}) ^ m :=
    { toRingHom :=
        Ideal.Quotient.lift ((Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ m)
          (evalMap.comp (DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R)))
          (fun x hx => by
            have hle : (Ideal.span {divisionFactorDisc G v w (𝓞 F) j}) ^ m ≤
                RingHom.ker (evalMap.comp (DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R))) := by
              rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
                RingHom.comp_apply, map_pow]
              have hz : DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R)
                  (divisionFactorDisc G v w (𝓞 F) j) = divisionFactorDisc G v w R j := by
                change DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R)
                    (toDivisionDisc G v w (𝓞 F) j (familyDivisionFactor G v w (𝓞 F) j)) =
                  toDivisionDisc G v w R j (familyDivisionFactor G v w R j)
                rw [← RingHom.comp_apply, DivisionDisc.baseChange_comp_toDivisionDisc,
                  RingHom.comp_apply]
                congr 1
                change ((PowerSeries.map _).comp (PowerSeries.map _)) _ = _
                rw [← PowerSeries.map_comp, LocalCoeffRing.baseChange_comp_fromInt]
                rfl
              rw [hz]
              have hev : evalMap (divisionFactorDisc G v w R j) =
                  Ideal.Quotient.mk ((Ideal.span {divisionFactorInv G v w R j}) ^ m)
                    (divisionFactorInv G v w R j) :=
                AdicCompletion.evalₐ_of _ _ _
              rw [map_pow, hev, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
              exact Ideal.subset_span (Set.mem_singleton _)
            exact hle hx)
      commutes' := fun a => by
        change evalMap
            (DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R)
              (toDivisionDisc G v w (𝓞 F) j (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a))) =
          Ideal.Quotient.mk ((Ideal.span {divisionFactorInv G v w R j}) ^ m)
            (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)
              (algebraMap (𝓞 F) (LocalDisc F H w R) a))
        have hcomp := RingHom.congr_fun
          (DivisionDisc.baseChange_comp_toDivisionDisc G v w j (Algebra.ofId (𝓞 F) R))
          (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a)
        simp only [RingHom.comp_apply] at hcomp
        rw [hcomp]
        have ha : LocalDisc.baseChange F H w (Algebra.ofId (𝓞 F) R)
            (algebraMap (𝓞 F) (LocalDisc F H w (𝓞 F)) a) =
            algebraMap (𝓞 F) (LocalDisc F H w R) a := by
          change PowerSeries.map (LocalCoeffRing.baseChange F H w (Algebra.ofId (𝓞 F) R))
              (algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w (𝓞 F))) a) =
            algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w R)) a
          rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, PowerSeries.map_C]
          congr 1
          apply (LocalCoeffRing.isRingTowerLimit F H w R).ext
          intro k
          change LocalCoeffRing.π F H w R k
              (LocalCoeffRing.baseChange F H w (Algebra.ofId (𝓞 F) R)
                (LocalCoeffRing.fromParam F H w (𝓞 F) a)) =
            LocalCoeffRing.π F H w R k (LocalCoeffRing.fromParam F H w R (algebraMap (𝓞 F) R a))
          simp [LocalCoeffRing.π_baseChange, LocalCoeffRing.π_fromParam]
        rw [ha]
        exact AdicCompletion.evalₐ_of _ _ _ }
  let fromParam : R →ₐ[𝓞 F]
      LocalDiscInv F H v w R ⧸ (Ideal.span {divisionFactorInv G v w R j}) ^ m :=
    { toRingHom :=
        (Ideal.Quotient.mk ((Ideal.span {divisionFactorInv G v w R j}) ^ m)).comp
          ((algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)).comp
            (PowerSeries.C.comp (LocalCoeffRing.fromParam F H w R)))
      commutes' := fun a => by
        change Ideal.Quotient.mk ((Ideal.span {divisionFactorInv G v w R j}) ^ m)
            (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)
              (PowerSeries.C (LocalCoeffRing.fromParam F H w R (algebraMap (𝓞 F) R a)))) =
          Ideal.Quotient.mk ((Ideal.span {divisionFactorInv G v w R j}) ^ m)
            (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)
              (algebraMap (𝓞 F) (PowerSeries (LocalCoeffRing F H w R)) a))
        rw [PowerSeries.algebraMap_apply]
        rfl }
  (Algebra.TensorProduct.lift fromQuot fromParam (fun _ _ => mul_comm _ _)).toRingHom

private theorem fixedToQuotLevel_compat (j : ℕ) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right hle :
        (Ideal.span {divisionFactorInv G v w R j}) ^ n ≤
          (Ideal.span {divisionFactorInv G v w R j}) ^ m)).comp
        ((fixedToQuotLevel G v w R j n).comp (FixedDivisionDisc.π G v w R j n)) =
      (fixedToQuotLevel G v w R j m).comp (FixedDivisionDisc.π G v w R j m) := by
  have hstep : ∀ k : ℕ,
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k) :
          (Ideal.span {divisionFactorInv G v w R j}) ^ (k + 1) ≤
            (Ideal.span {divisionFactorInv G v w R j}) ^ k)).comp
          ((fixedToQuotLevel G v w R j (k + 1)).comp (FixedDivisionDisc.π G v w R j (k + 1))) =
        (fixedToQuotLevel G v w R j k).comp (FixedDivisionDisc.π G v w R j k) := by
    intro k
    have hsq :
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k) :
            (Ideal.span {divisionFactorInv G v w R j}) ^ (k + 1) ≤
              (Ideal.span {divisionFactorInv G v w R j}) ^ k)).comp
            (fixedToQuotLevel G v w R j (k + 1)) =
          (fixedToQuotLevel G v w R j k).comp (fixedDivisionTowerStep G v w R j k) := by
      apply RingHom.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a r =>
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        let evalK : ∀ n : ℕ, DivisionDisc G v w R j →+*
            LocalDiscInv F H v w R ⧸ (Ideal.span {divisionFactorInv G v w R j}) ^ n :=
          fun n => (AdicCompletion.evalₐ (Ideal.span {divisionFactorInv G v w R j}) n).toRingHom
        have hfev : Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k))
            (evalK (k + 1) (DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R) b)) =
            evalK k (DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R) b) :=
          AdicCompletion.factor_evalₐTC (Nat.le_succ k) _
        change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k))
            (evalK (k + 1) (DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R) b) *
              Ideal.Quotient.mk ((Ideal.span {divisionFactorInv G v w R j}) ^ (k + 1))
                (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)
                  (PowerSeries.C (LocalCoeffRing.fromParam F H w R r)))) =
          evalK k (DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R) b) *
            Ideal.Quotient.mk ((Ideal.span {divisionFactorInv G v w R j}) ^ k)
              (algebraMap (LocalDisc F H w R) (LocalDiscInv F H v w R)
                (PowerSeries.C (LocalCoeffRing.fromParam F H w R r)))
        rw [map_mul, hfev, Ideal.Quotient.factor_mk]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [← RingHom.comp_assoc, hsq, RingHom.comp_assoc,
      (FixedDivisionDisc.isRingTowerLimit G v w R j).comp_eq k]
  apply RingHom.ext
  intro x
  induction hle with
  | refl =>
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
      ((fixedToQuotLevel G v w R j m) (FixedDivisionDisc.π G v w R j m x))
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right le_rfl :
          (Ideal.span {divisionFactorInv G v w R j}) ^ m ≤
            (Ideal.span {divisionFactorInv G v w R j}) ^ m)
        ((fixedToQuotLevel G v w R j m) (FixedDivisionDisc.π G v w R j m x)) =
      (fixedToQuotLevel G v w R j m) (FixedDivisionDisc.π G v w R j m x)
    rw [← hy]
    rfl
  | @step k hmk ih =>
    have hfac :
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ_of_le hmk) :
            (Ideal.span {divisionFactorInv G v w R j}) ^ (k + 1) ≤
              (Ideal.span {divisionFactorInv G v w R j}) ^ m) =
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmk :
              (Ideal.span {divisionFactorInv G v w R j}) ^ k ≤
                (Ideal.span {divisionFactorInv G v w R j}) ^ m)).comp
            (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k) :
              (Ideal.span {divisionFactorInv G v w R j}) ^ (k + 1) ≤
                (Ideal.span {divisionFactorInv G v w R j}) ^ k)) := by
      ext z; rfl
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ_of_le hmk) :
          (Ideal.span {divisionFactorInv G v w R j}) ^ (k + 1) ≤
            (Ideal.span {divisionFactorInv G v w R j}) ^ m)
        ((fixedToQuotLevel G v w R j (k + 1)) (FixedDivisionDisc.π G v w R j (k + 1) x)) =
      (fixedToQuotLevel G v w R j m) (FixedDivisionDisc.π G v w R j m x)
    rw [hfac, RingHom.comp_apply]
    have hk := RingHom.congr_fun (hstep k) x
    simp only [RingHom.comp_apply] at hk
    rw [hk]
    exact ih

/-- Paper: Complete IV.2.2.4, p. 415. Scalar-extension ring map
`P^+_{w,j}(R) →+* P^+_{w,j,R}` from (IV.2.2.4.1) to (IV.2.1.1.5). -/
def fixedToDivisionDisc (j : ℕ) :
    FixedDivisionDisc G v w R j →+* DivisionDisc G v w R j :=
  AdicCompletion.liftRingHom (Ideal.span {divisionFactorInv G v w R j})
    (fun m => (fixedToQuotLevel G v w R j m).comp (FixedDivisionDisc.π G v w R j m))
    (fun hle => fixedToQuotLevel_compat G v w R j hle)

/-- Characterizing equations for `fixedToDivisionDisc` on `fromBase` and `fromParam`. -/
theorem fixedToDivisionDisc_characterize (j : ℕ) (x : DivisionDisc G v w (𝓞 F) j) (r : R) :
    fixedToDivisionDisc G v w R j (FixedDivisionDisc.fromBase G v w R j x) =
        DivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R) x ∧
      fixedToDivisionDisc G v w R j (FixedDivisionDisc.fromParam G v w R j r) =
        toDivisionDisc G v w R j (PowerSeries.C (LocalCoeffRing.fromParam F H w R r)) := by
  constructor
  · apply AdicCompletion.ext_evalₐ
    intro m
    have hev := AdicCompletion.evalₐ_liftRingHom (Ideal.span {divisionFactorInv G v w R j})
      (fun k => (fixedToQuotLevel G v w R j k).comp (FixedDivisionDisc.π G v w R j k))
      (fun hle => fixedToQuotLevel_compat G v w R j hle) m (FixedDivisionDisc.fromBase G v w R j x)
    change AdicCompletion.evalₐ (Ideal.span {divisionFactorInv G v w R j}) m
        (AdicCompletion.liftRingHom (Ideal.span {divisionFactorInv G v w R j}) _ _
          (FixedDivisionDisc.fromBase G v w R j x)) = _
    rw [hev]
    change fixedToQuotLevel G v w R j m
        (FixedDivisionDisc.π G v w R j m (FixedDivisionDisc.fromBase G v w R j x)) = _
    rw [FixedDivisionDisc.π_fromBase]
    simp only [fixedToQuotLevel, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  · apply AdicCompletion.ext_evalₐ
    intro m
    have hev := AdicCompletion.evalₐ_liftRingHom (Ideal.span {divisionFactorInv G v w R j})
      (fun k => (fixedToQuotLevel G v w R j k).comp (FixedDivisionDisc.π G v w R j k))
      (fun hle => fixedToQuotLevel_compat G v w R j hle) m (FixedDivisionDisc.fromParam G v w R j r)
    change AdicCompletion.evalₐ (Ideal.span {divisionFactorInv G v w R j}) m
        (AdicCompletion.liftRingHom (Ideal.span {divisionFactorInv G v w R j}) _ _
          (FixedDivisionDisc.fromParam G v w R j r)) = _
    rw [hev]
    change fixedToQuotLevel G v w R j m
        (FixedDivisionDisc.π G v w R j m (FixedDivisionDisc.fromParam G v w R j r)) = _
    rw [FixedDivisionDisc.π_fromParam]
    simp only [fixedToQuotLevel, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact (AdicCompletion.evalₐ_of _ _ _).symm

/-- Paper: Complete IV.2.2.4, p. 415. `fixedToDivisionDisc` sends `z_j` to a unit in `P_{w,j,R}`. -/
theorem fixedToDivisionDisc_map_z_isUnit (j : ℕ) :
    IsUnit ((algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j))
      (fixedToDivisionDisc G v w R j (fixedDivisionFactor G v w R j))) := by
  rw [fixedDivisionFactor, (fixedToDivisionDisc_characterize G v w R j _ (0 : R)).1,
    ← PuncturedDivisionDisc.baseChange_algebraMap]
  exact (IsLocalization.Away.algebraMap_isUnit (divisionFactorDisc G v w (𝓞 F) j)).map
    (PuncturedDivisionDisc.baseChange G v w j (Algebra.ofId (𝓞 F) R))

/-- Paper: Complete IV.2.2.4, p. 415. Scalar-extension ring map
`P_{w,j}(R) →+* P_{w,j,R}` from (IV.2.2.4.1) to (IV.2.1.1.5). -/
def fixedToPuncturedDisc (j : ℕ) :
    FixedPuncturedDisc G v w R j →+* PuncturedDivisionDisc G v w R j :=
  IsLocalization.Away.lift (fixedDivisionFactor G v w R j)
    (g := (algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)).comp
      (fixedToDivisionDisc G v w R j))
    (fixedToDivisionDisc_map_z_isUnit G v w R j)

/-- Characterizing equation for `fixedToPuncturedDisc` on elements of `P^+_{w,j}(R)`. -/
@[simp] theorem fixedToPuncturedDisc_algebraMap (j : ℕ) (x : FixedDivisionDisc G v w R j) :
    fixedToPuncturedDisc G v w R j
        (algebraMap (FixedDivisionDisc G v w R j) (FixedPuncturedDisc G v w R j) x) =
      algebraMap (DivisionDisc G v w R j) (PuncturedDivisionDisc G v w R j)
        (fixedToDivisionDisc G v w R j x) := by
  exact IsLocalization.Away.lift_eq (fixedDivisionFactor G v w R j) _ x

end FixedTransitions

end FixedLocal

end FixedDiscRings

end Masullo.PartIV.Shtukas
