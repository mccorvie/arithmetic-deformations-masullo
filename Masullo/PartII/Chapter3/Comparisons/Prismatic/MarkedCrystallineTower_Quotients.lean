module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower_Diagram
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePDTower
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# The tower of marked crystalline terms

Complete, Theorem II.3.8.2.1, pp. 208–209, and II.3.7.1.2, pp. 202–204.

Choose marked Adams diagonals on all charts of `f` and reduce them modulo `IB`. For every
`m ≥ 0` the quotient of this diagram by `p^m` is `finitePDQuotientAlgebras p N f m`,
the diagram of the quotients `Dᵃ/pᵐDᵃ` of ordinary PD envelopes. The identification
respects restriction of charts, simplex maps and the change of `m`. The unraised variables go
to the variables and the marked lifts go to their `p`-th powers.

On the special fibre `m = 1` the marked point sends a function `r` to the `p`-th power
of any polynomial representing `r` in the PD envelope.

The comparison of completed envelopes is established before reduction. Here only
representatives are reduced, and nothing is divided by a factorial modulo `p^m`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation:max "hat" T:arg => AdicCompletion (pI T) T
local notation:max "R" m:arg => S ⧸ pI S ^ m
local notation:max "red" m:arg => Ideal.Quotient.mk (pI S ^ m)
local notation:max "step" h:arg => Ideal.Quotient.factorPow (pI S) h
local notation:max "mk" m:arg T:arg => Ideal.Quotient.mk (pI T ^ m)

section Systems

variable {V : Type u} [CommRing V] (I : Ideal V) {K : Type u} [Category.{u} K]

/-- An inverse system of diagrams of `V`-modules from diagrams of modules over `V/Iᵐ` and
semilinear changes of precision. -/
@[expose] def precisionTower (F : ∀ m : ℕ, K ⥤ ModuleCat.{u} (V ⧸ I ^ m))
    (r : ∀ {m n : ℕ} (h : n ≤ m), F m ⟶ F n ⋙ ModuleCat.restrictScalars (Ideal.Quotient.factorPow I h))
    (hid : ∀ (m : ℕ) (i : K) (z : (F m).obj i), (r (le_refl m)).app i z = z)
    (hcomp : ∀ {m n k : ℕ} (h : n ≤ m) (l : k ≤ n) (i : K) (z : (F m).obj i),
      (r (l.trans h)).app i z = (r l).app i ((r h).app i z)) :
    ℕᵒᵖ ⥤ K ⥤ ModuleCat.{u} V where
  obj m := F m.unop ⋙ ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ m.unop))
  map {m n} h := Functor.whiskerRight (r (leOfHom h.unop))
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ m.unop)))
  map_id m := NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => by
    exact hid m.unop i z))
  map_comp g h := NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => by
    exact hcomp (leOfHom g.unop) (leOfHom h.unop) i z))

/-- Isomorphisms at every precision which commute with the changes of precision give an
isomorphism of inverse systems. -/
@[expose] def precisionTowerIso {F F' : ∀ m : ℕ, K ⥤ ModuleCat.{u} (V ⧸ I ^ m)}
    {r : ∀ {m n : ℕ} (h : n ≤ m), F m ⟶ F n ⋙ ModuleCat.restrictScalars (Ideal.Quotient.factorPow I h)}
    {r' : ∀ {m n : ℕ} (h : n ≤ m),
      F' m ⟶ F' n ⋙ ModuleCat.restrictScalars (Ideal.Quotient.factorPow I h)}
    (hid : ∀ (m : ℕ) (i : K) (z : (F m).obj i), (r (le_refl m)).app i z = z)
    (hcomp : ∀ {m n k : ℕ} (h : n ≤ m) (l : k ≤ n) (i : K) (z : (F m).obj i),
      (r (l.trans h)).app i z = (r l).app i ((r h).app i z))
    (hid' : ∀ (m : ℕ) (i : K) (z : (F' m).obj i), (r' (le_refl m)).app i z = z)
    (hcomp' : ∀ {m n k : ℕ} (h : n ≤ m) (l : k ≤ n) (i : K) (z : (F' m).obj i),
      (r' (l.trans h)).app i z = (r' l).app i ((r' h).app i z))
    (e : ∀ m, F m ≅ F' m)
    (he : ∀ {m n : ℕ} (h : n ≤ m), r h ≫ Functor.whiskerRight (e n).hom
      (ModuleCat.restrictScalars (Ideal.Quotient.factorPow I h)) = (e m).hom ≫ r' h) :
    precisionTower I F r hid hcomp ≅ precisionTower I F' r' hid' hcomp' :=
  NatIso.ofComponents
    (fun m => Functor.isoWhiskerRight (e m.unop)
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ m.unop)))) (by
      intro m n h
      have k := congrArg (fun t => Functor.whiskerRight t
        (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk (I ^ m.unop)))) (he (leOfHom h.unop))
      exact k)

end Systems

section Quotient

/-- A ring map induces maps on the quotients by powers of `p`. -/
theorem primePow_le_comap (m : ℕ) {T T' : Type u} [CommRing T] [CommRing T'] (g : T →+* T') :
    pI T ^ m ≤ (pI T' ^ m).comap g :=
  (Ideal.pow_right_mono (prime_le_comap p g) m).trans (Ideal.le_comap_pow g m)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The literal quotient `T/pᵐT` of an `S`-algebra,
as an algebra over `S/pᵐ`. -/
@[expose] def primePowerQuotient (m : ℕ) (T : CommAlgCat.{u} S) : CommAlgCat.{u} (R m) :=
  letI := (Ideal.quotientMap (pI T ^ m) (algebraMap S T) (primePow_le_comap p m _)).toAlgebra
  CommAlgCat.of (R m) (T ⧸ pI T ^ m)

/-- The class of an element modulo `pᵐ`. -/
@[expose] def primePowerClass (m : ℕ) (T : CommAlgCat.{u} S) : T →+* primePowerQuotient p m T :=
  mk m T

/-- The map induced on quotients by `pᵐ`. -/
@[expose] def primePowerMap (m : ℕ) {T T' : CommAlgCat.{u} S} (g : T ⟶ T') :
    primePowerQuotient p m T →ₐ[R m] primePowerQuotient p m T' :=
  { Ideal.quotientMap (pI T' ^ m) g.hom.toRingHom (primePow_le_comap p m _) with
    commutes' := fun y => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact congrArg (mk m T') (g.hom.commutes y) }

/-- The induced map is given by the original map on representatives. -/
theorem primePowerMap_apply (m : ℕ) {T T' : CommAlgCat.{u} S} (g : T ⟶ T') (x : T) :
    primePowerMap p m g (primePowerClass p m T x) = primePowerClass p m T' (g.hom x) := rfl

variable (G) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Reduction modulo `pᵐ` on algebras over `S`. -/
@[expose] def primePowerReduction (m : ℕ) : CommAlgCat.{u} S ⥤ CommAlgCat.{u} (R m) where
  obj T := primePowerQuotient p m T
  map {T T'} g := CommAlgCat.ofHom (X := primePowerQuotient p m T)
    (Y := primePowerQuotient p m T') (primePowerMap p m g)
  map_id T := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp g h := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- The change of precision on the quotients of one algebra. -/
@[expose] def primePowerStep {m n : ℕ} (h : n ≤ m) (T : CommAlgCat.{u} S) :
    primePowerQuotient p m T →+* primePowerQuotient p n T :=
  Ideal.Quotient.factorPow (pI T) h

/-- The change of precision keeps representatives. -/
theorem primePowerStep_apply {m n : ℕ} (h : n ≤ m) (T : CommAlgCat.{u} S) (x : T) :
    primePowerStep p h T (primePowerClass p m T x) = primePowerClass p n T x := rfl

/-- The change of precision is semilinear for `S/pᵐ → S/pⁿ`. -/
theorem primePowerStep_scalar {m n : ℕ} (h : n ≤ m) (T : CommAlgCat.{u} S) (y : R m) :
    primePowerStep p h T (algebraMap (R m) (primePowerQuotient p m T) y) =
      algebraMap (R n) (primePowerQuotient p n T) (step h y) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl

end Quotient

section Precision

variable [Smooth f] (C : DiagonalChart f) (n m : ℕ)

/-- The completion map is an isomorphism modulo `pᵐ`. -/
theorem precision_bijective : Function.Bijective (Ideal.quotientMap
    (pI (hat (ordinaryPDAlgebra C n)) ^ m)
    (algebraMap (ordinaryPDAlgebra C n) (hat (ordinaryPDAlgebra C n)))
    (primePow_le_comap p m _)) := by
  have hL : ((pI (ordinaryPDAlgebra C n)).map (algebraMap (ordinaryPDAlgebra C n)
      (hat (ordinaryPDAlgebra C n)))) ^ m = pI (hat (ordinaryPDAlgebra C n)) ^ m := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have key (K : Ideal (hat (ordinaryPDAlgebra C n)))
      (hK : ((pI (ordinaryPDAlgebra C n)).map (algebraMap (ordinaryPDAlgebra C n)
        (hat (ordinaryPDAlgebra C n)))) ^ m = K)
      (hj : pI (ordinaryPDAlgebra C n) ^ m ≤ K.comap (algebraMap (ordinaryPDAlgebra C n)
        (hat (ordinaryPDAlgebra C n)))) :
      Function.Bijective (Ideal.quotientMap K (algebraMap (ordinaryPDAlgebra C n)
        (hat (ordinaryPDAlgebra C n))) hj) := by
    subst K
    exact AdicCompletion.quotientMap_algebraMap_bijective (Submodule.fg_span_singleton _) m
  exact key _ hL _

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Completion does not change the quotient of the
ordinary PD envelope by `pᵐ`. -/
@[expose] def precisionEquiv : finitePDQuotient p N m (ordinaryPDAlgebra C n) ≃ₐ[R m]
    primePowerQuotient p m (completedPD p N C n) :=
  AlgEquiv.ofCommutes (RingEquiv.ofBijective _ (precision_bijective p C n m)) fun y => by
    obtain ⟨z, rfl⟩ := (crystallineBaseModEquiv p N m).surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [crystallineBaseModEquiv_mk]
    exact (congrArg (RingEquiv.ofBijective _ (precision_bijective p C n m))
      (finitePDQuotientScalars_apply p N m (ordinaryPDAlgebra C n) x)).trans
        (congrArg (primePowerClass p m (completedPD p N C n)) (toCompletedPD_scalar p N C n x))

/-- The equivalence is induced by the inclusion in the completion. -/
theorem precisionEquiv_apply (x : ordinaryPDAlgebra C n) :
    precisionEquiv p N C n m (mk m (ordinaryPDAlgebra C n) x) =
      primePowerClass p m (completedPD p N C n) (toCompletedPD p N C n x) := rfl

/-- The inverse on elements of the uncompleted envelope. -/
theorem precisionEquiv_symm_apply (x : ordinaryPDAlgebra C n) :
    (precisionEquiv p N C n m).symm
        (primePowerClass p m (completedPD p N C n) (toCompletedPD p N C n x)) =
      mk m (ordinaryPDAlgebra C n) x :=
  (precisionEquiv p N C n m).symm_apply_eq.mpr (precisionEquiv_apply p N C n m x).symm

variable {C n m} in
private theorem precision_natural {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) :
    (primePowerReduction G p m).map ((completedPDAlgebras p N f).map g) ≫
        (CommAlgCat.isoMk (precisionEquiv p N j.1 j.2.len m).symm).hom =
      (CommAlgCat.isoMk (precisionEquiv p N i.1 i.2.len m).symm).hom ≫
        (finitePDQuotientAlgebras p N f m).map g := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
  obtain ⟨y, rfl⟩ := (precisionEquiv p N i.1 i.2.len m).surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  let e := precisionEquiv p N j.1 j.2.len m
  refine (congrArg (fun t => e.symm (primePowerClass p m _ t)) (completedPDMap_apply p N g x)).trans ?_
  refine (precisionEquiv_symm_apply p N j.1 j.2.len m _).trans ?_
  exact (congrArg ((finitePDQuotientAlgebras p N f m).map g).hom
    ((precisionEquiv p N i.1 i.2.len m).symm_apply_apply
      (mk m (ordinaryPDAlgebra i.1 i.2.len) x))).symm

variable (f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On all charts and simplices, reduction of the
completed PD envelopes modulo `pᵐ` is the diagram of the quotients `Dᵃ/pᵐDᵃ`. -/
@[expose] def precisionIso : completedPDAlgebras p N f ⋙ primePowerReduction G p m ≅
    finitePDQuotientAlgebras p N f m :=
  NatIso.ofComponents
    (fun i => CommAlgCat.isoMk (precisionEquiv p N i.1 i.2.len m).symm)
    (fun g => by exact precision_natural p N g)

end Precision

namespace MarkedFamily

variable {p N} [Smooth f] (M : MarkedFamily p N f)

section Levels

variable (m : ℕ)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The marked terms modulo `IB` and `pᵐ`. -/
@[expose] def quotients : DiagonalChart f × SimplexCategory ⥤ CommAlgCat.{u} (R m) :=
  M.fibre ⋙ primePowerReduction G p m

/-- The class modulo `IB` and `pᵐ` of an element of a marked prism. -/
@[expose] def quotientClass (i : DiagonalChart f × SimplexCategory) :
    (M.diagram i.1).algebras.obj i.2 →+* (M.quotients m).obj i :=
  (primePowerClass p m (markedTerm (M.diagram i.1) i.2)).comp (markedClass (M.diagram i.1) i.2)

/-- Every class at finite precision comes from the marked prism. -/
theorem quotientClass_surjective (i : DiagonalChart f × SimplexCategory) :
    Function.Surjective (M.quotientClass m i) :=
  Ideal.Quotient.mk_surjective.comp (markedClass_surjective _ _)

/-- The arrows are induced by the substitutions of marked terms. -/
theorem quotients_map {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    (z : (M.diagram i.1).algebras.obj i.2) :
    ((M.quotients m).map g).hom (M.quotientClass m i z) =
      M.quotientClass m j ((M.algebras.map g).hom z) := rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The marked terms modulo `IB` and `pᵐ` are the
quotients of the ordinary PD envelopes by `pᵐ`, compatibly with every change of chart
and every simplex map. -/
@[expose] def quotientIso : M.quotients m ≅ finitePDQuotientAlgebras p N f m :=
  Functor.isoWhiskerRight M.fibreIso (primePowerReduction G p m) ≪≫ precisionIso p N f m

/-- If a marked element is identified with an element `x` of the ordinary envelope in the
completion, then its class modulo `pᵐ` is the class of `x`. -/
theorem quotientIso_apply (i : DiagonalChart f × SimplexCategory)
    (z : (M.diagram i.1).algebras.obj i.2) (x : ordinaryPDAlgebra i.1 i.2.len)
    (h : markedTermEquiv (M.diagram i.1) (M.adams i.1) i.2 (markedClass (M.diagram i.1) i.2 z) =
      toCompletedPD p N i.1 i.2.len x) :
    ((M.quotientIso m).hom.app i).hom (M.quotientClass m i z) =
      mk m (ordinaryPDAlgebra i.1 i.2.len) x :=
  (congrArg (fun t => (precisionEquiv p N i.1 i.2.len m).symm (primePowerClass p m _ t)) h).trans
    (precisionEquiv_symm_apply p N i.1 i.2.len m x)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On polynomials the comparison reduces the
coefficients modulo `I` and takes the class in the PD envelope. -/
theorem quotientIso_polynomial (i : DiagonalChart f × SimplexCategory)
    (P : MvPolynomial (Fin (i.2.len+1) × i.1.V) A) :
    ((M.quotientIso m).hom.app i).hom
        (M.quotientClass m i ((M.diagram i.1).polynomialMap (M.adams i.1) i.2 P)) =
      mk m (ordinaryPDAlgebra i.1 i.2.len) ((i.1.pdEnvelope i.2.len).algebraMap.toRingHom
        (MvPolynomial.map (Ideal.Quotient.mk G.I) P)) :=
  M.quotientIso_apply m i _ _ (markedTermEquiv_polynomial _ (M.adams i.1) i.2 P)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The unraised variable goes to the class of the
variable. -/
theorem quotientIso_variable (i : DiagonalChart f × SimplexCategory)
    (v : Fin (i.2.len+1) × i.1.V) :
    ((M.quotientIso m).hom.app i).hom (M.quotientClass m i
        ((M.diagram i.1).polynomialMap (M.adams i.1) i.2 (MvPolynomial.X v))) =
      mk m (ordinaryPDAlgebra i.1 i.2.len)
        ((i.1.pdEnvelope i.2.len).algebraMap.toRingHom (MvPolynomial.X v)) :=
  M.quotientIso_apply m i _ _ (markedTermEquiv_variable _ (M.adams i.1) i.2 v)

/-- Paper: Complete Equation (II.3.7.1.7), p. 202, and Theorem II.3.8.2.1, p. 208. The marked
lift goes to the class of the `p`-th power of the variable. -/
theorem quotientIso_lift (i : DiagonalChart f × SimplexCategory)
    (v : Fin (i.2.len+1) × i.1.V) :
    ((M.quotientIso m).hom.app i).hom (M.quotientClass m i ((M.diagram i.1).lift i.2 v)) =
      mk m (ordinaryPDAlgebra i.1 i.2.len)
        ((i.1.pdEnvelope i.2.len).algebraMap.toRingHom (MvPolynomial.X v)) ^ p.val :=
  (M.quotientIso_apply m i _ (((i.1.pdEnvelope i.2.len).algebraMap.toRingHom
    (MvPolynomial.X v)) ^ p.val) ((markedTermEquiv_lift _ (M.adams i.1) i.2 v).trans
      (map_pow (toCompletedPD p N i.1 i.2.len) _ _).symm)).trans (map_pow _ _ _)

/-- The inverse sends the class of a variable to the class of the unraised variable. -/
theorem quotientIso_inv_variable (i : DiagonalChart f × SimplexCategory)
    (v : Fin (i.2.len+1) × i.1.V) :
    ((M.quotientIso m).inv.app i).hom (mk m (ordinaryPDAlgebra i.1 i.2.len)
        ((i.1.pdEnvelope i.2.len).algebraMap.toRingHom (MvPolynomial.X v))) =
      M.quotientClass m i ((M.diagram i.1).polynomialMap (M.adams i.1) i.2 (MvPolynomial.X v)) :=
  (congrArg ((M.quotientIso m).inv.app i).hom (M.quotientIso_variable m i v)).symm.trans
    (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((M.quotientIso m).hom_inv_id_app i)) _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Compatibility with a change of chart and a
simplex map, on elements. -/
theorem quotientIso_naturality {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    (z : (M.quotients m).obj i) :
    ((M.quotientIso m).hom.app j).hom (((M.quotients m).map g).hom z) =
      ((finitePDQuotientAlgebras p N f m).map g).hom (((M.quotientIso m).hom.app i).hom z) :=
  AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ((M.quotientIso m).hom.naturality g)) z

end Levels

section Transitions

/-- The change of precision on the marked terms. -/
@[expose] def quotientStep {m n : ℕ} (h : n ≤ m) (i : DiagonalChart f × SimplexCategory) :
    (M.quotients m).obj i →+* (M.quotients n).obj i :=
  primePowerStep p h (markedTerm (M.diagram i.1) i.2)

/-- The change of precision keeps the representative in the marked prism. -/
theorem quotientStep_apply {m n : ℕ} (h : n ≤ m) (i : DiagonalChart f × SimplexCategory)
    (z : (M.diagram i.1).algebras.obj i.2) :
    M.quotientStep h i (M.quotientClass m i z) = M.quotientClass n i z := rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The identifications at `pᵐ` and `pⁿ` commute
with the quotient maps. -/
theorem quotientIso_step {m n : ℕ} (h : n ≤ m) (i : DiagonalChart f × SimplexCategory)
    (z : (M.quotients m).obj i) :
    ((M.quotientIso n).hom.app i).hom (M.quotientStep h i z) =
      Ideal.Quotient.factorPow (pI (ordinaryPDAlgebra i.1 i.2.len)) h
        (((M.quotientIso m).hom.app i).hom z) := by
  let e := markedTermEquiv (M.diagram i.1) (M.adams i.1) i.2
  obtain ⟨y, hy⟩ := (precisionEquiv p N i.1 i.2.len m).surjective
    (primePowerMap p m (CommAlgCat.isoMk e).hom z)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hm : ((M.quotientIso m).hom.app i).hom (primePowerClass p m _ w) =
      mk m (ordinaryPDAlgebra i.1 i.2.len) x :=
    (precisionEquiv p N i.1 i.2.len m).symm_apply_eq.mpr hy.symm
  have hn : ((M.quotientIso n).hom.app i).hom (primePowerClass p n _ w) =
      mk n (ordinaryPDAlgebra i.1 i.2.len) x := by
    refine (precisionEquiv p N i.1 i.2.len n).symm_apply_eq.mpr ?_
    exact congrArg (primePowerStep p h (completedPD p N i.1 i.2.len)) hy.symm
  exact hn.trans (congrArg (Ideal.Quotient.factorPow
    (pI (ordinaryPDAlgebra i.1 i.2.len)) h) hm).symm

end Transitions

section Modules

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The diagram of `S/pᵐ`-modules underlying the
marked terms at precision `m`. -/
@[expose] def quotientModules (m : ℕ) : DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} (R m) :=
  M.quotients m ⋙ forget₂ (CommAlgCat (R m)) (AlgCat (R m)) ⋙ forget₂ _ (ModuleCat (R m))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The identification with the diagram
`finitePDQuotientDiagram` used for the crystalline sections. -/
@[expose] def quotientModuleIso (m : ℕ) : M.quotientModules m ≅ finitePDQuotientDiagram p N f m :=
  Functor.isoWhiskerRight (M.quotientIso m)
    (forget₂ (CommAlgCat (R m)) (AlgCat (R m)) ⋙ forget₂ _ (ModuleCat (R m)))

/-- The change of precision as a map of diagrams of modules, semilinear for `S/pᵐ → S/pⁿ`. -/
@[expose] def quotientReduction {m n : ℕ} (h : n ≤ m) :
    M.quotientModules m ⟶ M.quotientModules n ⋙ ModuleCat.restrictScalars (step h) where
  app i := ModuleCat.ofHom (X := ↑((M.quotientModules m).obj i))
    (Y := ↑((ModuleCat.restrictScalars (step h)).obj ((M.quotientModules n).obj i)))
    { toFun := M.quotientStep h i
      map_add' := map_add _
      map_smul' := fun r z => by
        let k := M.quotientStep h i
        exact (map_mul k (algebraMap (R m) ((M.quotients m).obj i) r) z).trans
          (congrArg (· * k z) (primePowerStep_scalar p h (markedTerm (M.diagram i.1) i.2) r)) }
  naturality {i j} g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl

/-- The reduction of diagrams is the quotient map on every term. -/
theorem quotientReduction_apply {m n : ℕ} (h : n ≤ m) (i : DiagonalChart f × SimplexCategory)
    (z : (M.quotients m).obj i) : (M.quotientReduction h).app i z = M.quotientStep h i z := rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The changes of precision for marked terms and
for ordinary PD quotients correspond on the full diagram. -/
theorem quotientModuleIso_reduction {m n : ℕ} (h : n ≤ m) :
    M.quotientReduction h ≫ Functor.whiskerRight (M.quotientModuleIso n).hom
        (ModuleCat.restrictScalars (step h)) =
      (M.quotientModuleIso m).hom ≫ pdReduction p f N h := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
  exact (M.quotientIso_step h i z).trans (pdReduction_apply p f N h i _).symm

end Modules

section Tower

/-- The change of precision from `pᵐ` to itself is the identity. -/
theorem quotientReduction_refl (m : ℕ) (i : DiagonalChart f × SimplexCategory)
    (z : (M.quotientModules m).obj i) : (M.quotientReduction (le_refl m)).app i z = z := by
  obtain ⟨x, rfl⟩ := M.quotientClass_surjective m i z
  exact (M.quotientReduction_apply le_rfl i _).trans (M.quotientStep_apply le_rfl i x)

/-- The changes of precision on marked terms compose. -/
theorem quotientReduction_trans {m n k : ℕ} (h : n ≤ m) (l : k ≤ n)
    (i : DiagonalChart f × SimplexCategory) (z : (M.quotientModules m).obj i) :
    (M.quotientReduction (l.trans h)).app i z =
      (M.quotientReduction l).app i ((M.quotientReduction h).app i z) := by
  obtain ⟨x, rfl⟩ := M.quotientClass_surjective m i z
  exact (M.quotientStep_apply (l.trans h) i x).trans
    ((congrArg (M.quotientStep l i) (M.quotientStep_apply h i x)).trans
      (M.quotientStep_apply l i x)).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The marked terms at all precisions as an inverse
system of diagrams of `S`-modules. The transition maps are the quotient maps. -/
@[expose] def tower : ℕᵒᵖ ⥤ (DiagonalChart f × SimplexCategory) ⥤ ModuleCat.{u} S :=
  precisionTower (pI S) M.quotientModules (fun h => M.quotientReduction h)
    M.quotientReduction_refl M.quotientReduction_trans

end Tower

end MarkedFamily

section OrdinaryTower

/-- The change of ordinary PD quotients from `pᵐ` to itself is the identity. -/
theorem pdReduction_refl (m : ℕ) (i : DiagonalChart f × SimplexCategory)
    (z : (finitePDQuotientDiagram p N f m).obj i) :
    (pdReduction p f N (le_refl m)).app i z = z := by
  refine (pdReduction_apply p f N (le_refl m) i z).trans ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The changes of precision on ordinary PD quotients compose. -/
theorem pdReduction_trans {m n k : ℕ} (h : n ≤ m) (l : k ≤ n)
    (i : DiagonalChart f × SimplexCategory) (z : (finitePDQuotientDiagram p N f m).obj i) :
    (pdReduction p f N (l.trans h)).app i z =
      (pdReduction p f N l).app i ((pdReduction p f N h).app i z) := by
  refine (pdReduction_apply p f N (l.trans h) i z).trans (Eq.trans ?_
    ((congrArg ((pdReduction p f N l).app i) (pdReduction_apply p f N h i z)).trans
      (pdReduction_apply p f N l i _)).symm)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

variable (f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The quotients `Dᵃ/pᵐDᵃ` of the ordinary PD
envelopes at all precisions as an inverse system of diagrams of `S`-modules. -/
@[expose] def pdQuotientTower : ℕᵒᵖ ⥤ (DiagonalChart f × SimplexCategory) ⥤ ModuleCat.{u} S :=
  precisionTower (pI S) (finitePDQuotientDiagram p N f) (fun h => pdReduction p f N h)
    (pdReduction_refl p N) (pdReduction_trans p N)

variable {p N} [Smooth f]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The tower of marked terms modulo `IB` is the
tower of ordinary PD quotients, on all charts, simplices and precisions. -/
@[expose] def MarkedFamily.towerIso (M : MarkedFamily p N f) : M.tower ≅ pdQuotientTower p N f :=
  precisionTowerIso (pI S) M.quotientReduction_refl M.quotientReduction_trans
    (pdReduction_refl p N) (pdReduction_trans p N) M.quotientModuleIso
    (fun h => M.quotientModuleIso_reduction h)

/-- At each precision the tower isomorphism is the identification of quotients. -/
theorem MarkedFamily.towerIso_apply (M : MarkedFamily p N f) (m : ℕ)
    (i : DiagonalChart f × SimplexCategory) (z : (M.quotients m).obj i) :
    ((M.towerIso.hom.app (Opposite.op m)).app i) z = ((M.quotientIso m).hom.app i).hom z := rfl

end OrdinaryTower

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
