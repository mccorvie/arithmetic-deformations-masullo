module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Envelope
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Words
public import TauCeti.RingTheory.AdicCompletion.AlgHom
import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateZero.Fibre
import Masullo.PartII.Chapter3.PrimewiseComparison.Toric
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# The completed ordinary PD algebras on charts and simplices

Complete, Theorem II.3.8.2.1, pp. 208–209, and II.3.7.1.2, pp. 202–204.

For a diagonal chart `C` and `n ≥ 0` the `p`-completion of the ordinary PD envelope
`ordinaryPDAlgebra C n` is an algebra over `S = B/IB`, the `p`-completion of `A/I`.
We assemble these algebras to a functor on `DiagonalChart f × SimplexCategory`, whose
arrows are the completions of the ordinary PD substitutions. Two homomorphisms from a
completed envelope to a `p`-complete and `p`-torsion-free ring agree if they agree on
coefficients and on the variables. All uses of this fact precede reduction modulo powers of `p`.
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

section Scalars

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Homomorphisms from `S`, the `p`-completion of
`A/I`, to a `p`-adically separated ring are determined on `A/I`. -/
theorem baseHom_ext (N : Normalization G) {T : Type u} [CommRing T] (hT : IsAdicComplete (pI T) T)
    {g h : S →+* T} (e : ∀ b : A₀, g (ρ b) = h (ρ b)) : g = h := by
  obtain ⟨σ, hσ⟩ := crystallineBase_completion p N
  have le (m : hat A₀ →+* T) : (pI A₀).map (algebraMap A₀ (hat A₀)) ≤ (pI T).comap m := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast]
  have hs (b : A₀) : σ (algebraMap A₀ (hat A₀) b) = ρ b := RingHom.congr_fun hσ b
  have H : g.comp σ.toRingHom = h.comp σ.toRingHom := by
    apply AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (le _) (le _)
    refine RingHom.ext fun b => ?_
    exact (congrArg g (hs b)).trans ((e b).trans (congrArg h (hs b)).symm)
  refine RingHom.ext fun x => ?_
  have hx := RingHom.congr_fun H (σ.symm x)
  exact (congrArg g (σ.apply_symm_apply x)).symm.trans (hx.trans (congrArg h (σ.apply_symm_apply x)))

end Scalars

section Extensionality

variable (C : DiagonalChart f) (n : ℕ)

/-- The original polynomial in the uncompleted envelope, included in the `p`-completion. -/
@[expose] def completedPolynomial : MvPolynomial (Fin (n+1) × C.V) A₀ →+* hat (ordinaryPDAlgebra C n) :=
  (algebraMap (ordinaryPDAlgebra C n) (hat (ordinaryPDAlgebra C n))).comp
    (C.pdEnvelope n).algebraMap.toRingHom

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Ring maps from the completed PD envelope to a
`p`-complete ring on which `p` is a nonzerodivisor agree if they agree on
the ordinary coefficients and on the unraised variables. The hypothesis on `p` is used on
the target itself and not on a quotient by a power of `p`. -/
theorem completedPDHom_ext {T : Type u} [CommRing T] (hT : IsAdicComplete (pI T) T)
    (hr : IsLeftRegular (p.val : T)) {g h : hat (ordinaryPDAlgebra C n) →+* T}
    (hc : ∀ b : A₀, g (completedPolynomial p C n (MvPolynomial.C b)) =
      h (completedPolynomial p C n (MvPolynomial.C b)))
    (hx : ∀ i, g (completedPolynomial p C n (MvPolynomial.X i)) =
      h (completedPolynomial p C n (MvPolynomial.X i))) : g = h := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact completedPD_ext (hc := hT) (C.pdEnvelope n) hr (MvPolynomial.ringHom_ext hc hx)

end Extensionality

section Algebra

variable [Smooth f] (C : DiagonalChart f) (n : ℕ)

/-- The action of `S` on the completed ordinary envelope, by transport along the
identification with the crystalline diagonal. It is the only extension of the
action of `A/I` by `completedPDScalars_unique`. -/
@[expose] def completedPDScalars : S →+* hat (ordinaryPDAlgebra C n) :=
  (envelopeEquiv p N C n).symm.toRingHom.comp
    (algebraMap S ((chartDiagram p N C).obj ⦋n⦌))

/-- The action extends the original coefficients in `A/I`. -/
theorem completedPDScalars_apply (b : A₀) :
    completedPDScalars p N C n (ρ b) =
      algebraMap (ordinaryPDAlgebra C n) _ (algebraMap A₀ (ordinaryPDAlgebra C n) b) :=
  (envelopeEquiv p N C n).symm_apply_eq.mpr (toEnvelope_scalar p N C n b).symm

/-- The completed ordinary envelope is `p`-adically complete. -/
theorem completedPD_complete : IsAdicComplete (pI (hat (ordinaryPDAlgebra C n)))
    (hat (ordinaryPDAlgebra C n)) :=
  HodgeTateZero.complete_hat p.val _

include N in
/-- The completed ordinary envelope has no `p`-torsion. -/
theorem completedPD_regular : IsLeftRegular (p.val : hat (ordinaryPDAlgebra C n)) := by
  let E := (chartDiagram p N C).obj ⦋n⦌
  have t : IsSMulRegular E (p.val : S) := (terms p N C ⦋n⦌).2
  have h : IsLeftRegular (p.val : E) := by
    have := ((isSMulRegular_algebraMap_iff E).mpr t).isLeftRegular
    rwa [map_natCast] at this
  let e : hat (ordinaryPDAlgebra C n) ≃+* E := envelopeEquiv p N C n
  intro x y hxy
  apply e.injective
  apply h
  have := congrArg e hxy
  simpa only [map_mul, map_natCast] using this

/-- The scalar action is characterized by its restriction to `A/I`. -/
theorem completedPDScalars_unique (g : S →+* hat (ordinaryPDAlgebra C n))
    (h : ∀ b : A₀, g (ρ b) = algebraMap (ordinaryPDAlgebra C n) _
      (algebraMap A₀ (ordinaryPDAlgebra C n) b)) : g = completedPDScalars p N C n :=
  baseHom_ext p N (completedPD_complete p C n)
    fun b => (h b).trans (completedPDScalars_apply p N C n b).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The `p`-completion of the ordinary PD envelope
of a chart, as an algebra over `S`. -/
@[expose] def completedPD : CommAlgCat.{u} S :=
  letI := (completedPDScalars p N C n).toAlgebra
  CommAlgCat.of S (hat (ordinaryPDAlgebra C n))

/-- The inclusion of the original envelope in its completion. -/
@[expose] def toCompletedPD : ordinaryPDAlgebra C n →+* completedPD p N C n :=
  algebraMap (ordinaryPDAlgebra C n) (hat (ordinaryPDAlgebra C n))

/-- The unraised variable at the vertex `i.1` in the completed envelope. -/
@[expose] def completedVariable (i : Fin (n+1) × C.V) : completedPD p N C n :=
  toCompletedPD p N C n ((C.pdEnvelope n).algebraMap.toRingHom (MvPolynomial.X i))

/-- Coefficients in `A/I` enter through `S`. -/
theorem toCompletedPD_scalar (b : A₀) :
    toCompletedPD p N C n (algebraMap A₀ (ordinaryPDAlgebra C n) b) =
      algebraMap S (completedPD p N C n) (ρ b) :=
  (completedPDScalars_apply p N C n b).symm

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The equivalence of
`CrystallineFiniteComparison.Envelope`, linear over `S`. -/
@[expose] def completedPDEquiv : completedPD p N C n ≃ₐ[S]
    (chartDiagram p N C).obj ⦋n⦌ :=
  AlgEquiv.ofCommutes (envelopeEquiv p N C n)
    fun _ => (envelopeEquiv p N C n).apply_symm_apply _

/-- On the uncompleted envelope the equivalence is `toEnvelope`. -/
theorem completedPDEquiv_apply (x : ordinaryPDAlgebra C n) :
    completedPDEquiv p N C n (toCompletedPD p N C n x) = toEnvelope p N C n x := rfl

end Algebra

section Diagram

variable [Smooth f]

/-- A ring map sends the ideal generated by `p` to the ideal generated by `p`. -/
theorem prime_le_comap {T T' : Type u} [CommRing T] [CommRing T'] (g : T →+* T') :
    pI T ≤ (pI T').comap g := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_natCast]

/-- The substitution of the ordinary envelopes as a map of algebras over `A/I`. -/
@[expose] def ordinaryPDHom {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) :
    ordinaryPDAlgebra i.1 i.2.len →ₐ[A₀] ordinaryPDAlgebra j.1 j.2.len :=
  ((ordinaryPDAlgebras f).map g).hom

/-- The completion of the ordinary PD substitution, before recording the action of `S`. -/
@[expose] def completedPDRingMap {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) :
    hat (ordinaryPDAlgebra i.1 i.2.len) →+* hat (ordinaryPDAlgebra j.1 j.2.len) :=
  (AdicCompletion.mapₐ (R := A₀) (ordinaryPDHom g) (prime_le_comap p _)).toRingHom

/-- The completed ring map extends the ordinary PD substitution. -/
theorem completedPDRingMap_apply {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    (x : ordinaryPDAlgebra i.1 i.2.len) :
    completedPDRingMap p g (algebraMap _ (hat (ordinaryPDAlgebra i.1 i.2.len)) x) =
      algebraMap (ordinaryPDAlgebra j.1 j.2.len) (hat (ordinaryPDAlgebra j.1 j.2.len))
        (ordinaryPDMap (leOfHom g.1) g.2 x) :=
  AdicCompletion.mapₐ_of _ _ _

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The completion of the ordinary PD substitution
for a change of chart and a simplex map, as an `S`-algebra map. -/
@[expose] def completedPDMap {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) :
    completedPD p N i.1 i.2.len →ₐ[S] completedPD p N j.1 j.2.len :=
  { completedPDRingMap p g with
    commutes' := fun s => RingHom.congr_fun (completedPDScalars_unique p N j.1 j.2.len
      ((completedPDRingMap p g).comp (completedPDScalars p N i.1 i.2.len)) fun b =>
        (congrArg (completedPDRingMap p g) (completedPDScalars_apply p N i.1 i.2.len b)).trans
          ((completedPDRingMap_apply p g _).trans
            (congrArg (algebraMap (ordinaryPDAlgebra j.1 j.2.len) (hat (ordinaryPDAlgebra j.1 j.2.len)))
              ((ordinaryPDHom g).commutes b)))) s }

/-- On ordinary elements the completed map is the ordinary PD substitution. -/
theorem completedPDMap_apply {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    (x : ordinaryPDAlgebra i.1 i.2.len) :
    completedPDMap p N g (toCompletedPD p N i.1 i.2.len x) =
      toCompletedPD p N j.1 j.2.len (ordinaryPDMap (leOfHom g.1) g.2 x) :=
  completedPDRingMap_apply p g x

/-- Maps from a completed envelope to a completed envelope agree if they agree on all
elements of the ordinary envelope. No division is involved. -/
theorem completedPD_dense (C : DiagonalChart f) (n : ℕ) {T : Type u} [CommRing T]
    (hT : IsAdicComplete (pI T) T) {g h : completedPD p N C n →+* T}
    (e : ∀ x, g (toCompletedPD p N C n x) = h (toCompletedPD p N C n x)) : g = h := by
  have le (m : hat (ordinaryPDAlgebra C n) →+* T) :
      (pI (ordinaryPDAlgebra C n)).map (algebraMap _ (hat (ordinaryPDAlgebra C n))) ≤
        (pI T).comap m := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      map_natCast]
  exact AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (le g) (le h) (RingHom.ext e)

private theorem completedPDMap_id (i : DiagonalChart f × SimplexCategory)
    (z : completedPD p N i.1 i.2.len) : completedPDMap p N (𝟙 i) z = z := by
  refine RingHom.congr_fun (completedPD_dense p N i.1 i.2.len (completedPD_complete p i.1 i.2.len)
    (g := (completedPDMap p N (𝟙 i)).toRingHom) (h := RingHom.id _) fun x => ?_) z
  exact (completedPDMap_apply p N (𝟙 i) x).trans (congrArg (toCompletedPD p N i.1 i.2.len)
    (RingHom.congr_fun (ordinaryPDMap_id (leOfHom (𝟙 i.1)) i.2) x))

private theorem completedPDMap_comp {i j k : DiagonalChart f × SimplexCategory}
    (g : i ⟶ j) (h : j ⟶ k) (z : completedPD p N i.1 i.2.len) :
    completedPDMap p N (g ≫ h) z = completedPDMap p N h (completedPDMap p N g z) := by
  refine RingHom.congr_fun (completedPD_dense p N i.1 i.2.len (completedPD_complete p k.1 k.2.len)
    (g := (completedPDMap p N (g ≫ h)).toRingHom)
    (h := (completedPDMap p N h).toRingHom.comp (completedPDMap p N g).toRingHom) fun x => ?_) z
  refine (completedPDMap_apply p N (g ≫ h) x).trans (Eq.trans ?_
    ((congrArg (completedPDMap p N h) (completedPDMap_apply p N g x)).trans
      (completedPDMap_apply p N h _)).symm)
  exact congrArg (toCompletedPD p N k.1 k.2.len)
    (RingHom.congr_fun (ordinaryPDMap_comp (leOfHom g.1) (leOfHom h.1) g.2 h.2) x)

variable (f) in
/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The completed ordinary PD algebras on all pairs
of charts and simplices. -/
@[expose] def completedPDAlgebras : DiagonalChart f × SimplexCategory ⥤ CommAlgCat.{u} S where
  obj i := completedPD p N i.1 i.2.len
  map {i j} g := CommAlgCat.ofHom (X := completedPD p N i.1 i.2.len)
    (Y := completedPD p N j.1 j.2.len) (completedPDMap p N g)
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun z => by exact completedPDMap_id p N i z)
  map_comp g h := CommAlgCat.hom_ext (AlgHom.ext fun z => by exact completedPDMap_comp p N g h z)

/-- The arrows restrict functions and relabel vertices, on unraised variables. -/
theorem completedPDAlgebras_variable {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    (v : Fin (i.2.len+1) × i.1.V) :
    ((completedPDAlgebras p N f).map g).hom (completedVariable p N i.1 i.2.len v) =
      completedVariable p N j.1 j.2.len (g.2.toOrderHom v.1,
        ⟨restriction g.1 v.2.val, (show i.1.Refines j.1 from leOfHom g.1).members _ v.2.property⟩) :=
  (completedPDMap_apply p N g _).trans
    (congrArg (toCompletedPD p N j.1 j.2.len) (ordinaryPDMap_X (leOfHom g.1) g.2 v))

end Diagram

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
