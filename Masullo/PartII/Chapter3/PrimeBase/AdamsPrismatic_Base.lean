module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Factor
public import Masullo.PartII.Chapter3.PrimeBase.PrimePrismWaveExact
import StacksFrontier.RingTheory.Flat.QuotientMap
import Mathlib.RingTheory.Regular.Flat

/-!
# Coefficients at the prime

Paper: Complete Theorem II.3.6.4.1, p. 197. Bound the Cartier quotient directly on the uncompleted base. Identify both prescribed derived completions with the ordinary models.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u t

variable {A : Type u} [CommRing A] {G : Prism A}
variable {P : Type u} [CommRing P] [Algebra A P]
variable {R : Type*} [CommRing R] [Algebra A R]
variable (Q : DivisionsExact.Presentation G P R) (N : Normalized G) (p : Nat.Primes)

local notation "F" => Q.fractions N
local notation "H" => Ideal.span {(p.val : A)} ⊔ G.I
local notation "HP" => Ideal.map (algebraMap A P) H
local notation "HF" => Ideal.map (ground Q N) H
local notation "Ap" => AdicCompletion H A
local notation "Pp" => AdicCompletion HP P
local notation "D" => AdicCompletion HF F

local instance instFactPrimeAdamsPrismaticBase (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

include N in
/-- Noetherianity suffices to bound the torsion before any completion. -/
theorem bounded : ∃ c, TorsionBound p c (A ⧸ G.J p.val) := by
  have := N.noetherian
  let f : Module.End A (A ⧸ G.J p.val) := algebraMap A _ (p.val : A)
  have hf (n : ℕ) (x : A ⧸ G.J p.val) : (f ^ n) x = p.val ^ n • x := by
    rw [← map_pow, ← Nat.cast_pow, Module.algebraMap_end_apply, Nat.cast_smul_eq_nsmul]
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.mp f.eventually_iSup_ker_pow_eq
  refine ⟨c, fun x ⟨n, _, hx⟩ => (hf c x).symm.trans (LinearMap.mem_ker.mp ?_)⟩
  exact (hc c le_rfl).le (Submodule.mem_iSup_of_mem n (LinearMap.mem_ker.mpr ((hf n x).trans hx)))

include N in
/-- The ordinary base model, including its unit. -/
theorem base_completion :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let hH := (Submodule.fg_span_singleton (p.val : A)).sup G.locallyPrincipal.fg
    let X := S.obj (ModuleCat.of A A)
    ∃ e : (completionFunctor H hH).obj X ≅ S.obj (ModuleCat.of A Ap),
      (completionUnit H hH).app X ≫ e.hom = S.map (ModuleCat.ofHom (AdicCompletion.of H A)) :=
  G.toPrimeDivisorData.boundedPrime_discrete p (bounded N p)

include N in
/-- The completed coefficient ring carries the canonical bounded prism structure. -/
theorem base_prism :
    ∃ d : DeltaRing p.val Ap,
      (∀ a : A, d.delta (algebraMap A Ap a) = algebraMap A Ap (canonicalDelta G.lambda p a)) ∧
      (let := d
       ∃ Z : TauCeti.Prism p.val Ap,
         Z.ideal = Ideal.span {algebraMap A Ap (N.d p.val)} ∧ Z.IsBounded) := by
  obtain ⟨d,hd,h⟩ := G.toPrimeDivisorData.boundedPrime_isPrism p (bounded N p)
  let := d
  obtain ⟨Z,hZ,hb⟩ := h
  refine ⟨d,hd,Z,?_,hb⟩
  rw [hZ]
  change (G.J p.val).map _ = _
  rw [← N.generates p.val p.property.one_lt, Ideal.map_span, Set.image_singleton]
  rfl

include Q N in
/-- The ordinary model of the completed presentation ring with its canonical unit. -/
theorem presentation_completion :
    let fg : (H).FG := (Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let X := S.obj (ModuleCat.of A P)
    ∃! e : (completionFunctor H fg).obj X ≅ S.obj (ModuleCat.of A Pp),
      (completionUnit H fg).app X ≫ e.hom =
        S.map (ModuleCat.ofHom ((AdicCompletion.of HP P).restrictScalars A)) := by
  have hf := Q.flat
  have h : G.I = ⊥ ∨ ∃ r : A, IsSMulRegular P r ∧ G.I = Ideal.span {r} := by
    rcases N.principal with h | ⟨r,hr,h⟩
    · exact Or.inl h
    · refine Or.inr ⟨r,?_,h⟩
      intro a b hab
      dsimp only at hab
      rw [Algebra.smul_def, Algebra.smul_def] at hab
      exact (hr.isSMulRegular.of_flat (S := P)) hab
  have ha := RingHom.flat_quotientMap (algebraMap A P) (RingHom.flat_algebraMap_iff.mpr hf) G.I
  exact discrete P G.I (p.val : A) _ h (powers _ _ h (regular_fibre _ _ N.flat ha))

end Masullo.ADIV.AllOrders.AdamsCompletion
