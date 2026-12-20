module

public import Masullo.PartIV.Chapter1.IntermediateQuotientGeometry
public import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Orbit
import Masullo.PartIV.Chapter1.IntermediateQuotientActions_Comparison_Imports

/-! Complete §IV.1.8.3, p. 399. Individual unit comparisons and their cocycle discrepancy. -/

public section

noncomputable section
namespace Masullo.PartIV.Chapter1.IntermediateQuotient
open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}
  {a : Generator D} {B : Base D}
  {T : Cover M (cyclic a B)}
local notation "E" => D.v.adicCompletion F

section

private theorem point_eq {Y Z : IntegralLocalTest M D.w.w} (h : Y = Z) : HEq Y.pt Z.pt :=
  h ▸ HEq.rfl

private def factorLast (u : D.units) {Y Z : X M B}
    (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z) : LocalCompletion.Arrow ⟨B, ⊤⟩ Y (shift u Z) := by
  refine ⟨f.a * u.val⁻¹, Subgroup.mem_top _, f.φ, f.coeff, ?_⟩
  have h : translate D (f.a * u.val⁻¹) (shift u Z).toIntegralLocalTest =
      translate D f.a Z.toIntegralLocalTest := by
    change translate D (f.a * u.val⁻¹) (translate D u.val Z.toIntegralLocalTest) = _
    rw [← translate_mul, inv_mul_cancel_right]
  have hp := point_eq (D := D) h
  exact f.point.trans (eq_of_heq hp).symm

private def cyclicFactor (u : D.units) {Y Z : X M B}
    (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z) (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars) :
    LocalCompletion.Arrow (cyclic a B) Y (shift u Z) :=
  let k := factorLast u f
  ⟨k.a, hf, k.φ, k.coeff, k.point⟩

private def pureArrow (u : D.units) (Z : X M B) :
    LocalCompletion.Arrow ⟨B, ⊤⟩ (shift u Z) Z :=
  ⟨u.val, Subgroup.mem_top _, 𝟙 Z.test, RingHom.id_comp _, PuncturedTowerPoint.map_id _⟩

private theorem pureAllowed (u : D.units) (Z : X M B) :
    (pureArrow u Z).a * u.val⁻¹ ∈ (cyclic a B).scalars := by
  change u.val * u.val⁻¹ ∈ _
  rw [mul_inv_cancel]
  exact Subgroup.one_mem _

private def topArrow {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z) :
    LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z := ⟨f.a, Subgroup.mem_top _, f.φ, f.coeff, f.point⟩

private def comparisonApp {u : D.units} (e : T ≅ (unitPull a M B u).obj T) (Z : X M B) :
    (((unitPull a M B u).obj T).alg Z).obj ≃ₐ[Z.test.carrier] (T.alg Z).obj :=
  AlgEquiv.ofAlgHom (e.hom.app Z) (e.inv.app Z)
    (congrArg (fun f : T ⟶ T ↦ f.app Z) e.hom_inv_id)
    (congrArg (fun f : (unitPull a M B u).obj T ⟶ (unitPull a M B u).obj T ↦ f.app Z) e.inv_hom_id)

/-- The pullback along an arrow with one prescribed unit factor, obtained from an
isomorphism of the two cyclic covers. -/
def comparisonPull {u : D.units} (e : T ≅ (unitPull a M B u).obj T)
    {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars) : (T.alg Y).obj →+* (T.alg Z).obj :=
  (comparisonApp e Z).toRingHom.comp (T.pull (cyclicFactor u f hf))

theorem comparisonPull_cartesian {u : D.units} (e : T ≅ (unitPull a M B u).obj T)
    {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars) :
    Cartesian (R := T.alg Y) (S := T.alg Z) f (comparisonPull e f hf) := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨c, hc⟩ := T.descent.cartesian (cyclicFactor u f hf)
  let c' : (Z.test.carrier ⊗[Y.test.carrier] (T.alg Y).obj) ≃ₐ[Z.test.carrier]
      (((unitPull a M B u).obj T).alg Z).obj := c
  exact ⟨c'.trans (comparisonApp e Z), fun x ↦ congrArg (comparisonApp e Z) (hc x)⟩

private theorem cartesian_smul {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (ψ : (T.alg Y).obj →+* (T.alg Z).obj) (hψ : Cartesian (R := T.alg Y) (S := T.alg Z) f ψ)
    (r : Y.test.carrier) (x : (T.alg Y).obj) : ψ (r • x) = f.φ.toRingHom r • ψ x := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := hψ
  rw [← he, ← he, ← map_smul]
  calc
    _ = e ((r • (1 : Z.test.carrier)) ⊗ₜ[Y.test.carrier] x) := congrArg e (TensorProduct.tmul_smul _ _ _)
    _ = _ := by rw [Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl

theorem comparisonPull_over {u : D.units} (e : T ≅ (unitPull a M B u).obj T)
    {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars) (b : Y.test.carrier) :
    comparisonPull e f hf (algebraMap _ _ b) = algebraMap _ _ (f.φ.toRingHom b) := by
  have h := cartesian_smul f _ (comparisonPull_cartesian e f hf) b 1
  simp only [Algebra.smul_def, map_one, mul_one] at h
  exact h

/-- If the test map is onto, a cartesian comparison pullback is onto. -/
theorem comparisonPull_surjective {u : D.units} (e : T ≅ (unitPull a M B u).obj T)
    {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars) (hφ : Function.Surjective f.φ.toRingHom) :
    Function.Surjective (comparisonPull e f hf) := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨c, hc⟩ := comparisonPull_cartesian e f hf
  intro y
  obtain ⟨w, rfl⟩ := c.surjective y
  induction w using TensorProduct.inductionOn with
  | tmul s x =>
    obtain ⟨r, rfl⟩ := hφ s
    refine ⟨r • x, ?_⟩
    exact (cartesian_smul f _ (comparisonPull_cartesian e f hf) r x).trans
      ((congrArg (f.φ.toRingHom r • ·) (hc x).symm).trans
        ((map_smul c _ _).symm.trans (congrArg c (TensorProduct.tmul_eq_smul_one_tmul _ _).symm)))
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [map_add, map_add, hr, hs]⟩


private theorem comparisonPull_pure {u : D.units} (e : T ≅ (unitPull a M B u).obj T) (Z : X M B) :
    comparisonPull e (pureArrow u Z) (pureAllowed u Z) = (comparisonApp e Z).toRingHom := by
  have he := T.descent.identity (cyclicFactor u (pureArrow u Z) (pureAllowed u Z))
    (mul_inv_cancel _) rfl
  exact RingHom.ext fun x ↦ congrArg (comparisonApp e Z) (RingHom.congr_fun he x)

private theorem comparisonPull_left {u : D.units} (e : T ≅ (unitPull a M B u).obj T)
    {Y Z W : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z)
    (h : LocalCompletion.Arrow ⟨B, ⊤⟩ Z W) (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y W)
    (hh : h.a * u.val⁻¹ ∈ (cyclic a B).scalars) (hj : j.a * u.val⁻¹ ∈ (cyclic a B).scalars)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    comparisonPull e j hj = (comparisonPull e h hh).comp (T.pull f) := by
  have he := T.descent.composition f (cyclicFactor u h hh) (cyclicFactor u j hj)
    (show j.a * u.val⁻¹ = f.a * (h.a * u.val⁻¹) by rw [ha, mul_assoc]) hφ
  exact RingHom.ext fun x ↦ congrArg (comparisonApp e W) (RingHom.congr_fun he x)

private theorem comparisonPull_right {u : D.units} (e : T ≅ (unitPull a M B u).obj T)
    {Y Z W : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (h : LocalCompletion.Arrow (cyclic a B) Z W) (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y W)
    (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars) (hj : j.a * u.val⁻¹ ∈ (cyclic a B).scalars)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    comparisonPull e j hj = (T.pull h).comp (comparisonPull e f hf) := by
  have he := T.descent.composition (cyclicFactor u f hf) (shiftArrow a u h) (cyclicFactor u j hj)
    (show j.a * u.val⁻¹ = (f.a * u.val⁻¹) * h.a by rw [ha]; ac_rfl) hφ
  rw [comparisonPull, he, comparisonPull]
  exact RingHom.ext fun x ↦ e.hom.natural h _

end

section
variable {u v : D.units} (e : T ≅ (unitPull a M B u).obj T) (d : T ≅ (unitPull a M B v).obj T)

private theorem factorAllowed {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars) :
    (factorLast v f).a * u.val⁻¹ ∈ (cyclic a B).scalars := by
  change (f.a * v.val⁻¹) * u.val⁻¹ ∈ _
  simpa only [Subgroup.coe_mul, mul_inv_rev, ← mul_assoc] using hf

private def productPull {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars) : (T.alg Y).obj →+* (T.alg Z).obj :=
  (comparisonApp d Z).toRingHom.comp (comparisonPull e (factorLast v f) (factorAllowed f hf))

private theorem product_factor {Y Z W : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (h : LocalCompletion.Arrow ⟨B, ⊤⟩ Z W) (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y W)
    (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars)
    (hh : h.a * v.val⁻¹ ∈ (cyclic a B).scalars)
    (hj : j.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    productPull e d j hj = (comparisonPull d h hh).comp (comparisonPull e f hf) := by
  have he := comparisonPull_right e f (cyclicFactor v h hh) (factorLast v j) hf (factorAllowed j hj)
    (show j.a * v.val⁻¹ = f.a * (h.a * v.val⁻¹) by rw [ha, mul_assoc]) hφ
  exact RingHom.ext fun x ↦ congrArg (comparisonApp d W) (RingHom.congr_fun he x)

private theorem product_left {Y Z W : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z)
    (h : LocalCompletion.Arrow ⟨B, ⊤⟩ Z W) (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y W)
    (hh : h.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars)
    (hj : j.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    productPull e d j hj = (productPull e d h hh).comp (T.pull f) := by
  have he := comparisonPull_left e f (factorLast v h) (factorLast v j)
    (factorAllowed h hh) (factorAllowed j hj)
    (show j.a * v.val⁻¹ = f.a * (h.a * v.val⁻¹) by rw [ha, mul_assoc]) hφ
  exact RingHom.ext fun x ↦ congrArg (comparisonApp d W) (RingHom.congr_fun he x)

private theorem product_right {Y Z W : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (h : LocalCompletion.Arrow (cyclic a B) Z W) (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y W)
    (hf : f.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars)
    (hj : j.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) :
    productPull e d j hj = (T.pull h).comp (productPull e d f hf) := by
  have he := comparisonPull_right e (factorLast v f) (shiftArrow a v h) (factorLast v j)
    (factorAllowed f hf) (factorAllowed j hj)
    (show j.a * v.val⁻¹ = (f.a * v.val⁻¹) * h.a by rw [ha]; ac_rfl) hφ
  rw [productPull, he, productPull]
  exact RingHom.ext fun x ↦ d.hom.natural h _

private theorem product_over {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars) (b : Y.test.carrier) :
    productPull e d f hf (algebraMap _ _ b) = algebraMap _ _ (f.φ.toRingHom b) := by
  exact (congrArg (comparisonApp d Z) (comparisonPull_over e (factorLast v f) (factorAllowed f hf) b)).trans
    ((comparisonApp d Z).commutes _)

variable (b : T ≅ (unitPull a M B (u * v)).obj T)

private def discrepancyApp (Z : X M B) : (T.alg Z).obj →ₐ[Z.test.carrier] (T.alg Z).obj where
  toRingHom := (productPull e d (pureArrow (u * v) Z) (pureAllowed (u * v) Z)).comp
    (comparisonApp b Z).symm.toRingHom
  commutes' x :=
    (congrArg (productPull e d (pureArrow (u * v) Z) (pureAllowed (u * v) Z))
      ((comparisonApp b Z).symm.commutes x)).trans
      (product_over e d (pureArrow (u * v) Z) (pureAllowed (u * v) Z) x)

private theorem discrepancyApp_pull {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (hf : f.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars) (x : (T.alg Y).obj) :
    discrepancyApp e d b Z (comparisonPull b f hf x) = productPull e d f hf x := by
  have he := product_left e d (cyclicFactor (u * v) f hf) (pureArrow (u * v) Z) f
    (pureAllowed (u * v) Z) hf (mul_inv_cancel_right _ _).symm
    (show f.φ = f.φ ≫ 𝟙 Z.test by rw [Category.comp_id])
  rw [he]
  exact congrArg (productPull e d (pureArrow (u * v) Z) (pureAllowed (u * v) Z))
    ((comparisonApp b Z).symm_apply_apply _)

/-- The discrepancy of a composition of individual comparisons with the comparison
for the product is an endomorphism of the original cyclic cover. -/
def comparisonDiscrepancy : T ⟶ T where
  app := discrepancyApp e d b
  natural {Y Z} f x := by
    let i := pureArrow (u * v) Y
    let y := (comparisonApp b Y).symm x
    obtain ⟨j, hj, hφ⟩ := (arrow_laws (Q := (⟨B, ⊤⟩ : Presentation D)) _).2 i (topArrow f)
    have hj' : j.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars := by
      have he : j.a * (u * v).val⁻¹ = f.a :=
        (congrArg (· * (u * v).val⁻¹) hj).trans (by change (u * v).val * f.a * (u * v).val⁻¹ = f.a; rw [mul_comm (u * v).val f.a, mul_inv_cancel_right])
      exact he.symm ▸ f.allowed
    have h₁ := comparisonPull_right b i f j (pureAllowed (u * v) Y) hj' hj hφ
    have h₂ := product_right e d i f j (pureAllowed (u * v) Y) hj' hj hφ
    have hy : comparisonPull b i (pureAllowed (u * v) Y) y = x := by
      exact (RingHom.congr_fun (comparisonPull_pure b Y) y).trans ((comparisonApp b Y).apply_symm_apply x)
    rw [← hy]
    exact (congrArg (discrepancyApp e d b Z) (RingHom.congr_fun h₁.symm y)).trans
      ((discrepancyApp_pull e d b j hj' y).trans ((RingHom.congr_fun h₂ y).trans
        (congrArg (T.pull f) (discrepancyApp_pull e d b i (pureAllowed (u * v) Y) y).symm)))

/-- Discrepancy on any factorization of a product-labelled arrow. -/
theorem comparisonDiscrepancy_spec {Y Z W : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (h : LocalCompletion.Arrow ⟨B, ⊤⟩ Z W) (j : LocalCompletion.Arrow ⟨B, ⊤⟩ Y W)
    (hf : f.a * u.val⁻¹ ∈ (cyclic a B).scalars)
    (hh : h.a * v.val⁻¹ ∈ (cyclic a B).scalars)
    (hj : j.a * (u * v).val⁻¹ ∈ (cyclic a B).scalars)
    (ha : j.a = f.a * h.a) (hφ : j.φ = f.φ ≫ h.φ) (x : (T.alg Y).obj) :
    (comparisonDiscrepancy e d b).app W (comparisonPull b j hj x) =
      comparisonPull d h hh (comparisonPull e f hf x) :=
  (discrepancyApp_pull e d b j hj x).trans (RingHom.congr_fun (product_factor e d f h j hf hh hj ha hφ) x)

end

/-- A normalized continuous family of individual isomorphisms between a cover and
its unit translates. The cocycle on a smaller subgroup is established separately. -/
structure UnitComparison (T : Cover M (cyclic a B)) (U : OpenSubgroup D.units) where
  iso : ∀ u : U, T ≅ (unitPull a M B u.val).obj T
  identity : ∀ {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (h : LocalCompletion.Arrow (cyclic a B) Y Z)
    (hf : f.a * ((1 : U).val.val)⁻¹ ∈ (cyclic a B).scalars),
    f.a = h.a → f.φ = h.φ → comparisonPull (iso 1) f hf = T.pull h
  continuous : ∀ {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (θ : L → U) (_hθ : Continuous θ) {Y Z : X M B}
    (f : L → LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (_hs : ∀ l, (f l).a = (θ l).val.val)
    (hf : ∀ l, (f l).a * (θ l).val.val⁻¹ ∈ (cyclic a B).scalars)
    (_hbase : ∀ r, Continuous (fun l ↦ (f l).φ.toRingHom r)) (x : (T.alg Y).obj),
    letI := moduleTopology Z.test.carrier (T.alg Z).obj
    Continuous (fun l ↦ comparisonPull (iso (θ l)) (f l) (hf l) x)

section ProductComparison

/-- The inclusion of an open unit subgroup as a continuous parameter. -/
@[expose] def unitParameter (U : OpenSubgroup D.units) : C(U,D.units) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- The product comparison specializes to the given individual comparisons. -/
def ProductCompatible {U : OpenSubgroup D.units} [CompactSpace U]
    (iso : ∀ u : U, T ≅ (unitPull a M B u.val).obj T) : Prop :=
  ∀ W : X M B,
    let Y := parameterTest W (unitParameter U)
    let Z := projectionTest W U
    ∃ e : (T.alg Y).obj ≃+* (T.alg Z).obj,
      ∀ (u : U) (x : (T.alg Y).obj),
        T.pull (projectionEval W u) (e x) = (iso u).hom.app W
          (T.pull (parameterEvalShift W (unitParameter U) u) x)

/-- The comparison over a compact unit neighbourhood, expressed on the tests of
continuous functions on the projection and action pullbacks. Its evaluations give
the individual isomorphisms of cyclic covers. -/
structure ProductUnitComparison (T : Cover M (cyclic a B)) (U : OpenSubgroup D.units) where
  iso : ∀ u : U, T ≅ (unitPull a M B u.val).obj T
  identity : ∀ {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (h : LocalCompletion.Arrow (cyclic a B) Y Z)
    (hf : f.a * ((1 : U).val.val)⁻¹ ∈ (cyclic a B).scalars),
    f.a = h.a → f.φ = h.φ → comparisonPull (iso 1) f hf = T.pull h
  parameterized :
    letI : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
    letI : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
    ProductCompatible iso

private theorem arrow_ext {Q : Presentation D} {Y Z : X M Q.base}
    {f h : LocalCompletion.Arrow Q Y Z} (ha : f.a = h.a) (hφ : f.φ = h.φ) : f = h := by
  cases f; cases h; cases ha; cases hφ; rfl

/-- A parameterized comparison gives the continuous family required for the cocycle argument,
by base change along an arbitrary continuous family of labelled arrows. -/
theorem productComparison_to_comparison {U : OpenSubgroup D.units} (C : ProductUnitComparison T U) :
    Nonempty (UnitComparison T U) := by
  let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  let : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  refine ⟨⟨C.iso, C.identity, fun {L} _ _ _ θ hθ {Y Z} f hs hf hbase x ↦ ?_⟩⟩
  let := moduleTopology Z.test.carrier (T.alg Z).obj
  have := IsModuleTopology.toContinuousAdd Z.test.carrier (T.alg Z).obj
  obtain ⟨e, he⟩ := C.parameterized Z
  let θ' : C(L,U) := ⟨θ,hθ⟩
  let α := (unitParameter U).comp θ'
  let res := parameterRestrict (a := a) Z (unitParameter U) θ'
  let evalU (u : U) := parameterEval Z (unitParameter U) u
  let evalL (l : L) := parameterEval Z α l
  have hallowU (u : U) : (evalU u).a * u.val.val⁻¹ ∈ (cyclic a B).scalars := by
    rw [show (evalU u).a = u.val.val from parameterEval_scalar _ _ _, mul_inv_cancel]
    exact Subgroup.one_mem _
  have hallowL (l : L) : (evalL l).a * (θ l).val.val⁻¹ ∈ (cyclic a B).scalars := by
    rw [show (evalL l).a = (θ l).val.val from parameterEval_scalar _ _ _, mul_inv_cancel]
    exact Subgroup.one_mem _
  have hUeval (u : U) (z : (T.alg (parameterTest Z (unitParameter U))).obj) :
      comparisonPull (C.iso u) (evalU u) (hallowU u) z = T.pull (projectionEval Z u) (e z) := by
    have heq : cyclicFactor u.val (evalU u) (hallowU u) = parameterEvalShift Z (unitParameter U) u := by
      apply arrow_ext
      · change (evalU u).a * u.val.val⁻¹ = _
        rw [parameterEval_scalar, parameterEvalShift_scalar]
        exact mul_inv_cancel _
      · exact (parameterEvalShift_phi Z (unitParameter U) u).symm
    exact (congrArg (fun j ↦ comparisonApp (C.iso u) Z (T.pull j z)) heq).trans (he u z).symm
  have hLeval (l : L) (z : (T.alg (parameterTest Z (unitParameter U))).obj) :
      comparisonPull (C.iso (θ l)) (evalL l) (hallowL l) (T.pull res z) =
        comparisonPull (C.iso (θ l)) (evalU (θ l)) (hallowU (θ l)) z := by
    have ha : (evalU (θ l)).a = res.a * (evalL l).a := by
      rw [show res.a = 1 from parameterRestrict_scalar Z (unitParameter U) θ', one_mul]
      exact (parameterEval_scalar Z (unitParameter U) (θ l)).trans
        (parameterEval_scalar Z α l).symm
    exact (RingHom.congr_fun (comparisonPull_left (C.iso (θ l)) res (evalL l) (evalU (θ l))
      (hallowL l) (hallowU (θ l)) ha (parameterRestrict_eval Z (unitParameter U) θ' l)) z).symm
  have hc (z : (T.alg (parameterTest Z α)).obj) :
      Continuous (fun l ↦ comparisonPull (C.iso (θ l)) (evalL l) (hallowL l) z) := by
    let := res.φ.toRingHom.toAlgebra
    obtain ⟨r, hr⟩ := T.descent.cartesian res
    obtain ⟨w, rfl⟩ := r.surjective z
    induction w using TensorProduct.inductionOn with
    | tmul s y =>
      have hsy : r (s ⊗ₜ y) = s • T.pull res y := by
        rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, hr]
      let s' : C(L,Z.test.carrier) := s
      refine (s'.continuous.smul
        ((projectionEval_continuous T Z (e y)).comp hθ)).congr fun l ↦ ?_
      have hsmul := cartesian_smul (evalL l) _
        (comparisonPull_cartesian (C.iso (θ l)) (evalL l) (hallowL l)) s (T.pull res y)
      have hs' : (evalL l).φ.toRingHom s = s' l := parameterEval_apply Z α l s
      rw [hs'] at hsmul
      exact (congrArg (s' l • ·) (hUeval (θ l) y).symm).trans
        ((congrArg (s' l • ·) (hLeval l y).symm).trans
          (hsmul.symm.trans (congrArg _ hsy.symm)))
    | add y z hy hz =>
      refine (hy.add hz).congr fun l ↦ ?_
      exact (map_add (comparisonPull (C.iso (θ l)) (evalL l) (hallowL l)) (r y) (r z)).symm.trans
        (congrArg (comparisonPull (C.iso (θ l)) (evalL l) (hallowL l)) (map_add r y z).symm)
  let b := parameterBundle (a := a) α f hs hbase
  refine (hc (T.pull b x)).congr fun l ↦ ?_
  have ha : (f l).a = b.a * (evalL l).a := by
    rw [show b.a = 1 from parameterBundle_scalar α f hs hbase, one_mul]
    exact (hs l).trans (parameterEval_scalar Z α l).symm
  exact (RingHom.congr_fun (comparisonPull_left (C.iso (θ l)) b (evalL l) (f l)
    (hallowL l) (hf l) ha (parameterBundle_eval α f hs hbase l)) x).symm

end ProductComparison
section ProductNaturality

/-- Ring isomorphisms of the section algebras on the two product tests. -/
@[expose] def ProductEquivalences (T : Cover M (cyclic a B)) (U : OpenSubgroup D.units)
    [CompactSpace U] :=
  ∀ W : X M B, (T.alg (parameterTest W (unitParameter U))).obj ≃+*
    (T.alg (projectionTest W U)).obj

/-- The product comparison is over the common parameterized base. -/
@[expose] def ProductOver {U : OpenSubgroup D.units} [CompactSpace U] (e : ProductEquivalences T U) : Prop :=
  ∀ W : X M B,
    let Y := parameterTest W (unitParameter U)
    let Z := projectionTest W U
    ∀ (r : Y.test.carrier), e W ((T.alg Y).obj.algebra.algebraMap r) =
      (T.alg Z).obj.algebra.algebraMap r

/-- The product comparison is natural for cyclic transitions. -/
@[expose] def ProductNatural {U : OpenSubgroup D.units} [CompactSpace U] (e : ProductEquivalences T U) : Prop :=
  ∀ {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z)
    (x : (T.alg (parameterTest Y (unitParameter U))).obj),
    e Z (T.pull (parameterMap (unitParameter U) f) x) =
      T.pull (parameterMap (ContinuousMap.const U (1 : D.units)) f) (e Y x)

/-- The product comparison restricts to the identity on the identity slice. -/
@[expose] def ProductIdentity {U : OpenSubgroup D.units} [CompactSpace U] (e : ProductEquivalences T U) : Prop :=
  ∀ (W : X M B) (x : (T.alg (parameterTest W (unitParameter U))).obj),
    T.pull (projectionEval W (1 : U)) (e W x) =
      T.pull (parameterEvalOne W (unitParameter U) (1 : U) rfl) x

/-- A normalized, natural comparison of projection and action on the product
of the cyclic quotient with a compact unit subgroup. -/
structure NaturalProductComparison (T : Cover M (cyclic a B)) (U : OpenSubgroup D.units)
    [CompactSpace U] where
  equiv : ProductEquivalences T U
  base_compatible : ProductOver equiv
  natural : ProductNatural equiv
  identity : ProductIdentity equiv

private theorem specialize_comparison {R S A A' P P' : Type} [CommRing R] [CommRing S]
    [CommRing A] [CommRing A'] [CommRing P] [CommRing P'] [Algebra R A] [Algebra R P]
    [Algebra S A'] [Algebra S P'] (p q : R →+* S) (hpq : p = q)
    (f : A →+* A') (g : P →+* P') (e : A ≃ₐ[R] P)
    (hf : letI := p.toAlgebra; ∃ c : S ⊗[R] A ≃ₐ[S] A', ∀ x, c (1 ⊗ₜ x) = f x)
    (hg : letI := q.toAlgebra; ∃ c : S ⊗[R] P ≃ₐ[S] P', ∀ x, c (1 ⊗ₜ x) = g x) :
    ∃ d : A' ≃ₐ[S] P', ∀ x, d (f x) = g (e x) := by
  subst q
  let := p.toAlgebra
  obtain ⟨c, hc⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨c.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e).trans b), fun x ↦ ?_⟩
  rw [AlgEquiv.trans_apply, ← hc, AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  exact hb (e x)

private theorem surj_cyclic_pull (T : Cover M (cyclic a B)) {Y Z : X M B}
    (f : LocalCompletion.Arrow (cyclic a B) Y Z) (hf : Function.Surjective f.φ.toRingHom) :
    Function.Surjective (T.pull f) := by
  let := f.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := T.descent.cartesian f
  intro z
  obtain ⟨y, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := Algebra.TensorProduct.includeRight_surjective (T.alg Y).obj hf y
  exact ⟨x, (he x).symm⟩

variable {U : OpenSubgroup D.units} [CompactSpace U] (C : NaturalProductComparison T U)

private theorem product_specialization (W : X M B) (u : U) :
    ∃ d : (((unitPull a M B u.val).obj T).alg W).obj ≃ₐ[W.test.carrier] (T.alg W).obj,
      ∀ x : (T.alg (parameterTest W (unitParameter U))).obj,
        d (T.pull (parameterEvalShift W (unitParameter U) u) x) =
          T.pull (projectionEval W u) (C.equiv W x) := by
  let Y := parameterTest W (unitParameter U)
  let Z := projectionTest W U
  let : Algebra Y.test.carrier (T.alg Y).obj := (T.alg Y).obj.algebra
  let : Algebra Y.test.carrier (T.alg Z).obj := (T.alg Z).obj.algebra
  let e : (T.alg Y).obj ≃ₐ[Y.test.carrier] (T.alg Z).obj :=
    AlgEquiv.ofCommutes (C.equiv W) (C.base_compatible W)
  let p := parameterEvalShift (a := a) W (unitParameter U) u
  let q := projectionEval (a := a) W u
  let : Algebra W.test.carrier (T.alg (shift u.val W)).obj := (T.alg (shift u.val W)).obj.algebra
  exact specialize_comparison (R := Y.test.carrier) (S := W.test.carrier)
    (A := (T.alg Y).obj) (P := (T.alg Z).obj) (A' := (T.alg (shift u.val W)).obj)
    (P' := (T.alg W).obj) p.φ.toRingHom q.φ.toRingHom
    (projectionEval_ringHom W (unitParameter U) u).symm
    (T.pull p) (T.pull q) e (T.descent.cartesian p) (T.descent.cartesian q)

private theorem compare_eval_comp {Y Z : X M B} (α : C(U,D.units))
    (f : LocalCompletion.Arrow (cyclic a B) Y Z) (u : U)
    (x : (T.alg (parameterTest Y α)).obj) :
    T.pull (shiftArrow a (α u) f) (T.pull (parameterEvalShift Y α u) x) =
      T.pull (parameterEvalShift Z α u) (T.pull (parameterMap α f) x) := by
  let p := parameterEvalShift (a := a) Y α u
  let q := parameterEvalShift (a := a) Z α u
  let j := parameterMap α f
  obtain ⟨k, hk, hk'⟩ := (arrow_laws (Q := cyclic a B) _).2 p (shiftArrow a (α u) f)
  have ha : k.a = j.a * q.a := by
    rw [hk, show p.a = 1 from parameterEvalShift_scalar Y α u, one_mul,
      show j.a = f.a from parameterMap_scalar α f, show q.a = 1 from parameterEvalShift_scalar Z α u, mul_one]
    rfl
  have hφ := hk'.trans (parameterMap_evalShift α f u).symm
  exact (RingHom.congr_fun (T.descent.composition p (shiftArrow a (α u) f) k hk hk') x).symm.trans
    (RingHom.congr_fun (T.descent.composition j q k ha hφ) x)

private theorem projection_eval_comp {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z)
    (u : U) (x : (T.alg (projectionTest Y U)).obj) :
    T.pull f (T.pull (projectionEval Y u) x) =
      T.pull (projectionEval Z u) (T.pull (parameterMap (ContinuousMap.const U (1 : D.units)) f) x) := by
  let p := projectionEval (a := a) Y u
  let q := projectionEval (a := a) Z u
  let j := parameterMap (ContinuousMap.const U (1 : D.units)) f
  obtain ⟨k, hk, hk'⟩ := (arrow_laws (Q := cyclic a B) _).2 p f
  have ha : k.a = j.a * q.a := by
    rw [hk, show p.a = 1 from projectionEval_scalar Y u, one_mul,
      show j.a = f.a from parameterMap_scalar _ f, show q.a = 1 from projectionEval_scalar Z u, mul_one]
  have hφ := hk'.trans (projectionMap_eval f u).symm
  exact (RingHom.congr_fun (T.descent.composition p f k hk hk') x).symm.trans
    (RingHom.congr_fun (T.descent.composition j q k ha hφ) x)

private theorem product_specialization_natural (u : U) :
    ∃ i : T ≅ (unitPull a M B u.val).obj T, ∀ W (x : (T.alg (parameterTest W (unitParameter U))).obj),
      i.hom.app W (T.pull (parameterEvalShift W (unitParameter U) u) x) =
        T.pull (projectionEval W u) (C.equiv W x) := by
  choose e he using fun W ↦ product_specialization C W u
  have hn {Y Z : X M B} (f : LocalCompletion.Arrow (cyclic a B) Y Z)
      (x : (T.alg (shift u.val Y)).obj) : e Z (T.pull (shiftArrow a u.val f) x) = T.pull f (e Y x) := by
    obtain ⟨y, rfl⟩ := surj_cyclic_pull T (parameterEvalShift Y (unitParameter U) u)
      (parameterEvalShift_surjective Y (unitParameter U) u) x
    calc
      _ = e Z (T.pull (parameterEvalShift Z (unitParameter U) u)
          (T.pull (parameterMap (unitParameter U) f) y)) :=
        congrArg (e Z) (compare_eval_comp (T := T) (unitParameter U) f u y)
      _ = T.pull (projectionEval Z u) (C.equiv Z (T.pull (parameterMap (unitParameter U) f) y)) := he Z _
      _ = T.pull (projectionEval Z u) (T.pull (parameterMap (ContinuousMap.const U (1 : D.units)) f)
          (C.equiv Y y)) := congrArg (T.pull (projectionEval Z u)) (C.natural f y)
      _ = T.pull f (T.pull (projectionEval Y u) (C.equiv Y y)) :=
        (projection_eval_comp (T := T) f u (C.equiv Y y)).symm
      _ = _ := congrArg (T.pull f) (he Y y).symm
  let h : T ⟶ (unitPull a M B u.val).obj T := ⟨fun W ↦ (e W).toAlgHom, fun {Y Z} f x ↦ hn (Y := Y) (Z := Z) f x⟩
  let j : (unitPull a M B u.val).obj T ⟶ T := ⟨fun W ↦ (e W).symm.toAlgHom, fun {Y Z} f x ↦ by
    apply (e Z).injective
    change e Z ((e Z).symm (T.pull f x)) = e Z (T.pull (shiftArrow a u.val f) ((e Y).symm x))
    exact ((e Z).apply_symm_apply _).trans ((congrArg (T.pull f) ((e Y).apply_symm_apply x).symm).trans
      (hn (Y := Y) (Z := Z) f ((e Y).symm x)).symm)⟩
  refine ⟨⟨h, j, ?_, ?_⟩, ?_⟩
  · apply Cover.Hom.ext
    funext W
    exact AlgHom.ext fun x ↦ by
      change e W ((e W).symm x) = x
      exact (e W).apply_symm_apply x
  · apply Cover.Hom.ext
    funext W
    exact AlgHom.ext fun x ↦ by
      change (e W).symm (e W x) = x
      exact (e W).symm_apply_apply x
  · intro W x
    exact he W x

private def shiftOneArrow (W : X M B) : LocalCompletion.Arrow (cyclic a B) (shift (1 : D.units) W) W :=
  ⟨1, Subgroup.one_mem _, 𝟙 W.test, RingHom.id_comp _, PuncturedTowerPoint.map_id _⟩

private theorem normalized_specialization (i : T ≅ (unitPull a M B (1 : D.units)).obj T)
    (hi : ∀ W (x : (T.alg (parameterTest W (unitParameter U))).obj),
      i.hom.app W (T.pull (parameterEvalShift W (unitParameter U) (1 : U)) x) =
        T.pull (projectionEval W (1 : U)) (C.equiv W x))
    {Y Z : X M B} (f : LocalCompletion.Arrow ⟨B, ⊤⟩ Y Z)
    (h : LocalCompletion.Arrow (cyclic a B) Y Z)
    (hf : f.a * (1 : D.units).val⁻¹ ∈ (cyclic a B).scalars)
    (ha : f.a = h.a) (hφ : f.φ = h.φ) : comparisonPull i f hf = T.pull h := by
  let p := parameterEvalShift (a := a) Z (unitParameter U) (1 : U)
  let q := parameterEvalOne (a := a) Z (unitParameter U) (1 : U) rfl
  let δ := shiftOneArrow (a := a) Z
  have hq : q.a = p.a * δ.a := by rw [show q.a = 1 from parameterEvalOne_scalar _ _ _ _,
    show p.a = 1 from parameterEvalShift_scalar _ _ _]; exact (one_mul _).symm
  have hq' : q.φ = p.φ ≫ δ.φ := (parameterEvalOne_phi _ _ _ _).trans (Category.comp_id _).symm
  have hδ (z : (T.alg (shift (1 : D.units) Z)).obj) : i.hom.app Z z = T.pull δ z := by
    obtain ⟨x, rfl⟩ := surj_cyclic_pull T p (parameterEvalShift_surjective Z (unitParameter U) (1 : U)) z
    exact (hi Z x).trans ((C.identity Z x).trans (RingHom.congr_fun (T.descent.composition p δ q hq hq') x))
  apply RingHom.ext
  intro x
  exact (hδ _).trans (RingHom.congr_fun (T.descent.composition (cyclicFactor (1 : D.units) f hf) δ h
    (by change h.a = (f.a * 1⁻¹) * 1; rw [ha, inv_one, mul_one, mul_one])
    (hφ.symm.trans (Category.comp_id _).symm)) x).symm

/-- Base change and naturality of the product comparison supply the individual
isomorphisms and their normalization at the identity. -/
theorem naturalProduct_to_product (C : NaturalProductComparison T U) :
    Nonempty (ProductUnitComparison T U) := by
  choose i hi using fun u ↦ product_specialization_natural C u
  refine ⟨⟨i, ?_, ?_⟩⟩
  · intro Y Z f h hf ha hφ
    exact normalized_specialization C (i 1) (hi 1) f h hf ha hφ
  · intro W
    exact ⟨C.equiv W, fun u x ↦ (hi u W x).symm⟩

/-- A normalized comparison on the product gives the continuous family of individual isomorphisms. -/
theorem naturalProduct_to_comparison (C : NaturalProductComparison T U) :
    Nonempty (UnitComparison T U) := by
  obtain ⟨P⟩ := naturalProduct_to_product C
  exact productComparison_to_comparison P

end ProductNaturality

section LocalProductComparison

open Filter Topology TauCeti

/-- A normalized comparison on the two product tests of a single test. -/
@[expose] def ProductComparisonAt (T : Cover M (cyclic a B)) (U : OpenSubgroup D.units) [CompactSpace U]
    (W : X M B) : Prop :=
  let Y := parameterTest W (unitParameter U)
  let Z := projectionTest W U
  ∃ e : (T.alg Y).obj ≃+* (T.alg Z).obj,
    (∀ (r : Y.test.carrier), e ((T.alg Y).obj.algebra.algebraMap r) = (T.alg Z).obj.algebra.algebraMap r) ∧
    ∀ x : (T.alg Y).obj, T.pull (projectionEval W (1 : U)) (e x) =
      T.pull (parameterEvalOne W (unitParameter U) (1 : U) rfl) x

private theorem quotient_comparison_restrict {R L P Q A B C : Type} [CommRing R] [CommRing L]
    [CommRing P] [CommRing Q] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R L] [Algebra R P] [Algebra R Q] [Algebra R A] [Algebra R B] [Algebra R C]
    [Algebra L A] [Algebra L B] [IsScalarTower R L A] [IsScalarTower R L B]
    (hL : Function.Surjective (algebraMap R L)) (K : Ideal R)
    (hK : RingHom.ker (algebraMap R L) ≤ K)
    (pF : (P ⧸ K.map (algebraMap R P)) ≃ₐ[R] C) (qF : (Q ⧸ K.map (algebraMap R Q)) ≃ₐ[R] C)
    (pL : (P ⧸ (RingHom.ker (algebraMap R L)).map (algebraMap R P)) ≃ₐ[R] A)
    (qL : (Q ⧸ (RingHom.ker (algebraMap R L)).map (algebraMap R Q)) ≃ₐ[R] B)
    (d : (P ⧸ (RingHom.ker (algebraMap R L)).map (algebraMap R P)) ≃ₐ[R]
      (Q ⧸ (RingHom.ker (algebraMap R L)).map (algebraMap R Q)))
    (hd : ∀ x : P, Ideal.Quotient.factor (Ideal.map_mono hK) (d (Ideal.Quotient.mk _ x)) =
      qF.symm (pF (Ideal.Quotient.mk _ x)))
    (p : A →+* C) (q : B →+* C)
    (hp : ∀ x : P, p (pL (Ideal.Quotient.mk _ x)) = pF (Ideal.Quotient.mk _ x))
    (hq : ∀ x : Q, q (qL (Ideal.Quotient.mk _ x)) = qF (Ideal.Quotient.mk _ x)) :
    ∃ e : A ≃ₐ[L] B, ∀ x, q (e x) = p x := by
  let e := AlgEquiv.extendScalarsOfSurjective hL (pL.symm.trans (d.trans qL))
  have hv (z : Q ⧸ (RingHom.ker (algebraMap R L)).map (algebraMap R Q)) :
      q (qL z) = qF (Ideal.Quotient.factor (Ideal.map_mono hK) z) := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact hq x
  refine ⟨e, fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := pL.surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : e (pL (Ideal.Quotient.mk _ x)) = qL (d (Ideal.Quotient.mk _ x)) := by
    change qL (d (pL.symm (pL (Ideal.Quotient.mk _ x)))) = _
    rw [AlgEquiv.symm_apply_apply]
  exact (congrArg q he).trans ((hv _).trans ((congrArg qF (hd x)).trans
    ((qF.apply_symm_apply _).trans (hp x).symm)))

/-- Cofinal open subgroups at the identity of the compact local unit group. -/
private theorem unitSubgroupBasis :
    ∃ U : ℕ → OpenSubgroup D.units,
      ∀ s ∈ 𝓝 (1 : D.units), ∀ᶠ n in atTop, (U n : Set D.units) ⊆ s := by
  have : NonarchimedeanGroup D.units := inferInstance
  let i : D.units → D.v.adicCompletion F := fun u ↦ u.val.val
  have hi : IsOpenEmbedding i :=
    IsOpenUnits.isOpenEmbedding_unitsVal.comp D.density.2.2.1.isOpenEmbedding_subtypeVal
  have : FirstCountableTopology D.units := hi.isEmbedding.firstCountableTopology
  have : (𝓝 (1 : D.units)).IsCountablyGenerated := inferInstance
  obtain ⟨V, _, hbase⟩ := (𝓝 (1 : D.units)).basis_sets.exists_antitone_subbasis
  choose U hU using fun n ↦ NonarchimedeanGroup.is_nonarchimedean (V n)
    (hbase.mem n)
  refine ⟨U, fun s hs ↦ ?_⟩
  obtain ⟨n, hn⟩ := hbase.mem_iff.mp hs
  exact eventually_atTop.mpr ⟨n, fun m hm ↦ (hU m).trans ((hbase.antitone hm).trans hn)⟩

private theorem eval_one_ringHom {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (W : X M B) (α : C(L,D.units)) (l : L) (h : α l = 1) :
    (parameterEvalOne (a := a) W α l h).φ.toRingHom = functionsEval (R := W.test.carrier) l := by
  rw [parameterEvalOne_phi, parameterEvalShift_phi]
  exact RingHom.ext fun x ↦ parameterEval_apply W α l x

private theorem projection_eval_ringHom {L : Type} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (W : X M B) (l : L) :
    (projectionEval (a := a) W l).φ.toRingHom = functionsEval (R := W.test.carrier) l := by
  rw [projectionEval_ringHom W (ContinuousMap.const L (1 : D.units)), parameterEvalShift_phi]
  exact RingHom.ext fun x ↦ parameterEval_apply W (ContinuousMap.const L (1 : D.units)) l x

/-- The identity slice comparison extends on the product of each individual test
with some open unit subgroup. This is the affine extension step before gluing on the atlas. -/
theorem productComparisonAt_nonempty (T : Cover M (cyclic a B)) (W : X M B) :
    ∃ U : OpenSubgroup D.units,
      letI : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
      letI : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
      ProductComparisonAt T U W := by
  let : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
  have : ZeroDimensionalSpace D.units := inferInstance
  let α : C(D.units,D.units) := ContinuousMap.id _
  let β : C(D.units,D.units) := ContinuousMap.const _ 1
  let R := C(D.units,W.test.carrier)
  let S := W.test.carrier
  let Y := parameterTest W α
  let Z := projectionTest W D.units
  let P : CommAlgCat.FiniteEtale R := T.alg Y
  let Q : CommAlgCat.FiniteEtale R := T.alg Z
  let A := (T.alg W).obj
  let r : R →+* S := functionsEval (R := S) (1 : D.units)
  let K := RingHom.ker r
  have hr : Function.Surjective r := fun x ↦ ⟨ContinuousMap.const _ x, rfl⟩
  let p := parameterEvalOne (a := a) W α (1 : D.units) rfl
  let q := projectionEval (a := a) W (1 : D.units)
  have hp : p.φ.toRingHom = r := eval_one_ringHom W α 1 rfl
  have hq : q.φ.toRingHom = r := projection_eval_ringHom W (1 : D.units)
  let : Algebra R A := ((algebraMap S A).comp r).toAlgebra
  let : Algebra R P.obj := P.obj.algebra
  let : Algebra R Q.obj := Q.obj.algebra
  have hp₀ : letI := r.toAlgebra; ∃ c : S ⊗[R] P.obj ≃ₐ[S] A, ∀ x, c (1 ⊗ₜ x) = T.pull p x := by
    rw [← hp]
    exact T.descent.cartesian p
  have hq₀ : letI := r.toAlgebra; ∃ c : S ⊗[R] Q.obj ≃ₐ[S] A, ∀ x, c (1 ⊗ₜ x) = T.pull q x := by
    rw [← hq]
    exact T.descent.cartesian q
  obtain ⟨pF, hpF⟩ := cartesian_quotient (R := R) (S := S) (A := P.obj) (B := A) r hr (T.pull p) hp₀
  obtain ⟨qF, hqF⟩ := cartesian_quotient (R := R) (S := S) (A := Q.obj) (B := A) r hr (T.pull q) hq₀
  let eF := pF.trans qF.symm
  obtain ⟨U, hU⟩ := unitSubgroupBasis (D := D)
  let t (n : ℕ) : R →+* C(U n,S) :=
    (ContinuousMap.compRightAlgHom S S (unitParameter (U n))).toRingHom
  let I (n : ℕ) : Ideal R := RingHom.ker (t n)
  have hI (n : ℕ) (f : R) (hf : f ∈ I n) : ∀ᶠ x in 𝓝 (1 : D.units), f x = 0 := by
    have he : t n f = 0 := hf
    filter_upwards [(U n).isOpen.mem_nhds (U n).one_mem] with x hx
    exact DFunLike.congr_fun he (⟨x,hx⟩ : U n)
  have hJ (f : R) (hf : ∀ᶠ x in 𝓝 (1 : D.units), f x = 0) : ∀ᶠ n in atTop, f ∈ I n :=
    (hU _ hf).mono fun n hn ↦ ContinuousMap.ext fun x ↦ hn x.prop
  have hK (n : ℕ) : I n ≤ K := fun f hf ↦ (hI n f hf).self_of_nhds
  obtain ⟨n, d, hd⟩ := affine_quotient_iso_near W.test (1 : D.units) P Q I hI hJ hK eF
  let V := U n
  let : CompactSpace V := isCompact_iff_compactSpace.mp V.isClosed.isCompact
  let θ := unitParameter V
  let p' := parameterRestrict (a := a) W α θ
  let q' := parameterRestrict (a := a) W β θ
  let Y' := parameterTest W θ
  let Z' := projectionTest W V
  let L := C(V,S)
  let t' : R →+* L := t n
  let := t'.toAlgebra
  have ht : Function.Surjective t' := functionsRestrict_surjective (R := S) ⟨V.isClosed, V.isOpen⟩
  have hp' : p'.φ.toRingHom = t' := parameterRestrict_ringHom W α θ
  have hq' : q'.φ.toRingHom = t' := parameterRestrict_ringHom W β θ
  let A' := (T.alg Y').obj
  let B' := (T.alg Z').obj
  let : Algebra L A' := (T.alg Y').obj.algebra
  let : Algebra L B' := (T.alg Z').obj.algebra
  let : Algebra R A' := ((algebraMap L A').comp t').toAlgebra
  let : Algebra R B' := ((algebraMap L B').comp t').toAlgebra
  have : IsScalarTower R L A' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R L B' := .of_algebraMap_eq fun _ ↦ rfl
  have hp₁ : letI := t'.toAlgebra; ∃ c : L ⊗[R] P.obj ≃ₐ[L] A', ∀ x, c (1 ⊗ₜ x) = T.pull p' x := by
    rw [← hp']
    exact T.descent.cartesian p'
  have hq₁ : letI := t'.toAlgebra; ∃ c : L ⊗[R] Q.obj ≃ₐ[L] B', ∀ x, c (1 ⊗ₜ x) = T.pull q' x := by
    rw [← hq']
    exact T.descent.cartesian q'
  obtain ⟨pL, hpL⟩ := cartesian_quotient (R := R) (S := L) (A := P.obj) (B := A') t' ht (T.pull p') hp₁
  obtain ⟨qL, hqL⟩ := cartesian_quotient (R := R) (S := L) (A := Q.obj) (B := B') t' ht (T.pull q') hq₁
  let pV := parameterEvalOne (a := a) W θ (1 : V) rfl
  let qV := projectionEval (a := a) W (1 : V)
  have hpV (x : P.obj) : T.pull pV (pL (Ideal.Quotient.mk _ x)) = pF (Ideal.Quotient.mk _ x) := by
    have he := T.descent.composition p' pV p (by
      rw [show p.a = 1 from parameterEvalOne_scalar W α 1 rfl,
        show p'.a = 1 from parameterRestrict_scalar W α θ,
        show pV.a = 1 from parameterEvalOne_scalar W θ 1 rfl, mul_one])
      (parameterEvalOne_restrict W α θ (1 : V) rfl)
    exact (congrArg (T.pull pV) (hpL x)).trans ((RingHom.congr_fun he x).symm.trans (hpF x).symm)
  have hqV (x : Q.obj) : T.pull qV (qL (Ideal.Quotient.mk _ x)) = qF (Ideal.Quotient.mk _ x) := by
    have he := T.descent.composition q' qV q (by
      rw [show q.a = 1 from projectionEval_scalar W (1 : D.units),
        show q'.a = 1 from parameterRestrict_scalar W β θ,
        show qV.a = 1 from projectionEval_scalar W (1 : V), mul_one])
      (projectionEval_restrict W θ (1 : V))
    exact (congrArg (T.pull qV) (hqL x)).trans ((RingHom.congr_fun he x).symm.trans (hqF x).symm)
  obtain ⟨e, he⟩ := quotient_comparison_restrict (R := R) (L := L) (P := P.obj) (Q := Q.obj)
    (A := A') (B := B') (C := A) ht K (hK n)
    pF qF pL qL d hd (T.pull pV) (T.pull qV) hpV hqV
  exact ⟨V, e.toRingEquiv, e.commutes, he⟩

end LocalProductComparison

section GenericGluing

open Topology

/-- Paper: Complete proof of Lemma IV.1.8.3.1, p. 399. Extend the identity
isomorphism of the projection and action pullbacks from the identity slice to
a clopen unit neighbourhood on the quasi-compact, quasi-separated generic
cyclic quotient, by gluing the normalized comparisons on each product test. -/
theorem product_comparison_generic (T : Cover M (cyclic a B))
    (hB : B = generic D ∨ ∃ A : ClosureData D, B = geometric A)
    {t : TowerParameter D.w M} (Q : OrbitAtlas a t B) [CompactSpace Q.space]
    [QuasiSeparatedSpace Q.space]
    (hlocal : ∀ W : X M B, ∃ V : OpenSubgroup D.units,
      letI : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
      letI : CompactSpace V := isCompact_iff_compactSpace.mp V.isClosed.isCompact
      ProductComparisonAt T V W) :
    ∃ U : OpenSubgroup D.units,
      letI : CompactSpace D.units := isCompact_iff_compactSpace.mp D.density.2.1
      letI : CompactSpace U := isCompact_iff_compactSpace.mp U.isClosed.isCompact
      Nonempty (NaturalProductComparison T U) := by sorry

end GenericGluing

end Masullo.PartIV.Chapter1.IntermediateQuotient
