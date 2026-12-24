module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Transition
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Union

/-!
# Algebraic analytification on affine schemes

Complete I.3.5.3.2, p. 103 and Sch1 9.3, p. 75. Quasi-compactness of a
test affinoid and finite generation of the algebra give the two directions
of the universal property. Change of coordinates may change the radius.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti Huber ValuationSpectrum CategoryTheory Topology Filter
open scoped NormedField Valued

variable {K A D E : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [CommRing D] [Algebra K D] [CommRing E] [Algebra K E]

namespace Presentation

variable (P : Presentation K A) (Q : Presentation K D) (S : Presentation K E)
  {B C : Test}

/-- The increasing sequence of Tate charts of a polynomial presentation. -/
@[expose] def exhaustion : Exhaustion where
  X n := (P.chart n).space
  inc h := P.transition h
  refl _ := P.transition_id
  trans := P.transition_comp
  open_inc := P.transition_open

/-- Algebraic analytification of the affine scheme Spec A. -/
@[expose] def affine : AdicSpace.{0} := P.exhaustion.union

/-- The chart of radius |π|⁻ⁿ. -/
def incl (n : ℕ) : (P.chart n).space ⟶ P.affine := P.exhaustion.incl n

instance incl_open (n : ℕ) : PreAdicSpace.IsOpenImmersion (P.incl n).hom :=
  P.exhaustion.incl_open n

theorem cover (x : P.affine.obj) : ∃ n y, (P.incl n).hom.base y = x :=
  P.exhaustion.incl_joint x

theorem transition_incl {n m : ℕ} (h : n ≤ m) : P.transition h ≫ P.incl m = P.incl n :=
  P.exhaustion.inc_incl h

theorem factor (f : B.space ⟶ P.affine) :
    ∃ (n : ℕ) (g : B.space ⟶ (P.chart n).space), g ≫ P.incl n = f :=
  have : CompactSpace B.space.obj :=
    (PreAdicSpace.spectralSpace_of_isAffinoid (AdicSpace.isAffinoid_ofPair B.pair B.sheaf)).toCompactSpace
  P.exhaustion.factor f

theorem ext {Y : AdicSpace.{0}} {f g : P.affine ⟶ Y}
    (h : ∀ i, P.incl i ≫ f = P.incl i ≫ g) : f = g := P.exhaustion.ext h

theorem descend {Y : AdicSpace.{0}} (f : ∀ i, (P.chart i).space ⟶ Y)
    (h : ∀ i j (hij : i ≤ j), P.transition hij ≫ f j = f i) :
    ∃ g : P.affine ⟶ Y, ∀ i, P.incl i ≫ g = f i := P.exhaustion.descend f h

/-- Equality of the two analytic maps can be checked on algebraic functions
by lifting both maps to a common radius. -/
theorem incl_eq_iff {n m : ℕ} (f : B.space ⟶ (P.chart n).space)
    (g : B.space ⟶ (P.chart m).space) :
    f ≫ P.incl n = g ≫ P.incl m ↔ P.eval n f = P.eval m g := by
  have hn := le_max_left n m
  have hm := le_max_right n m
  rw [← P.transition_incl hn, ← P.transition_incl hm, ← Category.assoc, ← Category.assoc,
    cancel_mono, ← (P.eval_injective (B := B) (max n m)).eq_iff,
    eval_comp_transition, eval_comp_transition]

/-- Restrict a map of adic spaces to the algebraic coordinate ring. -/
def functions (f : B.space ⟶ P.affine) : A →+* B.R :=
  P.eval (P.factor f).choose (P.factor f).choose_spec.choose

theorem functions_incl (n : ℕ) (g : B.space ⟶ (P.chart n).space) :
    P.functions (g ≫ P.incl n) = P.eval n g :=
  (P.incl_eq_iff _ g).mp (P.factor (g ≫ P.incl n)).choose_spec.choose_spec

theorem functions_chart (n : ℕ) : P.functions (P.incl n) = P.point n := by
  simpa only [Category.id_comp, eval_id] using P.functions_incl n (𝟙 (P.chart n).space)

theorem functions_over (f : B.space ⟶ P.affine) :
    OverField (K := K) B (P.functions f) := P.eval_over _ _

theorem functions_comp (f : C.space ⟶ B.space) (g : B.space ⟶ P.affine) :
    P.functions (f ≫ g) = (Test.pull f).toRingHom.comp (P.functions g) := by
  obtain ⟨i, a, rfl⟩ := P.factor g
  rw [← Category.assoc, functions_incl, functions_incl, eval_comp]

theorem functions_injective : Function.Injective (P.functions (B := B)) := by
  intro f g h
  obtain ⟨i, u, rfl⟩ := P.factor f
  obtain ⟨j, v, rfl⟩ := P.factor g
  rw [functions_incl, functions_incl] at h
  exact (P.incl_eq_iff u v).mpr h

/-- Universal property on every complete separated analytic affinoid.
Fixing the base map in the codomain restricts this to K-algebra maps. -/
theorem universal (φ : A →+* B.R) (hφ : OverField (K := K) B φ) :
    ∃! f : B.space ⟶ P.affine, P.functions f = φ := by
  obtain ⟨n, hn⟩ := (P.eventually_bounded B φ hφ).exists
  obtain ⟨g, hg, _⟩ := P.represents n φ hφ hn
  have he := (P.functions_incl n g).trans hg
  exact ⟨_, he, fun _ hf => P.functions_injective (hf.trans he.symm)⟩

/-- Universal property as a bijection. -/
def homEquiv (B : Test) : (B.space ⟶ P.affine) ≃
    {φ : A →+* B.R // OverField (K := K) B φ} where
  toFun f := ⟨_, P.functions_over f⟩
  invFun φ := (P.universal φ.val φ.property).choose
  left_inv f := P.functions_injective (P.universal _ (P.functions_over f)).choose_spec.1
  right_inv φ := Subtype.ext (P.universal _ φ.property).choose_spec.1

theorem through_chart (f : B.space ⟶ P.affine) (n : ℕ) :
    (∃ g : B.space ⟶ (P.chart n).space, g ≫ P.incl n = f) ↔
      P.Bounded n B (P.functions f) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [functions_incl]
    exact P.eval_bounded _ _
  · intro h
    obtain ⟨g, hg, _⟩ := P.represents n _ (P.functions_over f) h
    exact ⟨g, P.functions_injective ((P.functions_incl n g).trans hg)⟩

section Functoriality

private theorem over_comp (u : A →ₐ[K] D) (n : ℕ) :
    OverField (K := K) (Q.chart n) ((Q.point n).comp u.toRingHom) := by
  obtain ⟨c, hc⟩ := Q.point_over n
  refine ⟨c, fun k => ?_⟩
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, u.commutes, hc]

private theorem map_exists (u : A →ₐ[K] D) :
    ∃ f : Q.affine ⟶ P.affine,
      ∀ i, P.functions (Q.incl i ≫ f) = (Q.point i).comp u.toRingHom := by
  choose g hg using fun n => (P.universal _ (Q.over_comp u n)).exists
  have h (i j : ℕ) (hij : i ≤ j) : Q.transition hij ≫ g j = g i := by
    apply P.functions_injective
    rw [functions_comp, hg, hg, ← RingHom.comp_assoc]
    exact congrArg (fun r => RingHom.comp r u.toRingHom) (Q.eval_transition hij)
  obtain ⟨f, hf⟩ := Q.descend g h
  exact ⟨f, fun i => by rw [hf, hg]⟩

/-- Analytification of an arbitrary algebraic morphism of affines. -/
def map (u : A →ₐ[K] D) : Q.affine ⟶ P.affine := (P.map_exists Q u).choose

theorem functions_map (u : A →ₐ[K] D) (f : B.space ⟶ Q.affine) :
    P.functions (f ≫ P.map Q u) = (Q.functions f).comp u.toRingHom := by
  obtain ⟨i, g, rfl⟩ := Q.factor f
  rw [Category.assoc, functions_comp, show P.functions (Q.incl i ≫ P.map Q u) = _ from
    (P.map_exists Q u).choose_spec i, functions_comp, functions_chart, RingHom.comp_assoc]

theorem map_id : P.map P (AlgHom.id K A) = 𝟙 _ := by
  apply P.ext
  intro n
  apply P.functions_injective
  rw [functions_map, Category.comp_id]
  rfl

theorem map_comp (u : A →ₐ[K] D) (v : D →ₐ[K] E) :
    Q.map S v ≫ P.map Q u = P.map S (v.comp u) := by
  apply S.ext
  intro n
  apply P.functions_injective
  rw [← Category.assoc, functions_map, functions_map, functions_map]
  rfl

/-- The canonical adic isomorphism for any change of generators and radii. -/
def changePresentation (P' : Presentation K A) : P.affine ≅ P'.affine where
  hom := P'.map P (AlgHom.id K A)
  inv := P.map P' (AlgHom.id K A)
  hom_inv_id := (P.map_comp P' P _ _).trans P.map_id
  inv_hom_id := (P'.map_comp P P' _ _).trans P'.map_id

end Functoriality

end Presentation

end Masullo.Foundations.PrismaticSite.Analytification
