module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

/-!
# Centres on a proper model

Complete I.3.5.3.2, p. 103, Sch1 9.3, p. 75. We use the full valuation
subring of the residue field of a point. The value group need not have
rank one. The closed point of the extension determines exactly which
affine model charts admit an integral factorization.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open CategoryTheory AlgebraicGeometry

variable {O F : Type} [CommRing O] [Field F] {Y : Scheme.{0}}

/-- A valued field point over the base, with integral base map. -/
structure ValuedPoint (p : Y ⟶ Spec (CommRingCat.of O)) (V : ValuationSubring F) where
  baseMap : O →+* V
  generic : Spec (CommRingCat.of F) ⟶ Y
  comm : generic ≫ p = Spec.map (CommRingCat.ofHom (algebraMap V F)) ≫
    Spec.map (CommRingCat.ofHom baseMap)

namespace ValuedPoint

variable {p : Y ⟶ Spec (CommRingCat.of O)} {V : ValuationSubring F} (x : ValuedPoint p V)

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap V F))

/-- Properness gives a unique morphism out of the valuation ring, over the base. -/
theorem extends_uniquely [IsProper p] :
    ∃! l : Spec (CommRingCat.of V) ⟶ Y, η ≫ l = x.generic ∧
      l ≫ p = Spec.map (CommRingCat.ofHom x.baseMap) := by
  have h : IsProper p := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  let sq : ValuativeCommSq p :=
    { R := V, K := F, i₁ := x.generic, i₂ := Spec.map (CommRingCat.ofHom x.baseMap)
      commSq := ⟨x.comm⟩ }
  obtain ⟨u⟩ := h.1.1.1 sq
  refine ⟨u.default.l, ⟨u.default.fac_left, u.default.fac_right⟩, ?_⟩
  rintro m ⟨hm, hm'⟩
  exact congrArg (fun z : sq.commSq.LiftStruct => z.l) (u.uniq ⟨m, hm, hm'⟩)

/-- The unique extension to the valuation ring. -/
def lift [IsProper p] : Spec (CommRingCat.of V) ⟶ Y := x.extends_uniquely.choose

theorem lift_generic [IsProper p] : η ≫ x.lift = x.generic :=
  x.extends_uniquely.choose_spec.1.1

theorem lift_base [IsProper p] : x.lift ≫ p = Spec.map (CommRingCat.ofHom x.baseMap) :=
  x.extends_uniquely.choose_spec.1.2

/-- The centre on the model. -/
def centre [IsProper p] : Y := x.lift (IsLocalRing.closedPoint V)

variable {R : Type} [CommRing R]

/-- The unit-radius condition for an affine open, stated on every
integral function and for the fixed field-valued point. -/
@[expose] def IntegralOn (j : Spec (CommRingCat.of R) ⟶ Y) : Prop :=
  ∃ φ : R →+* F, Spec.map (CommRingCat.ofHom φ) ≫ j = x.generic ∧ ∀ r, φ r ∈ V

private theorem integral_of_centre [IsProper p] (j : Spec (CommRingCat.of R) ⟶ Y)
    [IsOpenImmersion j] (h : x.centre ∈ Set.range j) : x.IntegralOn j := by
  have hs : Set.range x.lift ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map x.lift.continuous).mem_open
      j.isOpenEmbedding.isOpenMap.isOpen_range h
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j x.lift hs)
  refine ⟨(algebraMap V F).comp φ.hom, ?_, fun r => (φ.hom r).property⟩
  change Spec.map (φ ≫ CommRingCat.ofHom (algebraMap V F)) ≫ j = _
  rw [Spec.map_comp, Category.assoc, hφ, IsOpenImmersion.lift_fac, lift_generic]

/-- Integral factorization determines the centre, independently of the open used. -/
theorem integral_iff_centre [IsProper p] (j : Spec (CommRingCat.of R) ⟶ Y)
    [IsOpenImmersion j] : x.IntegralOn j ↔ x.centre ∈ Set.range j := by
  refine ⟨?_, x.integral_of_centre j⟩
  rintro ⟨φ, hf, hv⟩
  let u := CommRingCat.ofHom (φ.codRestrict V hv)
  let l := Spec.map u ≫ j
  have he : η ≫ l = x.generic := by
    dsimp only [l]
    rw [← Category.assoc, ← Spec.map_comp]
    exact hf
  have hb : l ≫ p = Spec.map (CommRingCat.ofHom x.baseMap) := by
    obtain ⟨a, ha⟩ := Spec.map_surjective (l ≫ p)
    have hc : η ≫ Spec.map a = η ≫ Spec.map (CommRingCat.ofHom x.baseMap) := by
      rw [ha, ← Category.assoc, he, x.comm]
    rw [← Spec.map_comp, ← Spec.map_comp] at hc
    have eq := Spec.map_injective hc
    rw [← ha]
    congr 1
    ext r
    exact ConcreteCategory.congr_hom eq r
  have hl : l = x.lift := x.extends_uniquely.choose_spec.2 l ⟨he, hb⟩
  exact ⟨Spec.map u (IsLocalRing.closedPoint V), congrArg
    (fun f : Spec (CommRingCat.of V) ⟶ Y => f (IsLocalRing.closedPoint V)) hl⟩

/-- For every affine open cover, the unit-radius charts cover all valued points. -/
theorem cover [IsProper p] {ι : Type} {R : ι → CommRingCat.{0}}
    (j : ∀ i, Spec (R i) ⟶ Y) [∀ i, IsOpenImmersion (j i)]
    (h : ∀ y : Y, ∃ i, y ∈ Set.range (j i)) : ∃ i, x.IntegralOn (j i) := by
  obtain ⟨i, hi⟩ := h x.centre
  exact ⟨i, (x.integral_iff_centre (j i)).mpr hi⟩

/-- The valuation criterion is natural in maps of proper models. -/
theorem lift_comp {Z : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of O)}
    [IsProper p] [IsProper q] (y : ValuedPoint q V) (f : Y ⟶ Z)
    (hf : f ≫ q = p) (h : x.generic ≫ f = y.generic) : x.lift ≫ f = y.lift := by
  apply y.extends_uniquely.choose_spec.2
  constructor
  · rw [← Category.assoc, lift_generic, h]
  · rw [Category.assoc, hf, lift_base]
    have he := x.comm.symm.trans ((congrArg (fun t => x.generic ≫ t) hf.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ q) h).trans y.comm)))
    rw [← Spec.map_comp, ← Spec.map_comp] at he
    congr 1
    ext r
    exact ConcreteCategory.congr_hom (Spec.map_injective he) r

end ValuedPoint

open TauCeti

variable {p : Y ⟶ Spec (CommRingCat.of O)} {X : AdicSpace.{0}} (x : X.obj)

local notation "κx" => IsLocalRing.ResidueField (X.obj.toRingPresheafedSpace.presheaf.stalk x)

/-- The valuative covering lemma at an actual adic point, using the valuation on
the residue field of its stalk. The base map is required to be integral only
on the base valuation ring. -/
theorem adicPoint_cover [IsProper p] {ι : Type} {R : ι → CommRingCat.{0}}
    (j : ∀ i, Spec (R i) ⟶ Y) [∀ i, IsOpenImmersion (j i)]
    (h : ∀ y : Y, ∃ i, y ∈ Set.range (j i))
    (a : O →+* κx) (ha : ∀ b, (X.obj.valuation x).valuation (a b) ≤ 1)
    (g : Spec (CommRingCat.of κx) ⟶ Y) (hg : g ≫ p = Spec.map (CommRingCat.ofHom a)) :
    ∃ (i : ι) (φ : R i →+* κx), Spec.map (CommRingCat.ofHom φ) ≫ j i = g ∧
      ∀ r, (X.obj.valuation x).valuation (φ r) ≤ 1 := by
  let V := (X.obj.valuation x).valuation.valuationSubring
  let v : ValuedPoint p V := {
    baseMap := a.codRestrict V ha
    generic := g
    comm := by rw [← Spec.map_comp]; exact hg }
  obtain ⟨i, φ, he, hφ⟩ := v.cover j h
  exact ⟨i, φ, he, hφ⟩

end Masullo.Foundations.PrismaticSite.Analytification
