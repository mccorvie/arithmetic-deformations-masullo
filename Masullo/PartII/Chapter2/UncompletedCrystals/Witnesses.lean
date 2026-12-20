module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham

/-! # Joint non-vacuity witnesses for the uncompleted crystals

Complete, Part II, §II.2.2, pp. 160–163. The trivial rank-one crystal `O_fac` on the identity of
`Spec (ℤ/I)` over the integral prism `ADIV.AllOrders.intPrism` (`I = 0`, which is `I`-crystalline
and normalized): all the hypotheses of Proposition II.2.2.1.1 and Theorem II.2.2.2.2 hold together,
for both fraction kinds, at a presentation with nonzero rings `B^a_{U,V,r}`, so that the stratified
system of `O_fac` is a nonzero system of finite projective modules with invertible `ε`. The second
witness (`etaleCoefficientWitness`) does the same for the coefficient statements of
Proposition II.2.2.1.1: a module with connection induced by `O_fac`, the structure sheaf with the
trivial connection, with nonzero sections and an étale de Rham model identified with the reduction
of the cohomology of the crystal; its proof is open.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory

universe u

/-- Joint non-vacuity witness for Proposition II.2.2.1.1 and Theorem II.2.2.2.2, pp. 160-162:
over the integral prism (`I`-crystalline, normalized) and the smooth identity of `Spec (ℤ/I)`, for
both fraction kinds and a presentation `(U, V)` with `B^0_{U,V,1} ≠ 0`, the structure crystal
`O_fac` is a finite locally free crystal, its stratified system has the nonzero value `B^0_{U,V,1}`
at `((U, V), 1)` with invertible `ε` at every index, and the corresponding system with connection
exists. -/
theorem uncompletedCrystalsWitness :
    ∃ (G : ADIV.AllOrders.Prism ℤ) (N : ADIV.AllOrders.Normalized G), G.IsICrystalline ∧
      ∃ f : Spec (CommRingCat.of (ℤ ⧸ G.I)) ⟶ Spec (CommRingCat.of (ℤ ⧸ G.I)), Smooth f ∧
        ∀ k : ADIV.AllOrders.Choice, ∃ C : Chart f,
          Nontrivial (chartLevelRing f N k C 0 1) ∧
          IsFacCrystal f N k (𝟙_ _) ∧
          Nontrivial (((facStratification f N k).obj (unitCrystal f N k)).obj.system.value
            (C, OrderDual.toDual 1)) ∧
          (∀ c : Chart f × ℕ+ᵒᵈ,
            IsIso (((facStratification f N k).obj (unitCrystal f N k)).obj.map c)) ∧
          Nonempty ((IsConnectionSystem (levelRings f N k)).FullSubcategory) := by
  refine ⟨ADIV.AllOrders.intPrism, ADIV.AllOrders.intNormalized,
    ADIV.AllOrders.intPrism_isICrystalline, ?_⟩
  let B := CommRingCat.of (ℤ ⧸ ADIV.AllOrders.intPrism.I)
  refine ⟨𝟙 (Spec B), inferInstance, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_chart (f := 𝟙 (Spec B)) (AffineEtale.whole B)
  have hn : Nontrivial C.U.left.unop := by
    rw [hC]
    change Nontrivial (ℤ ⧸ ADIV.AllOrders.intPrism.I)
    rw [ADIV.AllOrders.intPrism_I]
    exact (RingEquiv.quotientBot ℤ).symm.injective.nontrivial
  obtain ⟨e, -⟩ := level_one (N := ADIV.AllOrders.intNormalized) (k := k) C 0
  have hB : Nontrivial (chartLevelRing (𝟙 (Spec B)) ADIV.AllOrders.intNormalized k C 0 1) :=
    e.symm.injective.nontrivial
  exact ⟨C, hB, isFacCrystal_unit _ _ _, hB,
    fun c => ((facStratification _ ADIV.AllOrders.intNormalized k).obj
      (unitCrystal _ ADIV.AllOrders.intNormalized k)).property.2 c,
    ⟨((facConnection _ ADIV.AllOrders.intNormalized k).obj
      (unitCrystal _ ADIV.AllOrders.intNormalized k))⟩⟩

/-- Joint non-vacuity witness for the repaired Proposition II.2.2.1.1 (c3)-(c4), p. 160-161: over the
integral prism (`I`-crystalline, normalized) and the smooth identity of `Spec (ℤ/I)`, for both
fraction kinds, there is a chart and a module with connection `E` induced by the structure crystal
(`Induces`), which is the structure sheaf with the trivial connection (`IsUnitMIC`), whose section
module over the chart is nonzero, and a model of its étale de Rham complex identified with the
reduction of the cohomology of the crystal. -/
theorem etaleCoefficientWitness :
    let G := ADIV.AllOrders.intPrism
    let N := ADIV.AllOrders.intNormalized
    let f := 𝟙 (Spec (CommRingCat.of (ℤ ⧸ G.I)))
    G.IsICrystalline ∧ Smooth f ∧ ∀ k : ADIV.AllOrders.Choice,
      ∃ (C : Chart f) (E : EtaleMIC f), Induces f N k (unitCrystal f N k) E ∧
        IsUnitMIC f E ∧ Nontrivial (fiber E.M C.U) ∧ ∃ T : EtaleDR f E,
          Nonempty ((reduceToBase G.I).obj (facCohomology f N k (unitCrystal f N k)) ≅
            etaleDRSections f T) := by sorry

end Masullo.PartII.Chapter2
