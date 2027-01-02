module

public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Envelope
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.EnvelopeTransport
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearTerms
public import StacksFrontier.AlgebraicGeometry.Crystalline.SpecSchemeThickening

/-! The affine situation over (D,H,γ) with special fibre Spec C, compared with the affine
situation of global sections of the associated crystalline site. -/

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat
  Crystalline.GlobalCrystallineSituation.SmallSite.instWEqualsLocallyBijectiveAddCommGrpCat

public section

noncomputable section

open CategoryTheory Crystalline MvPolynomial DividedPowers AlgebraicGeometry Opposite

universe u

namespace Masullo.ADIV.PrimeComparison.ModelSite

variable (p : ℕ) [Fact p.Prime] {D : Type u} [CommRing D] {H : Ideal D} (γ : DividedPowers H)
  [Algebra (IntegersAtPrime p) D] {C : Type u} [CommRing C] (q : D ⧸ H →+* C)

/-- The affine crystalline situation over (D,H,γ) with special fibre C. -/
@[expose] def model (hp : (p : D) ∈ H) : AffineCrystallineSituation.{u, u} where
  p := p
  prime := inferInstance
  A := DividedPowerRing.of D H γ
  C := C
  algebraAtPrime := inferInstanceAs (Algebra (IntegersAtPrime p) D)
  algebraC := (q.comp (Ideal.Quotient.mk H)).toAlgebra
  ideal_map_eq_bot := by
    change Ideal.map (q.comp (Ideal.Quotient.mk H)) H = ⊥
    rw [← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot]
  prime_nilpotent := by
    have h : (p : D ⧸ H) = 0 := (map_natCast (Ideal.Quotient.mk H) p).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    have h' : (p : C) = 0 := (map_natCast q p).symm.trans ((congrArg q h).trans (map_zero q))
    exact h' ▸ IsNilpotent.zero

variable {Y : Scheme.{u}} (j : Y ⟶ Spec (CommRingCat.of (D ⧸ H)))

/-- The crystalline situation of a scheme over D/H. -/
@[expose] def site (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) :
    GlobalCrystallineSituation.{u} :=
  specSituation H γ p Y
    (j ≫ (DividedPowerScheme.specClosedFiberIso (DividedPowerRing.of D H γ)).inv) hY

variable (ε : Y ≅ Spec (CommRingCat.of C))

/-- The coordinate ring of an affine scheme. -/
@[expose] def coords : C ≃+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of C)).symm ≪≫ Scheme.Γ.mapIso ε.op).commRingCatIsoToRingEquiv

variable {q j}

omit [Fact p.Prime] [Algebra (IntegersAtPrime p) D] in
private theorem nilpotent_aux (hp : (p : D) ∈ H) (j : Y ⟶ Spec (CommRingCat.of (D ⧸ H))) :
    IsNilpotent (p : Γ(Y, ⊤)) := by
  let r : (D ⧸ H) →+* Γ(Y, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of (D ⧸ H))).inv ≫ j.appTop).hom
  have h : (p : Γ(Y, ⊤)) = 0 := by
    rw [← map_natCast r, ← map_natCast (Ideal.Quotient.mk H),
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  exact h ▸ IsNilpotent.zero

theorem nilpotent (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y)) (hp : (p : D) ∈ H) :
    IsNilpotent ((site p γ j hY).p : Γ((site p γ j hY).X, ⊤)) :=
  nilpotent_aux p hp j

variable {ε} in
theorem coords_base (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y))
    (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j) (d : D) :
    coords ε (q (Ideal.Quotient.mk H d)) =
      GlobalCrystallineSituation.baseSectionsToSections (site p γ j hY)
        ((Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom d) := by
  have h : ε.hom ≫ Spec.map (CommRingCat.ofHom (q.comp (Ideal.Quotient.mk H))) =
      GlobalCrystallineSituation.sourceToBase (site p γ j hY) := by
    have h₁ : Spec.map (CommRingCat.ofHom (q.comp (Ideal.Quotient.mk H))) =
        Spec.map (CommRingCat.ofHom q) ≫
          DividedPowerScheme.specQuotientImmersion (DividedPowerRing.of D H γ) :=
      Spec.map_comp (CommRingCat.ofHom (Ideal.Quotient.mk H)) (CommRingCat.ofHom q)
    refine (congrArg (ε.hom ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hj).trans ?_))
    exact (congrArg (j ≫ ·) (DividedPowerScheme.specClosedFiberIso_inv_closedFiberι
      (DividedPowerRing.of D H γ)).symm).trans (Category.assoc _ _ _).symm
  have h₂ := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (q.comp (Ideal.Quotient.mk H)))
  refine (congrArg ε.hom.appTop.hom (ConcreteCategory.congr_hom h₂ d)).trans ?_
  exact ConcreteCategory.congr_hom
    ((Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop h))
    ((Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom d)

variable {ε} in
/-- The section ring of the site, as a situation, receives the model situation. -/
@[expose] def toSections (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y))
    (hp : (p : D) ∈ H) (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j) :
    AffineCrystallineSituation.Hom (model p γ q hp)
      (GlobalCrystallineSituation.affineSituation (site p γ j hY) (nilpotent p γ hY hp)) where
  base := DividedPowerScheme.specDividedPowerSchemeUnit (DividedPowerRing.of D H γ)
  target := (coords ε).toRingHom
  commutes := RingHom.ext fun d ↦ coords_base p γ hY hj d

variable {ε} in
/-- The inverse of toSections. -/
@[expose] def ofSections (hY : ∀ y : Y, IsNilpotent (p : Y.presheaf.stalk y))
    (hp : (p : D) ∈ H) (hj : ε.hom ≫ Spec.map (CommRingCat.ofHom q) = j) :
    AffineCrystallineSituation.Hom
      (GlobalCrystallineSituation.affineSituation (site p γ j hY) (nilpotent p γ hY hp))
      (model p γ q hp) where
  base := (DividedPowerScheme.specSectionsRingIso (DividedPowerRing.of D H γ)).inv
  target := (coords ε).symm.toRingHom
  commutes := RingHom.ext fun a ↦ by
    let U := Scheme.ΓSpecIso (CommRingCat.of D)
    refine ((coords ε).symm_apply_eq).mpr ?_
    refine Eq.trans ?_ (coords_base p γ hY hj (U.hom.hom a)).symm
    exact congrArg (GlobalCrystallineSituation.baseSectionsToSections (site p γ j hY))
      (U.hom_inv_id_apply a).symm

end Masullo.ADIV.PrimeComparison.ModelSite
