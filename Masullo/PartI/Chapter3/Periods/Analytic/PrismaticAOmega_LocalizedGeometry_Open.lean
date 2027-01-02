module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Pairs
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry_Open_Imports

/-!
# Rational opens of generic fibres and their base change

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. Let `B` be `p`-complete and
`p`-regular and let `W` be identified with the completed localization `B[1/s]`. The generic fibre of
`W` is the open subspace `|s| = 1` of the generic fibre of `B`. For a map `M → B` carrying `s₀` to `s`
it is the fibre product with the open `|s₀| = 1` of the generic fibre of `M`.

The element `s` is arbitrary. If it is nilpotent modulo `p` all these opens are empty.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Huber affineGeneric
open scoped nonZeroDivisors

variable (p : ℕ) [Fact p.Prime] {M B W : Type} [CommRing M] [CommRing B] [CommRing W]

local notation "Q(" X "," s ")" =>
  Chart.localizedPair (genericChart p X) (algebraMap X (GenericRing p X) s)
local notation "G" X:max => GenericRing.pair p X
local notation "Sheafy" P:max => IsSheafyForEveryPresentation (Pair.plus P)

section Open

variable (s : B) (e : AwayRing p s ≃+* W)

/-- The map of Huber pairs from the generic fibre of `B` to that of its completed localization. -/
def awayHom : Pair.Hom (G B) (G W) := genericHom p (e.toRingHom.comp (toAway p s))

theorem awayHom_apply (x : B) : (awayHom p s e).toRingHom (algebraMap B (GenericRing p B) x) =
    algebraMap W (GenericRing p W) (e (toAway p s x)) := genericHom_apply p _ x

/-- The comparison with the rational localization. -/
def rationalHom (hB : (p : B) ∈ B⁰) : Pair.Hom Q(B, s) (G W) :=
  (genericHom p e.toRingHom).comp (rationalToAwayPair p s hB)

theorem rationalHom_comp (hB : (p : B) ∈ B⁰) :
    (rationalHom p s e hB).comp (rationalMap p s) = awayHom p s e := by
  rw [rationalHom, Pair.Hom.comp_assoc, rationalToAwayPair_comp, awayHom, genericHom_comp]

private def rationalInv : Pair.Hom (G W) Q(B, s) :=
  (awayToRationalPair p s).comp (genericHom p e.symm.toRingHom)

private theorem rationalHom_left (hB : (p : B) ∈ B⁰) :
    (rationalInv p s e).comp (rationalHom p s e hB) = Pair.Hom.id _ := by
  rw [rationalHom, rationalInv, Pair.Hom.comp_assoc, ← Pair.Hom.comp_assoc (genericHom p _),
    ← genericHom_comp, genericHom_congr p (RingHom.ext fun x => e.symm_apply_apply x :
      e.symm.toRingHom.comp e.toRingHom = RingHom.id _), genericHom_id, Pair.Hom.id_comp,
    awayToRationalPair_left]

private theorem rationalHom_right (hB : (p : B) ∈ B⁰) :
    (rationalHom p s e hB).comp (rationalInv p s e) = Pair.Hom.id _ := by
  rw [rationalHom, rationalInv, Pair.Hom.comp_assoc, ← Pair.Hom.comp_assoc (rationalToAwayPair p s hB),
    awayToRationalPair_right, Pair.Hom.id_comp, ← genericHom_comp,
    genericHom_congr p (RingHom.ext fun x => e.apply_symm_apply x :
      e.toRingHom.comp e.symm.toRingHom = RingHom.id _), genericHom_id]

/-- The generic fibre of the completed localization is the rational localization as an adic space. -/
def rationalSpaceIso (hB : (p : B) ∈ B⁰) (hQ : Sheafy Q(B, s)) (hW : Sheafy (G W)) :
    AdicSpace.ofPair (G W) hW ≅ AdicSpace.ofPair Q(B, s) hQ where
  hom := AdicSpace.comapOfPair hQ hW (rationalHom p s e hB)
  inv := AdicSpace.comapOfPair hW hQ (rationalInv p s e)
  hom_inv_id := by
    rw [← AdicSpace.comapOfPair_comp hW hQ hW, rationalHom_right, AdicSpace.comapOfPair_id]
  inv_hom_id := by
    rw [← AdicSpace.comapOfPair_comp hQ hW hQ, rationalHom_left, AdicSpace.comapOfPair_id]

theorem rationalSpaceIso_hom (hB : (p : B) ∈ B⁰) (hQ : Sheafy Q(B, s)) (hW : Sheafy (G W)) :
    (rationalSpaceIso p s e hB hQ hW).hom =
      AdicSpace.comapOfPair hQ hW (rationalHom p s e hB) := by rfl

theorem rationalSpaceIso_comp (hB : (p : B) ∈ B⁰) (hS : Sheafy (G B)) (hQ : Sheafy Q(B, s))
    (hW : Sheafy (G W)) :
    (rationalSpaceIso p s e hB hQ hW).hom ≫ AdicSpace.comapOfPair hS hQ (rationalMap p s) =
      AdicSpace.comapOfPair hS hW (awayHom p s e) := by
  rw [rationalSpaceIso_hom, ← AdicSpace.comapOfPair_comp hS hQ hW, rationalHom_comp]

theorem rationalMap_open (hS : Sheafy (G B)) (hQ : Sheafy Q(B, s)) :
    PreAdicSpace.IsOpenImmersion (AdicSpace.comapOfPair hS hQ (rationalMap p s)).hom :=
  (genericChart p B).restrictMap_open _ hS

/-- The image of the rational localization is the locus where `s` has absolute value one. -/
theorem rationalMap_image (hS : Sheafy (G B)) (hQ : Sheafy Q(B, s)) :
    Set.range (AdicSpace.comapOfPair hS hQ (rationalMap p s)).hom.base =
      {x | (AdicSpace.ofPairHomeomorph (G B) hS x).val.valuation
        (algebraMap B (GenericRing p B) s) = 1} := by
  have hw (y : (AdicSpace.ofPair Q(B, s) hQ).obj) := AdicSpace.ofPairHomeomorph_comapOfPair_apply
    hS hQ (rationalMap p s) y
  have hr := (rationalMap_range p s).2
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have h := Set.mem_range_self (f := (rationalMap p s).spaComap)
      (AdicSpace.ofPairHomeomorph Q(B, s) hQ y)
    rw [hr, ← hw] at h
    exact h
  · intro hx
    have h : AdicSpace.ofPairHomeomorph (G B) hS x ∈ Set.range (rationalMap p s).spaComap := by
      rw [hr]
      exact hx
    obtain ⟨y, hy⟩ := h
    refine ⟨(AdicSpace.ofPairHomeomorph Q(B, s) hQ).symm y,
      (AdicSpace.ofPairHomeomorph (G B) hS).injective ?_⟩
    rw [hw, Homeomorph.apply_symm_apply, hy]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The generic fibre of the completed localization is an
open subspace of the generic fibre. -/
theorem awayHom_open (hB : (p : B) ∈ B⁰) (hS : Sheafy (G B)) (hW : Sheafy (G W)) :
    PreAdicSpace.IsOpenImmersion (AdicSpace.comapOfPair hS hW (awayHom p s e)).hom := by
  have hQ := (genericChart p B).localized_sheafy (algebraMap B (GenericRing p B) s) hS
  have := rationalMap_open p s hS hQ
  rw [← rationalSpaceIso_comp p s e hB hS hQ hW]
  have : IsIso (rationalSpaceIso p s e hB hQ hW).hom.hom :=
    ((ObjectProperty.ι _).mapIso (rationalSpaceIso p s e hB hQ hW)).isIso_hom
  rw [ObjectProperty.FullSubcategory.comp_hom]
  infer_instance

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The generic fibre of the completed localization
`B[1/s]` is the locus `|s| = 1`. -/
theorem awayHom_image (hB : (p : B) ∈ B⁰) (hS : Sheafy (G B)) (hW : Sheafy (G W)) :
    Set.range (AdicSpace.comapOfPair hS hW (awayHom p s e)).hom.base =
      {x | (AdicSpace.ofPairHomeomorph (G B) hS x).val.valuation
        (algebraMap B (GenericRing p B) s) = 1} := by
  have hQ := (genericChart p B).localized_sheafy (algebraMap B (GenericRing p B) s) hS
  rw [← rationalMap_image p s hS hQ, ← rationalSpaceIso_comp p s e hB hS hQ hW]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(rationalSpaceIso p s e hB hQ hW).hom.hom.base y, (AdicSpace.comp_hom_base_apply _ _ y).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(rationalSpaceIso p s e hB hQ hW).inv.hom.base y, ?_⟩
    rw [← AdicSpace.comp_hom_base_apply, Iso.inv_hom_id_assoc]

end Open

section Locus

variable (a : M →+* B) (s₀ : M)

/-- The locus where a function has absolute value one is compatible with pullback of functions. -/
theorem genericHom_locus (x : ValuationSpectrum.spa (G B).plus) :
    ((genericHom p a).spaComap x).val.valuation (algebraMap M (GenericRing p M) s₀) = 1 ↔
      x.val.valuation (algebraMap B (GenericRing p B) (a s₀)) = 1 := by
  classical
  have h := (genericHom p a).spaComap_preimage_rationalSubset {1}
    (algebraMap M (GenericRing p M) s₀)
  rw [Finset.image_singleton, map_one, genericHom_apply] at h
  exact ((integral_basic_iff _ ((genericChart p M).le_plus (generic_mem_definition p s₀)) _).symm.trans
    (ValuationSpectrum.mem_spaBasicOpen.trans ((Set.ext_iff.mp h x).trans
      ValuationSpectrum.mem_spaBasicOpen.symm))).trans
    (integral_basic_iff _ ((genericChart p B).le_plus (generic_mem_definition p (a s₀))) x)

end Locus

section Square

variable (a : M →+* B) (s₀ : M) {s : B} (e : AwayRing p s ≃+* W) (w : AwayRing p s₀ →+* W)

/-- The map from the open `|s₀| = 1` of `M` to the localization of `B`. -/
def squareHom (hM : (p : M) ∈ M⁰) : Pair.Hom Q(M, s₀) (G W) :=
  (genericHom p w).comp (rationalToAwayPair p s₀ hM)

theorem squareHom_comp (hM : (p : M) ∈ M⁰)
    (hw : ∀ x, w (toAway p s₀ x) = e (toAway p s (a x))) :
    (squareHom p s₀ w hM).comp (rationalMap p s₀) = (awayHom p s e).comp (genericHom p a) := by
  rw [squareHom, Pair.Hom.comp_assoc, rationalToAwayPair_comp, awayHom, ← genericHom_comp,
    ← genericHom_comp]
  exact genericHom_congr p (RingHom.ext hw)

/-- The maps from the open `|s₀| = 1` are compatible with maps of integral models. -/
theorem squareHom_change (hM : (p : M) ∈ M⁰) {W' : Type} [CommRing W'] (w' : AwayRing p s₀ →+* W')
    (u : W →+* W') (h : ∀ x, u (w x) = w' x) :
    (genericHom p u).comp (squareHom p s₀ w hM) = squareHom p s₀ w' hM := by
  rw [squareHom, ← Pair.Hom.comp_assoc, ← genericHom_comp, squareHom,
    genericHom_congr p (RingHom.ext h : u.comp w = w')]

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The generic fibre of the
completed localization `B[1/s]` is the fibre product of the generic fibre of `B` with the open
`|s₀| = 1`. -/
theorem rational_isPullback (hM : (p : M) ∈ M⁰) (hB : (p : B) ∈ B⁰) (h : a s₀ = s)
    (hw : ∀ x, w (toAway p s₀ x) = e (toAway p s (a x)))
    (hS₀ : Sheafy (G M)) (hS : Sheafy (G B)) (hQ : Sheafy Q(M, s₀)) (hW : Sheafy (G W)) :
    IsPullback (AdicSpace.comapOfPair hQ hW (squareHom p s₀ w hM))
      (AdicSpace.comapOfPair hS hW (awayHom p s e))
      (AdicSpace.comapOfPair hS₀ hQ (rationalMap p s₀))
      (AdicSpace.comapOfPair hS₀ hS (genericHom p a)) := by
  have := rationalMap_open p s₀ hS₀ hQ
  have := awayHom_open p s e hB hS hW
  apply AdicSpace.isPullback_of_isOpenImmersion
  · rw [← AdicSpace.comapOfPair_comp hS₀ hQ hW, ← AdicSpace.comapOfPair_comp hS₀ hS hW,
      squareHom_comp p a s₀ e w hM hw]
  · rw [rationalMap_image, awayHom_image p s e hB]
    intro x hx
    have hx' : ((genericHom p a).spaComap (AdicSpace.ofPairHomeomorph (G B) hS x)).val.valuation
        (algebraMap M (GenericRing p M) s₀) = 1 := by
      rw [← AdicSpace.ofPairHomeomorph_comapOfPair_apply hS₀ hS]
      exact hx
    have h' := (genericHom_locus p a s₀ _).mp hx'
    rw [h] at h'
    exact h'

end Square

end Masullo.Foundations.PrismaticSite.LocalizedTower
