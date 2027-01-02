module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Restriction
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisRoof_Covers

/-!
# The crystalline Zariski topology on the chosen basis
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}
variable {X : Scheme.{u}} {ι : Type u} {g : X ⟶ Spec (CommRingCat.of A)}
  {U : ι → X.Opens}

variable {P Q T : Object g U}

/-- Ambient open restrictions extend the PD ideal. -/
@[expose] def Restriction (f : P ⟶ Q) : Prop :=
  IsOpenImmersion (Spec.map (CommRingCat.ofHom f.ring.toRingHom)) ∧
    Q.thickening.B.ideal.map f.ring.toRingHom = P.thickening.B.ideal

/-- A sieve contains open restrictions covering the ambient spectrum. -/
@[expose] def Covers (s : Sieve Q) : Prop :=
  ∀ p : PrimeSpectrum Q.thickening.B, ∃ (P : Object g U) (f : P ⟶ Q),
    s f ∧ Restriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring.toRingHom)

theorem covers_patch (W : Window g U) {T : AffineCris W.base} (s : Sieve (W.embed.obj T)) :
    Covers s ↔ s.functorPullback W.embed ∈ zariski W.base .small T := by
  rw [covers_iff]
  constructor
  · intro hs p
    obtain ⟨P, f, hf, hr, hp⟩ := hs p
    refine ⟨_, W.lift f, ?_, ?_, ?_⟩
    · change s (W.embed.map _)
      rw [W.lift_fac]
      exact s.downward_closed hf _
    · unfold IsRestriction
      rw [W.lift_ring]
      exact hr
    · rw [W.lift_ring]
      exact hp
  · intro hs p
    obtain ⟨P, f, hf, hr, hp⟩ := hs p
    exact ⟨_, W.embed.map f, hf, hr, hp⟩

theorem covers_iff_restrict (W : Window g U) (s : Sieve Q)
    (h : Set.range Q.window.j ⊆ Set.range W.j) :
    Covers s ↔ (s.pullback (W.restrictionIso Q h).hom).functorPullback W.embed ∈
      zariski W.base .small (W.restrict Q h) := by
  rw [← covers_patch]
  constructor
  · intro hs p
    obtain ⟨P, f, hf, hr, hp⟩ := hs p
    refine ⟨P, f ≫ (W.restrictionIso Q h).inv, ?_, hr, hp⟩
    change s ((f ≫ _) ≫ _)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hf
  · intro hs p
    obtain ⟨P, f, hf, hr, hp⟩ := hs p
    exact ⟨P, f ≫ (W.restrictionIso Q h).hom, hf, hr, hp⟩

theorem covers_pullback (s : Sieve Q) (hs : Covers s) (f : P ⟶ Q) :
    Covers (s.pullback f) := by
  let W := Q.window
  let i := W.restrictionIso P (range_le f)
  let j := W.restrictionIso Q (Set.Subset.refl _)
  let k := W.embed.preimage (i.hom ≫ f ≫ j.inv)
  have h := (zariski W.base).pullback_stable k
    ((covers_iff_restrict W s (Set.Subset.refl _)).mp hs)
  rw [← Sieve.functorPullback_pullback] at h
  have e : W.embed.map k ≫ j.hom = i.hom ≫ f := by
    unfold k
    rw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (covers_iff_restrict W _ (range_le f)).mpr
  change (Sieve.pullback i.hom _).functorPullback W.embed ∈ _
  change (Sieve.pullback _ (Sieve.pullback j.hom s)).functorPullback W.embed ∈ _ at h
  rwa [← Sieve.pullback_comp, e, Sieve.pullback_comp] at h

theorem comp_restriction (f : P ⟶ Q) (k : Q ⟶ T)
    (hf : Restriction f) (hk : Restriction k) : Restriction (f ≫ k) := by
  constructor
  · have := hf.1
    have := hk.1
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom k.ring.toRingHom ≫
      CommRingCat.ofHom f.ring.toRingHom))
    rw [Spec.map_comp]
    infer_instance
  · exact (Ideal.map_map _ _).symm.trans
      ((congrArg (Ideal.map f.ring.toRingHom) hk.2).trans hf.2)

/-- Paper: GB §6.1, pp. 30–31. The Zariski topology on the basis of
affine thickenings of opens subordinate to the cover. -/
@[expose] def topology (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) :
    GrothendieckTopology (Object g U) where
  sieves Q := {s | Covers s}
  top_mem' Q := by
    intro p
    refine ⟨Q, 𝟙 Q, trivial, ⟨?_, Ideal.map_id _⟩, p, rfl⟩
    change IsOpenImmersion (Spec.map (𝟙 _))
    infer_instance
  pullback_stable' := fun _ _ s f hs ↦ covers_pullback s hs f
  transitive' := by
    intro Q s hs t ht p
    obtain ⟨P, f, hf, hr, y, rfl⟩ := hs p
    obtain ⟨L, k, hk, hm, x, hx⟩ := ht hf y
    exact ⟨L, k ≫ f, hk, comp_restriction k f hm hr, x,
      congrArg (PrimeSpectrum.comap f.ring.toRingHom) hx⟩

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
