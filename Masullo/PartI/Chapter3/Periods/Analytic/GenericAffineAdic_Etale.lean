module

public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Restriction
import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic_Etale_Imports

/-!
# From a simple root to the local description of an étale morphism

For each valuation on the source choose a translation of the equation
whose resultant is nonzero there. Shrink the base to make this resultant
a unit. The pullback of that rational open now has a separable presentation.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.affineGeneric.Equation

open TauCeti Huber ValuationSpectrum CategoryTheory Polynomial

section

variable {A B : Type} [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]

private theorem powers_injective [CompleteSpace B] [T2Space B] {K : Type} [Field K]
    (ρ : B →+* K) (n : ℕ) (hn : IsPseudoUniformizer (n : B)) :
    Function.Injective fun k : ℕ => (n : K) ^ (k + 1) := by
  have hn' : (n : K) ≠ 0 := by simpa only [map_natCast] using (hn.isUnit.map ρ).ne_zero
  have hne (k l : ℕ) (h : k < l) : (n : K) ^ k ≠ (n : K) ^ l := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [Nat.add_assoc, pow_add]
    intro he
    have h₁ := mul_left_cancel₀ (pow_ne_zero k hn') ((mul_one _).trans he)
    have h₂ := ((hn.isTopologicallyNilpotent.pow (Nat.succ_ne_zero m)).isUnit_one_sub.map ρ).ne_zero
    rw [map_sub, map_one, map_pow, map_natCast, Ne, sub_eq_zero] at h₂
    exact h₂ h₁
  intro k l h
  exact le_antisymm (le_of_not_gt fun hl => hne _ _ (Nat.succ_lt_succ hl) h.symm)
    (le_of_not_gt fun hk => hne _ _ (Nat.succ_lt_succ hk) h)

private theorem scale_domain (U : Chart A) (V : Chart B) (f : U.pair.Hom V.pair)
    (n : ℕ) (hn : IsPseudoUniformizer (n : A)) (w : spa V.pair.plus)
    (d : A) (hd : f.toRingHom d ∉ w.val.supp) :
    ∃ s : A, w ∈ spaBasicOpen V.pair.plus {1} (f.toRingHom s) ∧
      IsUnit ((U.restrictMap s).toRingHom d) := by
  have hcont := ((mem_spa_iff _ _).mp w.property).1
  obtain ⟨k, hk⟩ := hcont.exists_pow_vlt_of_isTopologicallyNilpotent
    (hn.map f.continuous_toRingHom).isTopologicallyNilpotent hd
  let u := (hn.isUnit.pow k).unit
  let s := d * ↑u⁻¹
  have hs : s * (n : A) ^ k = d := Units.inv_mul_cancel_right d u
  refine ⟨s, ?_, ?_⟩
  · have hv := (valuation_lt_iff _ _ _).mpr hk
    rw [← hs, map_mul f.toRingHom, map_pow f.toRingHom, map_mul] at hv
    have ht : 1 < w.val.valuation (f.toRingHom s) := by
      refine lt_of_mul_lt_mul_right (a := w.val.valuation (f.toRingHom (n : A) ^ k)) ?_ zero_le
      rwa [one_mul]
    rw [mem_spaBasicOpen, mem_rationalSubset_iff]
    refine ⟨w.property, ?_, ?_⟩
    · intro t ht'
      rw [Finset.mem_singleton.mp ht', ← valuation_le_iff, map_one]
      exact ht.le
    · rw [← valuation_le_iff, map_zero, not_le]
      exact zero_lt_one.trans ht
  · obtain ⟨z, -, hz⟩ := U.exists_inverse s
    rw [← hs, map_mul]
    exact (isUnit_iff_exists_inv'.mpr ⟨z, hz⟩).mul ((hn.isUnit.pow k).map _)

end

section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
  [CompleteSpace B] [T2Space B] (U : Chart A) (V : Chart B)
  {F G : R[X]} {i : R →+* U.pair.plus} {f : U.pair.Hom V.pair} {x : V.pair.plus}

private theorem exists_separable (h : Presents F (G * derivative F) i f x) (hm : F.Monic)
    (n : ℕ) (hn : IsPseudoUniformizer (n : A)) (w : spa V.pair.plus) :
    ∃ (s : A) (H : R[X]) (y : V.pair.plus),
      w ∈ spaBasicOpen V.pair.plus {1} (f.toRingHom s) ∧
      Presents H (G * derivative F) i f y ∧ H.Monic ∧
      (H.map ((U.localizedPair s).plus.subtype.comp
        ((plus (U.restrictMap s)).comp i))).Separable := by
  let K := FractionRing (B ⧸ w.val.supp)
  let ρ := (algebraMap (B ⧸ w.val.supp) K).comp (Ideal.Quotient.mk w.val.supp)
  let j := ρ.comp (f.toRingHom.comp (U.pair.plus.subtype.comp i))
  have hd : (derivative F).map j ≠ 0 := by
    have hu := h.solution.2
    rw [eval₂_mul] at hu
    have hv := ((isUnit_of_mul_isUnit_right hu).map (ρ.comp V.pair.plus.subtype)).ne_zero
    rw [hom_eval₂, ← eval_map] at hv
    intro he
    exact hv (by change ((derivative F).map j).eval _ = 0; rw [he, eval_zero])
  have hn' := hn.map f.continuous_toRingHom
  rw [map_natCast] at hn'
  obtain ⟨b, hb, hm', hd'⟩ := exists_shift hm j hd n (powers_injective ρ n hn')
  let H := F - C b
  let d := (U.pair.plus.subtype.comp i) (H.resultant (derivative H))
  have hw : f.toRingHom d ∉ w.val.supp := by
    intro hw
    apply hd'
    change algebraMap _ K (Ideal.Quotient.mk w.val.supp (f.toRingHom d)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hw, map_zero]
  obtain ⟨s, hs, hu⟩ := scale_domain U V f n hn w d hw
  obtain ⟨y, hy⟩ := h.perturb n hn b hb
  exact ⟨s, H, y, hs, hy, hm', (isUnit_resultant_map_iff hm' _).mp hu⟩

end

section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [IsStronglyNoetherian A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
  [CompleteSpace B] [T2Space B] (U : Chart A) (V : Chart B)
  {F G : R[X]} {i : R →+* U.pair.plus} {f : U.pair.Hom V.pair} {x : V.pair.plus}

private theorem etale_near
    (hs : IsSheafyForEveryPresentation U.pair.plus)
    (ht : IsSheafyForEveryPresentation V.pair.plus)
    (h : Presents F (G * derivative F) i f x) (hm : F.Monic)
    (n : ℕ) (hn : IsPseudoUniformizer (n : A)) (w : spa V.pair.plus) :
    ∃ t : B, w ∈ spaBasicOpen V.pair.plus {1} t ∧
      AdicSpace.IsEtaleLocalDescription
        (AdicSpace.comapOfPair ht (V.localized_sheafy t ht) (V.restrictMap t) ≫
          AdicSpace.comapOfPair hs ht f) := by
  obtain ⟨s, H, y, hw, hy, hm', hsep⟩ := exists_separable U V h hm n hn w
  refine ⟨_, hw, ?_⟩
  obtain ⟨g, hg, hp⟩ := restrict U V s hy
  have := U.stronglyNoetherian s
  have he := hp.isEtale_of_separable (U.localized_sheafy s hs) (V.localized_sheafy _ ht) hm' hsep
  rw [← AdicSpace.comapOfPair_comp, ← hg, AdicSpace.comapOfPair_comp hs
    (U.localized_sheafy s hs)]
  have := U.restrictMap_open s hs
  exact he.comp_isOpenImmersion _ (.ofPair _ _)

/-- A simple-root presentation is étale in the local description of adic spaces
when a natural number is a pseudouniformizer on the strongly Noetherian base. -/
theorem Presents.isEtale
    (hs : IsSheafyForEveryPresentation U.pair.plus)
    (ht : IsSheafyForEveryPresentation V.pair.plus)
    (h : Presents F (G * derivative F) i f x) (hm : F.Monic)
    (n : ℕ) (hn : IsPseudoUniformizer (n : A)) :
    AdicSpace.IsEtaleLocalDescription (AdicSpace.comapOfPair hs ht f) := by
  choose t hw he using etale_near U V hs ht h hm n hn
  let u := fun w => AdicSpace.comapOfPair ht (V.localized_sheafy (t w) ht) (V.restrictMap (t w))
  have : ∀ w, PreAdicSpace.IsOpenImmersion (u w).hom := fun w => V.restrictMap_open (t w) ht
  refine AdicSpace.IsEtaleLocalDescription.of_jointly_surjective (.ofPair _ _) u ?_ he
  intro y
  let w := AdicSpace.ofPairHomeomorph V.pair ht y
  have hw' : w ∈ Set.range (V.restrictMap (t w)).spaComap := by
    rw [V.range_restrictMap]
    exact hw w
  obtain ⟨z, hz⟩ := hw'
  refine ⟨w, (AdicSpace.ofPairHomeomorph _ (V.localized_sheafy (t w) ht)).symm z,
    (AdicSpace.ofPairHomeomorph _ ht).injective ?_⟩
  dsimp only [u]
  rw [AdicSpace.ofPairHomeomorph_comapOfPair_apply, Homeomorph.apply_symm_apply]
  exact hz

end

end Masullo.Foundations.PrismaticSite.affineGeneric.Equation
