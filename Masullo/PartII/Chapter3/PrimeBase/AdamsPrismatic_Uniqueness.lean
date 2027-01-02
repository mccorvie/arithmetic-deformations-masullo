module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsPrismatic_Envelope

/-!
# Canonicity of the envelope

Paper: Complete Theorem II.3.6.4.1, p. 197. Uniqueness of the comparison over the marked δ-ring follows directly from the initiality proved in the previous file.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits

universe u t

variable {p : ℕ} [Fact p.Prime] {S B C : Type u} [CommRing S] [CommRing B] [CommRing C]
  [DeltaRing p S] [DeltaRing p B] [DeltaRing p C]

/-- Paper: Complete Theorem II.3.6.4.1, p. 197. There is exactly one prism
isomorphism over the pair between any two realizations of its envelope. In
particular this applies to the actual realization by the Adams fractions in
`primewise_prismaticEnvelope` and any other choice of the same universal object. -/
theorem envelope_uniqueIso (M : Ideal S) (Z : TauCeti.Prism p B) (W : TauCeti.Prism p C)
    (i : S →+* B) (j : S →+* C) (hi : DeltaRing.IsDeltaMap p i) (hj : DeltaRing.IsDeltaMap p j)
    (hM : M.map i ≤ Z.ideal) (hN : M.map j ≤ W.ideal)
    (hZ : ∀ (T : Type u) [CommRing T] [DeltaRing p T] (V : TauCeti.Prism p T)
      (f : S →+* T), DeltaRing.IsDeltaMap p f → M.map f ≤ V.ideal →
        ∃! g : B →+* T, DeltaRing.IsDeltaMap p g ∧ Z.ideal.map g ≤ V.ideal ∧ g.comp i = f)
    (hW : ∀ (T : Type u) [CommRing T] [DeltaRing p T] (V : TauCeti.Prism p T)
      (f : S →+* T), DeltaRing.IsDeltaMap p f → M.map f ≤ V.ideal →
        ∃! g : C →+* T, DeltaRing.IsDeltaMap p g ∧ W.ideal.map g ≤ V.ideal ∧ g.comp j = f) :
    ∃! e : B ≃+* C, DeltaRing.IsDeltaMap p e.toRingHom ∧
      DeltaRing.IsDeltaMap p e.symm.toRingHom ∧ Z.ideal.map e.toRingHom = W.ideal ∧
        e.toRingHom.comp i = j := by
  obtain ⟨f,⟨hf,hfM,hfi⟩,uf⟩ := hZ C W j hj hN
  obtain ⟨g,⟨hg,hgM,hgj⟩,_⟩ := hW B Z i hi hM
  have hfg : f.comp g = RingHom.id C := by
    apply (hW C W j hj hN).unique
    · refine ⟨hf.comp hg,?_,by rw [RingHom.comp_assoc,hgj,hfi]⟩
      rw [← Ideal.map_map]
      exact (Ideal.map_mono hgM).trans hfM
    · exact ⟨⟨fun _ => rfl⟩,by rw [Ideal.map_id],rfl⟩
  have hgf : g.comp f = RingHom.id B := by
    apply (hZ B Z i hi hM).unique
    · refine ⟨hg.comp hf,?_,by rw [RingHom.comp_assoc,hfi,hgj]⟩
      rw [← Ideal.map_map]
      exact (Ideal.map_mono hfM).trans hgM
    · exact ⟨⟨fun _ => rfl⟩,by rw [Ideal.map_id],rfl⟩
  have hm : Z.ideal.map f = W.ideal := by
    refine le_antisymm hfM ?_
    have he := Ideal.map_mono (f := f) hgM
    rwa [Ideal.map_map,hfg,Ideal.map_id] at he
  refine ⟨RingEquiv.ofRingHom f g hfg hgf, ⟨hf,hg,hm,hfi⟩, ?_⟩
  rintro e ⟨he,_,heM,hei⟩
  exact RingEquiv.ext fun x => RingHom.congr_fun (uf e.toRingHom ⟨he,heM.le,hei⟩) x

end Masullo.ADIV.AllOrders.AdamsCompletion
