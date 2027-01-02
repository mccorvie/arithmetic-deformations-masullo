module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Extension
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Sections
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.Flat

/-!
# The ambient algebra of a section

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15678–15690).

Let `(D, J)` be a divided power ring with a surjection `p : D → R` with kernel `J`, let `s : R → D` be a
section of `p`, and let `φ : R → S` be a flat map. The ambient algebra is `Z = D ⊗_R S`, formed along
`s`. It is a lift of `S` to `D`:

* `ambientBase : D → Z` is flat, smooth or étale if `φ` is;
* `ambientResidue : Z → S` is surjective with kernel `J Z`;
* `ambient` is the ring `Z` with the divided powers on `J Z` extended by flatness. If `n! J^{[n]} = 0`, then
  `n! (J Z)^{[n]} = 0` (`ambient_order`);
* `ambientSelfEnvelope`: `Z` is the divided power envelope of `Z → S` relative to `(D, J)`, and
  `ambientCompletion`: it is factorially complete.

For maps `D → D₁`, `R → R₁`, `S → S₁` compatible with the two sections we get a map `ambientMap` of divided
power rings, strictly compatible with composition. For a fixed base and an étale map `S → S₁` it is
étale, and `Z₁ = Z ⊗_S S₁` (`ambientLocal_isPushout`). Conversely every étale `Z`-algebra arises from its
reduction in this way (`existsUnique_etaleModel`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmoothLift

open CategoryTheory Crystalline DividedPowers SpecialDiagonal
open scoped TensorProduct

universe u

/-! ### The underlying ring -/

section Ring

variable {R D S : Type u} [CommRing R] [CommRing D] [CommRing S] (s : R →+* D) (φ : R →+* S)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ring `D ⊗_R S` of functions on
`Spec S ×_{Spec R} Spec D`, formed along a map `s : R → D`. -/
@[expose] def AmbientRing : Type u :=
  letI := s.toAlgebra
  letI := φ.toAlgebra
  D ⊗[R] S

/-- The ring structure of `D ⊗_R S`. -/
instance instCommRingAmbientRing : CommRing (AmbientRing s φ) :=
  @Algebra.TensorProduct.instCommRing R D S _ _ s.toAlgebra _ φ.toAlgebra

/-- The structure map `D → D ⊗_R S`. -/
def ambientBase : D →+* AmbientRing s φ :=
  letI := s.toAlgebra
  letI := φ.toAlgebra
  (Algebra.TensorProduct.includeLeftRingHom : D →+* D ⊗[R] S)

/-- The map `S → D ⊗_R S`. -/
def ambientFibre : S →+* AmbientRing s φ :=
  letI := s.toAlgebra
  letI := φ.toAlgebra
  (Algebra.TensorProduct.includeRight : S →ₐ[R] D ⊗[R] S).toRingHom

/-- The ring `D ⊗_R S` is the pushout of `D` and `S` over `R`. -/
theorem ambient_isPushout : IsPushout (CommRingCat.ofHom s) (CommRingCat.ofHom φ)
    (CommRingCat.ofHom (ambientBase s φ)) (CommRingCat.ofHom (ambientFibre s φ)) :=
  letI := s.toAlgebra
  letI := φ.toAlgebra
  CommRingCat.isPushout_tensorProduct R D S

/-- The two maps to `D ⊗_R S` agree on `R`. -/
theorem ambient_comm : (ambientBase s φ).comp s = (ambientFibre s φ).comp φ :=
  congrArg CommRingCat.Hom.hom (ambient_isPushout s φ).w

/-- The two maps to `D ⊗_R S` agree on elements of `R`. -/
theorem ambient_comm_apply (x : R) : ambientBase s φ (s x) = ambientFibre s φ (φ x) :=
  RingHom.congr_fun (ambient_comm s φ) x

variable {T : Type u} [CommRing T]

/-- The map out of `D ⊗_R S` given by compatible maps on `D` and `S`. -/
def ambientDesc (f : D →+* T) (g : S →+* T) (h : f.comp s = g.comp φ) : AmbientRing s φ →+* T :=
  ((ambient_isPushout s φ).desc (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    (congrArg CommRingCat.ofHom h)).hom

/-- The map `ambientDesc` on `D`. -/
theorem ambientDesc_base (f : D →+* T) (g : S →+* T) (h : f.comp s = g.comp φ) :
    (ambientDesc s φ f g h).comp (ambientBase s φ) = f :=
  congrArg CommRingCat.Hom.hom ((ambient_isPushout s φ).inl_desc (CommRingCat.ofHom f)
    (CommRingCat.ofHom g) (congrArg CommRingCat.ofHom h))

/-- The map `ambientDesc` on `S`. -/
theorem ambientDesc_fibre (f : D →+* T) (g : S →+* T) (h : f.comp s = g.comp φ) :
    (ambientDesc s φ f g h).comp (ambientFibre s φ) = g :=
  congrArg CommRingCat.Hom.hom ((ambient_isPushout s φ).inr_desc (CommRingCat.ofHom f)
    (CommRingCat.ofHom g) (congrArg CommRingCat.ofHom h))

variable {s φ} in
/-- Maps out of `D ⊗_R S` agree if they agree on `D` and on `S`. -/
theorem ambient_hom_ext {f g : AmbientRing s φ →+* T}
    (h₁ : f.comp (ambientBase s φ) = g.comp (ambientBase s φ))
    (h₂ : f.comp (ambientFibre s φ) = g.comp (ambientFibre s φ)) : f = g :=
  congrArg CommRingCat.Hom.hom ((ambient_isPushout s φ).hom_ext (W := CommRingCat.of T)
    (k := CommRingCat.ofHom f) (l := CommRingCat.ofHom g)
    (congrArg CommRingCat.ofHom h₁) (congrArg CommRingCat.ofHom h₂))

end Ring

/-! ### Properties stable under pushout -/

section Pushout

/-- A property of ring maps which is stable under base change passes to pushouts. -/
theorem of_isPushout {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) {R D S Z : Type u} [CommRing R] [CommRing D] [CommRing S]
    [CommRing Z] {s : R →+* D} {φ : R →+* S} {j : D →+* Z} {k : S →+* Z}
    (h : IsPushout (CommRingCat.ofHom s) (CommRingCat.ofHom φ) (CommRingCat.ofHom j)
      (CommRingCat.ofHom k)) (hφ : P φ) : P j :=
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr hP
  MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty P) h hφ

variable {R D S : Type u} [CommRing R] [CommRing D] [CommRing S] (s : R →+* D) {φ : R →+* S}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ambient algebra is flat over `D`. -/
theorem ambientBase_flat (h : φ.Flat) : (ambientBase s φ).Flat :=
  of_isPushout RingHom.Flat.isStableUnderBaseChange (ambient_isPushout s φ) h

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ambient algebra is smooth over `D`. -/
theorem ambientBase_smooth (h : φ.Smooth) : (ambientBase s φ).Smooth :=
  of_isPushout RingHom.Smooth.isStableUnderBaseChange (ambient_isPushout s φ) h

/-- The ambient algebra of an étale algebra is étale over `D`. -/
theorem ambientBase_etale (h : φ.Etale) : (ambientBase s φ).Etale :=
  of_isPushout RingHom.Etale.isStableUnderBaseChange (ambient_isPushout s φ) h

end Pushout

/-! ### The reduction -/

section Residue

variable {R D S : Type u} [CommRing R] [CommRing D] [CommRing S] (p : D →+* R) (s : R →+* D)
  (φ : R →+* S)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The reduction `Z → S`, `d ⊗ x ↦ φ(p(d)) x`. It
is the closed immersion `X_U → Z_n`. -/
def ambientResidue (hs : p.comp s = RingHom.id R) : AmbientRing s φ →+* S :=
  ambientDesc s φ (φ.comp p) (RingHom.id S)
    (by rw [RingHom.comp_assoc, hs, RingHom.comp_id, RingHom.id_comp])

/-- The reduction on `D`. -/
theorem ambientResidue_base (hs : p.comp s = RingHom.id R) :
    (ambientResidue p s φ hs).comp (ambientBase s φ) = φ.comp p := ambientDesc_base _ _ _ _ _

/-- The reduction on `S`. -/
theorem ambientResidue_fibre (hs : p.comp s = RingHom.id R) :
    (ambientResidue p s φ hs).comp (ambientFibre s φ) = RingHom.id S := ambientDesc_fibre _ _ _ _ _

/-- The reduction is surjective. -/
theorem ambientResidue_surjective (hs : p.comp s = RingHom.id R) :
    Function.Surjective (ambientResidue p s φ hs) := fun x =>
  ⟨ambientFibre s φ x, RingHom.congr_fun (ambientResidue_fibre p s φ hs) x⟩

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "`X_U ↪ Z_n` is cut out by `J_n O_{Z_n}`": the
kernel of the reduction is the extension of the kernel of `p`. -/
theorem ker_ambientResidue (hs : p.comp s = RingHom.id R) :
    RingHom.ker (ambientResidue p s φ hs) = (RingHom.ker p).map (ambientBase s φ) := by
  let I := (RingHom.ker p).map (ambientBase s φ)
  refine le_antisymm (fun z hz => ?_) (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_)
  · have h : ((Ideal.Quotient.mk I).comp (ambientFibre s φ)).comp (ambientResidue p s φ hs) =
        Ideal.Quotient.mk I := by
      refine ambient_hom_ext ?_ ?_
      · rw [RingHom.comp_assoc, ambientResidue_base, RingHom.comp_assoc, ← RingHom.comp_assoc p,
          ← ambient_comm]
        refine RingHom.ext fun d => Ideal.Quotient.eq.mpr ?_
        have hd : s (p d) - d ∈ RingHom.ker p := by
          rw [RingHom.mem_ker, map_sub, show p (s (p d)) = p d from RingHom.congr_fun hs (p d), sub_self]
        have := Ideal.mem_map_of_mem (ambientBase s φ) hd
        rwa [map_sub] at this
      · rw [RingHom.comp_assoc, ambientResidue_fibre, RingHom.comp_id]
    refine Ideal.Quotient.eq_zero_iff_mem.mp ((RingHom.congr_fun h z).symm.trans ?_)
    exact (congrArg ((Ideal.Quotient.mk I).comp (ambientFibre s φ)) hz).trans (map_zero _)
  · refine (RingHom.congr_fun (ambientResidue_base p s φ hs) x).trans ?_
    exact (congrArg φ hx).trans (map_zero φ)

end Residue

/-! ### The divided power ring -/

section Ambient

variable (D : DividedPowerRing.{u}) {R S : Type u} [CommRing R] [CommRing S] (s : R →+* D)
  {φ : R →+* S}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ambient algebra `Z = D ⊗_R S` with the ideal
`J Z` and the divided powers extended from `(D, J)` by flatness. -/
@[expose] def ambient (hφ : φ.Flat) : DividedPowerRing.{u} :=
  flatExtension D (ambientBase s φ) (ambientBase_flat s hφ)

/-- The structure map `D → Z` as a map of divided power rings. -/
@[expose] def ambientStructure (hφ : φ.Flat) : DPMorphism D.dividedPowers (ambient D s hφ).dividedPowers :=
  flatExtensionMap D (ambientBase s φ) (ambientBase_flat s hφ)

/-- The underlying ring map of the structure map. -/
theorem ambientStructure_toRingHom (hφ : φ.Flat) :
    (ambientStructure D s hφ).toRingHom = ambientBase s φ := by rfl

/-- The divided power ideal of `Z` is the kernel of the reduction `Z → S`. -/
theorem ambient_ideal (hφ : φ.Flat) {p : D →+* R} (hk : RingHom.ker p = D.ideal)
    (hs : p.comp s = RingHom.id R) :
    (ambient D s hφ).ideal = RingHom.ker (ambientResidue p s φ hs) :=
  ((ker_ambientResidue p s φ hs).trans (congrArg (Ideal.map (ambientBase s φ)) hk)).symm

/-- The ideal `n! (J Z)^{[n]}` is the extension of `n! J^{[n]}`. -/
theorem ambient_order_eq (hφ : φ.Flat) (n : ℕ) :
    order (ambient D s hφ) n = (order D n).map (ambientBase s φ) :=
  flatExtension_order D (ambientBase s φ) (ambientBase_flat s hφ) n

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "`n! (J_n O_{Z_n})^{[n]} = 0`." -/
theorem ambient_order (hφ : φ.Flat) {n : ℕ} (h : order D n = ⊥) : order (ambient D s hφ) n = ⊥ :=
  flatExtension_order_eq_bot D (ambientBase s φ) (ambientBase_flat s hφ) h

/-- The divided power ideal of `D` extends into the kernel of `Z → S`. -/
theorem ambient_map_le {p : D →+* R} (hk : RingHom.ker p = D.ideal)
    (hs : p.comp s = RingHom.id R) :
    D.ideal.map (ambientBase s φ) ≤ RingHom.ker (ambientResidue p s φ hs) :=
  ((ker_ambientResidue p s φ hs).trans (congrArg (Ideal.map (ambientBase s φ)) hk)).ge

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Hence `Z_n` itself is the relative divided power
envelope": `Z` is the divided power envelope of the kernel of `Z → S` relative to `(D, J)`. -/
@[expose] def ambientSelfEnvelope (hφ : φ.Flat) {p : D →+* R} (hk : RingHom.ker p = D.ideal)
    (hs : p.comp s = RingHom.id R) :
    DividedPowerEnvelope D (ambientBase s φ) (RingHom.ker (ambientResidue p s φ hs))
      (ambient_map_le D s hk hs) :=
  flatEnvelope (ambientBase_flat s hφ) _ (ambient_map_le D s hk hs)
    (ambient_ideal D s hφ hk hs).ge

/-- The divided power ring of the envelope is the ambient algebra. -/
theorem ambientSelfEnvelope_object (hφ : φ.Flat) {p : D →+* R} (hk : RingHom.ker p = D.ideal)
    (hs : p.comp s = RingHom.id R) :
    (ambientSelfEnvelope D s hφ hk hs).object = ambient D s hφ := by rfl

/-- The map of the ambient algebra to its envelope is the identity. -/
theorem ambientSelfEnvelope_algebraMap (hφ : φ.Flat) {p : D →+* R} (hk : RingHom.ker p = D.ideal)
    (hs : p.comp s = RingHom.id R) (x : AmbientRing s φ) :
    (ambientSelfEnvelope D s hφ hk hs).algebraMap.toRingHom x = x := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The relative divided power envelope `Z_n` "is
already factorially complete". -/
@[expose] def ambientCompletion (hφ : φ.Flat) {n : ℕ} (h : order D n = ⊥) :
    ambient D s hφ ≃+* (pdSystem (ambient D s hφ).dividedPowers).limit :=
  factorialEquiv (ambient D s hφ) (ambient_order D s hφ h)

end Ambient

/-! ### Changes of all rings -/

section Change

variable {D D₁ D₂ : DividedPowerRing.{u}} {R R₁ R₂ S S₁ S₂ : Type u} [CommRing R] [CommRing R₁]
  [CommRing R₂] [CommRing S] [CommRing S₁] [CommRing S₂] {s : R →+* D} {s₁ : R₁ →+* D₁}
  {s₂ : R₂ →+* D₂} {φ : R →+* S} {φ₁ : R₁ →+* S₁} {φ₂ : R₂ →+* S₂}

/-- The map `D ⊗_R S → D₁ ⊗_{R₁} S₁` of ambient rings. -/
def ambientRingMap (δ : D →+* D₁) (ρ : R →+* R₁) (ψ : S →+* S₁) (h₁ : δ.comp s = s₁.comp ρ)
    (h₂ : ψ.comp φ = φ₁.comp ρ) : AmbientRing s φ →+* AmbientRing s₁ φ₁ :=
  ambientDesc s φ ((ambientBase s₁ φ₁).comp δ) ((ambientFibre s₁ φ₁).comp ψ)
    (by rw [RingHom.comp_assoc, h₁, RingHom.comp_assoc, h₂, ← RingHom.comp_assoc, ambient_comm,
      RingHom.comp_assoc])

/-- The map of ambient rings on `D`. -/
theorem ambientRingMap_base (δ : D →+* D₁) (ρ : R →+* R₁) (ψ : S →+* S₁) (h₁ : δ.comp s = s₁.comp ρ)
    (h₂ : ψ.comp φ = φ₁.comp ρ) : (ambientRingMap δ ρ ψ h₁ h₂).comp (ambientBase s φ) =
      (ambientBase s₁ φ₁).comp δ := ambientDesc_base _ _ _ _ _

/-- The map of ambient rings on `S`. -/
theorem ambientRingMap_fibre (δ : D →+* D₁) (ρ : R →+* R₁) (ψ : S →+* S₁) (h₁ : δ.comp s = s₁.comp ρ)
    (h₂ : ψ.comp φ = φ₁.comp ρ) : (ambientRingMap δ ρ ψ h₁ h₂).comp (ambientFibre s φ) =
      (ambientFibre s₁ φ₁).comp ψ := ambientDesc_fibre _ _ _ _ _

/-- The maps of ambient rings are compatible with the reductions. -/
theorem ambientResidue_map (δ : D →+* D₁) (ρ : R →+* R₁) (ψ : S →+* S₁) (h₁ : δ.comp s = s₁.comp ρ)
    (h₂ : ψ.comp φ = φ₁.comp ρ) {p : D →+* R} {p₁ : D₁ →+* R₁} (hs : p.comp s = RingHom.id R)
    (hs₁ : p₁.comp s₁ = RingHom.id R₁) (hp : p₁.comp δ = ρ.comp p) :
    (ambientResidue p₁ s₁ φ₁ hs₁).comp (ambientRingMap δ ρ ψ h₁ h₂) =
      ψ.comp (ambientResidue p s φ hs) := by
  refine ambient_hom_ext ?_ ?_
  · rw [RingHom.comp_assoc, ambientRingMap_base, ← RingHom.comp_assoc, ambientResidue_base,
      RingHom.comp_assoc, hp, RingHom.comp_assoc, ambientResidue_base, ← RingHom.comp_assoc,
      ← RingHom.comp_assoc, h₂]
  · rw [RingHom.comp_assoc, ambientRingMap_fibre, ← RingHom.comp_assoc, ambientResidue_fibre,
      RingHom.comp_assoc, ambientResidue_fibre, RingHom.comp_id, RingHom.id_comp]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. A map `D_n → D'_n` of divided power rings with
compatible sections and a map of fibre charts induce a map of the ambient divided power rings. -/
@[expose] def ambientMap (hφ : φ.Flat) (hφ₁ : φ₁.Flat) (δ : DPMorphism D.dividedPowers D₁.dividedPowers)
    (ρ : R →+* R₁) (ψ : S →+* S₁) (h₁ : δ.toRingHom.comp s = s₁.comp ρ)
    (h₂ : ψ.comp φ = φ₁.comp ρ) :
    DPMorphism (ambient D s hφ).dividedPowers (ambient D₁ s₁ hφ₁).dividedPowers :=
  flatExtensionLift (ambientBase_flat s hφ) ((ambientStructure D₁ s₁ hφ₁).comp δ)
    (ambientRingMap δ.toRingHom ρ ψ h₁ h₂) (ambientRingMap_base _ _ _ _ _)

/-- The underlying ring map of `ambientMap`. -/
theorem ambientMap_toRingHom (hφ : φ.Flat) (hφ₁ : φ₁.Flat)
    (δ : DPMorphism D.dividedPowers D₁.dividedPowers)
    (ρ : R →+* R₁) (ψ : S →+* S₁) (h₁ : δ.toRingHom.comp s = s₁.comp ρ)
    (h₂ : ψ.comp φ = φ₁.comp ρ) : (ambientMap hφ hφ₁ δ ρ ψ h₁ h₂).toRingHom =
      ambientRingMap δ.toRingHom ρ ψ h₁ h₂ := by rfl

/-- The identity induces the identity of the ambient ring. -/
theorem ambientRingMap_id (h₁ : (RingHom.id D).comp s = s.comp (RingHom.id R))
    (h₂ : (RingHom.id S).comp φ = φ.comp (RingHom.id R)) :
    ambientRingMap (RingHom.id D) (RingHom.id R) (RingHom.id S) h₁ h₂ =
      RingHom.id (AmbientRing s φ) :=
  ambient_hom_ext (ambientRingMap_base _ _ _ _ _) (ambientRingMap_fibre _ _ _ _ _)

/-- The maps of ambient rings compose strictly. -/
theorem ambientRingMap_comp (δ : D →+* D₁) (ρ : R →+* R₁) (ψ : S →+* S₁) (h₁ : δ.comp s = s₁.comp ρ)
    (h₂ : ψ.comp φ = φ₁.comp ρ) (δ' : D₁ →+* D₂) (ρ' : R₁ →+* R₂) (ψ' : S₁ →+* S₂)
    (h₁' : δ'.comp s₁ = s₂.comp ρ') (h₂' : ψ'.comp φ₁ = φ₂.comp ρ')
    (h₃ : (δ'.comp δ).comp s = s₂.comp (ρ'.comp ρ)) (h₄ : (ψ'.comp ψ).comp φ = φ₂.comp (ρ'.comp ρ)) :
    (ambientRingMap δ' ρ' ψ' h₁' h₂').comp (ambientRingMap δ ρ ψ h₁ h₂) =
      ambientRingMap (δ'.comp δ) (ρ'.comp ρ) (ψ'.comp ψ) h₃ h₄ := by
  refine ambient_hom_ext ?_ ?_
  · rw [RingHom.comp_assoc, ambientRingMap_base, ← RingHom.comp_assoc, ambientRingMap_base,
      ambientRingMap_base, RingHom.comp_assoc]
  · rw [RingHom.comp_assoc, ambientRingMap_fibre, ← RingHom.comp_assoc, ambientRingMap_fibre,
      ambientRingMap_fibre, RingHom.comp_assoc]

end Change

/-! ### Étale localization -/

section Etale

variable {R D S S₁ : Type u} [CommRing R] [CommRing D] [CommRing S] [CommRing S₁]
  (s : R →+* D) {φ : R →+* S} {φ₁ : R →+* S₁}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `D ⊗_R S → D ⊗_R S₁` given by a map
`S → S₁` over `R`. -/
def ambientLocal (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) : AmbientRing s φ →+* AmbientRing s φ₁ :=
  ambientDesc s φ (ambientBase s φ₁) ((ambientFibre s φ₁).comp ψ)
    (by rw [ambient_comm, RingHom.comp_assoc, h])

/-- The localization map is a map over `D`. -/
theorem ambientLocal_base (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) :
    (ambientLocal s ψ h).comp (ambientBase s φ) = ambientBase s φ₁ := ambientDesc_base _ _ _ _ _

/-- The localization map on `S`. -/
theorem ambientLocal_fibre (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) :
    (ambientLocal s ψ h).comp (ambientFibre s φ) = (ambientFibre s φ₁).comp ψ :=
  ambientDesc_fibre _ _ _ _ _

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ambient algebra of `W ×_{Spec R} Spec D_n` is
the base change of that of `Z_n` along `S → S₁`. -/
theorem ambientLocal_isPushout (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) :
    IsPushout (CommRingCat.ofHom (ambientFibre s φ)) (CommRingCat.ofHom ψ)
      (CommRingCat.ofHom (ambientLocal s ψ h)) (CommRingCat.ofHom (ambientFibre s φ₁)) := by
  have h₀ := (ambient_isPushout s φ₁).flip
  subst h
  have h₁ : CommRingCat.ofHom (ambientBase s (ψ.comp φ)) =
      CommRingCat.ofHom (ambientBase s φ) ≫ CommRingCat.ofHom (ambientLocal s ψ rfl) :=
    congrArg CommRingCat.ofHom (ambientLocal_base s ψ rfl).symm
  rw [h₁] at h₀
  exact (IsPushout.of_left (h₁₁ := CommRingCat.ofHom φ) (h₁₂ := CommRingCat.ofHom ψ) h₀
    (congrArg CommRingCat.ofHom (ambientLocal_fibre s ψ rfl).symm) (ambient_isPushout s φ).flip).flip

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For `W → X_U` étale, `W ×_{Spec R} Spec D_n` "is
étale over `Z_n`". -/
theorem ambientLocal_etale (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) (hψ : ψ.Etale) :
    (ambientLocal s ψ h).Etale :=
  of_isPushout RingHom.Etale.isStableUnderBaseChange (ambientLocal_isPushout s ψ h) hψ

/-- The localization map is compatible with the reductions. -/
theorem ambientResidue_local (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) {p : D →+* R}
    (hs : p.comp s = RingHom.id R) :
    (ambientResidue p s φ₁ hs).comp (ambientLocal s ψ h) = ψ.comp (ambientResidue p s φ hs) := by
  refine ambient_hom_ext ?_ ?_
  · rw [RingHom.comp_assoc, ambientLocal_base, ambientResidue_base, RingHom.comp_assoc,
      ambientResidue_base, ← RingHom.comp_assoc, h]
  · rw [RingHom.comp_assoc, ambientLocal_fibre, ← RingHom.comp_assoc, ambientResidue_fibre,
      RingHom.comp_assoc, ambientResidue_fibre, RingHom.comp_id, RingHom.id_comp]

/-- The kernel of the reduction after localization is the extension of the kernel before it. -/
theorem ker_ambientResidue_local (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) {p : D →+* R}
    (hs : p.comp s = RingHom.id R) : RingHom.ker (ambientResidue p s φ₁ hs) =
      (RingHom.ker (ambientResidue p s φ hs)).map (ambientLocal s ψ h) := by
  rw [ker_ambientResidue, ker_ambientResidue, Ideal.map_map, ambientLocal_base]

/-- The identity induces the identity. -/
theorem ambientLocal_id (h : (RingHom.id S).comp φ = φ) :
    ambientLocal s (RingHom.id S) h = RingHom.id (AmbientRing s φ) :=
  ambient_hom_ext (ambientLocal_base s _ h) (ambientLocal_fibre s _ h)

/-- The localization maps compose strictly. -/
theorem ambientLocal_comp {S₂ : Type u} [CommRing S₂] {φ₂ : R →+* S₂} (ψ : S →+* S₁)
    (h : ψ.comp φ = φ₁) (ψ₁ : S₁ →+* S₂) (h₁ : ψ₁.comp φ₁ = φ₂) (h₂ : (ψ₁.comp ψ).comp φ = φ₂) :
    (ambientLocal s ψ₁ h₁).comp (ambientLocal s ψ h) = ambientLocal s (ψ₁.comp ψ) h₂ := by
  refine ambient_hom_ext ?_ ?_
  · rw [RingHom.comp_assoc, ambientLocal_base, ambientLocal_base, ambientLocal_base]
  · rw [RingHom.comp_assoc, ambientLocal_fibre, ← RingHom.comp_assoc, ambientLocal_fibre,
      ambientLocal_fibre, RingHom.comp_assoc]

end Etale

section EtaleDividedPowers

variable {D : DividedPowerRing.{u}} {R S S₁ : Type u} [CommRing R] [CommRing S] [CommRing S₁]
  (s : R →+* D) {φ : R →+* S} {φ₁ : R →+* S₁}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The localization map along `S → S₁` respects the
divided powers. -/
@[expose] def ambientLocalMap (hφ : φ.Flat) (hφ₁ : φ₁.Flat) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) :
    DPMorphism (ambient D s hφ).dividedPowers (ambient D s hφ₁).dividedPowers :=
  flatExtensionLift (ambientBase_flat s hφ) (ambientStructure D s hφ₁) (ambientLocal s ψ h)
    (ambientLocal_base s ψ h)

/-- The underlying ring map of `ambientLocalMap`. -/
theorem ambientLocalMap_toRingHom (hφ : φ.Flat) (hφ₁ : φ₁.Flat) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) :
    (ambientLocalMap (D := D) s hφ hφ₁ ψ h).toRingHom = ambientLocal s ψ h := by rfl

/-- The divided power ideal of the localization is the extension of the divided power ideal. -/
theorem ambientLocal_ideal (hφ : φ.Flat) (hφ₁ : φ₁.Flat) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) :
    (ambient D s hφ).ideal.map (ambientLocal s ψ h) = (ambient D s hφ₁).ideal :=
  (Ideal.map_map (ambientBase s φ) (ambientLocal s ψ h)).trans
    (congrArg (fun q => D.ideal.map q) (ambientLocal_base s ψ h))

end EtaleDividedPowers

/-! ### All étale algebras over the ambient algebra -/

section Model

/-- The quotient of an algebra by an extended ideal is a pushout. -/
theorem quotient_isPushout {Z S P : Type u} [CommRing Z] [CommRing S] [CommRing P] (π : Z →+* S)
    (hπ : Function.Surjective π) (b : Z →+* P) (ψ : S →+* P ⧸ (RingHom.ker π).map b)
    (hψ : ψ.comp π = (Ideal.Quotient.mk _).comp b) :
    IsPushout (CommRingCat.ofHom π) (CommRingCat.ofHom b) (CommRingCat.ofHom ψ)
      (CommRingCat.ofHom (Ideal.Quotient.mk ((RingHom.ker π).map b))) := by
  refine ⟨⟨congrArg CommRingCat.ofHom hψ⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (Ideal.Quotient.lift _ t.inr.hom ?_)) (fun t => ?_) (fun t => ?_)
    fun t m _ h => ?_⟩⟩
  · refine fun x hx => (Ideal.map_le_iff_le_comap.mpr fun z hz => ?_ :
      (RingHom.ker π).map b ≤ RingHom.ker t.inr.hom) hx
    exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom t.condition) z).symm.trans
      ((congrArg t.inl.hom hz).trans (map_zero t.inl.hom))
  · refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨z, rfl⟩ := hπ x
    exact (congrArg _ (RingHom.congr_fun hψ z)).trans
      (RingHom.congr_fun (congrArg CommRingCat.Hom.hom t.condition) z).symm
  · rfl
  · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (congrArg CommRingCat.Hom.hom h))

variable {R D S P : Type u} [CommRing R] [CommRing D] [CommRing S] [CommRing P] {p : D →+* R}
  (s : R →+* D) (φ : R →+* S)

/-- The reduction `S → P/(J P)` of an algebra `P` over the ambient algebra. -/
@[expose] def etaleReduction (hs : p.comp s = RingHom.id R) (b : AmbientRing s φ →+* P) :
    S →+* P ⧸ (RingHom.ker (ambientResidue p s φ hs)).map b :=
  ((Ideal.Quotient.mk _).comp b).comp (ambientFibre s φ)

/-- The reduction of `P` extends along `Z → S`. -/
theorem etaleReduction_comp (hs : p.comp s = RingHom.id R) (b : AmbientRing s φ →+* P) :
    (etaleReduction s φ hs b).comp (ambientResidue p s φ hs) = (Ideal.Quotient.mk _).comp b := by
  refine RingHom.ext fun z => Ideal.Quotient.eq.mpr ?_
  rw [← map_sub]
  refine Ideal.mem_map_of_mem b (RingHom.mem_ker.mpr ?_)
  rw [map_sub, sub_eq_zero]
  exact RingHom.congr_fun (ambientResidue_fibre p s φ hs) _

/-- The reduction of an étale algebra is étale. -/
theorem etaleReduction_etale (hs : p.comp s = RingHom.id R) (b : AmbientRing s φ →+* P)
    (hb : b.Etale) : (etaleReduction s φ hs b).Etale :=
  of_isPushout RingHom.Etale.isStableUnderBaseChange (quotient_isPushout _
    (ambientResidue_surjective p s φ hs) b _ (etaleReduction_comp s φ hs b)) hb

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Every étale chart on `Z_n` arises locally in this
way since `J_n` is nil." On affine charts: an étale algebra `P` over `Z = D ⊗_R S` is the ambient
algebra of its reduction `P/(J P)`, which is étale over `S`, by a unique isomorphism over `Z` which
induces the identity of `P/(J P)`. -/
theorem existsUnique_etaleModel (hs : p.comp s = RingHom.id R) (hn : RingHom.ker p ≤ nilradical D)
    (b : AmbientRing s φ →+* P) (hb : b.Etale) :
    ∃! e : AmbientRing s ((etaleReduction s φ hs b).comp φ) ≃+* P,
      e.toRingHom.comp (ambientLocal s (etaleReduction s φ hs b) rfl) = b ∧
        (Ideal.Quotient.mk _).comp e.toRingHom = ambientResidue p s _ hs := by
  have hN : RingHom.ker (ambientResidue p s φ hs) ≤ nilradical (AmbientRing s φ) :=
    (ker_ambientResidue p s φ hs).le.trans (map_le_nilradical hn _)
  exact RingHom.Etale.existsUnique_ringEquiv_of_isLocallyNilpotent
    (ambientLocal_etale s _ rfl (etaleReduction_etale s φ hs b hb)) hb (isLocallyNilpotent_of_le hN)
    (ambientResidue_surjective p s _ hs) Ideal.Quotient.mk_surjective
    (ker_ambientResidue_local s _ rfl hs) Ideal.mk_ker
    ((ambientResidue_local s _ rfl hs).trans (etaleReduction_comp s φ hs b))

/-- The form of `existsUnique_etaleModel` for a reduction `ρ : P → S₁` which is given in advance. -/
theorem existsUnique_etaleModel_of_reduction {S₁ : Type u} [CommRing S₁] {φ₁ : R →+* S₁}
    (hs : p.comp s = RingHom.id R) (hn : RingHom.ker p ≤ nilradical D) (b : AmbientRing s φ →+* P)
    (hb : b.Etale) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁) (hψ : ψ.Etale) (ρ : P →+* S₁)
    (hρ : Function.Surjective ρ) (hk : RingHom.ker ρ = (RingHom.ker (ambientResidue p s φ hs)).map b)
    (hc : ψ.comp (ambientResidue p s φ hs) = ρ.comp b) :
    ∃! e : AmbientRing s φ₁ ≃+* P,
      e.toRingHom.comp (ambientLocal s ψ h) = b ∧ ρ.comp e.toRingHom = ambientResidue p s φ₁ hs :=
  RingHom.Etale.existsUnique_ringEquiv_of_isLocallyNilpotent
    (ambientLocal_etale s ψ h hψ) hb
    (isLocallyNilpotent_of_le ((ker_ambientResidue p s φ hs).le.trans (map_le_nilradical hn _)))
    (ambientResidue_surjective p s _ hs) hρ (ker_ambientResidue_local s ψ h hs) hk
    ((ambientResidue_local s ψ h hs).trans hc)

end Model

end Masullo.PartII.Chapter3.EtaleMixed.SmoothLift
