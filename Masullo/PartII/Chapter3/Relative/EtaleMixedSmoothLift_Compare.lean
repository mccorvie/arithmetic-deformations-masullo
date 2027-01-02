module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Ambient
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Two sections with the same reduction

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15675–15695).

The section `R → D` is a choice. Let `s` and `s₁` be two sections of `p : D → R` with nil kernel, and
let `S` be smooth over `R`. We compare the ambient algebras `D ⊗_{R,s} S` and `D ⊗_{R,s₁} S`.

* `bijective_of_unipotent`: an endomorphism of a `D`-algebra of finite type which is the identity
  modulo a nil ideal of `D` is bijective. No flatness and no nilpotence of the ideal is used.
* `exists_smoothLiftEquiv`: two smooth lifts of the same algebra along a nil ideal are isomorphic over
  `D`, by an isomorphism which induces the identity of the reduction.
* `SectionComparison`: these isomorphisms for two sections. They exist (`nonempty_sectionComparison`),
  respect the divided powers (`SectionComparison.dpMap`), and are unique if `S` is étale over `R`
  (`SectionComparison.eq_of_etale`).
* `SectionComparison.localize`: a comparison for `S` determines the one for every étale `S`-algebra,
  compatibly with composition. So on an affine `X_U` one choice gives an isomorphism of the
  two diagrams on all affine étale charts.

For `S` smooth and not étale the comparison is not unique, and for non-affine `X_U` the two lifts need
not be isomorphic. So the isomorphisms here are not maps for descent in `X_U`. Those are the maps
which are defined before a section is chosen.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SmoothLift

open CategoryTheory Crystalline DividedPowers SpecialDiagonal

universe u

/-! ### Unipotent endomorphisms -/

section Unipotent

variable {D Z : Type*} [CommRing D] [CommRing Z]

/-- An element of an extended ideal lies in the extension of a finitely generated subideal. -/
theorem exists_fg_mem_map (c : D →+* Z) {I : Ideal D} {x : Z} (hx : x ∈ I.map c) :
    ∃ K : Ideal D, K ≤ I ∧ K.FG ∧ x ∈ K.map c := by
  refine Submodule.span_induction (p := fun x _ => ∃ K : Ideal D, K ≤ I ∧ K.FG ∧ x ∈ K.map c)
    ?_ ⟨⊥, bot_le, Submodule.fg_bot, Submodule.zero_mem _⟩ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨Ideal.span {y}, (Ideal.span_singleton_le_iff_mem I).mpr hy, ⟨{y}, by simp⟩,
      Ideal.mem_map_of_mem c (Ideal.mem_span_singleton_self y)⟩
  · rintro a b _ _ ⟨K, hK, hf, ha⟩ ⟨K₁, hK₁, hf₁, hb⟩
    exact ⟨K ⊔ K₁, sup_le hK hK₁, Submodule.FG.sup hf hf₁, Ideal.add_mem _ (Ideal.map_mono le_sup_left ha)
      (Ideal.map_mono le_sup_right hb)⟩
  · rintro a b _ ⟨K, hK, hf, hb⟩
    exact ⟨K, hK, hf, Ideal.mul_mem_left _ a hb⟩

/-- Finitely many elements of an extended ideal lie in the extension of one finitely generated
subideal. -/
theorem exists_fg_forall_mem_map (c : D →+* Z) {I : Ideal D} (t : Finset Z)
    (ht : ∀ x ∈ t, x ∈ I.map c) : ∃ K : Ideal D, K ≤ I ∧ K.FG ∧ ∀ x ∈ t, x ∈ K.map c := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊥, bot_le, Submodule.fg_bot, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a t _ ih =>
    obtain ⟨K, hK, hf, h⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
    obtain ⟨K₁, hK₁, hf₁, h₁⟩ := exists_fg_mem_map c (ht a (Finset.mem_insert_self a t))
    refine ⟨K ⊔ K₁, sup_le hK hK₁, Submodule.FG.sup hf hf₁, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Ideal.map_mono le_sup_right h₁
    · exact Ideal.map_mono le_sup_left (h x hx)

private theorem sub_mem_step (c : D →+* Z) (K : Ideal D) (e : Z →+* Z) (he : e.comp c = c)
    (h : ∀ z, z - e z ∈ K.map c) (m : ℕ) {z : Z} (hz : z ∈ (K ^ m).map c) :
    z - e z ∈ (K ^ (m + 1)).map c := by
  refine Submodule.span_induction (p := fun z _ => z - e z ∈ (K ^ (m + 1)).map c) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, _, rfl⟩
    rw [show e (c y) = c y from RingHom.congr_fun he y, sub_self]
    exact Submodule.zero_mem _
  · rw [map_zero, sub_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  · intro a b hb ih
    have h₁ : a * b - e (a * b) = (a - e a) * b + e a * (b - e b) := by
      rw [map_mul]
      ring
    have h₂ : (a - e a) * b ∈ (K ^ (m + 1)).map c := by
      rw [pow_succ', Ideal.map_mul]
      exact Ideal.mul_mem_mul (h a) hb
    exact h₁ ▸ Ideal.add_mem _ h₂ (Ideal.mul_mem_left _ _ ih)

/-- An endomorphism of an algebra of finite type over `D` which is the identity modulo a nil ideal
of `D` is bijective. The ideal is not assumed to be nilpotent. -/
theorem bijective_of_unipotent (c : D →+* Z) (hc : c.FiniteType) {I : Ideal D}
    (hI : I ≤ nilradical D) (e : Z →+* Z) (he : e.comp c = c) (h : ∀ z, z - e z ∈ I.map c) :
    Function.Bijective e := by
  let : Algebra D Z := c.toAlgebra
  have : Algebra.FiniteType D Z := hc
  let e₀ : Z →ₐ[D] Z := { e with commutes' := RingHom.congr_fun he }
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := D) (A := Z)
  obtain ⟨K, hK, hf, hKt⟩ := exists_fg_forall_mem_map c (t.image fun x => x - e x) fun x hx => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact h y
  obtain ⟨n, hn⟩ := isNilpotent_of_fg (isLocallyNilpotent_of_le hI) hK hf
  have h₁ : (Ideal.Quotient.mkₐ D (K.map c)).comp e₀ = Ideal.Quotient.mkₐ D (K.map c) :=
    AlgHom.ext_of_adjoin_eq_top ht fun x hx =>
      (Ideal.Quotient.eq.mpr (hKt _ (Finset.mem_image_of_mem _ hx))).symm
  have h₂ (z : Z) : z - e z ∈ K.map c := Ideal.Quotient.eq.mp (AlgHom.congr_fun h₁ z).symm
  let N : Module.End D Z := 1 - e₀.toLinearMap
  have h₃ (m : ℕ) (z : Z) : (N ^ m) z ∈ (K ^ m).map c := by
    induction m with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
      exact Submodule.mem_top
    | succ m ih =>
      exact (congrArg (· ∈ (K ^ (m + 1)).map c) (LinearMap.congr_fun (pow_succ' N m) z)).mpr
        (sub_mem_step c K e he h₂ m ih)
  have h₄ : IsNilpotent N := ⟨n, LinearMap.ext fun z => by
    have := h₃ n z
    rwa [hn, Ideal.zero_eq_bot, Ideal.map_bot] at this⟩
  have h₅ := h₄.isUnit_one_sub
  rw [show 1 - N = e₀.toLinearMap from sub_sub_cancel _ _] at h₅
  exact (Module.End.isUnit_iff _).mp h₅

end Unipotent

/-! ### Smooth lifts along a nil ideal -/

section Lifts

variable {D Z Z₁ C : Type*} [CommRing D] [CommRing Z] [CommRing Z₁] [CommRing C]

/-- Two smooth lifts `Z`, `Z₁` of the same algebra `C` along a nil ideal `I` of `D` are isomorphic over `D`,
compatibly with the maps to `C`. -/
theorem exists_smoothLiftEquiv {b : D →+* Z} {b₁ : D →+* Z₁} (hb : b.Smooth) (hb₁ : b₁.Smooth)
    {I : Ideal D} (hI : I ≤ nilradical D) {q : Z →+* C} {q₁ : Z₁ →+* C}
    (hq : Function.Surjective q) (hq₁ : Function.Surjective q₁) (hk : RingHom.ker q = I.map b)
    (hk₁ : RingHom.ker q₁ = I.map b₁) (h : q.comp b = q₁.comp b₁) :
    ∃ e : Z ≃+* Z₁, e.toRingHom.comp b = b₁ ∧ q₁.comp e.toRingHom = q := by
  obtain ⟨f, hf, hfq⟩ := exists_nilLift hb b₁ q₁ hq₁ (hk₁.le.trans (map_le_nilradical hI b₁)) q h
  obtain ⟨g, hg, hgq⟩ := exists_nilLift hb₁ b q hq (hk.le.trans (map_le_nilradical hI b)) q₁ h.symm
  have h₁ : Function.Bijective (g.comp f) := by
    refine bijective_of_unipotent b (RingHom.FiniteType.of_finitePresentation hb.finitePresentation) hI _
      (by rw [RingHom.comp_assoc, hf, hg]) fun z => hk.le (RingHom.mem_ker.mpr ?_)
    rw [map_sub, sub_eq_zero]
    exact ((RingHom.congr_fun hgq (f z)).trans (RingHom.congr_fun hfq z)).symm
  have h₂ : Function.Bijective (f.comp g) := by
    refine bijective_of_unipotent b₁ (RingHom.FiniteType.of_finitePresentation hb₁.finitePresentation) hI _
      (by rw [RingHom.comp_assoc, hg, hf]) fun z => hk₁.le (RingHom.mem_ker.mpr ?_)
    rw [map_sub, sub_eq_zero]
    exact ((RingHom.congr_fun hfq (g z)).trans (RingHom.congr_fun hgq z)).symm
  exact ⟨RingEquiv.ofBijective f ⟨Function.Injective.of_comp (f := g) h₁.1,
    Function.Surjective.of_comp (g := g) h₂.2⟩, hf, hfq⟩

end Lifts

/-! ### Comparison of two sections -/

/-- An isomorphism of the ambient algebras of two sections `s`, `s₁` over `D` which induces the identity
of `S`. -/
@[ext] structure SectionComparison {R D S : Type u} [CommRing R] [CommRing D] [CommRing S]
    (p : D →+* R) (s s₁ : R →+* D) (φ : R →+* S) (hs : p.comp s = RingHom.id R)
    (hs₁ : p.comp s₁ = RingHom.id R) where
  equiv : AmbientRing s φ ≃+* AmbientRing s₁ φ
  base : equiv.toRingHom.comp (ambientBase s φ) = ambientBase s₁ φ
  residue : (ambientResidue p s₁ φ hs₁).comp equiv.toRingHom = ambientResidue p s φ hs

namespace SectionComparison

section Basic

variable {R D S : Type u} [CommRing R] [CommRing D] [CommRing S] {p : D →+* R} {s s₁ s₂ : R →+* D}
  {φ : R →+* S}

/-- The identity comparison. -/
@[expose] def refl (s : R →+* D) (φ : R →+* S) (hs : p.comp s = RingHom.id R) :
    SectionComparison p s s φ hs hs := ⟨RingEquiv.refl _, rfl, rfl⟩

/-- The inverse comparison. -/
@[expose] def symm {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) : SectionComparison p s₁ s φ hs₁ hs where
  equiv := e.equiv.symm
  base := RingHom.ext fun x => e.equiv.symm_apply_eq.mpr (RingHom.congr_fun e.base x).symm
  residue := RingHom.ext fun x => (RingHom.congr_fun e.residue (e.equiv.symm x)).symm.trans
    (congrArg (ambientResidue p s₁ φ hs₁) (e.equiv.apply_symm_apply x))

/-- The composite of two comparisons. -/
@[expose] def trans {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    {hs₂ : p.comp s₂ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (e₁ : SectionComparison p s₁ s₂ φ hs₁ hs₂) :
    SectionComparison p s s₂ φ hs hs₂ where
  equiv := e.equiv.trans e₁.equiv
  base := RingHom.ext fun x => (congrArg e₁.equiv (RingHom.congr_fun e.base x)).trans
    (RingHom.congr_fun e₁.base x)
  residue := RingHom.ext fun x => (RingHom.congr_fun e₁.residue (e.equiv x)).trans
    (RingHom.congr_fun e.residue x)

/-- Two comparisons agree if their maps of rings agree. -/
theorem ext_toRingHom {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    {e e₁ : SectionComparison p s s₁ φ hs hs₁}
    (h : e.equiv.toRingHom = e₁.equiv.toRingHom) : e = e₁ :=
  SectionComparison.ext (RingEquiv.ext (RingHom.congr_fun h))

/-- If `S` is étale over `R`, then there is exactly one comparison of two sections. -/
theorem eq_of_etale {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (hφ : φ.Etale) (hn : RingHom.ker p ≤ nilradical D)
    (e e₁ : SectionComparison p s s₁ φ hs hs₁) : e = e₁ :=
  ext_toRingHom (etaleLift_unique (ambientBase_etale s hφ) (ambientResidue p s₁ φ hs₁)
    ((ker_ambientResidue p s₁ φ hs₁).le.trans (map_le_nilradical hn _))
    (e.base.trans e₁.base.symm) (e.residue.trans e₁.residue.symm))

end Basic

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For a smooth `S` over `R` the ambient algebras of
any two sections are isomorphic over `D`, with the identity as reduction. For `S` not étale the
isomorphism is not unique. -/
theorem _root_.Masullo.PartII.Chapter3.EtaleMixed.SmoothLift.nonempty_sectionComparison
    {R D S : Type u} [CommRing R] [CommRing D] [CommRing S] {p : D →+* R} (s s₁ : R →+* D)
    {φ : R →+* S} (hφ : φ.Smooth) (hn : RingHom.ker p ≤ nilradical D)
    (hs : p.comp s = RingHom.id R) (hs₁ : p.comp s₁ = RingHom.id R) :
    Nonempty (SectionComparison p s s₁ φ hs hs₁) := by
  obtain ⟨e, h, h₁⟩ := exists_smoothLiftEquiv (ambientBase_smooth s hφ) (ambientBase_smooth s₁ hφ) hn
    (ambientResidue_surjective p s φ hs) (ambientResidue_surjective p s₁ φ hs₁)
    (ker_ambientResidue p s φ hs) (ker_ambientResidue p s₁ φ hs₁)
    ((ambientResidue_base p s φ hs).trans (ambientResidue_base p s₁ φ hs₁).symm)
  exact ⟨⟨e, h, h₁⟩⟩

section DividedPowers

variable {D : DividedPowerRing.{u}} {R S : Type u} [CommRing R] [CommRing S] {p : D →+* R}
  {s s₁ : R →+* D} {φ : R →+* S}

/-- Every comparison of two sections is a map of divided power rings. -/
@[expose] def dpMap {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (hφ : φ.Flat) :
    DPMorphism (ambient D s hφ).dividedPowers (ambient D s₁ hφ).dividedPowers :=
  flatExtensionLift (ambientBase_flat s hφ) (ambientStructure D s₁ hφ) e.equiv.toRingHom e.base

/-- The underlying ring map of `dpMap`. -/
theorem dpMap_toRingHom {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (hφ : φ.Flat) :
    (e.dpMap hφ).toRingHom = e.equiv.toRingHom := by rfl

end DividedPowers

/-! ### Étale localization of a comparison -/

section Localize

variable {R D S S₁ S₂ : Type u} [CommRing R] [CommRing D] [CommRing S] [CommRing S₁] [CommRing S₂]
  {p : D →+* R} {s s₁ s₂ : R →+* D} {φ : R →+* S} {φ₁ : R →+* S₁} {φ₂ : R →+* S₂}

/-- A comparison of two sections for `S` extends in exactly one way to every étale `S`-algebra `S₁`. -/
theorem existsUnique_localize {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (ψ : S →+* S₁)
    (h : ψ.comp φ = φ₁) (hψ : ψ.Etale) (hn : RingHom.ker p ≤ nilradical D) :
    ∃! e₁ : SectionComparison p s s₁ φ₁ hs hs₁,
      e₁.equiv.toRingHom.comp (ambientLocal s ψ h) = (ambientLocal s₁ ψ h).comp e.equiv.toRingHom := by
  have hN : RingHom.ker (ambientResidue p s φ hs) ≤ nilradical (AmbientRing s φ) :=
    (ker_ambientResidue p s φ hs).le.trans (map_le_nilradical hn _)
  have hE : ((ambientLocal s₁ ψ h).comp e.equiv.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.equiv.bijective)
      (ambientLocal_etale s₁ ψ h hψ)
  have hker : (RingHom.ker (ambientResidue p s φ hs)).map ((ambientLocal s₁ ψ h).comp
      e.equiv.toRingHom) = RingHom.ker (ambientResidue p s₁ φ₁ hs₁) := by
    rw [ker_ambientResidue, Ideal.map_map, RingHom.comp_assoc, e.base, ambientLocal_base,
      ker_ambientResidue]
  have hres : (ambientResidue p s φ₁ hs).comp (ambientLocal s ψ h) =
      (ambientResidue p s₁ φ₁ hs₁).comp ((ambientLocal s₁ ψ h).comp e.equiv.toRingHom) := by
    rw [ambientResidue_local, ← RingHom.comp_assoc, ambientResidue_local _ _ _ hs₁, RingHom.comp_assoc,
      e.residue]
  obtain ⟨f, ⟨hf, hr⟩, hu⟩ := RingHom.Etale.existsUnique_ringEquiv_of_isLocallyNilpotent
    (ambientLocal_etale s ψ h hψ) hE (isLocallyNilpotent_of_le hN)
    (ambientResidue_surjective p s φ₁ hs) (ambientResidue_surjective p s₁ φ₁ hs₁)
    (ker_ambientResidue_local s ψ h hs) hker.symm hres
  refine ⟨⟨f, ?_, hr⟩, hf, fun e₁ h₁ => SectionComparison.ext (hu e₁.equiv ⟨h₁, e₁.residue⟩)⟩
  have h₁ := congrArg (RingHom.comp · (ambientBase s φ)) hf
  rw [RingHom.comp_assoc, ambientLocal_base, RingHom.comp_assoc, e.base, ambientLocal_base] at h₁
  exact h₁

/-- The comparison for an étale `S`-algebra determined by a comparison for `S`. -/
def localize {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁)
    (hψ : ψ.Etale) (hn : RingHom.ker p ≤ nilradical D) : SectionComparison p s s₁ φ₁ hs hs₁ :=
  (e.existsUnique_localize ψ h hψ hn).choose

/-- The localized comparison commutes with the localization maps. -/
theorem localize_comp {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁)
    (hψ : ψ.Etale) (hn : RingHom.ker p ≤ nilradical D) :
    (e.localize ψ h hψ hn).equiv.toRingHom.comp (ambientLocal s ψ h) =
      (ambientLocal s₁ ψ h).comp e.equiv.toRingHom :=
  (e.existsUnique_localize ψ h hψ hn).choose_spec.1

/-- The localized comparison is determined by this square. -/
theorem eq_localize {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁)
    (hψ : ψ.Etale) (hn : RingHom.ker p ≤ nilradical D) {e₁ : SectionComparison p s s₁ φ₁ hs hs₁}
    (h₁ : e₁.equiv.toRingHom.comp (ambientLocal s ψ h) =
      (ambientLocal s₁ ψ h).comp e.equiv.toRingHom) : e₁ = e.localize ψ h hψ hn :=
  (e.existsUnique_localize ψ h hψ hn).choose_spec.2 e₁ h₁

/-- Localization of comparisons along the composite of two étale maps. So the localized comparisons
form a map of the diagrams of ambient algebras over all étale `S`-algebras. -/
theorem localize_localize {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁)
    (hψ : ψ.Etale) (hn : RingHom.ker p ≤ nilradical D) (ψ₁ : S₁ →+* S₂) (h₁ : ψ₁.comp φ₁ = φ₂)
    (hψ₁ : ψ₁.Etale) (h₂ : (ψ₁.comp ψ).comp φ = φ₂) (hψ₂ : (ψ₁.comp ψ).Etale) :
    (e.localize ψ h hψ hn).localize ψ₁ h₁ hψ₁ hn = e.localize (ψ₁.comp ψ) h₂ hψ₂ hn := by
  refine e.eq_localize _ h₂ hψ₂ hn ?_
  rw [← ambientLocal_comp s ψ h ψ₁ h₁ h₂, ← RingHom.comp_assoc, localize_comp, RingHom.comp_assoc,
    localize_comp, ← RingHom.comp_assoc, ambientLocal_comp s₁ ψ h ψ₁ h₁ h₂]

/-- Localization of comparisons is compatible with a third section. -/
theorem localize_trans {hs : p.comp s = RingHom.id R} {hs₁ : p.comp s₁ = RingHom.id R}
    {hs₂ : p.comp s₂ = RingHom.id R}
    (e : SectionComparison p s s₁ φ hs hs₁)
    (e' : SectionComparison p s₁ s₂ φ hs₁ hs₂) (ψ : S →+* S₁) (h : ψ.comp φ = φ₁)
    (hψ : ψ.Etale) (hn : RingHom.ker p ≤ nilradical D) :
    (e.localize ψ h hψ hn).trans (e'.localize ψ h hψ hn) = (e.trans e').localize ψ h hψ hn := by
  refine (e.trans e').eq_localize ψ h hψ hn (RingHom.ext fun x => ?_)
  exact (congrArg (e'.localize ψ h hψ hn).equiv (RingHom.congr_fun (e.localize_comp ψ h hψ hn) x)).trans
    (RingHom.congr_fun (e'.localize_comp ψ h hψ hn) (e.equiv x))

end Localize

end SectionComparison

end Masullo.PartII.Chapter3.EtaleMixed.SmoothLift
