module

public import Masullo.GeneralBases.Sec5
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.RingTheory.DividedPowers.Extension
import Mathlib.RingTheory.Localization.Ideal

/-!
# Covering sieves of an affine crystalline site
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CrisRoof

open CategoryTheory Limits Crystalline Opposite AlgebraicGeometry AffineCris
open scoped TensorProduct

universe u

variable {A : DividedPowerRing.{u}} {S : CrisBase A}

-- Localizing the source gives the pointwise criterion for covering.
-- This is the calculation from the private part of GeneralBases.Sec5.
open scoped Pointwise
variable {kind : AffineSiteKind}

private theorem hom_eq_of_ring_eq {X Y : AffineCris S kind} {f g : X ⟶ Y}
    (h : f.ring = g.ring) : f = g := by
  apply AffineCris.Hom.ext h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Y.thickening.surjective x
  exact (AlgHom.congr_fun f.comm y).symm.trans
    ((congrArg (fun k : Y.thickening.B →ₐ[A] X.thickening.B ↦ X.thickening.augmentation (k y))
      h).trans (AlgHom.congr_fun g.comm y))

private theorem compatible_localization {B : DividedPowerRing.{u}} [Algebra A B]
    (h : DividedPowerRing.IsCompatible A B (algebraMap A B)) (b : B) :
    DividedPowerRing.IsCompatible A
      (.of (Localization.Away b) _
        (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)))
      ((algebraMap B (Localization.Away b)).comp (algebraMap A B)) := by
  obtain ⟨δ, hA, hB⟩ := h
  let l := algebraMap B (Localization.Away b)
  let ε := δ.mapOfIsLocalization (.powers b) (Localization.Away b)
  have hε := δ.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  have hI : (B.ideal + A.ideal.map (algebraMap A B)).map l =
      B.ideal.map l + A.ideal.map (l.comp (algebraMap A B)) := by
    simp only [Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_map]
  have hE : ∃ γ : DividedPowers ((B.ideal + A.ideal.map (algebraMap A B)).map l),
      A.dividedPowers.IsDPMorphism γ (l.comp (algebraMap A B)) ∧
      (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
        γ (RingHom.id _) := by
    have hd := hε.comp _ hB
    have hh : (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
        ε (RingHom.id _) :=
      (B.dividedPowers.isDPMorphism_mapOfIsLocalization_iff (.powers b) _ ε _).mpr hd
    exact ⟨ε, hε.comp _ hA, hh⟩
  change ∃ γ : DividedPowers (B.ideal.map l + A.ideal.map (l.comp (algebraMap A B))),
    A.dividedPowers.IsDPMorphism γ (l.comp (algebraMap A B)) ∧
    (B.dividedPowers.mapOfIsLocalization (.powers b) (Localization.Away b)).IsDPMorphism
      γ (RingHom.id _)
  rw [← hI]
  exact hE

private theorem extends_localization {R : Type u} [CommRing R] [Algebra A R]
    (h : A.dividedPowers.Extends (algebraMap A R)) (r : R) :
    A.dividedPowers.Extends ((algebraMap R (Localization.Away r)).comp (algebraMap A R)) := by
  obtain ⟨δ, hδ⟩ := h
  have hm := δ.isDPMorphism_mapOfIsLocalization (.powers r) (Localization.Away r)
  have he := Ideal.map_map (I := A.ideal) (algebraMap A R) (algebraMap R (Localization.Away r))
  have hE : ∃ ε : DividedPowers ((A.ideal.map (algebraMap A R)).map
      (algebraMap R (Localization.Away r))),
      A.dividedPowers.IsDPMorphism ε
        ((algebraMap R (Localization.Away r)).comp (algebraMap A R)) :=
    ⟨_, hm.comp _ hδ⟩
  change ∃ ε : DividedPowers (A.ideal.map
      ((algebraMap R (Localization.Away r)).comp (algebraMap A R))),
    A.dividedPowers.IsDPMorphism ε
      ((algebraMap R (Localization.Away r)).comp (algebraMap A R))
  rw [← he]
  exact hE

private def localizationBase (X : AffineCris S kind) (b : X.thickening.B) : CrisBase A where
  R := Localization.Away (X.thickening.augmentation b)
  extends_pd := by
    rw [IsScalarTower.algebraMap_eq A X.openBase.R]
    exact extends_localization X.openBase.extends_pd _

private def localizationThickening (X : AffineCris S kind) (b : X.thickening.B) :
    Cris (localizationBase X b) := by
  let B := X.thickening.B
  let L := Localization.Away b
  let l := algebraMap B L
  let δ := B.dividedPowers.mapOfIsLocalization (.powers b) L
  let a := X.thickening.augmentation
  let aL : L →ₐ[A] Localization.Away (a b) := IsLocalization.Away.mapₐ _ _ a b
  refine {
    B := .of L _ δ
    compatible := ?_
    augmentation := aL
    surjective := ?_
    ker_eq := ?_
    bounded := ?_ }
  · exact compatible_localization X.thickening.compatible b
  · exact IsLocalization.Away.mapₐ_surjective_of_surjective (Aₚ := L)
      (Bₚ := Localization.Away (a b)) b X.thickening.surjective
  · have he := IsLocalization.ker_map (S := L) (Localization.Away (a b)) a.toRingHom
      (Submonoid.map_powers a.toRingHom b)
    exact he.trans (congrArg (Ideal.map l) X.thickening.ker_eq)
  · obtain ⟨m, n, hb⟩ := X.thickening.bounded
    have hd := B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) L
    refine ⟨m, n, ?_⟩
    have he := hd.map_pdFiltration_eq rfl n
    rw [← he, ← map_natCast l, ← Ideal.map_pointwise_smul, hb, Ideal.map_bot]

private def localizationObject (X : AffineCris S kind) (b : X.thickening.B) : AffineCris S kind where
  openBase := localizationBase X b
  inclusion := (IsScalarTower.toAlgHom A X.openBase.R
    (Localization.Away (X.thickening.augmentation b))).comp X.inclusion
  isOpen hk := by
    have := X.isOpen hk
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom
      ((algebraMap X.openBase.R (Localization.Away (X.thickening.augmentation b))).comp
        X.inclusion.toRingHom)))
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  thickening := localizationThickening X b

private def localizationArrow (X : AffineCris S kind) (b : X.thickening.B) :
    localizationObject X b ⟶ X where
  ring := IsScalarTower.toAlgHom A X.thickening.B (Localization.Away b)
  closed := IsScalarTower.toAlgHom A X.openBase.R (Localization.Away (X.thickening.augmentation b))
  pd := X.thickening.B.dividedPowers.isDPMorphism_mapOfIsLocalization (.powers b) (Localization.Away b)
  comm := by
    apply AlgHom.ext
    intro x
    let a := X.thickening.augmentation
    exact IsLocalization.map_eq (S := Localization.Away b)
      (Q := Localization.Away (a b)) (g := a.toRingHom)
      (M := .powers b) (T := .powers (a b))
      (by
        rintro _ ⟨n, rfl⟩
        exact ⟨n, (map_pow a.toRingHom b n).symm⟩) x
  over := rfl

private def ambientSpec (S : CrisBase A) (kind : AffineSiteKind) :
    AffineCris S kind ⥤ Scheme.{u} where
  obj X := Spec (CommRingCat.of X.thickening.B)
  map f := Spec.map (CommRingCat.ofHom f.ring.toRingHom)
  map_id _ := Spec.map_id _
  map_comp f g := Spec.map_comp (CommRingCat.ofHom g.ring.toRingHom) (CommRingCat.ofHom f.ring.toRingHom)

private theorem restriction_factor {X Y W : AffineCris S kind}
    (f : Y ⟶ X) (hf : IsRestriction f) (g : W ⟶ X)
    (hr : Set.range ((ambientSpec S kind).map g) ⊆ Set.range ((ambientSpec S kind).map f)) :
    ∃ k : W ⟶ Y, k ≫ f = g := by
  let F := ambientSpec S kind
  have hf' : IsOpenImmersion (F.map f) := hf.1
  let d : Spec (CommRingCat.of W.thickening.B) ⟶ Spec (CommRingCat.of Y.thickening.B) :=
    @IsOpenImmersion.lift _ _ _ (F.map f) (F.map g) hf' hr
  let k := (Spec.preimage d).hom
  have hk : k.comp f.ring.toRingHom = g.ring.toRingHom := by
    suffices he : CommRingCat.ofHom (k.comp f.ring.toRingHom) =
        CommRingCat.ofHom g.ring.toRingHom by exact congrArg CommRingCat.Hom.hom he
    apply Spec.map_injective
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (Spec.preimage d) ≫ F.map f = F.map g
    rw [Spec.map_preimage]
    exact @IsOpenImmersion.lift_fac _ _ _ (F.map f) (F.map g) hf' hr
  let φ : Y.thickening.B →ₐ[A] W.thickening.B :=
    { __ := k
      commutes' := fun a ↦ by
        rw [← f.ring.commutes a]
        exact (RingHom.congr_fun hk _).trans (g.ring.commutes a) }
  have hp : Y.thickening.B.dividedPowers.IsDPMorphism W.thickening.B.dividedPowers k :=
    DividedPowers.IsDPMorphism.of_comp _ _ _ _ _ hf.2.symm f.pd (hk.symm ▸ g.pd)
  let aY := Y.thickening.augmentation
  let aW := W.thickening.augmentation
  have hker : RingHom.ker aY.toRingHom ≤ RingHom.ker (aW.comp φ).toRingHom := by
    change RingHom.ker aY.toRingHom ≤ RingHom.ker (aW.toRingHom.comp k)
    rw [Y.thickening.ker_eq, ← RingHom.comap_ker, W.thickening.ker_eq]
    exact Ideal.map_le_iff_le_comap.mp hp.ideal_comp
  let c := aY.liftOfSurjective Y.thickening.surjective (aW.comp φ) hker
  have hc : c.comp aY = aW.comp φ := AlgHom.liftOfSurjective_comp _ _ _ _
  have he : c.comp f.closed = g.closed := by
    apply AlgHom.ext
    intro x
    obtain ⟨y, rfl⟩ := X.thickening.surjective x
    exact (congrArg c (AlgHom.congr_fun f.comm y).symm).trans
      ((AlgHom.congr_fun hc (f.ring y)).trans
        ((congrArg aW (RingHom.congr_fun hk y)).trans (AlgHom.congr_fun g.comm y)))
  have ho : c.comp Y.inclusion = W.inclusion := by
    rw [← f.over, ← AlgHom.comp_assoc, he, g.over]
  exact ⟨⟨φ, c, hp, hc.symm, ho⟩, hom_eq_of_ring_eq (AlgHom.toRingHom_injective hk)⟩

private theorem localization_ambient_open (X : AffineCris S kind) (b : X.thickening.B) :
    IsOpenImmersion ((ambientSpec S kind).map (localizationArrow X b)) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of X.thickening.B) b

private theorem localization_ambient_range (X : AffineCris S kind) (b : X.thickening.B) :
    Set.range ((ambientSpec S kind).map (localizationArrow X b)) =
      (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum X.thickening.B)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away b) b

private theorem exists_local_factor {X Y W : AffineCris S kind}
    (f : Y ⟶ X) (hf : IsRestriction f) (g : W ⟶ X)
    (x : (ambientSpec S kind).obj W)
    (hx : (ambientSpec S kind).map g x ∈ Set.range ((ambientSpec S kind).map f)) :
    ∃ (b : W.thickening.B) (k : localizationObject W b ⟶ Y),
      x ∈ Set.range ((ambientSpec S kind).map (localizationArrow W b)) ∧
      k ≫ f = localizationArrow W b ≫ g := by
  let F := ambientSpec S kind
  have hf' : IsOpenImmersion (F.map f) := hf.1
  have ho : IsOpen ((F.map g) ⁻¹' Set.range (F.map f)) :=
    (F.map f).isOpenEmbedding.isOpen_range.preimage (F.map g).continuous
  have hx' : x ∈ (F.map g) ⁻¹' Set.range (F.map f) := hx
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx' ho
  have hr := localization_ambient_range W b
  obtain ⟨k, hk⟩ := restriction_factor f hf (localizationArrow W b ≫ g) (by
    rw [Functor.map_comp]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hsub (hr ▸ Set.mem_range_self y))
  exact ⟨b, k, hr.symm ▸ hb, hk⟩

private theorem localization_restriction (X : AffineCris S) (a : X.thickening.B) :
    IsRestriction (localizationArrow X a) := ⟨localization_ambient_open _ _, rfl⟩

private theorem restriction_comp {U V W : AffineCris S} {f : U ⟶ V} {g : V ⟶ W}
    (hf : IsRestriction f) (hg : IsRestriction g) : IsRestriction (f ≫ g) := by
  have : IsOpenImmersion ((ambientSpec S .small).map f) := hf.1
  have : IsOpenImmersion ((ambientSpec S .small).map g) := hg.1
  constructor
  · change IsOpenImmersion ((ambientSpec S .small).map (f ≫ g))
    rw [Functor.map_comp]
    infer_instance
  · exact (Ideal.map_map _ _).symm.trans ((congrArg (Ideal.map f.ring.toRingHom) hg.2).trans hf.2)

/-- Covering by restrictions is already stable under pullback and transitivity. -/
private theorem covering_restrictions {X : AffineCris S} (s : Sieve X) :
    s ∈ zariski S .small X ↔ ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range ((ambientSpec S .small).map f) := by
  let J : GrothendieckTopology (AffineCris S) := {
    sieves X := {s | ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range ((ambientSpec S .small).map f)}
    top_mem' X := by
      intro p
      refine ⟨X, 𝟙 X, trivial, ⟨?_, ?_⟩, p, ?_⟩
      · change IsOpenImmersion (Spec.map (𝟙 _))
        infer_instance
      · exact Ideal.map_id _
      · rfl
    pullback_stable' := by
      intro X Y s g hs p
      obtain ⟨V, f, hsf, hf, hp⟩ := hs ((ambientSpec S .small).map g p)
      obtain ⟨a, k, ha, hk⟩ := exists_local_factor f hf g p hp
      have hsa : s (localizationArrow Y a ≫ g) := hk ▸ s.downward_closed hsf k
      exact ⟨_, localizationArrow Y a, hsa, localization_restriction _ _, ha⟩
    transitive' := by
      intro X s hs t ht p
      obtain ⟨Y, f, hsf, hf, y, rfl⟩ := hs p
      obtain ⟨Z, g, htg, hg, z, hz⟩ := ht hsf y
      exact ⟨Z, g ≫ f, htg, restriction_comp hg hf, z, congrArg ((ambientSpec S .small).map f) hz⟩ }
  constructor
  · intro hs
    exact (sInf_le (show J ∈ _ from fun _ _ hs ↦ hs) : zariski S ≤ J) X hs
  · intro hs
    apply (GrothendieckTopology.mem_sInf _ s).2
    intro J hJ
    exact hJ X s hs

/-- A covering sieve is characterized by affine ambient restrictions
covering every point. This will also test covers in each open chart. -/
theorem covers_iff {X : AffineCris S} (s : Sieve X) :
    s ∈ zariski S .small X ↔ ∀ p : PrimeSpectrum X.thickening.B, ∃ (Y : AffineCris S) (f : Y ⟶ X),
      s f ∧ IsRestriction f ∧ p ∈ Set.range (PrimeSpectrum.comap f.ring.toRingHom) :=
  covering_restrictions s

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
