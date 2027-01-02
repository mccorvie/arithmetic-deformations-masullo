module

public import Masullo.GeneralBases.Sec5
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# A basis for crystalline sections over a fixed affine PD base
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

/-- Paper: GB §6.1, pp. 30–31. An affine open over the PD base
contained in one of the chosen opens. -/
structure Window (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) where
  base : CrisBase A
  j : Spec (CommRingCat.of base.R) ⟶ X
  [isOpen : IsOpenImmersion j]
  over : j ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A base.R))
  sub : ∃ i, Set.range j ⊆ (U i : Set X)

attribute [instance] Window.isOpen

/-- Paper: GB Definition 6.1.1, p. 30. An affine PD thickening
of a window with its bounded compatible PD structure. -/
structure Object (g : X ⟶ Spec (CommRingCat.of A)) (U : ι → X.Opens) where
  window : Window g U
  thickening : Cris window.base

/-- A morphism of affine crystalline objects, with the closed part over X. -/
structure Arrow (P Q : Object g U) where
  ring : Q.thickening.B →ₐ[A] P.thickening.B
  closed : Q.window.base.R →ₐ[A] P.window.base.R
  pd : Q.thickening.B.dividedPowers.IsDPMorphism P.thickening.B.dividedPowers ring.toRingHom
  comm : P.thickening.augmentation.comp ring = closed.comp Q.thickening.augmentation
  over : Spec.map (CommRingCat.ofHom closed.toRingHom) ≫ Q.window.j = P.window.j

instance instObjectCategory : Category (Object g U) where
  Hom := Arrow
  id P := ⟨AlgHom.id _ _, AlgHom.id _ _, (DividedPowers.DPMorphism.id _).isDPMorphism, rfl, by
    change Spec.map (𝟙 _) ≫ _ = _
    rw [Spec.map_id, Category.id_comp]⟩
  comp f t := ⟨f.ring.comp t.ring, f.closed.comp t.closed, f.pd.comp _ t.pd, by
    rw [← AlgHom.comp_assoc, f.comm, AlgHom.comp_assoc, t.comm, ← AlgHom.comp_assoc], by
    change Spec.map (CommRingCat.ofHom t.closed.toRingHom ≫ CommRingCat.ofHom f.closed.toRingHom) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, t.over, f.over]⟩

theorem arrow_ext {P Q : Object g U} {f t : P ⟶ Q} (h : f.ring = t.ring) : f = t := by
  have h₁ : f.closed = t.closed := by
    apply AlgHom.toRingHom_injective
    apply congrArg CommRingCat.Hom.hom (a₁ := CommRingCat.ofHom f.closed.toRingHom)
      (a₂ := CommRingCat.ofHom t.closed.toRingHom)
    exact Spec.map_injective ((cancel_mono Q.window.j).mp (f.over.trans t.over.symm))
  cases f
  cases t
  congr

theorem range_le {P Q : Object g U} (f : P ⟶ Q) :
    Set.range P.window.j ⊆ Set.range Q.window.j := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, congrArg (fun e ↦ e.base x) f.over⟩

namespace Window

variable (W : Window g U)

/-- Forget the choice of an affine chart while retaining the actual open. -/
@[expose] def patch (P : AffineCris W.base) : Window g U where
  base := P.openBase
  j := Spec.map (CommRingCat.ofHom P.inclusion.toRingHom) ≫ W.j
  isOpen := by
    have := P.isOpen rfl
    infer_instance
  over := by
    rw [Category.assoc, W.over, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext P.inclusion.commutes))
  sub := by
    obtain ⟨i, hi⟩ := W.sub
    exact ⟨i, fun _ ⟨x, hx⟩ ↦ hi ⟨_, hx⟩⟩

/-- The closed morphism of a restriction commutes with its map into the scheme. -/
theorem over_patch {P Q : AffineCris W.base} (t : P ⟶ Q) :
    Spec.map (CommRingCat.ofHom t.closed.toRingHom) ≫ (W.patch Q).j = (W.patch P).j := by
  let q := CommRingCat.ofHom Q.inclusion.toRingHom
  let p := CommRingCat.ofHom P.inclusion.toRingHom
  let k := CommRingCat.ofHom t.closed.toRingHom
  have e : q ≫ k = p := congrArg (fun c : W.base.R →ₐ[A] P.openBase.R ↦
    CommRingCat.ofHom c.toRingHom) t.over
  change Spec.map k ≫ Spec.map q ≫ W.j = Spec.map p ≫ W.j
  rw [← Category.assoc, ← Spec.map_comp, e]

/-- The inclusion of the full crystalline site over this affine open. -/
@[expose] def embed : AffineCris W.base ⥤ Object g U where
  obj P := ⟨W.patch P, P.thickening⟩
  map {P Q} t := ⟨t.ring, t.closed, t.pd, t.comm, over_patch W t⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance instEmbedFaithful : W.embed.Faithful where
  map_injective {P Q _ _} h := AffineCris.Hom.ext
    (congrArg (fun t : W.embed.obj P ⟶ W.embed.obj Q ↦ t.ring) h)
    (congrArg (fun t : W.embed.obj P ⟶ W.embed.obj Q ↦ t.closed) h)

instance instEmbedFull : W.embed.Full where
  map_surjective {P Q} t := by
    refine ⟨⟨t.ring, t.closed, t.pd, t.comm, ?_⟩, rfl⟩
    apply AlgHom.toRingHom_injective
    suffices h : CommRingCat.ofHom (t.closed.comp Q.inclusion).toRingHom =
        CommRingCat.ofHom P.inclusion.toRingHom from congrArg CommRingCat.Hom.hom h
    apply Spec.map_injective
    apply (cancel_mono W.j).mp
    change Spec.map (CommRingCat.ofHom Q.inclusion.toRingHom ≫
      CommRingCat.ofHom t.closed.toRingHom) ≫ W.j = _
    rw [Spec.map_comp, Category.assoc]
    exact t.over

end Window

end Masullo.PartII.Chapter3.EtaleMixed.CrisRoof
