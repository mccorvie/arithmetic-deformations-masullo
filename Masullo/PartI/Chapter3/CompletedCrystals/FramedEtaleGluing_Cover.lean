module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Tower
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Descent
import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Cover_Imports

/-! # The geometric affine Čech diagram in inherited coordinates -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII.Affine Masullo.ADII.Site
open Frame Lifting ListDescent
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Patch
variable {F : Frame}

theorem smooth {A B : CommRingCat.{0}} (p : A ⟶ B)
    (ha : smoothRings A) (hp : p.hom.Etale) : smoothRings B := by
  let := p.hom.toAlgebra
  have : Algebra.Smooth ℤ A := ha
  have : Algebra.Smooth A B := (Algebra.Etale.iff_formallyUnramified_and_smooth.mp hp).2
  exact Algebra.Smooth.comp ℤ A B

section
variable {I : Type} [Finite I] (X : I → Patch F)

@[expose] def familyMap : F.R.obj ⟶ CommRingCat.of (∀ i, (X i).ring.obj) :=
  CommRingCat.ofHom (RingHom.pi fun i => (X i).base.hom.hom)

theorem family_etale : (familyMap X).hom.Etale := by
  let B (i : I) := (X i).ring.obj
  let : ∀ i, Algebra F.R.obj (B i) := fun i => (X i).base.hom.hom.toAlgebra
  have : ∀ i, Algebra.Etale F.R.obj (B i) := fun i => (X i).etale
  exact (RingHom.etale_algebraMap (R := F.R.obj) (S := ∀ i, B i)).mpr inferInstance

/-- A finite disjoint union of affine étale patches with inherited parameters. -/
@[expose] def unionPatch : Patch F :=
  ⟨⟨_,smooth (familyMap X) F.R.property (family_etale X)⟩,
    ObjectProperty.homMk (familyMap X),family_etale X⟩

/-- Joint surjectivity on geometric spectra suffices for faithful flatness. -/
theorem union_ff (h : ∀ x : PrimeSpectrum F.R.obj,
    ∃ (i : I) (y : PrimeSpectrum (X i).ring.obj), PrimeSpectrum.comap (X i).base.hom.hom y = x) :
    (unionPatch X).base.hom.hom.FaithfullyFlat := by
  let B (i : I) := (X i).ring.obj
  let : ∀ i, Algebra F.R.obj (B i) := fun i => (X i).base.hom.hom.toAlgebra
  have : ∀ i, Algebra.Etale F.R.obj (B i) := fun i => (X i).etale
  refine (RingHom.faithfullyFlat_algebraMap_iff (R := F.R.obj) (S := ∀ i, B i)).mpr ?_
  apply Module.FaithfullyFlat.of_comap_surjective
  intro x
  obtain ⟨i,y,hy⟩ := h x
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i => ↥(B i)) i) y, hy⟩

end

section
variable (X Y : Patch F)

theorem pair_etale :
    (X.base.hom ≫ pushout.inl X.base.hom Y.base.hom).hom.Etale :=
  RingHom.Etale.stableUnderComposition _ _ X.etale
    ((RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.Etale.isStableUnderBaseChange).of_isPushout
        (IsPushout.of_hasPushout X.base.hom Y.base.hom) Y.etale)

/-- The geometric fibre product of two affine étale patches. -/
@[expose] def pair : Patch F :=
  let p := X.base.hom ≫ pushout.inl X.base.hom Y.base.hom
  ⟨⟨_,smooth p F.R.property (pair_etale X Y)⟩,ObjectProperty.homMk p,pair_etale X Y⟩

@[expose] def fst : X.ring ⟶ (X.pair Y).ring :=
  ObjectProperty.homMk (pushout.inl X.base.hom Y.base.hom)

@[expose] def snd : Y.ring ⟶ (X.pair Y).ring :=
  ObjectProperty.homMk (pushout.inr X.base.hom Y.base.hom)

theorem fst_over : X.base ≫ X.fst Y = (X.pair Y).base := rfl

theorem snd_over : Y.base ≫ X.snd Y = (X.pair Y).base :=
  ObjectProperty.hom_ext _ pushout.condition.symm

theorem pair_pushout : IsPushout X.base.hom Y.base.hom (X.fst Y).hom (X.snd Y).hom :=
  IsPushout.of_hasPushout _ _

/-- At each pair of precisions the Čech tensor product is represented
by the framed ring on the geometric overlap. -/
theorem pair_stage (t : Shape) :
    IsPushout (X.restrict.app t) (Y.restrict.app t)
      (stage (X.fst Y) (X.fst_over Y) t) (stage (X.snd Y) (X.snd_over Y) t) :=
  overlap _ _ (X.fst_over Y) (X.snd_over Y) (X.pair_pushout Y) t

end

section
variable (X : Patch F)
local notation "D" => X.pair X
local notation "T" => X.pair (D)
local notation "i" => X.fst X
local notation "j" => X.snd X
local notation "r" => X.fst (D)
local notation "m" => X.snd (D)

theorem triangle {u : X.ring ⟶ (D).ring} (h : X.base ≫ u = (D).base) :
    ∃ k : (D).ring ⟶ (T).ring, (D).base ≫ k = (T).base ∧
      (i) ≫ k = (r) ∧ (j) ≫ k = u ≫ (m) := by
  have w : X.base ≫ (r) = X.base ≫ u ≫ (m) := by
    rw [← Category.assoc, h, snd_over, fst_over]
  let a := X.pair_pushout X
  have e : X.base.hom ≫ (r).hom = X.base.hom ≫ (u ≫ (m)).hom :=
    congrArg (fun x => x.hom) w
  let k : (D).ring ⟶ (T).ring := ObjectProperty.homMk (a.desc _ _ e)
  have eq : (i) ≫ k = (r) := ObjectProperty.hom_ext _ (a.inl_desc _ _ e)
  exact ⟨k, by rw [← fst_over, Category.assoc, eq, fst_over], eq,
    ObjectProperty.hom_ext _ (a.inr_desc _ _ e)⟩

theorem compLevels {A B C : Patch F}
    (f : A.ring ⟶ B.ring) (w : A.base ≫ f = B.base)
    (g : B.ring ⟶ C.ring) (v : B.base ≫ g = C.base)
    (u : A.ring ⟶ C.ring) (h : A.base ≫ u = C.base) (e : f ≫ g = u) :
    levelMap (changeChart f w) ≫ levelMap (changeChart g v) = levelMap (changeChart u h) :=
  NatTrans.ext (funext fun x =>
    stage_comp f w g v u h e (x.unop.unop.1,x.unop.unop.2,x.unop.unop.2))

/-- The Čech diagram on the cofinal tower. The edges 01 and 02 are
constructed by the universal property of the geometric double. -/
@[expose] def nerve (h : X.base.hom.hom.FaithfullyFlat) :
    Cech (levels F) (levels X.frame) (levels (D).frame) (levels (T).frame) := by
  let a := X.triangle (X.fst_over X)
  let b := X.triangle (X.snd_over X)
  let i₀ := X.fst_over X
  let j₀ := X.snd_over X
  let m₀ := X.snd_over (D)
  let r₀ := X.fst_over (D)
  have ak := compLevels _ i₀ _ a.choose_spec.1 _ r₀ a.choose_spec.2.1
  have bl := compLevels _ i₀ _ b.choose_spec.1 _ r₀ b.choose_spec.2.1
  refine ⟨levelMap X.restrict,levelMap (changeChart _ i₀),levelMap (changeChart _ j₀),
    levelMap (changeChart _ a.choose_spec.1),levelMap (changeChart _ b.choose_spec.1),
    levelMap (changeChart _ m₀),?_,?_,?_,bl.trans ak.symm,?_,?_⟩
  · exact fun x => X.restrict_ff h (x.unop.unop.1,x.unop.unop.2,x.unop.unop.2)
  · exact fun x => X.pair_stage X (x.unop.unop.1,x.unop.unop.2,x.unop.unop.2)
  · intro x
    let t : Shape := (x.unop.unop.1,x.unop.unop.2,x.unop.unop.2)
    change IsPushout (X.restrict.app t) (X.restrict.app t ≫ stage _ i₀ t)
      (stage _ i₀ t ≫ stage _ a.choose_spec.1 t) (stage _ m₀ t)
    erw [restrict_comp, stage_comp _ i₀ _ a.choose_spec.1 _ r₀ a.choose_spec.2.1]
    exact X.pair_stage (D) t
  · have w : X.base ≫ (i) ≫ (m) = (T).base := by rw [← Category.assoc, i₀, m₀]
    exact (compLevels _ j₀ _ a.choose_spec.1 _ w a.choose_spec.2.2).trans
      (compLevels _ i₀ _ m₀ _ w rfl).symm
  · have w : X.base ≫ (j) ≫ (m) = (T).base := by rw [← Category.assoc, j₀, m₀]
    exact (compLevels _ j₀ _ b.choose_spec.1 _ w b.choose_spec.2.2).trans
      (compLevels _ j₀ _ m₀ _ w rfl).symm

end
end Patch
end Masullo.Complete.Crystals.FramedEtale
