module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_Members

/-!
# Naturality of the affine identifications

Paper: Complete Theorem II.3.8.2.1, p. 208. The diagram on spectra maps to the actual formal opens by an isomorphism, commuting with every restriction.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open Masullo.Foundations.PrismaticSite.SectionModels
open ProjectionBC ProjectionDescent Prismatic CrystallineTower.Finite
attribute [local instance] HasDerivedCategory.standard

universe u

variable (p : Nat.Primes) [Fact p.val.Prime]
variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : Normalization G)

local notation "𝐏" => completedBP p N
local notation "B" => CompletedBase G p
local notation "ρ" => Spec.map (CommRingCat.ofHom (completedResidue G p))
local notation "g" => pullback.snd f ρ
local notation "v" => pullback.fst f ρ
local notation "Z" => adamsOver p N f

/-- Forget the change of universe in the indexing category. -/
@[expose] def charts : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ ⥤ DiagonalChart f :=
  (opOpEquivalence (AsSmall.{u + 1} (DiagonalChart f))).functor ⋙ AsSmall.down

variable {f}
local notation "C" i:arg => CategoryTheory.Functor.obj (charts f) i
local notation "α" i:arg => Quiver.Hom.unop (NatTrans.app (augmentation p f N) i)

variable {i j k : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ}

/-- The members in the two affine descriptions are isomorphic. -/
@[expose] def asSpectrum (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) :
    adamsOver p N ((C i).affine.fromSpec ≫ f) ≅ ((targets p f N).obj i).unop :=
  spectrumIso p N (C i) ≪≫ (memberIso p f N (C i)).symm

theorem spectrum_inclusion (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) :
    (asSpectrum p N i).hom ≫ α i = adamsMap (C i).affine.fromSpec p N f := by
  have h : (memberIso p f N (C i)).hom ≫ adamsMap (C i).U.ι p N f = α i :=
    memberIso_inclusion p f N (C i)
  refine (Category.assoc (spectrumIso p N (C i)).hom (memberIso p f N (C i)).inv (α i)).trans ?_
  have e := (congrArg ((memberIso p f N (C i)).inv ≫ ·) h.symm).trans
    (Iso.inv_hom_id_assoc (memberIso p f N (C i)) _)
  exact (congrArg ((spectrumIso p N (C i)).hom ≫ ·) e).trans (spectrumIso_inclusion p N (C i))

private theorem mono_open {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) (U : Y.Opens) :
    Mono (((completionChart (P := P) q).obj U).hom) where
  right_cancellation a b h := by
    refine PadicFormalTarget.Hom.ext (funext fun n => ?_)
    have : IsOpenImmersion (openInclusion (P := P) q U).left :=
      inferInstanceAs (IsOpenImmersion U.ι)
    have := completion_openImmersion (openInclusion (P := P) q U) n
    exact (cancel_mono (((schemeCompletion P).map (openInclusion q U)).app n)).mp
      (congrArg (fun k => PadicFormalTarget.Hom.app k n) h)

theorem mono_augmentation (i : (AsSmall.{u + 1} (DiagonalChart f))ᵒᵖᵒᵖ) : Mono (α i) :=
  mono_open (P := 𝐏) g (v ⁻¹ᵁ (C i).U)

theorem augmentation_natural (a : i ⟶ j) :
    ((targets p f N).map a).unop ≫ α i = α j := by
  have e := congrArg Quiver.Hom.unop ((augmentation p f N).naturality a)
  exact e.symm.trans (Category.comp_id _)

variable [Smooth f]

theorem asSpectrum_natural (a : i ⟶ j) :
    move p N ((charts f).map a) ≫ (asSpectrum p N i).hom =
      (asSpectrum p N j).hom ≫ ((targets p f N).map a).unop := by
  have := mono_augmentation p N i
  apply (cancel_mono (α i)).mp
  rw [Category.assoc, Category.assoc, augmentation_natural,
    spectrum_inclusion, spectrum_inclusion, move_inclusion]

end Masullo.ADIV.PrimeComparison.MarkedDescent
