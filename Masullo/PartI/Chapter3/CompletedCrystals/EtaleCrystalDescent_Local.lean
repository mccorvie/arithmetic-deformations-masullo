module
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalPullback
public import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalBridge

/-! # Principal opens and local evaluation on a smooth affine test -/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
open TestPull MonoidalCategory

open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Site (Frame)
namespace EtaleDescent

section
variable {Y : SmSch} (U : Test Y)

/-- A principal localization of a smooth ring is again smooth. -/
theorem smoothLoc {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (h : Algebra.Smooth ℤ A) (r : A) [IsLocalization.Away r B] :
    smoothRings (CommRingCat.of B) := by
  have : Algebra.Smooth A B := Algebra.Smooth.of_isLocalization_Away r
  exact Algebra.Smooth.comp ℤ A B

/-- The smooth affine ring of a principal open in a test. -/
@[expose] def away (r : U.pres.ring.obj) : Sm :=
  ⟨CommRingCat.of (Localization.Away r),
    smoothLoc (B := Localization.Away r) U.pres.ring.property r⟩

/-- The localization homomorphism defining the open in the test. -/
@[expose] def loc (r : U.pres.ring.obj) : U.pres.ring ⟶ away U r :=
  ObjectProperty.homMk (CommRingCat.ofHom (algebraMap _ (Localization.Away r)))

/-- Factorization of the specified principal open through an affine
open of the target, retaining the map on coordinate rings. -/
structure Piece (r : U.pres.ring.obj) where
  chart : Y.obj.AffineEtale
  embedding : IsOpenImmersion chart.hom
  base : (Descent.chartRings Y).obj (op chart) ⟶ away U r
  over : Spec.map base.hom ≫ chart.hom = Spec.map (loc U r).hom ≫ U.into

private theorem neighborhood (x : PrimeSpectrum U.pres.ring.obj) :
    ∃ r : U.pres.ring.obj, x ∈ PrimeSpectrum.basicOpen r ∧ Nonempty (Piece U r) := by
  obtain ⟨R, v, hv, hx, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show U.into x ∈ (⊤ : Y.obj.Opens) from trivial)
  let W := U.into ⁻¹ᵁ v.opensRange
  obtain ⟨_, ⟨r, rfl⟩, hxr, hr⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ W from hx) W.isOpen
  let g := Spec.map (loc U r).hom
  have hg : Set.range g = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum U.pres.ring.obj)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  have hs : Set.range (g ≫ U.into) ⊆ Set.range v := by
    rintro _ ⟨z, rfl⟩
    apply hr
    exact Set.ext_iff.mp hg (g z) |>.mp ⟨z, rfl⟩
  let w := IsOpenImmersion.lift v (g ≫ U.into) hs
  refine ⟨r, hxr, ⟨⟨Scheme.AffineEtale.mk v, hv, ObjectProperty.homMk (Spec.preimage w), ?_⟩⟩⟩
  change Spec.map (Spec.preimage w) ≫ v = g ≫ U.into
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

/-- Paper: Complete Proposition I.3.4.3.1, p. 98. On an arbitrary
smooth affine test, choose a finite covering by principal opens each
of which maps into an affine open of the target. -/
theorem principalCover : ∃ s : Finset U.pres.ring.obj,
    Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧ ∀ r ∈ s, Nonempty (Piece U r) := by
  let t := {r | Nonempty (Piece U r)}
  have h : Ideal.span t = ⊤ := by
    rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff']
    refine top_unique fun x _ => ?_
    obtain ⟨r, hx, hr⟩ := neighborhood U x
    exact (le_iSup₂ (f := fun r (_ : r ∈ t) => PrimeSpectrum.basicOpen r) r hr) hx
  obtain ⟨s, hs, e⟩ := (Ideal.span_eq_top_iff_finite t).mp h
  exact ⟨s, e, fun _ hr => hs hr⟩

end

section
open Presented
variable (P Q : Presented) (f : P.ring ⟶ Q.ring)

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. Evaluate on the
source list and use scalar extension to the specified test list. -/
@[expose] def localEval :
    HatCrys (smoothSpec.obj (op P.ring)) ⥤ Strat (forgetAlg (DV Q.ring Q.list)) :=
  evalList P.ring P.list ⋙ pullLists P Q f

/-- Comparison with the direct substitution for maps preserving the lists. -/
def localEval_compatible (g : P ⟶ Q) :
    localEval P Q g.base ≅ evalList P.ring P.list ⋙ bc (substLimit g) :=
  Functor.isoWhiskerLeft _ (pullLists_compatible P Q g)

/-- Transition to a further test, without any compatibility requirement
on the lists of the three affines. -/
def localEval_comp (T : Presented) (g : Q.ring ⟶ T.ring) :
    localEval P Q f ⋙ pullLists Q T g ≅ localEval P T (f ≫ g) :=
  Functor.associator (evalList P.ring P.list) (pullLists P Q f) (pullLists Q T g) ≪≫
    Functor.isoWhiskerLeft (evalList P.ring P.list) (pullListsComp P Q f T g)

/-- Enlarge the generating set of the receiving affine. -/
def localEval_enlarge {V : generatingSets Q.ring.obj} (h : Q.list ≤ V) :
    localEval P Q f ⋙ bc (u (enlargeMap Q.ring h)) ≅ localEval P ⟨Q.ring, V⟩ f := by
  let T : Presented := ⟨Q.ring, V⟩
  let g : Q ⟶ T := ⟨𝟙 _, fun _ hx => h hx⟩
  have w : pullLists Q T (𝟙 _) ≅ bc (u (enlargeMap Q.ring h)) :=
    pullLists_compatible Q T g ≪≫ eqToIso (congrArg bc (substLimit_enlarge Q.ring h))
  exact Functor.isoWhiskerLeft (localEval P Q f) w.symm ≪≫
    localEval_comp P Q f T (𝟙 _) ≪≫ eqToIso (congrArg (localEval P T) (Category.comp_id _))

/-- Enlarge the generating set on which the crystal was first evaluated. -/
def localEval_source {V : generatingSets P.ring.obj} (h : P.list ≤ V) :
    localEval ⟨P.ring, V⟩ Q f ≅ localEval P Q f := by
  let T : Presented := ⟨P.ring, V⟩
  let g : P ⟶ T := ⟨𝟙 _, fun _ hx => h hx⟩
  have w : localEval P T (𝟙 _) ≅ evalList P.ring V :=
    localEval_compatible P T g ≪≫
      Functor.isoWhiskerLeft _ (eqToIso (congrArg bc (substLimit_enlarge P.ring h))) ≪≫
      evalList_bc P.ring h
  exact Functor.isoWhiskerRight w.symm (pullLists T Q f) ≪≫
    localEval_comp P T (𝟙 _) Q f ≪≫ eqToIso (congrArg (localEval P Q) (Category.id_comp _))

end
section
variable (F : Frame) {B : Sm} (f : F.R ⟶ B)

/-- Pull the given parameters back along the étale homomorphism. -/
@[expose] def inherited (hf : f.hom.hom.Etale) : Frame :=
  ⟨B, F.dim, f.hom.hom.comp F.coord,
    RingHom.Etale.stableUnderComposition _ _ F.etale hf⟩

/-- The receiving list already contains the inherited coordinates if
it contains the images of the original list. -/
theorem inherited_coords (hf : f.hom.hom.Etale)
    {V : generatingSets F.R.obj} (hV : HasCoords F V) {W : generatingSets B.obj}
    (h : ∀ x ∈ V.val, f.hom x ∈ W.val) : HasCoords (inherited F f hf) W :=
  fun i => h _ (hV i)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 97. Restrict to the test
and evaluate in the inherited frame. -/
@[expose] def localFrame (hf : f.hom.hom.Etale) (V : generatingSets F.R.obj)
    (W : generatingSets B.obj) (hW : HasCoords (inherited F f hf) W) :
    HatCrys (smoothSpec.obj (op F.R)) ⥤ (inherited F f hf).Connection :=
  localEval ⟨F.R, V⟩ ⟨B, W⟩ f ⋙ (framedListEquiv (inherited F f hf) W hW).functor

/-- Independence of the generating set used for the inherited frame. -/
def localFrame_enlarge (hf : f.hom.hom.Etale) (V : generatingSets F.R.obj)
    {W T : generatingSets B.obj} (h : W ≤ T) (hW : HasCoords (inherited F f hf) W)
    (hT : HasCoords (inherited F f hf) T) :
    localFrame F f hf V W hW ≅ localFrame F f hf V T hT :=
  Functor.isoWhiskerLeft (localEval ⟨F.R, V⟩ ⟨B, W⟩ f)
    (framedListEquiv_enlarge (inherited F f hf) h hW hT).symm ≪≫
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight (localEval_enlarge ⟨F.R, V⟩ ⟨B, W⟩ f h)
    (framedListEquiv (inherited F f hf) T hT).functor

end
end EtaleDescent
end Masullo.Complete.Crystals
