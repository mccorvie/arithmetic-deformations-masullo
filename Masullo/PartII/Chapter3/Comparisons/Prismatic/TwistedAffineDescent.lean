module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Charts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.AffineFrobenius
import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Smooth
import Masullo.Foundations.PrismaticSite.TestCompleteness
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd

/-!
# Descent for the Frobenius twist along affine open subsets (II.3.8.2.1 c8, target side)

Complete, Theorem II.3.8.2.1, p. 208 (TeX 17226–17261).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, §§4–5, in particular Construction 4.4.

For an arbitrary smooth `g : Z ⟶ Spec (S / p)`, `twistedDescent` identifies derived sections on the
whole twist `Z^(1)` with the derived limit of the derived sections on the twists `U^(1)`.
Here `U` runs through the affine open subsets of `Z` (`twistedAffineDescent`), or through any
family of open subsets satisfying `IsLocallyDirected`. No quasi-compactness, separation, or
stability of the family under intersections is assumed.

The subsets `U^(1)` need not form a basis of `Z^(1)`, and this is not used. What is used is that the
`U` cover `Z` and that near each point of `U ∩ V` there is a third member contained in both.
This passes to `Z^(1)` by inverse images along `Z^(1) ⟶ Z`. It makes the stalks along the family
filtered colimits. Hence an injective étale sheaf on `Z^(1)` restricts to an injective diagram
(`TwistedAffineDescent_Injective`), and its limit is the module of sections on `Z^(1)`.

* `twistedDescent_projection`: the marked projections are the pullback maps.
* `affinePhi_projection`, `affinePhi_unique`: for affine `Z` the comparison given by the affine
  isomorphisms (II.3.8.2.4) on the members `U` is the isomorphism `affinePhi` for `Z` itself.
* `globalize`: an isomorphism of diagrams with target `U ↦ RΓ_Δ(U^(1) / S)` gives a global one.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.OpenDescent
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

/-- An open subscheme of a smooth scheme is smooth. -/
instance instSmoothOpenRestriction {Y Z : Scheme.{u}} (g : Z ⟶ Y) [Smooth g] (U : Z.Opens) :
    Smooth (U.ι ≫ g) := inferInstance

section Family

variable {l : ℕ} [Fact l.Prime] {T : Type u} [CommRing T] [DeltaRing l T]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Frobenius `φ_S` of the crystalline prism
`(S, (p))`. -/
@[expose] def twistEnd (P : Prism l T) (hc : P.IsCrystalline) : cbase P hc ⟶ cbase P hc :=
  crysEnd (cbase P hc) ((cbase P hc).obj.prism.isCrystalline_iff.mpr rfl)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The Frobenius twists of the open subschemes,
as a diagram of formal targets. -/
@[expose] def openTwist (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)}))) :
    Z.Opens ⥤ PadicFormalTarget (cbase P hc) :=
  openOver (P := cbase P hc) g ⋙ targetFunctor (twistEnd P hc)

/-- The members of the diagram are the Frobenius twists of the open subschemes. -/
theorem openTwist_obj (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)}))) (U : Z.Opens) :
    (openTwist P hc g).obj U = twistedOver P hc (U.ι ≫ g) := by rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The map from the Frobenius twist of an open
subscheme to the twist of the whole scheme. -/
@[expose] def twistedRestriction (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)}))) (U : Z.Opens) :
    twistedOver P hc (U.ι ≫ g) ⟶ twistedOver P hc g :=
  (targetFunctor (twistEnd P hc)).map (openInclusion (P := cbase P hc) g U)

/-- The target diagram `U ↦ U^(1)` attached to a family of open subsets. -/
@[expose] def twistedDiagram (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) :
    Dᵒᵖ ⥤ (PadicFormalTarget (cbase P hc))ᵒᵖ :=
  (O ⋙ openTwist P hc g).op

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The restriction maps from the whole twist to the
members of the diagram. -/
@[expose] def twistedCone (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) :
    (Functor.const Dᵒᵖ).obj (op (twistedOver P hc g)) ⟶ twistedDiagram P hc g O :=
  chartCone (cbase P hc) (twistedOver P hc g) (O ⋙ openChart (twistEnd P hc) g)

/-- The components of the cone are the restriction maps. -/
theorem twistedCone_app (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) (d : D) :
    ((twistedCone P hc g O).app (op d)).unop = twistedRestriction P hc g (O.obj d) := by rfl

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The derived limit of the relative prismatic
cohomology of the twists of a family of opens. -/
@[expose] def twistedLimit (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) :
    DerivedCategory (ModuleCat.{u + 1} (cbase P hc).obj.carrier) :=
  Plus.ι.obj ((diagramRlim (cbase P hc).obj.carrier Dᵒᵖ).obj
    (sectionDiagram (cbase P hc) (twistedDiagram P hc g O)))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The marked projection of the derived limit onto
the cohomology of one twist. -/
@[expose] def twistedProjection (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) (d : D) :
    twistedLimit P hc g O ⟶ RGammaDelta (cbase P hc) (twistedOver P hc ((O.obj d).ι ≫ g)) :=
  rlimAt (cbase P hc) (twistedDiagram P hc g O) (op d)

/-- The Frobenius twist of an arbitrary smooth scheme over `S / p` is a smooth formal target. -/
theorem twistedOver_smooth (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)}))) [Smooth g] :
    SmoothPadic (cbase P hc) (twistedOver P hc g) :=
  @targetFunctor_smooth l _ (cbase P hc) (cbase P hc) (twistEnd P hc)
    ((cbase P hc).obj.prism.isCrystalline_iff.mpr rfl) Z g (inferInstance : Smooth g)

/-- The canonical map to the derived limit over a locally directed family is invertible. -/
theorem isIso_twisted (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) [Smooth g] (h : IsLocallyDirected O) :
    IsIso (toRlim (cbase P hc) (twistedDiagram P hc g O) (twistedOver P hc g)
      (twistedCone P hc g O)) :=
  isIso_toRlim (cbase P hc) (twistedOver P hc g) (O ⋙ openChart (twistEnd P hc) g)
    (twistedOver_smooth P hc g) (isLocalFamily_openChart (twistEnd P hc) g h)
    (injective_openChart (twistEnd P hc) g h)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208; BS Construction 4.4, p. 37. For an
arbitrary smooth scheme `Z` over `S / p`, relative prismatic cohomology of `Z^(1)` is the derived
limit of that of the twists of a locally directed family of open subsets of `Z`.
Deviation (generality): any locally directed family is allowed. The affine open subsets are the case
`twistedAffineDescent`. -/
def twistedDescent (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) [Smooth g] (h : IsLocallyDirected O) :
    RGammaDelta (cbase P hc) (twistedOver P hc g) ≅ twistedLimit P hc g O :=
  @asIso _ _ _ _ (toRlim (cbase P hc) (twistedDiagram P hc g O) (twistedOver P hc g)
    (twistedCone P hc g O)) (isIso_twisted P hc g O h)

/-- The descent isomorphism is the canonical map assembled from the pullbacks. -/
theorem twistedDescent_hom (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) [Smooth g] (h : IsLocallyDirected O) :
    (twistedDescent P hc g O h).hom = toRlim (cbase P hc) (twistedDiagram P hc g O)
      (twistedOver P hc g) (twistedCone P hc g O) := by rfl

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. Each marked projection of the descent
isomorphism is the pullback to the corresponding twist. -/
theorem twistedDescent_projection (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) [Smooth g] (h : IsLocallyDirected O)
    (d : D) :
    (twistedDescent P hc g O h).hom ≫ twistedProjection P hc g O d =
      deltaPullback (cbase P hc) (twistedRestriction P hc g (O.obj d)) :=
  toRlim_at (cbase P hc) (twistedDiagram P hc g O) (twistedOver P hc g)
    (twistedCone P hc g O) (op d)

/-- The projections commute with restriction between members of the family. -/
theorem twistedProjection_transition (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) {d e : D} (i : d ⟶ e) :
    twistedProjection P hc g O e ≫
        deltaPullback (cbase P hc) ((openTwist P hc g).map (O.map i)) =
      twistedProjection P hc g O d :=
  rlimAt_transition (cbase P hc) (twistedDiagram P hc g O) i.op

/-- The projection to a member equal to the whole scheme is an isomorphism. -/
theorem twistedProjection_top_isIso (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) [Smooth g] (h : IsLocallyDirected O)
    (d : D) (hd : O.obj d = ⊤) : IsIso (twistedProjection P hc g O d) := by
  have hr : IsIso (openInclusion (P := cbase P hc) g (O.obj d)) := by
    have : IsIso (openInclusion (P := cbase P hc) g (O.obj d)).left := by
      change IsIso (O.obj d).ι
      rw [hd]
      exact inferInstanceAs (IsIso Z.topIso.hom)
    have : IsIso ((Over.forget _).map (openInclusion (P := cbase P hc) g (O.obj d))) := this
    exact isIso_of_reflects_iso _ (Over.forget _)
  have hp : IsIso (deltaPullback (cbase P hc) (twistedRestriction P hc g (O.obj d))) :=
    inferInstanceAs (IsIso ((deltaFunctor (cbase P hc)).map
      ((targetFunctor (twistEnd P hc)).map (openInclusion (P := cbase P hc) g (O.obj d))).op))
  rw [← twistedDescent_projection P hc g O h d] at hp
  exact (isIso_comp_left_iff (twistedDescent P hc g O h).hom _).mp hp

end Family

section AffineOpens

/-- The poset of affine open subsets of a scheme, in the universe of the section diagrams. -/
@[expose] def AffineOpenIndex (Z : Scheme.{u}) : Type (u + 1) := AsSmall.{u + 1} Z.affineOpens

instance instSmallCategoryAffineOpenIndex (Z : Scheme.{u}) : SmallCategory (AffineOpenIndex Z) :=
  inferInstanceAs (SmallCategory (AsSmall.{u + 1} Z.affineOpens))

/-- An affine open subset as an index. -/
@[expose] def affineOpenIndex {Z : Scheme.{u}} (U : Z.affineOpens) : AffineOpenIndex Z :=
  AsSmall.up.obj U

/-- The inclusion of affine open subsets into all open subsets. -/
@[expose] def affineFamily (Z : Scheme.{u}) : AffineOpenIndex Z ⥤ Z.Opens :=
  AsSmall.down ⋙ (Subtype.val_monotone (p := (· ∈ Z.affineOpens))).functor

/-- The member of the family at an affine open subset. -/
theorem affineFamily_obj {Z : Scheme.{u}} (U : Z.affineOpens) :
    (affineFamily Z).obj (affineOpenIndex U) = U.val := by rfl

variable {Y Z : Scheme.{u}}

/-- The affine open subsets of a scheme, pulled back along any morphism. -/
@[expose] def pulledFamily (h : Y ⟶ Z) : AffineOpenIndex Z ⥤ Y.Opens :=
  affineFamily Z ⋙ TopologicalSpace.Opens.map h.base

/-- Inverse images of affine open subsets cover, and are refined by third members near each point
of an intersection. They need not form a basis of the source. -/
theorem pulledFamily_directed (h : Y ⟶ Z) : IsLocallyDirected (pulledFamily h) where
  thin f g := ULift.ext (Subsingleton.elim _ _)
  cover y := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (h y)) isOpen_univ
    exact ⟨affineOpenIndex ⟨U, hU⟩, hy⟩
  refine y d e hd he := by
    let U := (affineFamily Z).obj d
    let V := (affineFamily Z).obj e
    obtain ⟨_, ⟨W, hW, rfl⟩, hy, hs⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
      (show h y ∈ (U : Set Z) ∩ (V : Set Z) from ⟨hd, he⟩) (U.isOpen.inter V.isOpen)
    exact ⟨affineOpenIndex ⟨W, hW⟩, ⟨homOfLE fun _ hx => (hs hx).1⟩,
      ⟨homOfLE fun _ hx => (hs hx).2⟩, hy⟩

/-- The affine open subsets of an arbitrary scheme are locally directed. Intersections need not be
affine, nor quasi-compact. -/
theorem affineFamily_directed (Z : Scheme.{u}) : IsLocallyDirected (affineFamily Z) :=
  pulledFamily_directed (𝟙 Z)

end AffineOpens

section AffineDescent

variable {l : ℕ} [Fact l.Prime] {T : Type u} [CommRing T] [DeltaRing l T]

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208; BS Construction 4.4, p. 37. For an
arbitrary smooth scheme `Z` over `S / p`, relative prismatic cohomology of `Z^(1)` is the derived
limit of that of the twists `U^(1)` of all affine open subsets `U` of `Z`. -/
def twistedAffineDescent (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)}))) [Smooth g] :
    RGammaDelta (cbase P hc) (twistedOver P hc g) ≅ twistedLimit P hc g (affineFamily Z) :=
  twistedDescent P hc g (affineFamily Z) (affineFamily_directed Z)

/-- The marked projection onto the cohomology of the twist of an affine open subset. -/
@[expose] def affineProjection (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    (U : Z.affineOpens) :
    twistedLimit P hc g (affineFamily Z) ⟶
      RGammaDelta (cbase P hc) (twistedOver P hc (U.val.ι ≫ g)) :=
  twistedProjection P hc g (affineFamily Z) (affineOpenIndex U)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The projections of the affine descent
isomorphism are the pullbacks to the twists of the affine open subsets. -/
theorem twistedAffineDescent_projection (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)}))) [Smooth g]
    (U : Z.affineOpens) :
    (twistedAffineDescent P hc g).hom ≫ affineProjection P hc g U =
      deltaPullback (cbase P hc) (twistedRestriction P hc g U.val) :=
  twistedDescent_projection P hc g (affineFamily Z) (affineFamily_directed Z) (affineOpenIndex U)

end AffineDescent

section AffinePhi

variable (p : Nat.Primes) [Fact p.val.Prime] {S : Type u} [CommRing S] [DeltaRing p.val S]

local notation "S₀" => Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208. The source of (II.3.8.2.4), the completed
extension of scalars along `φ_S`, for a scheme over `S / p`. -/
@[expose] def frobeniusExtended (P : Prism p.val S) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ S₀) :
    DerivedCategory (ModuleCat.{u + 1} (cbase P hc).obj.carrier) :=
  (complete (cbase P hc)).obj ((ext (twistEnd P hc)).obj
    (RGammaDelta (cbase P hc) (PadicFormalTarget.ofScheme (cbase P hc) g)))

/-- Restriction on the source of (II.3.8.2.4). -/
@[expose] def frobeniusRestriction (P : Prism p.val S) (hc : P.IsCrystalline)
    {Y Z : Scheme.{u}} {f : Y ⟶ S₀} {g : Z ⟶ S₀}
    (j : (Over.mk f : Over S₀) ⟶ Over.mk g) :
    frobeniusExtended p P hc g ⟶ frobeniusExtended p P hc f :=
  (complete (cbase P hc)).map ((ext (twistEnd P hc)).map
    (deltaPullback (cbase P hc) ((schemeCompletion (cbase P hc)).map j)))

/-- The Frobenius twist of a morphism of schemes over `S / p`. -/
@[expose] def twistedMap (P : Prism p.val S) (hc : P.IsCrystalline)
    {Y Z : Scheme.{u}} {f : Y ⟶ S₀} {g : Z ⟶ S₀}
    (j : (Over.mk f : Over S₀) ⟶ Over.mk g) : twistedOver P hc f ⟶ twistedOver P hc g :=
  (targetFunctor (twistEnd P hc)).map j

private theorem unit_square {C : Type*} [Category* C] {A A' B B' M M' : C} {r : A ⟶ A'}
    {φ : A ⟶ B} {φ' : A' ⟶ B'} {η : B ⟶ M} {η' : B' ⟶ M'} {δ : B ⟶ B'} {δ' : M ⟶ M'}
    {b : A ⟶ M} {b' : A' ⟶ M'} (h₁ : φ' ≫ η' = b') (h₂ : φ ≫ η = b) (h₃ : r ≫ b' = b ≫ δ')
    (h₄ : δ ≫ η' = η ≫ δ') : (r ≫ φ') ≫ η' = (φ ≫ δ) ≫ η' := by
  rw [Category.assoc, h₁, h₃, Category.assoc, h₄, ← Category.assoc, h₂]

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208. The isomorphism (II.3.8.2.4) is natural
for all morphisms of smooth affine schemes over `S / p`. -/
theorem affinePhi_natural (P : Prism p.val S) (hc : P.IsCrystalline)
    {Y Z : Scheme.{u}} {f : Y ⟶ S₀} {g : Z ⟶ S₀} [Smooth f] [Smooth g]
    [IsAffine Y] [IsAffine Z] (j : (Over.mk f : Over S₀) ⟶ Over.mk g) :
    frobeniusRestriction p P hc j ≫ (affinePhi p P f hc).hom =
      (affinePhi p P g hc).hom ≫ deltaPullback (cbase P hc) (twistedMap p P hc j) := by
  have hc₀ : (cbase P hc).obj.prism.IsCrystalline :=
    (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
  let := instCocontinuous_of_bs_3_12 (twistEnd P hc)
  have hunit : IsIso ((completeUnit (cbase P hc)).app
      (RGammaDelta (cbase P hc) (twistedOver P hc f))) :=
    delta_unit_iso (cbase P hc) hc₀ (twistedOver P hc f)
  have e1 := affinePhi_eq p P f hc
  have e2 := affinePhi_eq p P g hc
  have e3 := rawBC_naturality (twistEnd P hc) ((schemeCompletion (cbase P hc)).map j)
  have e4 := (completeUnit (cbase P hc)).naturality
    (deltaPullback (cbase P hc) (twistedMap p P hc j))
  refine (@cancel_mono _ _ _ _ _ ((completeUnit (cbase P hc)).app
    (RGammaDelta (cbase P hc) (twistedOver P hc f))) inferInstance _ _).mp ?_
  exact unit_square e1 e2 (((complete (cbase P hc)).map_comp _ _).symm.trans
    ((congrArg (complete (cbase P hc)).map e3).trans ((complete (cbase P hc)).map_comp _ _))) e4

end AffinePhi

section Recovery

variable (p : Nat.Primes) [Fact p.val.Prime] {S : Type u} [CommRing S] [DeltaRing p.val S]

/-- Restriction to an open subset on the source of (II.3.8.2.4). -/
@[expose] def frobeniusOpen (P : Prism p.val S) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    (U : Z.Opens) :
    frobeniusExtended p P hc g ⟶ frobeniusExtended p P hc (U.ι ≫ g) :=
  frobeniusRestriction p P hc (openInclusion (P := cbase P hc) g U)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208. The isomorphism (II.3.8.2.4) on an
affine open subset. -/
@[expose] def affinePhiOpen (P : Prism p.val S) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] (U : Z.Opens) [IsAffine U] :
    frobeniusExtended p P hc (U.ι ≫ g) ≅
      RGammaDelta (cbase P hc) (twistedOver P hc (U.ι ≫ g)) :=
  affinePhi p P (U.ι ≫ g) hc

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208. For affine `Z` the isomorphism
`affinePhi`, followed by descent, has the affine isomorphisms of the members as its components. -/
theorem affinePhi_projection (P : Prism p.val S) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] [IsAffine Z] (h : IsLocallyDirected O) (d : D)
    [IsAffine (O.obj d)] :
    (affinePhi p P g hc).hom ≫ (twistedDescent P hc g O h).hom ≫ twistedProjection P hc g O d =
      frobeniusOpen p P hc g (O.obj d) ≫ (affinePhiOpen p P hc g (O.obj d)).hom :=
  (congrArg (_ ≫ ·) (twistedDescent_projection P hc g O h d)).trans
    (affinePhi_natural (f := (O.obj d).ι ≫ g) p P hc
      (openInclusion (P := cbase P hc) g (O.obj d))).symm

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208. For affine `Z`, a map to the
derived limit whose components are the affine isomorphisms (II.3.8.2.4) is `affinePhi` followed by
descent. -/
theorem affinePhi_unique (P : Prism p.val S) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] [IsAffine Z] (h : IsLocallyDirected O) (d₀ : D)
    (h₀ : O.obj d₀ = ⊤) (γ : frobeniusExtended p P hc g ⟶ twistedLimit P hc g O)
    (hγ : ∀ (d : D) [IsAffine (O.obj d)], γ ≫ twistedProjection P hc g O d =
      frobeniusOpen p P hc g (O.obj d) ≫ (affinePhiOpen p P hc g (O.obj d)).hom) :
    γ = (affinePhi p P g hc).hom ≫ (twistedDescent P hc g O h).hom := by
  have ha : IsAffine (O.obj d₀) := by
    rw [h₀]
    exact .of_isIso Z.topIso.hom
  have := twistedProjection_top_isIso P hc g O h d₀ h₀
  exact (cancel_mono (twistedProjection P hc g O d₀)).mp ((hγ d₀).trans
    ((affinePhi_projection p P hc g O h d₀).symm.trans (Category.assoc _ _ _).symm))

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208. The recovery statement for the
diagram of all affine open subsets of an affine `Z`. -/
theorem affinePhi_affineProjection (P : Prism p.val S) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] [IsAffine Z] (U : Z.affineOpens) :
    (affinePhi p P g hc).hom ≫ (twistedAffineDescent P hc g).hom ≫ affineProjection P hc g U =
      frobeniusOpen p P hc g U.val ≫ (affinePhiOpen p P hc g U.val).hom :=
  have : IsAffine ((affineFamily Z).obj (affineOpenIndex U)) := U.property
  affinePhi_projection p P hc g (affineFamily Z) (affineFamily_directed Z) (affineOpenIndex U)

end Recovery

section Coherent

private theorem glue_square {C : Type*} [Category* C] {A B G E E' X : C} {r : A ⟶ B}
    {i : B ⟶ G} {i' : G ⟶ B} {q : B ⟶ E} {s : E ⟶ X} {q' : A ⟶ E'} {t : E' ⟶ E}
    (h₁ : i ≫ i' = 𝟙 B) (h₂ : r ≫ q = q' ≫ t) :
    (r ≫ i) ≫ i' ≫ q ≫ s = q' ≫ t ≫ s := by
  rw [Category.assoc, ← Category.assoc i, h₁, Category.id_comp, ← Category.assoc, h₂,
    Category.assoc]

variable {l : ℕ} [Fact l.Prime] {T : Type u} [CommRing T] [DeltaRing l T]

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, "by descent after making the scalar
extension on affine opens". An isomorphism of coherent diagrams onto the target diagram gives an
isomorphism from the derived limit of the source to the cohomology of the whole twist. -/
def globalize (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    {M : DerivedCategory.Plus (Dᵒᵖ ⥤ ModuleCat.{u + 1} (cbase P hc).obj.carrier)}
    [Smooth g] (h : IsLocallyDirected O)
    (θ : M ≅ sectionDiagram (cbase P hc) (twistedDiagram P hc g O)) :
    Plus.ι.obj ((diagramRlim (cbase P hc).obj.carrier Dᵒᵖ).obj M) ≅
      RGammaDelta (cbase P hc) (twistedOver P hc g) :=
  Plus.ι.mapIso ((diagramRlim (cbase P hc).obj.carrier Dᵒᵖ).mapIso θ) ≪≫
    (twistedDescent P hc g O h).symm

/-- The value at a member of the family of a map into the coherent target diagram. -/
@[expose] def componentAt (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    {M : DerivedCategory.Plus (Dᵒᵖ ⥤ ModuleCat.{u + 1} (cbase P hc).obj.carrier)}
    (θ : M ⟶ sectionDiagram (cbase P hc) (twistedDiagram P hc g O)) (d : D) :
    (evalDerived (op d)).obj (Plus.ι.obj M) ⟶
      RGammaDelta (cbase P hc) (twistedOver P hc ((O.obj d).ι ≫ g)) :=
  (evalDerived (op d)).map (Plus.ι.map θ) ≫
    (sectionEval (cbase P hc) (twistedDiagram P hc g O) (op d)).hom

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. Restricting the global isomorphism to a
member of the family gives the corresponding component of the isomorphism of diagrams. -/
theorem globalize_projection (P : Prism l T) (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(l : T)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    {M : DerivedCategory.Plus (Dᵒᵖ ⥤ ModuleCat.{u + 1} (cbase P hc).obj.carrier)}
    [Smooth g] (h : IsLocallyDirected O)
    (θ : M ≅ sectionDiagram (cbase P hc) (twistedDiagram P hc g O)) (d : D) :
    (globalize P hc g O h θ).hom ≫
        deltaPullback (cbase P hc) (twistedRestriction P hc g (O.obj d)) =
      Plus.ι.map ((rlimProjection (cbase P hc).obj.carrier (op d)).app M) ≫
        componentAt P hc g O θ.hom d := by
  have e := twistedDescent_projection P hc g O h d
  have e1 := (rlimProjection (cbase P hc).obj.carrier (op d)).naturality θ.hom
  have e2 := congrArg Plus.ι.map e1
  unfold globalize componentAt
  rw [← e]
  exact glue_square (Iso.inv_hom_id _) ((Plus.ι.map_comp _ _).symm.trans
    (e2.trans (Plus.ι.map_comp _ _)))

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208. For affine `Z`, suppose that the
source maps to the derived limit so that its component at the whole scheme is (II.3.8.2.4). Then the
global isomorphism recovers `affinePhi`. -/
theorem globalize_affine {p : Nat.Primes} [Fact p.val.Prime] {S : Type u} [CommRing S]
    [DeltaRing p.val S] (P : Prism p.val S) (hc : P.IsCrystalline) {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))) {D : Type (u + 1)}
    [SmallCategory D] (O : D ⥤ Z.Opens)
    {M : DerivedCategory.Plus (Dᵒᵖ ⥤ ModuleCat.{u + 1} (cbase P hc).obj.carrier)}
    [Smooth g] [IsAffine Z] (h : IsLocallyDirected O)
    (θ : M ≅ sectionDiagram (cbase P hc) (twistedDiagram P hc g O))
    (d₀ : D) (h₀ : O.obj d₀ = ⊤) [IsAffine (O.obj d₀)]
    (ν : frobeniusExtended p P hc g ⟶ Plus.ι.obj ((diagramRlim (cbase P hc).obj.carrier Dᵒᵖ).obj M))
    (hν : ν ≫ Plus.ι.map ((rlimProjection (cbase P hc).obj.carrier (op d₀)).app M) ≫
        componentAt P hc g O θ.hom d₀ =
      frobeniusOpen p P hc g (O.obj d₀) ≫ (affinePhiOpen p P hc g (O.obj d₀)).hom) :
    ν ≫ (globalize P hc g O h θ).hom = (affinePhi p P g hc).hom := by
  have hp : IsIso (deltaPullback (cbase P hc) (twistedRestriction P hc g (O.obj d₀))) := by
    have := twistedProjection_top_isIso P hc g O h d₀ h₀
    rw [← twistedDescent_projection P hc g O h d₀]
    infer_instance
  exact (cancel_mono (deltaPullback (cbase P hc) (twistedRestriction P hc g (O.obj d₀)))).mp
    ((Category.assoc _ _ _).trans ((congrArg (ν ≫ ·) (globalize_projection P hc g O h θ d₀)).trans
      (hν.trans (affinePhi_natural (f := (O.obj d₀).ι ≫ g) p P hc
        (openInclusion (P := cbase P hc) g (O.obj d₀))))))

end Coherent

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
