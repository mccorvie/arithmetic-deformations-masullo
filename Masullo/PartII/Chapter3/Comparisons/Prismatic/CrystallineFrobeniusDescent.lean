module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent
import Masullo.Foundations.PrismaticSite.SchemeTargets
import Masullo.Foundations.PrismaticSite.TestCompleteness

/-!
# Descent of the Frobenius isomorphism from affine opens (II.3.8.2.1 c8)

Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4) (TeX 17226–17261).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 1.8(5), p. 4, and
Construction 4.4, p. 37.

Let `g : Z ⟶ Spec (S / p)` be smooth and let `O` be a locally directed family of affine open
subsets of `Z`, for example all of them (`affineFamily Z`). The completed Frobenius extension
of the coherent sections of the members is one object `frobeniusSource` of the derived category of
diagrams. It is bounded below because `frobeniusTargetsIso` identifies it with the coherent sections
of the twists. Its derived limit is `frobeniusSourceLimit`, that is
`Rlim_U (RΓ_Δ(U / S) ⊗_{S, φ_S} S)^` with the scalar extension and completion made on the members.

* `frobeniusGlobalDescent`: this derived limit is `RΓ_Δ(Z^(1) / S)`.
* `frobeniusGlobalDescent_projection`: over each member `U` it is the isomorphism `affinePhi` of
  clause 7 for `U`.
* `affineSourceIso`, `frobeniusGlobalDescent_affine`: for affine `Z` the derived limit is
  the completed extension of `RΓ_Δ(Z / S)`, and the global isomorphism is `affinePhi` for `Z`.

`Z` need not be quasi-compact or separated, and Frobenius need not be flat. The extension of
scalars is not moved through the derived limit.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.DiagramExtension
open Masullo.Foundations.PrismaticSite.OpenDescent
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

section Evaluation

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l) {D₀ : Type (u + 1)} [SmallCategory D₀]

/-- The two evaluation isomorphisms of a section diagram agree. -/
theorem sectionDiagramAt_eq_sectionEval (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (i : D₀) :
    sectionDiagramAt P V i = sectionEval P V i :=
  sectionDiagramAt_def P V i

end Evaluation

section Source

variable (p : Nat.Primes) [Fact p.val.Prime] {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The formal targets of a family of open subschemes,
before the Frobenius twist. -/
@[expose] def memberTargets (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) :
    Dᵒᵖ ⥤ (PadicFormalTarget (cbase P hc))ᵒᵖ :=
  (O ⋙ openOver (P := cbase P hc) g ⋙ schemeCompletion (cbase P hc)).op

/-- The member at an index is the formal target of the open subscheme. -/
theorem memberTargets_obj (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) (d : D) :
    ((memberTargets p P hc g O).obj (op d)).unop =
      PadicFormalTarget.ofScheme (cbase P hc) ((O.obj d).ι ≫ g) := by rfl

/-- Base change of the members along `φ_S` is the diagram of twists used in `twistedDescent`. -/
theorem memberTargets_twist (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) :
    memberTargets p P hc g O ⋙ (bcFunctor (twistEnd P hc)).op = twistedDiagram P hc g O := by rfl

/-- The members of a family of affine opens of a smooth scheme are affine and smooth. -/
theorem memberTargets_smooth (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) (i : Dᵒᵖ) :
    AffinePadic (cbase P hc) ((memberTargets p P hc g O).obj i).unop ∧
      SmoothPadic (cbase P hc) ((memberTargets p P hc g O).obj i).unop :=
  @crystallineAffine p.val _ (cbase P hc) ((cbase P hc).obj.prism.isCrystalline_iff.mpr rfl) _
    ((O.obj i.unop).ι ≫ g) (instSmoothOpenRestriction g (O.obj i.unop)) (hO i.unop)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, "after making the scalar extension on
affine opens". The completed Frobenius extension of the coherent sections of the members, as one
object of the derived category of diagrams. -/
@[expose] def frobeniusSource (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) :
    DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u + 1} (cbase P hc).obj.carrier) :=
  (completeDiag (cbase P hc) Dᵒᵖ).obj
    (extendedSections (twistEnd P hc) (memberTargets p P hc g O))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4). The coherent
Frobenius isomorphism `frobeniusTargetsIso` on the members of the family. -/
def memberFrobeniusIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    frobeniusSource p P hc g O ≅
      Plus.ι.obj (sectionDiagram (cbase P hc) (twistedDiagram P hc g O)) :=
  frobeniusTargetsIso p (cbase P hc) ((cbase P hc).obj.prism.isCrystalline_iff.mpr rfl)
    (memberTargets p P hc g O) (memberTargets_smooth p P hc g O hO)

/-- The coherent isomorphism on the members is `frobeniusTargetsIso`. -/
theorem memberFrobeniusIso_eq (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    memberFrobeniusIso p P hc g O hO =
      frobeniusTargetsIso p (cbase P hc) ((cbase P hc).obj.prism.isCrystalline_iff.mpr rfl)
        (memberTargets p P hc g O) (memberTargets_smooth p P hc g O hO) := by rfl

/-- The completed extended sections are bounded below, because the coherent Frobenius isomorphism
identifies them with the sections of the twists. -/
theorem frobeniusSource_plus (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    (TStructure.t (C := Dᵒᵖ ⥤ ModuleCat.{u + 1} (cbase P hc).obj.carrier)).plus
      (frobeniusSource p P hc g O) :=
  ObjectProperty.prop_of_iso _ (memberFrobeniusIso p P hc g O hO).symm
    (sectionDiagram (cbase P hc) (twistedDiagram P hc g O)).property

/-- The completed extended sections, as an object of the bounded below derived category. -/
@[expose] def frobeniusSourcePlus (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    DerivedCategory.Plus (Dᵒᵖ ⥤ ModuleCat.{u + 1} (cbase P hc).obj.carrier) :=
  ⟨frobeniusSource p P hc g O, frobeniusSource_plus p P hc g O hO⟩

/-- The underlying object is unchanged. -/
theorem frobeniusSourcePlus_obj (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    Plus.ι.obj (frobeniusSourcePlus p P hc g O hO) = frobeniusSource p P hc g O := by rfl

/-- The coherent Frobenius isomorphism in the bounded below derived category. -/
def memberFrobeniusPlusIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    frobeniusSourcePlus p P hc g O hO ≅
      sectionDiagram (cbase P hc) (twistedDiagram P hc g O) :=
  Plus.ι.preimageIso (memberFrobeniusIso p P hc g O hO)

/-- The lifted isomorphism has `frobeniusTargetsIso` as its underlying map. -/
theorem memberFrobeniusPlusIso_hom (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    Plus.ι.map (memberFrobeniusPlusIso p P hc g O hO).hom =
      (memberFrobeniusIso p P hc g O hO).hom :=
  Plus.ι.map_preimage _

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The derived limit over the members of
their completed Frobenius extensions `(RΓ_Δ(U / S) ⊗_{S, φ_S} S)^`. -/
@[expose] def frobeniusSourceLimit (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) :
    DerivedCategory (ModuleCat.{u + 1} (cbase P hc).obj.carrier) :=
  Plus.ι.obj ((diagramRlim (cbase P hc).obj.carrier Dᵒᵖ).obj (frobeniusSourcePlus p P hc g O hO))

/-- The value of the completed extended sections at a member is the source of (II.3.8.2.4). -/
@[expose] def frobeniusSourceAt (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens) (d : D) :
    (evalDerived (op d)).obj (frobeniusSource p P hc g O) ≅
      frobeniusExtended p P hc ((O.obj d).ι ≫ g) :=
  completedExtendedAt (twistEnd P hc) (memberTargets p P hc g O) (op d)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The marked projection of the derived
limit onto the completed Frobenius extension for one member. -/
@[expose] def frobeniusSourceProjection (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) (d : D) :
    frobeniusSourceLimit p P hc g O hO ⟶ frobeniusExtended p P hc ((O.obj d).ι ≫ g) :=
  Plus.ι.map ((rlimProjection (cbase P hc).obj.carrier (op d)).app
    (frobeniusSourcePlus p P hc g O hO)) ≫ (frobeniusSourceAt p P hc g O d).hom

/-- The projections of the source commute with restriction between members. -/
theorem frobeniusSourceProjection_transition (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) {d e : D}
    (i : d ⟶ e) :
    frobeniusSourceProjection p P hc g O hO e ≫
        frobeniusRestriction p P hc ((openOver (P := cbase P hc) g).map (O.map i)) =
      frobeniusSourceProjection p P hc g O hO d := by
  have h := rlimProjection_transition (cbase P hc).obj.carrier i.op
    (frobeniusSourcePlus p P hc g O hO)
  have e := completedExtendedAt_natural (twistEnd P hc) (memberTargets p P hc g O) i.op
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)))

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). The value
of the coherent isomorphism at a member is the isomorphism `affinePhi` of clause 7. -/
theorem memberFrobeniusIso_at (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (hO : ∀ d, IsAffine (O.obj d)) (d : D) :
    have := hO d
    componentAt P hc g O (memberFrobeniusPlusIso p P hc g O hO).hom d =
      (frobeniusSourceAt p P hc g O d).hom ≫ (affinePhiOpen p P hc g (O.obj d)).hom := by
  intro _
  have hc₀ : (cbase P hc).obj.prism.IsCrystalline :=
    (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
  let := instCocontinuous_of_bs_3_12 (twistEnd P hc)
  have hu : IsIso ((completeUnit (cbase P hc)).app
      (RGammaDelta (cbase P hc) (twistedOver P hc ((O.obj d).ι ≫ g)))) :=
    delta_unit_iso (cbase P hc) hc₀ _
  have e1 := frobeniusTargetsIso_at p (cbase P hc) hc₀ (memberTargets p P hc g O)
    (memberTargets_smooth p P hc g O hO) (op d)
  have e2 := affinePhi_eq p P ((O.obj d).ι ≫ g) hc
  have e3 : componentAt P hc g O (memberFrobeniusPlusIso p P hc g O hO).hom d =
      (evalDerived (op d)).map (memberFrobeniusIso p P hc g O hO).hom ≫
        (sectionDiagramAt (cbase P hc) (twistedDiagram P hc g O) (op d)).hom := by
    unfold componentAt
    rw [memberFrobeniusPlusIso_hom, sectionDiagramAt_eq_sectionEval]
    rfl
  refine (@cancel_mono _ _ _ _ _ ((completeUnit (cbase P hc)).app
    (RGammaDelta (cbase P hc) (twistedOver P hc ((O.obj d).ι ≫ g)))) inferInstance _ _).mp ?_
  exact (congrArg (· ≫ _) e3).trans (e1.trans
    ((congrArg (_ ≫ ·) e2.symm).trans (Category.assoc _ _ _).symm))

end Source

section Descent

variable (p : Nat.Primes) [Fact p.val.Prime] {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4); BS Theorem 1.8(5),
p. 4. "For general `X`, the affine formula gives the same assertion by descent after making the
scalar extension on affine opens." For an arbitrary smooth `Z` over `S / p`, the derived limit of
the completed Frobenius extensions of `RΓ_Δ(U / S)` is `RΓ_Δ(Z^(1) / S)`.
Deviation (generality): `U` runs through any locally directed family of affine opens. All affine
opens are the case `frobeniusAffineDescent`. -/
def frobeniusGlobalDescent (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (h : IsLocallyDirected O) (hO : ∀ d, IsAffine (O.obj d)) :
    frobeniusSourceLimit p P hc g O hO ≅ RGammaDelta (cbase P hc) (twistedOver P hc g) :=
  globalize P hc g O h (memberFrobeniusPlusIso p P hc g O hO)

/-- The global isomorphism is `globalize` applied to the coherent isomorphism of the members. -/
theorem frobeniusGlobalDescent_def (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) :
    frobeniusGlobalDescent p P hc g O h hO =
      globalize P hc g O h (memberFrobeniusPlusIso p P hc g O hO) := by rfl

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). Over each
affine member `U`, the global isomorphism is the affine isomorphism `affinePhi` of `U`. -/
theorem frobeniusGlobalDescent_projection (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) (d : D) :
    have := hO d
    (frobeniusGlobalDescent p P hc g O h hO).hom ≫
        deltaPullback (cbase P hc) (twistedRestriction P hc g (O.obj d)) =
      frobeniusSourceProjection p P hc g O hO d ≫ (affinePhiOpen p P hc g (O.obj d)).hom :=
  (globalize_projection P hc g O h (memberFrobeniusPlusIso p P hc g O hO) d).trans
    ((congrArg (_ ≫ ·) (memberFrobeniusIso_at p P hc g O hO d)).trans
      (Category.assoc _ _ _).symm)

end Descent

section Affine

variable (p : Nat.Primes) [Fact p.val.Prime] {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S)

/-- The inclusion of the whole scheme, as an open subscheme, is invertible over the base. -/
theorem openInclusion_top_isIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    (U : Z.Opens) (hU : U = ⊤) :
    IsIso (openInclusion (P := cbase P hc) g U) := by
  have : IsIso (openInclusion (P := cbase P hc) g U).left := by
    change IsIso U.ι
    rw [hU]
    exact inferInstanceAs (IsIso Z.topIso.hom)
  have : IsIso ((Over.forget _).map (openInclusion (P := cbase P hc) g U)) := this
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- Restriction on the source of (II.3.8.2.4) reverses composition. -/
theorem frobeniusRestriction_comp (hc : P.IsCrystalline) {W Y Z' : Scheme.{u}}
    {e : W ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
    {f : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
    {f' : Z' ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
    (i : (Over.mk e : Over (Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))) ⟶ Over.mk f)
    (j : (Over.mk f : Over (Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))) ⟶ Over.mk f') :
    frobeniusRestriction p P hc (i ≫ j) =
      frobeniusRestriction p P hc j ≫ frobeniusRestriction p P hc i :=
  ((schemeCompletion (cbase P hc)).op ⋙ deltaFunctor (cbase P hc) ⋙ ext (twistEnd P hc) ⋙
    complete (cbase P hc)).map_comp j.op i.op

/-- Restriction on the source of (II.3.8.2.4) along the identity is the identity. -/
theorem frobeniusRestriction_id (hc : P.IsCrystalline) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))) :
    frobeniusRestriction p P hc (𝟙 (Over.mk f)) = 𝟙 (frobeniusExtended p P hc f) :=
  ((schemeCompletion (cbase P hc)).op ⋙ deltaFunctor (cbase P hc) ⋙ ext (twistEnd P hc) ⋙
    complete (cbase P hc)).map_id (op (Over.mk f))

/-- Restriction of the source of (II.3.8.2.4) along an isomorphism is an isomorphism. -/
theorem frobeniusRestriction_isIso (hc : P.IsCrystalline) {Y Z' : Scheme.{u}}
    {f : Y ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
    {f' : Z' ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))}
    (j : (Over.mk f : Over (Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))) ⟶ Over.mk f')
    (hj : IsIso j) : IsIso (frobeniusRestriction p P hc j) :=
  have _h₁ : IsIso ((schemeCompletion (cbase P hc)).map j) :=
    @Functor.map_isIso _ _ _ _ _ _ (schemeCompletion (cbase P hc)) j hj
  have _h₂ : IsIso (deltaPullback (cbase P hc) ((schemeCompletion (cbase P hc)).map j)) :=
    inferInstanceAs (IsIso ((deltaFunctor (cbase P hc)).map
      ((schemeCompletion (cbase P hc)).map j).op))
  (complete (cbase P hc)).map_isIso ((ext (twistEnd P hc)).map
    (deltaPullback (cbase P hc) ((schemeCompletion (cbase P hc)).map j)))

/-- The canonical identification of the source of (II.3.8.2.4) for `Z` with that for the open
subscheme `⊤` of `Z`. -/
theorem frobeniusOpen_top_isIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    (U : Z.Opens) (hU : U = ⊤) : IsIso (frobeniusOpen p P hc g U) :=
  frobeniusRestriction_isIso p P hc _ (openInclusion_top_isIso p P hc g U hU)

/-- Pullback of the twists to the open subscheme `⊤` is invertible. -/
theorem twistedRestriction_top_isIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    (U : Z.Opens) (hU : U = ⊤) :
    IsIso (deltaPullback (cbase P hc) (twistedRestriction P hc g U)) :=
  have := openInclusion_top_isIso p P hc g U hU
  inferInstanceAs (IsIso ((deltaFunctor (cbase P hc)).map
    ((targetFunctor (twistEnd P hc)).map (openInclusion (P := cbase P hc) g U)).op))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. If a member of the family is all of `Z`,
the projection of the source limit to that member is an isomorphism. -/
theorem frobeniusSourceProjection_top_isIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) (d₀ : D) (h₀ : O.obj d₀ = ⊤) :
    IsIso (frobeniusSourceProjection p P hc g O hO d₀) := by
  have := hO d₀
  have e := frobeniusGlobalDescent_projection p P hc g O h hO d₀
  have := twistedRestriction_top_isIso p P hc g (O.obj d₀) h₀
  have hi : IsIso (frobeniusSourceProjection p P hc g O hO d₀ ≫
      (affinePhiOpen p P hc g (O.obj d₀)).hom) := by
    rw [← e]
    infer_instance
  exact (isIso_comp_right_iff _ (affinePhiOpen p P hc g (O.obj d₀)).hom).mp hi

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208. If a member of the family is all
of `Z`, the completed Frobenius extension of `RΓ_Δ(Z / S)` is the derived limit of those of the
members. The map is restriction to that member followed by the inverse of its projection;
`affineSourceIso_projection` computes all its components. -/
def affineSourceIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (h : IsLocallyDirected O) (hO : ∀ d, IsAffine (O.obj d))
    (d₀ : D) (h₀ : O.obj d₀ = ⊤) :
    frobeniusExtended p P hc g ≅ frobeniusSourceLimit p P hc g O hO :=
  @asIso _ _ _ _ (frobeniusOpen p P hc g (O.obj d₀))
      (frobeniusOpen_top_isIso p P hc g (O.obj d₀) h₀) ≪≫
    (@asIso _ _ _ _ (frobeniusSourceProjection p P hc g O hO d₀)
      (frobeniusSourceProjection_top_isIso p P hc g O h hO d₀ h₀)).symm

private theorem affineSourceIso_top (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) (d₀ : D) (h₀ : O.obj d₀ = ⊤) :
    (affineSourceIso p P hc g O h hO d₀ h₀).hom ≫ frobeniusSourceProjection p P hc g O hO d₀ =
      frobeniusOpen p P hc g (O.obj d₀) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _
    (frobeniusSourceProjection_top_isIso p P hc g O h hO d₀ h₀))).trans (Category.comp_id _))

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). For affine
`Z`, the global isomorphism is the isomorphism `affinePhi` of clause 7 for `Z` itself. -/
theorem frobeniusGlobalDescent_affine (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] [IsAffine Z] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) (d₀ : D) (h₀ : O.obj d₀ = ⊤) :
    (affineSourceIso p P hc g O h hO d₀ h₀).hom ≫ (frobeniusGlobalDescent p P hc g O h hO).hom =
      (affinePhi p P g hc).hom := by
  have := hO d₀
  refine globalize_affine P hc g O h (memberFrobeniusPlusIso p P hc g O hO) d₀ h₀ _ ?_
  refine (congrArg (fun t => _ ≫ _ ≫ t) (memberFrobeniusIso_at p P hc g O hO d₀)).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (affinePhiOpen p P hc g (O.obj d₀)).hom)
    (affineSourceIso_top p P hc g O h hO d₀ h₀))

/-- The global isomorphism for affine `Z`, written through `affinePhi`. -/
theorem frobeniusGlobalDescent_eq_affinePhi (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] [IsAffine Z] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) (d₀ : D) (h₀ : O.obj d₀ = ⊤) :
    frobeniusGlobalDescent p P hc g O h hO =
      (affineSourceIso p P hc g O h hO d₀ h₀).symm ≪≫ affinePhi p P g hc :=
  Iso.ext ((Iso.eq_inv_comp _).mpr (frobeniusGlobalDescent_affine p P hc g O h hO d₀ h₀))

/-- The components of the identification of the source for affine `Z` are the restriction maps, at
every member. -/
theorem affineSourceIso_projection (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] [IsAffine Z] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) (d₀ : D) (h₀ : O.obj d₀ = ⊤) (d : D) :
    (affineSourceIso p P hc g O h hO d₀ h₀).hom ≫ frobeniusSourceProjection p P hc g O hO d =
      frobeniusOpen p P hc g (O.obj d) := by
  have := hO d
  have e1 := frobeniusGlobalDescent_projection p P hc g O h hO d
  have e2 := frobeniusGlobalDescent_affine p P hc g O h hO d₀ h₀
  have e3 := affinePhi_natural (f := (O.obj d).ι ≫ g) p P hc
    (openInclusion (P := cbase P hc) g (O.obj d))
  refine (cancel_mono (affinePhiOpen p P hc g (O.obj d)).hom).mp ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e1.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e2).trans e3.symm)))

/-- The identification of the source for affine `Z` is the only map whose component at the whole
scheme is the restriction map. It does not depend on the chosen index of the whole scheme. -/
theorem affineSourceIso_unique (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    {D : Type (u + 1)} [SmallCategory D] (O : D ⥤ Z.Opens)
    [Smooth g] (h : IsLocallyDirected O)
    (hO : ∀ d, IsAffine (O.obj d)) (d₀ : D) (h₀ : O.obj d₀ = ⊤)
    (ν : frobeniusExtended p P hc g ⟶ frobeniusSourceLimit p P hc g O hO)
    (hν : ν ≫ frobeniusSourceProjection p P hc g O hO d₀ = frobeniusOpen p P hc g (O.obj d₀)) :
    ν = (affineSourceIso p P hc g O h hO d₀ h₀).hom :=
  (@cancel_mono _ _ _ _ _ (frobeniusSourceProjection p P hc g O hO d₀)
    (@IsIso.mono_of_iso _ _ _ _ _
      (frobeniusSourceProjection_top_isIso p P hc g O h hO d₀ h₀)) _ _).mp
    (hν.trans (affineSourceIso_top p P hc g O h hO d₀ h₀).symm)

end Affine

section AffineOpens

variable (p : Nat.Primes) [Fact p.val.Prime] {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S)

/-- The members of the family of all affine opens are affine. -/
theorem affineFamily_affine (Z : Scheme.{u}) (d : AffineOpenIndex Z) :
    IsAffine ((affineFamily Z).obj d) :=
  (AsSmall.down.obj d : Z.affineOpens).property

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. The derived limit, over all affine opens
`U` of `Z`, of the completed Frobenius extensions of `RΓ_Δ(U / S)`. -/
@[expose] def frobeniusAffineLimit (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))) [Smooth g] :
    DerivedCategory (ModuleCat.{u + 1} (cbase P hc).obj.carrier) :=
  frobeniusSourceLimit p P hc g (affineFamily Z) (affineFamily_affine Z)

/-- The marked projection of the derived limit at an affine open. -/
@[expose] def frobeniusAffineProjection (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] (U : Z.affineOpens) :
    frobeniusAffineLimit p P hc g ⟶ frobeniusExtended p P hc (U.val.ι ≫ g) :=
  frobeniusSourceProjection p P hc g (affineFamily Z) (affineFamily_affine Z) (affineOpenIndex U)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4); BS Theorem 1.8(5),
p. 4. For an arbitrary smooth scheme `Z` over `S / p`, the derived limit over all affine opens `U`
of `(RΓ_Δ(U / S) ⊗_{S, φ_S} S)^` is `RΓ_Δ(Z^(1) / S)`. -/
def frobeniusAffineDescent (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)}))) [Smooth g] :
    frobeniusAffineLimit p P hc g ≅ RGammaDelta (cbase P hc) (twistedOver P hc g) :=
  frobeniusGlobalDescent p P hc g (affineFamily Z) (affineFamily_directed Z) (affineFamily_affine Z)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). Over every
affine open `U`, the global isomorphism is `affinePhi` for `U`. -/
theorem frobeniusAffineDescent_projection (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] (U : Z.affineOpens) :
    have : IsAffine U.val := U.property
    (frobeniusAffineDescent p P hc g).hom ≫
        deltaPullback (cbase P hc) (twistedRestriction P hc g U.val) =
      frobeniusAffineProjection p P hc g U ≫ (affinePhi p P (U.val.ι ≫ g) hc).hom :=
  frobeniusGlobalDescent_projection p P hc g (affineFamily Z) (affineFamily_directed Z)
    (affineFamily_affine Z) (affineOpenIndex U)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208. For affine `Z` the derived limit over all
affine opens is the completed Frobenius extension of `RΓ_Δ(Z / S)`. -/
def frobeniusAffineSourceIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] [IsAffine Z] :
    frobeniusExtended p P hc g ≅ frobeniusAffineLimit p P hc g :=
  affineSourceIso p P hc g (affineFamily Z) (affineFamily_directed Z) (affineFamily_affine Z)
    (affineOpenIndex ⟨⊤, isAffineOpen_top Z⟩) rfl

/-- For affine `Z`, the projection of the derived limit at the affine open `⊤` is invertible. -/
theorem frobeniusAffineProjection_top_isIso (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] [IsAffine Z] :
    IsIso (frobeniusAffineProjection p P hc g ⟨⊤, isAffineOpen_top Z⟩) :=
  frobeniusSourceProjection_top_isIso p P hc g (affineFamily Z) (affineFamily_directed Z)
    (affineFamily_affine Z) (affineOpenIndex ⟨⊤, isAffineOpen_top Z⟩) rfl

/-- The components of the identification for affine `Z` are the restriction maps. -/
theorem frobeniusAffineSourceIso_projection (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] [IsAffine Z] (U : Z.affineOpens) :
    (frobeniusAffineSourceIso p P hc g).hom ≫ frobeniusAffineProjection p P hc g U =
      frobeniusOpen p P hc g U.val :=
  affineSourceIso_projection p P hc g (affineFamily Z) (affineFamily_directed Z)
    (affineFamily_affine Z) (affineOpenIndex ⟨⊤, isAffineOpen_top Z⟩) rfl (affineOpenIndex U)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4). For affine
`Z`, descent over all affine opens gives back the isomorphism `affinePhi` of clause 7. -/
theorem frobeniusAffineDescent_affine (hc : P.IsCrystalline)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] [IsAffine Z] :
    (frobeniusAffineSourceIso p P hc g).hom ≫ (frobeniusAffineDescent p P hc g).hom =
      (affinePhi p P g hc).hom :=
  frobeniusGlobalDescent_affine p P hc g (affineFamily Z) (affineFamily_directed Z)
    (affineFamily_affine Z) (affineOpenIndex ⟨⊤, isAffineOpen_top Z⟩) rfl

end AffineOpens

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
