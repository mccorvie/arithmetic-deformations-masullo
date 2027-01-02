module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.AffineFrobenius
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram_BaseChange
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram_Imports

/-!
# The coherent Frobenius isomorphism on affine opens (II.3.8.2.1 c8)

Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4) (TeX 17226-17261).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 1.8(5), p. 4, and
Construction 4.4, p. 37.

Let `Q₀` be a bounded crystalline prism with Frobenius `φ = crysEnd Q₀ hc₀`, and let `g` be a
smooth scheme over its residue ring. The affine opens of the scheme give a diagram of formal
targets `affineOpenTargets Q₀ g`. `frobeniusDiagramIso` is an isomorphism in the derived category
of diagrams

  `completeDiag Q₀ (φ-extension of RΓ_Δ(U / Q₀)) ≅ RΓ_Δ(U^(1) / Q₀)`, with `U` affine open.

Its value at each affine open is the affine Frobenius isomorphism of clause 7: followed by the
completion unit it is `(complete Q₀).map (rawBC φ U)`, and it agrees with `affinePhi`. The version
`affinePhiGlobalDiagram` is indexed by the affine opens of a smooth scheme over the uncompleted
base, and its values agree with `affinePhiGlobal`.

No flatness or perfectness of Frobenius is assumed, and `bs_4_12` is not used.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.DiagramExtension
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u

section Opens

/-- The affine opens of a scheme, as an index category for coherent diagrams of modules. The
arrows are the restrictions. -/
@[expose] def AffineIndex (Z : Scheme.{u}) : Type (u + 1) := (AsSmall.{u + 1} Z.affineOpens)ᵒᵖ

/-- The order on affine opens, reversed. -/
instance affineIndexCategory (Z : Scheme.{u}) : SmallCategory (AffineIndex Z) :=
  inferInstanceAs (SmallCategory (AsSmall.{u + 1} Z.affineOpens)ᵒᵖ)

/-- The affine open at an index. -/
@[expose] def AffineIndex.affineOpen {Z : Scheme.{u}} (i : AffineIndex Z) : Z.affineOpens :=
  AsSmall.down.obj (Opposite.unop i)

/-- The index of an affine open. -/
@[expose] def AffineIndex.of {Z : Scheme.{u}} (U : Z.affineOpens) : AffineIndex Z :=
  op (AsSmall.up.obj U)

/-- The affine open at the index of `U` is `U`. -/
theorem AffineIndex.affineOpen_of {Z : Scheme.{u}} (U : Z.affineOpens) :
    (AffineIndex.of U).affineOpen = U := rfl

/-- The open subscheme at an index is affine. -/
instance affineIndex_isAffine {Z : Scheme.{u}} (i : AffineIndex Z) :
    IsAffine (i.affineOpen : Z.Opens).toScheme := i.affineOpen.2

/-- The affine opens of a scheme over a base, as schemes over the base. -/
@[expose] def affineOpenOver {Z B : Scheme.{u}} (g : Z ⟶ B) : (AffineIndex Z)ᵒᵖ ⥤ Over B where
  obj i := Over.mk ((i.unop.affineOpen : Z.Opens).ι ≫ g)
  map h := Over.homMk (Z.homOfLE (leOfHom (AsSmall.down.map h.unop.unop)))
    (by simp)
  map_id i := by ext1; simp
  map_comp a b := by ext1; simp

end Opens

section Targets

variable {l : ℕ} [Fact l.Prime] (P : BP.{u} l)

/-- Paper: BS §1.2, p. 11 and §4, p. 36. The p-adic formal target of a scheme over the residue
ring, as a functor on schemes over the residue ring. Its values are `PadicFormalTarget.ofScheme`. -/
@[expose] def schemeTargets :
    Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) ⥤ PadicFormalTarget P where
  obj X := PadicFormalTarget.ofScheme P X.hom
  map k :=
    { app n := ((Over.pullback (baseMap P n)).map k).left
      «over» n := Over.w ((Over.pullback (baseMap P n)).map k)
      naturality n := by
        apply pullback.hom_ext
        · simp only [PadicFormalTarget.ofScheme, Over.pullback_map_left, Category.assoc,
            pullback.lift_fst, pullback.lift_fst_assoc]
        · simp only [PadicFormalTarget.ofScheme, Over.pullback_map_left, Category.assoc,
            pullback.lift_snd, pullback.lift_snd_assoc] }
  map_id X := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_id X)
  map_comp a b := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_comp a b)

variable {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17242-17261). The formal targets of the
affine opens of `g`, with their restriction maps. -/
@[expose] def affineOpenTargets : AffineIndex Z ⥤ (PadicFormalTarget P)ᵒᵖ :=
  (affineOpenOver g ⋙ schemeTargets P).rightOp

/-- The target at an affine open `U` is the formal target of `U`. -/
theorem affineOpenTargets_obj (i : AffineIndex Z) :
    ((affineOpenTargets P g).obj i).unop =
      PadicFormalTarget.ofScheme P ((i.affineOpen : Z.Opens).ι ≫ g) := rfl

end Targets

section Frobenius

variable (p : Nat.Primes) [Fact p.val.Prime] (Q₀ : BP.{u} p.val)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261); BS Theorem 1.8(5), p. 4. For every diagram of smooth affine formal targets
over a bounded crystalline prism, the completed Frobenius base-change map of coherent sections is
an isomorphism in the derived category of diagrams. Frobenius is not assumed flat. -/
theorem completedFrobenius_isIso (hc₀ : Q₀.obj.prism.IsCrystalline)
    {D₀ : Type (u + 1)} [SmallCategory D₀]
    (V : D₀ ⥤ (PadicFormalTarget Q₀)ᵒᵖ)
    (hV : ∀ i, AffinePadic Q₀ (V.obj i).unop ∧ SmoothPadic Q₀ (V.obj i).unop) :
    IsIso (completedDiagramBC (crysEnd Q₀ hc₀) V) :=
  letI := instCocontinuous_of_bs_3_12 (crysEnd Q₀ hc₀)
  completedDiagramBC_isIso (crysEnd Q₀ hc₀) V fun i =>
    CanonicalRawBC.rawBC_smoothAffine_isIso (crysEnd Q₀ hc₀) hc₀ hc₀ _ (hV i).2 (hV i).1

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261); BS Theorem 1.8(5), p. 4. The coherent Frobenius isomorphism for a diagram of
smooth affine formal targets over a bounded crystalline prism: the completed Frobenius extension
of the coherent sections is the diagram of coherent sections of the Frobenius twists. -/
def frobeniusTargetsIso (hc₀ : Q₀.obj.prism.IsCrystalline)
    {D₀ : Type (u + 1)} [SmallCategory D₀]
    (V : D₀ ⥤ (PadicFormalTarget Q₀)ᵒᵖ)
    (hV : ∀ i, AffinePadic Q₀ (V.obj i).unop ∧ SmoothPadic Q₀ (V.obj i).unop) :
    (completeDiag Q₀ D₀).obj (extendedSections (crysEnd Q₀ hc₀) V) ≅
      changedSections (crysEnd Q₀ hc₀) V :=
  letI := instCocontinuous_of_bs_3_12 (crysEnd Q₀ hc₀)
  diagramBCIso (crysEnd Q₀ hc₀) V
    (fun i => CanonicalRawBC.rawBC_smoothAffine_isIso (crysEnd Q₀ hc₀) hc₀ hc₀ _
      (hV i).2 (hV i).1)
    fun _ => delta_unit_iso Q₀ hc₀ _

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261). The coherent Frobenius isomorphism followed by the completion unit is the
completed base-change map of diagrams; this determines it. -/
theorem frobeniusTargetsIso_unit (hc₀ : Q₀.obj.prism.IsCrystalline)
    {D₀ : Type (u + 1)} [SmallCategory D₀]
    (V : D₀ ⥤ (PadicFormalTarget Q₀)ᵒᵖ)
    (hV : ∀ i, AffinePadic Q₀ (V.obj i).unop ∧ SmoothPadic Q₀ (V.obj i).unop) :
    (frobeniusTargetsIso p Q₀ hc₀ V hV).hom ≫
        (completeDiagUnit Q₀ D₀).app (changedSections (crysEnd Q₀ hc₀) V) =
      completedDiagramBC (crysEnd Q₀ hc₀) V :=
  diagramBCIso_unit _ _ _ _

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). The value at an index of the coherent Frobenius isomorphism, followed by the
completion unit, is the completed base-change map `rawBC` of the target at that index. -/
theorem frobeniusTargetsIso_at (hc₀ : Q₀.obj.prism.IsCrystalline)
    {D₀ : Type (u + 1)} [SmallCategory D₀]
    (V : D₀ ⥤ (PadicFormalTarget Q₀)ᵒᵖ)
    (hV : ∀ i, AffinePadic Q₀ (V.obj i).unop ∧ SmoothPadic Q₀ (V.obj i).unop) (i : D₀) :
    letI := instCocontinuous_of_bs_3_12 (crysEnd Q₀ hc₀)
    ((evalDerived i).map (frobeniusTargetsIso p Q₀ hc₀ V hV).hom ≫
        (sectionDiagramAt Q₀ (V ⋙ (bcFunctor (crysEnd Q₀ hc₀)).op) i).hom) ≫
          (completeUnit Q₀).app (RGammaDelta Q₀ (bc (crysEnd Q₀ hc₀) (V.obj i).unop)) =
      (completedExtendedAt (crysEnd Q₀ hc₀) V i).hom ≫
        (complete Q₀).map (rawBC (crysEnd Q₀ hc₀) (V.obj i).unop) :=
  diagramBCIso_at _ _ _ _ i

/-- The value of the coherent Frobenius isomorphism is any map with the same composite to the
completed sections. -/
private theorem frobeniusTargetsIso_eq (hc₀ : Q₀.obj.prism.IsCrystalline)
    {D₀ : Type (u + 1)} [SmallCategory D₀]
    (V : D₀ ⥤ (PadicFormalTarget Q₀)ᵒᵖ)
    (hV : ∀ i, AffinePadic Q₀ (V.obj i).unop ∧ SmoothPadic Q₀ (V.obj i).unop) (i : D₀)
    (e : (complete Q₀).obj ((ext (crysEnd Q₀ hc₀)).obj (RGammaDelta Q₀ (V.obj i).unop)) ⟶
      RGammaDelta Q₀ (bc (crysEnd Q₀ hc₀) (V.obj i).unop))
    (he : letI := instCocontinuous_of_bs_3_12 (crysEnd Q₀ hc₀)
      e ≫ (completeUnit Q₀).app (RGammaDelta Q₀ (bc (crysEnd Q₀ hc₀) (V.obj i).unop)) =
        (complete Q₀).map (rawBC (crysEnd Q₀ hc₀) (V.obj i).unop)) :
    (evalDerived i).map (frobeniusTargetsIso p Q₀ hc₀ V hV).hom ≫
        (sectionDiagramAt Q₀ (V ⋙ (bcFunctor (crysEnd Q₀ hc₀)).op) i).hom =
      (completedExtendedAt (crysEnd Q₀ hc₀) V i).hom ≫ e := by
  let := instCocontinuous_of_bs_3_12 (crysEnd Q₀ hc₀)
  have hu := delta_unit_iso Q₀ hc₀ (bc (crysEnd Q₀ hc₀) (V.obj i).unop)
  refine (cancel_mono ((completeUnit Q₀).app
    (RGammaDelta Q₀ (bc (crysEnd Q₀ hc₀) (V.obj i).unop)))).mp ?_
  exact (frobeniusTargetsIso_at p Q₀ hc₀ V hV i).trans
    ((congrArg (_ ≫ ·) he.symm).trans (Category.assoc _ _ _).symm)

variable {Z : Scheme.{u}}

/-- The targets of the affine opens of a smooth scheme are affine and smooth. -/
theorem affineOpenTargets_smooth (hc₀ : Q₀.obj.prism.IsCrystalline)
    (g : Z ⟶ Spec (CommRingCat.of (Q₀.obj.carrier ⧸ Q₀.obj.prism.ideal))) [Smooth g]
    (i : AffineIndex Z) :
    AffinePadic Q₀ ((affineOpenTargets Q₀ g).obj i).unop ∧
      SmoothPadic Q₀ ((affineOpenTargets Q₀ g).obj i).unop :=
  crystallineAffine Q₀ hc₀ ((i.affineOpen : Z.Opens).ι ≫ g)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261); BS Theorem 1.8(5), p. 4. For a smooth scheme `g` over the residue ring of a
bounded crystalline prism, the affine Frobenius isomorphisms of clause 7 on all affine opens are
the values of one isomorphism in the derived category of diagrams over the affine opens. -/
def frobeniusDiagramIso (hc₀ : Q₀.obj.prism.IsCrystalline)
    (g : Z ⟶ Spec (CommRingCat.of (Q₀.obj.carrier ⧸ Q₀.obj.prism.ideal))) [Smooth g] :
    (completeDiag Q₀ (AffineIndex Z)).obj
        (extendedSections (crysEnd Q₀ hc₀) (affineOpenTargets Q₀ g)) ≅
      changedSections (crysEnd Q₀ hc₀) (affineOpenTargets Q₀ g) :=
  frobeniusTargetsIso p Q₀ hc₀ _ (affineOpenTargets_smooth p Q₀ hc₀ g)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261). The coherent Frobenius isomorphism on affine opens followed by the completion
unit is the completed transpose of `prismChangeTests`. -/
theorem frobeniusDiagramIso_unit (hc₀ : Q₀.obj.prism.IsCrystalline)
    (g : Z ⟶ Spec (CommRingCat.of (Q₀.obj.carrier ⧸ Q₀.obj.prism.ideal))) [Smooth g] :
    (frobeniusDiagramIso p Q₀ hc₀ g).hom ≫ (completeDiagUnit Q₀ (AffineIndex Z)).app
        (changedSections (crysEnd Q₀ hc₀) (affineOpenTargets Q₀ g)) =
      completedDiagramBC (crysEnd Q₀ hc₀) (affineOpenTargets Q₀ g) :=
  frobeniusTargetsIso_unit p Q₀ hc₀ _ _

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). At every affine open the coherent Frobenius isomorphism, followed by the
completion unit, is the completed comparison `(complete Q₀).map (rawBC φ U)` of clause 7. -/
theorem frobeniusDiagramIso_at (hc₀ : Q₀.obj.prism.IsCrystalline)
    (g : Z ⟶ Spec (CommRingCat.of (Q₀.obj.carrier ⧸ Q₀.obj.prism.ideal))) [Smooth g]
    (i : AffineIndex Z) :
    letI := instCocontinuous_of_bs_3_12 (crysEnd Q₀ hc₀)
    let U := PadicFormalTarget.ofScheme Q₀ ((i.affineOpen : Z.Opens).ι ≫ g)
    ((evalDerived i).map (frobeniusDiagramIso p Q₀ hc₀ g).hom ≫
        (sectionDiagramAt Q₀
          (affineOpenTargets Q₀ g ⋙ (bcFunctor (crysEnd Q₀ hc₀)).op) i).hom) ≫
          (completeUnit Q₀).app (RGammaDelta Q₀ (bc (crysEnd Q₀ hc₀) U)) =
      (completedExtendedAt (crysEnd Q₀ hc₀) (affineOpenTargets Q₀ g) i).hom ≫
        (complete Q₀).map (rawBC (crysEnd Q₀ hc₀) U) :=
  frobeniusTargetsIso_at p Q₀ hc₀ _ _ i

end Frobenius

section GeneralCrystalline

variable (p : Nat.Primes) [Fact p.val.Prime]
  {S : Type u} [CommRing S] [DeltaRing p.val S] (P : Prism p.val S)
  {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261). The coherent Frobenius isomorphism on the affine opens of a smooth scheme over
`S / p`, for a crystalline prism `(S, (p))`. -/
def affinePhiDiagram (hc : P.IsCrystalline) [Smooth g] :
    let hc₀ : (cbase P hc).obj.prism.IsCrystalline :=
      (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
    (completeDiag (cbase P hc) (AffineIndex Z)).obj
        (extendedSections (crysEnd (cbase P hc) hc₀) (affineOpenTargets (cbase P hc) g)) ≅
      changedSections (crysEnd (cbase P hc) hc₀) (affineOpenTargets (cbase P hc) g) :=
  let hc₀ : (cbase P hc).obj.prism.IsCrystalline :=
    (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
  @frobeniusDiagramIso p _ (cbase P hc) Z hc₀ g (inferInstance : Smooth g)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). At every affine open the coherent Frobenius isomorphism is the affine Frobenius
isomorphism `affinePhi` of clause 7. -/
theorem affinePhiDiagram_at (hc : P.IsCrystalline) [Smooth g] (i : AffineIndex Z) :
    let hc₀ : (cbase P hc).obj.prism.IsCrystalline :=
      (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
    (evalDerived i).map (affinePhiDiagram p P g hc).hom ≫
        (sectionDiagramAt (cbase P hc) (affineOpenTargets (cbase P hc) g ⋙
          (bcFunctor (crysEnd (cbase P hc) hc₀)).op) i).hom =
      (completedExtendedAt (crysEnd (cbase P hc) hc₀) (affineOpenTargets (cbase P hc) g) i).hom ≫
        (affinePhi p P ((i.affineOpen : Z.Opens).ι ≫ g) hc).hom :=
  let hc₀ : (cbase P hc).obj.prism.IsCrystalline :=
    (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
  frobeniusTargetsIso_eq p (cbase P hc) hc₀ (affineOpenTargets (cbase P hc) g)
    (@affineOpenTargets_smooth p _ (cbase P hc) Z hc₀ g (inferInstance : Smooth g)) i
    (affinePhi p P ((i.affineOpen : Z.Opens).ι ≫ g) hc).hom
    (affinePhi_eq p P ((i.affineOpen : Z.Opens).ι ≫ g) hc)

end GeneralCrystalline

section GlobalUncompleted

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (p : Nat.Primes) [Fact p.val.Prime]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17261). The formal targets of the
ordinary reductions `U_k` of the affine opens `U` of a scheme over the uncompleted special fibre,
with their restriction maps. -/
@[expose] def reducedOpenTargets :
    AffineIndex X ⥤ (PadicFormalTarget (crystallineBP p (jointOfBridge N).normalization))ᵒᵖ :=
  (affineOpenOver f ⋙
    Over.map (Spec.map (CommRingCat.ofHom
      (RingEquiv.ofBijective _ (jointOfBridge N).residueMap_bijective).symm.toRingHom)) ⋙
    Over.pullback (Spec.map (CommRingCat.ofHom (ordinaryResidue p (jointOfBridge N).prism))) ⋙
      schemeTargets (crystallineBP p (jointOfBridge N).normalization)).rightOp

/-- The target at an affine open `U` is the formal target of the reduction `U_k`. -/
theorem reducedOpenTargets_obj (i : AffineIndex X) :
    ((reducedOpenTargets N p f).obj i).unop =
      PadicFormalTarget.ofScheme (crystallineBP p (jointOfBridge N).normalization)
        (pullback.snd ((jointOfBridge N).structureMap ((i.affineOpen : X.Opens).ι ≫ f))
          (Spec.map (CommRingCat.ofHom (ordinaryResidue p (jointOfBridge N).prism)))) := rfl

/-- The ordinary reductions of the affine opens of a smooth scheme are affine and smooth. -/
theorem reducedOpenTargets_smooth [Smooth f] (i : AffineIndex X) :
    AffinePadic _ ((reducedOpenTargets N p f).obj i).unop ∧
      SmoothPadic _ ((reducedOpenTargets N p f).obj i).unop := by
  let L := jointOfBridge N
  let f' := L.structureMap ((i.affineOpen : X.Opens).ι ≫ f)
  let s := Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism))
  have h : Smooth f' := (L.smooth_structureMap_iff _).mpr inferInstance
  have hs : Smooth (pullback.snd f' s) := inferInstance
  have ha : IsAffine (pullback f' s) := inferInstance
  exact @crystallineAffine p.val _ (crystallineBP p L.normalization)
    (crystallineBP_isCrystalline p L.normalization) _ (pullback.snd f' s) hs ha

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261); BS Theorem 1.8(5), p. 4. For a smooth scheme over the special fibre of the
uncompleted base, the affine Frobenius isomorphisms on the reductions of its affine opens are the
values of one isomorphism in the derived category of diagrams over the affine opens. -/
def affinePhiGlobalDiagram [Smooth f] :
    let Q₀ := crystallineBP p (jointOfBridge N).normalization
    let hc := crystallineBP_isCrystalline p (jointOfBridge N).normalization
    (completeDiag Q₀ (AffineIndex X)).obj
        (extendedSections (crysEnd Q₀ hc) (reducedOpenTargets N p f)) ≅
      changedSections (crysEnd Q₀ hc) (reducedOpenTargets N p f) :=
  frobeniusTargetsIso p _ (crystallineBP_isCrystalline p (jointOfBridge N).normalization)
    (reducedOpenTargets N p f) (reducedOpenTargets_smooth N p f)

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261). The global coherent Frobenius isomorphism followed by the completion unit is
the completed transpose of `prismChangeTests`. -/
theorem affinePhiGlobalDiagram_unit [Smooth f] :
    let Q₀ := crystallineBP p (jointOfBridge N).normalization
    let hc := crystallineBP_isCrystalline p (jointOfBridge N).normalization
    (affinePhiGlobalDiagram N p f).hom ≫ (completeDiagUnit Q₀ (AffineIndex X)).app
        (changedSections (crysEnd Q₀ hc) (reducedOpenTargets N p f)) =
      completedDiagramBC (crysEnd Q₀ hc) (reducedOpenTargets N p f) :=
  frobeniusTargetsIso_unit p _ (crystallineBP_isCrystalline p (jointOfBridge N).normalization)
    (reducedOpenTargets N p f) (reducedOpenTargets_smooth N p f)

/-- Paper: Complete Theorem II.3.8.2.1 (clauses 7 and 8), p. 208, equation (II.3.8.2.4)
(TeX 17233-17261). At every affine open the global coherent Frobenius isomorphism is the affine
Frobenius isomorphism `affinePhiGlobal` of clause 7. -/
theorem affinePhiGlobalDiagram_at [Smooth f] (i : AffineIndex X) :
    let Q₀ := crystallineBP p (jointOfBridge N).normalization
    let hc := crystallineBP_isCrystalline p (jointOfBridge N).normalization
    (evalDerived i).map (affinePhiGlobalDiagram N p f).hom ≫
        (sectionDiagramAt Q₀ (reducedOpenTargets N p f ⋙ (bcFunctor (crysEnd Q₀ hc)).op) i).hom =
      (completedExtendedAt (crysEnd Q₀ hc) (reducedOpenTargets N p f) i).hom ≫
        (affinePhiGlobal N p ((i.affineOpen : X.Opens).ι ≫ f)).hom :=
  frobeniusTargetsIso_eq p _ (crystallineBP_isCrystalline p (jointOfBridge N).normalization)
    (reducedOpenTargets N p f) (reducedOpenTargets_smooth N p f) i
    (affinePhiGlobal N p ((i.affineOpen : X.Opens).ι ≫ f)).hom
    (affinePhiGlobal_eq N p ((i.affineOpen : X.Opens).ι ≫ f))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208 (TeX 17233-17239). The ordinary reduction `X_k`,
as a scheme over the residue ring of the crystalline prism. -/
@[expose] def reductionMap :
    pullback ((jointOfBridge N).structureMap f)
        (Spec.map (CommRingCat.ofHom (ordinaryResidue p (jointOfBridge N).prism))) ⟶
      Spec (CommRingCat.of ((crystallineBP p (jointOfBridge N).normalization).obj.carrier ⧸
        (crystallineBP p (jointOfBridge N).normalization).obj.prism.ideal)) :=
  pullback.snd _ _

/-- The ordinary reduction of a smooth scheme is smooth. -/
theorem reductionMap_smooth [Smooth f] : Smooth (reductionMap N p f) := by
  have _h : Smooth ((jointOfBridge N).structureMap f) :=
    ((jointOfBridge N).smooth_structureMap_iff f).mpr inferInstance
  exact inferInstanceAs (Smooth (pullback.snd ((jointOfBridge N).structureMap f)
    (Spec.map (CommRingCat.ofHom (ordinaryResidue p (jointOfBridge N).prism)))))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 8), p. 208, equation (II.3.8.2.4)
(TeX 17242-17261). The coherent Frobenius isomorphism on all affine opens of the ordinary
reduction `X_k` itself, including those not pulled back from `X`. It is `frobeniusDiagramIso` for
`reductionMap`, so its values are given by `frobeniusDiagramIso_at`. -/
@[expose] def reductionPhiDiagram [Smooth f] :
    (completeDiag (crystallineBP p (jointOfBridge N).normalization) (AffineIndex _)).obj
        (extendedSections (crysEnd _
          (crystallineBP_isCrystalline p (jointOfBridge N).normalization))
          (affineOpenTargets _ (reductionMap N p f))) ≅
      changedSections (crysEnd _
          (crystallineBP_isCrystalline p (jointOfBridge N).normalization))
        (affineOpenTargets _ (reductionMap N p f)) :=
  letI := reductionMap_smooth N p f
  frobeniusDiagramIso p _ (crystallineBP_isCrystalline p (jointOfBridge N).normalization)
    (reductionMap N p f)

end GlobalUncompleted

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
