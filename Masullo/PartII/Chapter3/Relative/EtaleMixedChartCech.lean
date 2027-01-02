module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Contraction
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagramRoof
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientChange

/-!
# Finite affine covers of the smooth lifts

Complete II.3.5.2.2, p. 189. A single cover of the closed fibre pulls back
to every lift. For each nonempty intersection, the restriction diagram is
computed by its labelled affine chart.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open CategoryTheory Limits AlgebraicGeometry ChartIntersection DerivedCategory
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open SpecialDiagonal SmoothLift
open scoped AlgebraicGeometry

universe u
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] instHasLimitsModule

section Cover

/-- A finite cover indexed in the universe of the scheme. -/
theorem exists_cover (Z : Scheme.{u}) [CompactSpace Z] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → Z.Opens), (∀ i, IsAffineOpen (U i)) ∧
      (⨆ i, U i) = ⊤ := by
  let c := Z.affineCover.finiteSubcover
  refine ⟨c.I₀, inferInstance, fun i ↦ (c.f i).opensRange, fun i ↦ ?_, c.iSup_opensRange⟩
  have : IsAffine (c.X i) := by
    erw [Z.affineCover.finiteSubcover_X]
    apply Scheme.isAffine_affineCover
  exact isAffineOpen_opensRange _

private theorem separated_over_affine {X Z : Scheme.{u}} [IsAffine Z] (v : X ⟶ Z)
    [IsSeparated v] : X.IsSeparated := by
  constructor
  rw [← terminal.comp_from v]
  infer_instance

end Cover

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) {C : Chart g}
  [Smooth g] [Smooth f] [IsProper f] {a : SimplexCategory} {n : ℕ+}

section Lift

/-- The projection back to the source fibre is affine as a pullback
of a morphism of affine schemes. -/
theorem source_affine (s : ChartSection C a.len n) : IsAffineHom (ambientToSource f s) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (ambientScheme_isPullback f s).flip
    (inferInstanceAs (IsAffineHom (sectionSpec s)))

/-- A finite affine cover on the source fibre exists by properness. -/
theorem fibre_cover (C : Chart g) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → (pullback f C.U.hom).Opens),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ :=
  haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f C.U.hom)
  exists_cover _

/-- The pulled back opens cover each ambient scheme. -/
theorem cover_lift (s : ChartSection C a.len n) {ι : Type*}
    (U : ι → (pullback f C.U.hom).Opens) (h : (⨆ i, U i) = ⊤) :
    (⨆ i, ambientToSource f s ⁻¹ᵁ U i) = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, h, Scheme.Hom.preimage_top]

/-- Every nonempty finite intersection of lifted affine opens is affine. -/
theorem intersection_affine (s : ChartSection C a.len n) {ι : Type*}
    (U : ι → (pullback f C.U.hom).Opens) (hU : ∀ i, IsAffineOpen (U i))
    (I : Set ι) (hI : I.Finite) (hne : I.Nonempty) :
    IsAffineOpen (⨅ i ∈ I, ambientToSource f s ⁻¹ᵁ U i) := by
  have := ambientScheme_proper f s
  have := separated_over_affine (ambientToBase f s)
  have := source_affine f (a := a) s
  exact IsAffineOpen.biInf I hI hne (fun i _ ↦ (hU i).preimage _)

end Lift

section Sections

local notation "Charts" => Chart (fibreStructure f C)

variable (a : SimplexCategory) (s : ChartSection C a.len n)
  {R : Type u} [CommRing R] (K : CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} R))

/-- The intersection diagram over each affine open has the indicated
cartesian components and its derived limit is evaluation. -/
theorem affine_open (U : (ambientScheme f s).Opens) (hU : IsAffineOpen U) :
    ∃ (V : Charts) (_ : IsOpenImmersion V.U.hom)
      (i : Spec (CommRingCat.of (chartAmbient ⟨C, V⟩ a.len n s)) ≅ U.toScheme),
      i.hom ≫ U.ι = ambientChart ⟨C, V⟩ s ∧
      (∀ W : Charts, IsPullback (restriction s ((p V).app W))
        (restriction s ((q V).app W) ≫ i.hom) (ambientChart ⟨C, W⟩ s) U.ι) ∧
      Nonempty (DiagramRoof.sections (onOpen V K) ≅
        Plus.Q.obj (((evaluation Charts (ModuleCat.{u} R)).obj V).mapCochainComplexPlus.obj K)) := by
  obtain ⟨W, hW, i, hi⟩ := exists_ambient_open s U hU
  exact ⟨W, hW, i, hi, fun T ↦ intersection_over_open s W T U i hi, ⟨sectionsIso W K⟩⟩

/-- Evaluation at a chart, with the module category inferred from the diagram. -/
@[expose] def value (V : Charts) (K : CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} R)) :
    Plus (ModuleCat.{u} R) :=
  Plus.Q.obj (((evaluation Charts (ModuleCat.{u} R)).obj V).mapCochainComplexPlus.obj K)

variable (V : Chart (fibreStructure f C)) [IsOpenImmersion V.U.hom]

/-- The comparison for a complex given as an ordinary diagram in natural degrees. -/
@[expose] def diagramIso (Z : Charts ⥤ CochainComplex (ModuleCat.{u} R) ℕ) :
    DiagramRoof.sections (onOpen V (DiagramRoof.plus Z)) ≅
      value f V (DiagramRoof.plus Z) :=
  sectionsIso V (DiagramRoof.plus Z)

/-- Paper: Complete II.3.5.2.2, p. 189. Over the lifted open `V`,
the derived limit of the ordinary forms diagram is its value on `V`. -/
@[expose] def openFormsIso :
    DiagramRoof.sections (onOpen V (DiagramRoof.plus (AmbientChange.diagram f C a n s))) ≅
      value f V (DiagramRoof.plus (AmbientChange.diagram f C a n s)) :=
  diagramIso f V (AmbientChange.diagram f C a n s)

end Sections

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
