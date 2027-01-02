module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Shift
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard

open DiagramExtension

-- The square on a cochain model, as in CrystallineFrobeniusDiagram_Extension.
section Square
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

private theorem compIso_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (T ⋙ R).mapDerivedCategoryFactors.inv.app K := by
  have hi : (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (ComplexShape.up ℤ)).hom.app K =
      𝟙 _ := by
    ext n : 1
    rfl
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    ((congrArg DerivedCategory.Q.map hi).trans (DerivedCategory.Q.map_id _))).trans
      (Category.id_comp _)))

private theorem compIso_inv_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).inv.app (DerivedCategory.Q.obj K) =
      (T ⋙ R).mapDerivedCategoryFactors.hom.app K ≫
        R.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app K) := by
  rw [← cancel_epi ((Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app, compIso_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl

private theorem square_app_Q {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ⟶ L ⋙ S) (K : CochainComplex A ℤ) :
    (DiagramExtension.square a).app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K) ≫
        S.mapDerivedCategoryFactors.inv.app ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        S.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app K) := by
  unfold DiagramExtension.square
  rw [NatTrans.comp_app, NatTrans.comp_app, compIso_app_Q, compIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

end Square

variable {D : Type (u + 1)} [SmallCategory D] {J : GrothendieckTopology D}
  {S : Type u} [CommRing S] {W V₀ V₁ V₀₁ : D}
  {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}

local notation "ev" => evaluation Dᵒᵖ (ModuleCat S)
local notation "E" V => Functor.mapHomologicalComplex (Functor.obj ev (op V)) (ComplexShape.up ℤ)
local notation "RS" V => evalDerived (R := S) (op V)

variable {B : Type u} [CommRing B] (σ : B →+* S)

local notation "res" => ModuleCat.restrictScalars σ
local notation "diag" => resDiagFunctor (D₀ := Dᵒᵖ) σ
local notation "resC" => Functor.mapHomologicalComplex res (ComplexShape.up ℤ)
local notation "diagC" => Functor.mapHomologicalComplex diag (ComplexShape.up ℤ)
local notation "V" Z:arg => evalDerived (R := B) (op Z)

section Restrict

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

private def sequenceIso (h : TwoCharts J f₀ f₁ a b) (K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ) :
    (h.sequence K).map resC ≅ h.sequence ((diagC).obj K) := by
  refine ShortComplex.isoMk (Iso.refl _) ((resC).mapBiprod ((E V₀).obj K) ((E V₁).obj K))
    (Iso.refl _) ?_ ?_
  · erw [Iso.refl_hom, Category.id_comp]
    exact (biprod.map_lift_mapBiprod (resC) _ _
      (((ev).map f₀.op).mapHomologicalComplex _ |>.app K)
      (((ev).map f₁.op).mapHomologicalComplex _ |>.app K)).symm
  · erw [Iso.refl_hom, Category.comp_id]
    dsimp only [ShortComplex.map_g, sequence]
    erw [Functor.map_sub, Functor.map_comp, Functor.map_comp, Functor.mapBiprod_hom,
      Preadditive.comp_sub, biprod.lift_snd_assoc, biprod.lift_fst_assoc]
    rfl

theorem sequence_restrict (h : TwoCharts J f₀ f₁ a b) {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (hk : (h.sequence K).ShortExact) : (h.sequence ((diagC).obj K)).ShortExact :=
  ShortComplex.shortExact_of_iso (h.sequenceIso σ K) (hk.map_of_exact resC)

private theorem delta_restrict (h : TwoCharts J f₀ f₁ a b) {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (hk : (h.sequence K).ShortExact) :
    triangleOfSESδ (hk.map_of_exact resC) = triangleOfSESδ (h.sequence_restrict σ hk) := by
  have e := triangleOfSESδ_naturality (hk.map_of_exact resC)
    (h.sequence_restrict σ hk) (h.sequenceIso σ K).hom
  dsimp only [sequenceIso, ShortComplex.isoMk_hom_τ₁, ShortComplex.isoMk_hom_τ₃, Iso.refl_hom] at e
  erw [Q.map_id, Q.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at e
  exact e

/-- Restricting coefficients preserves the existence of a short exact section model. -/
theorem resolved_restrict (h : TwoCharts J f₀ f₁ a b) {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hx : h.Resolved X) : h.Resolved ((diag).mapDerivedCategory.obj X) := by
  obtain ⟨K, hk, ⟨e⟩⟩ := hx
  exact ⟨_, h.sequence_restrict σ hk,
    ⟨(diag).mapDerivedCategory.mapIso e ≪≫ (diag).mapDerivedCategoryFactors.app K⟩⟩

end Restrict

section Evaluation

private theorem square_model (K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ) (Z : D) :
    (evalSquare Dᵒᵖ σ (op Z)).app (Q.obj K) ≫
      (res).mapDerivedCategory.map (((ev).obj (op Z)).mapDerivedCategoryFactors.hom.app K) ≫
        (res).mapDerivedCategoryFactors.hom.app ((E Z).obj K) =
    (V Z).map ((diag).mapDerivedCategoryFactors.hom.app K) ≫
      ((evaluation Dᵒᵖ (ModuleCat.{u + 1} B)).obj (op Z)).mapDerivedCategoryFactors.hom.app
        ((diagC).obj K) := by
  have hi : (NatTrans.mapHomologicalComplex (evalResIso σ (op Z)).hom (ComplexShape.up ℤ)).app K = 𝟙 _ := by
    ext n : 1
    rfl
  unfold evalSquare
  erw [square_app_Q, hi, Q.map_id]
  erw [Category.id_comp, Category.assoc, Category.assoc, Category.assoc]
  erw [← Functor.map_comp_assoc _ (((ev).obj (op Z)).mapDerivedCategoryFactors.inv.app K),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app,
    Category.comp_id]
  rfl

private theorem square_atModel {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} {K : CochainComplex (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (e : X ≅ Q.obj K) (Z : D) :
    (evalSquare Dᵒᵖ σ (op Z)).app X ≫ (res).mapDerivedCategory.map (atModel e Z).hom ≫
      (res).mapDerivedCategoryFactors.hom.app ((E Z).obj K) =
    (atModel ((diag).mapDerivedCategory.mapIso e ≪≫ (diag).mapDerivedCategoryFactors.app K) Z).hom := by
  change _ ≫ (res).mapDerivedCategory.map ((RS Z).map e.hom ≫
    ((ev).obj (op Z)).mapDerivedCategoryFactors.hom.app K) ≫ _ =
    (V Z).map ((diag).mapDerivedCategory.map e.hom ≫ (diag).mapDerivedCategoryFactors.hom.app K) ≫
      ((evaluation Dᵒᵖ (ModuleCat.{u + 1} B)).obj (op Z)).mapDerivedCategoryFactors.hom.app
        ((diagC).obj K)
  erw [(res).mapDerivedCategory.map_comp, (V Z).map_comp,
    Category.assoc ((res).mapDerivedCategory.map ((RS Z).map e.hom))]
  erw [← (evalSquare Dᵒᵖ σ (op Z)).naturality_assoc e.hom, square_model, Category.assoc ((V Z).map ((diag).mapDerivedCategory.map e.hom))]
  rfl

end Evaluation

section Compatibility

private theorem transport {C C₁ : Type*} [Category* C] [Category* C₁]
    [HasShift C ℤ] [HasShift C₁ ℤ] (F : C ⥤ C₁) [F.CommShift ℤ]
    {X Y X₁ Y₁ : C} {A B A₁ B₁ : C₁} (i : X ≅ X₁) (j : Y ≅ Y₁)
    (k : A ≅ A₁) (l : B ≅ B₁) (u : A ⟶ F.obj X) (v : B ⟶ F.obj Y)
    (p : F.obj X₁ ≅ A₁) (q : F.obj Y₁ ≅ B₁)
    (δ : X₁ ⟶ Y₁⟦(1 : ℤ)⟧) (ε : A₁ ⟶ B₁⟦(1 : ℤ)⟧)
    (hu : u ≫ F.map i.hom ≫ p.hom = k.hom)
    (hv : v ≫ F.map j.hom ≫ q.hom = l.hom)
    (he : F.map δ = p.hom ≫ ε ≫ q.inv⟦(1 : ℤ)⟧' ≫
      (F.commShiftIso (1 : ℤ)).inv.app Y₁) :
    (k.hom ≫ ε ≫ l.inv⟦(1 : ℤ)⟧') ≫ v⟦(1 : ℤ)⟧' =
      u ≫ ShiftedHom.map (i.hom ≫ δ ≫ j.inv⟦(1 : ℤ)⟧') F := by
  have hv₁ : l.inv ≫ v = q.inv ≫ F.map j.inv := by
    rw [Iso.inv_comp_eq, ← hv, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  simp only [ShiftedHom.map, F.map_comp, Category.assoc]
  rw [← Functor.map_comp, hv₁, Functor.map_comp, he]
  simp only [Category.assoc]
  erw [(F.commShiftIso (1 : ℤ)).hom.naturality j.inv, Iso.inv_hom_id_app_assoc,
    reassoc_of% hu]
  rfl
end Compatibility

/-- Scalar restriction respects the derived connecting arrow, via the very
evaluation square used by the reduction unit. -/
theorem boundary_restrict (h : TwoCharts J f₀ f₁ a b) {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hx : h.Resolved X) :
    h.boundary (h.resolved_restrict σ hx) ≫
        ((evalSquare Dᵒᵖ σ (op W)).app X)⟦(1 : ℤ)⟧' =
      (evalSquare Dᵒᵖ σ (op V₀₁)).app X ≫
        ShiftedHom.map (h.boundary hx) (ModuleCat.restrictScalars.{u + 1} σ).mapDerivedCategory := by
  let K := hx.choose
  let e := hx.choose_spec.2.some
  have hk : (h.sequence K).ShortExact := hx.choose_spec.1
  let d := (diag).mapDerivedCategory.mapIso e ≪≫ (diag).mapDerivedCategoryFactors.app K
  rw [h.boundary_def hx e hk, h.boundary_def _ d (h.sequence_restrict σ hk)]
  let T := ModuleCat.restrictScalars.{u + 1} σ
  refine transport T.mapDerivedCategory (atModel e V₀₁) (atModel e W) (atModel d V₀₁)
    (atModel d W) _ _ (T.mapDerivedCategoryFactors.app ((E V₀₁).obj K))
    (T.mapDerivedCategoryFactors.app ((E W).obj K)) (triangleOfSESδ hk)
    (triangleOfSESδ (h.sequence_restrict σ hk)) (square_atModel σ e V₀₁)
    (square_atModel σ e W) ?_
  erw [map_triangleOfSESδ, h.delta_restrict σ hk]
  rfl

/-- Compatibility with a map to a diagram with reduced coefficients. In particular
the morphism can be the derived extension-of-scalars unit. -/
theorem boundary_reduction (h : TwoCharts J f₀ f₁ a b)
    {Y : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u + 1} B)} {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hy : h.Resolved Y) (hx : h.Resolved X) (g : Y ⟶ (diag).mapDerivedCategory.obj X) :
    h.boundary hy ≫ ((V W).map g ≫ (evalSquare Dᵒᵖ σ (op W)).app X)⟦(1 : ℤ)⟧' =
      ((V V₀₁).map g ≫ (evalSquare Dᵒᵖ σ (op V₀₁)).app X) ≫
        ShiftedHom.map (h.boundary hx) (ModuleCat.restrictScalars.{u + 1} σ).mapDerivedCategory := by
  rw [Functor.map_comp, ← Category.assoc, ← h.boundary_natural hy (h.resolved_restrict σ hx),
    Category.assoc, h.boundary_restrict σ hx, Category.assoc]

/-- Reduction on chart cohomology, using the canonical evaluation square and
the exactness of restriction of scalars. -/
@[expose] def reduceAt {Y : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u + 1} B)}
    {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))} (g : Y ⟶ (diag).mapDerivedCategory.obj X) (Z : D) (i : ℤ) :
    (homologyFunctor (ModuleCat.{u + 1} B) i).obj ((V Z).obj Y) ⟶
      (res).obj ((homologyFunctor (ModuleCat.{u + 1} S) i).obj ((RS Z).obj X)) :=
  (homologyFunctor (ModuleCat.{u + 1} B) i).map
    ((V Z).map g ≫ (evalSquare Dᵒᵖ σ (op Z)).app X) ≫
      ((ModuleCat.restrictScalars.{u + 1} σ).mapDerivedCategoryHomologyIso i).hom.app _

theorem boundaryOne_reduction (h : TwoCharts J f₀ f₁ a b)
    {Y : DerivedCategory (Dᵒᵖ ⥤ ModuleCat.{u + 1} B)} {X : DerivedCategory (Dᵒᵖ ⥤ (ModuleCat.{u + 1} S))}
    (hy : h.Resolved Y) (hx : h.Resolved X) (g : Y ⟶ (diag).mapDerivedCategory.obj X) :
    h.boundaryOne hy ≫ reduceAt σ g W 2 =
      reduceAt σ g V₀₁ 1 ≫ (res).map (h.boundaryOne hx) := by
  let H := homologyFunctor (ModuleCat.{u + 1} B) 0
  let T := ModuleCat.restrictScalars.{u + 1} σ
  have e := (H.shiftMap_comp (h.boundary hy)
    ((V W).map g ≫ (evalSquare Dᵒᵖ σ (op W)).app X) 1 2 rfl).symm.trans
      ((congrArg (fun t => H.shiftMap t 1 2 rfl) (h.boundary_reduction σ hy hx g)).trans
        (H.shiftMap_comp' _ _ 1 2 rfl))
  unfold boundaryOne reduceAt
  erw [← Category.assoc, e, Category.assoc, HodgeTateChart.exactHomology_shiftMap T,
    Category.assoc]
  rfl

section Prismatic

open HodgeTate

/-- The square for the actual derived reduction unit of the prismatic diagram.
Descent is an explicit input on each side. -/
theorem boundaryOne_reducedUnit {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
    (Y : PadicFormalTarget P) (ρ : P.obj.carrier →+* S)
    {Z U₀ U₁ U₀₁ : FormalEt Y} {i₀ : U₀ ⟶ Z} {i₁ : U₁ ⟶ Z}
    {r₀ : U₀₁ ⟶ U₀} {r₁ : U₀₁ ⟶ U₁} (h : TwoCharts (JEt Y) i₀ i₁ r₀ r₁)
    (hy : h.Resolved (chartDiagram Y)) (hx : h.Resolved (reducedPresheaf Y ρ)) :
    h.boundaryOne hy ≫ reduceAt ρ (reducedUnit Y ρ) Z 2 =
      reduceAt ρ (reducedUnit Y ρ) U₀₁ 1 ≫ (ModuleCat.restrictScalars ρ).map (h.boundaryOne hx) :=
  h.boundaryOne_reduction ρ hy hx (reducedUnit Y ρ)

end Prismatic

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
