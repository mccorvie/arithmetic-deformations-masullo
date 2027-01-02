module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Prismatic
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_TateReduction

/-!
# The signed edge with the Hodge–Tate identification

Complete II.3.8.1.2, p. 207. Move the coefficient isomorphism through
the derived boundary before taking classical cohomology. This applies
the single-sheaf calculation directly to the sheaf of twisted forms.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite
open Masullo.Foundations.PrismaticSite HodgeTateChart TateTwist HodgeTate ContinuousForms

universe u
attribute [local instance] HasDerivedCategory.standard

section Shift

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (G : DerivedCategory C ⥤ DerivedCategory D) [G.CommShift ℤ]

private theorem shift_naturality {A B : C} (f : A ⟶ B) :
    G.map ((singleFunctor C 1).map f) ≫
      G.map (((singleFunctors C).shiftIso (-1) 1 0 (neg_add_cancel 1)).inv.app B) ≫
      (G.commShiftIso (-1 : ℤ)).hom.app ((singleFunctor C 0).obj B) =
    G.map (((singleFunctors C).shiftIso (-1) 1 0 (neg_add_cancel 1)).inv.app A) ≫
      (G.commShiftIso (-1 : ℤ)).hom.app ((singleFunctor C 0).obj A) ≫
      (G.map ((singleFunctor C 0).map f))⟦(-1 : ℤ)⟧' := by
  have h := ((singleFunctors C).shiftIso (-1) 1 0 (neg_add_cancel 1)).inv.naturality f
  dsimp only [Functor.comp_map] at h
  erw [← G.map_comp_assoc, h, G.map_comp, Category.assoc,
    (G.commShiftIso (-1 : ℤ)).hom.naturality]
  rfl

theorem unshift_natural {A B : C} (f : A ⟶ B) :
    (homologyFunctor D 2).map (G.map ((singleFunctor C 1).map f)) ≫
      (unshift G B 2 1 rfl).hom =
    (unshift G A 2 1 rfl).hom ≫
      (homologyFunctor D 1).map (G.map ((singleFunctor C 0).map f)) := by
  let H := homologyFunctor D 2
  have h := shift_naturality G f
  have e := ((homologyFunctor D 0).shiftIso (-1) 2 1 rfl).hom.naturality
    (G.map ((singleFunctor C 0).map f))
  dsimp only [Functor.comp_map] at e
  simp only [unshift, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Category.assoc]
  erw [← H.map_comp_assoc, h, ← Category.assoc _ _ ((G.map _)⟦(-1 : ℤ)⟧'), H.map_comp,
    Category.assoc, e]
  rfl

end Shift

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}

section Naturality

variable {S : Type u} [CommRing S] {F G : Sheaf (JEt Y) (ModuleCat.{u + 1} S)}

theorem overlapSection_map (V : FormalEt Y) (f : F ⟶ G)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj
      ((chartSections Y S V).obj ((singleFunctor _ 1).obj F))) :
    overlapSection G V ((homologyFunctor (ModuleCat.{u + 1} S) 1).map
      ((chartSections Y S V).map ((singleFunctor _ 1).map f)) z) =
      f.hom.app (op V) (overlapSection F V z) := by
  have e := congrArg (fun g => (sectionsAt (JEt Y) S V).map g)
    ((singleFunctorCompHomologyFunctorIso _ 1).hom.naturality f)
  exact (congrArg (((singleFunctorCompHomologyFunctorIso _ 1).hom.app G).hom.app (op V))
    (toCohomologySheaf_natural_apply Y S ((singleFunctor _ 1).map f) 1 V z)).trans
      (ConcreteCategory.congr_hom e _)

end Naturality

local notation "C₀" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "W" => FormalEt.whole Y
local notation "Γ" => chartSections Y C₀ W
local notation "Ω" => twistedOmega Y 1 0

variable {V₀ V₁ Z : FormalEt Y} {f₀ : V₀ ⟶ FormalEt.whole Y} {f₁ : V₁ ⟶ FormalEt.whole Y} {a : Z ⟶ V₀} {b : Z ⟶ V₁}

private theorem transport_single (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (F : Sheaf (JEt Y) (ModuleCat.{u + 1} C₀)) (g : F ⟶ Ω)
    (z : (homologyFunctor (ModuleCat.{u + 1} C₀) 1).obj
      ((chartSections Y C₀ Z).obj ((singleFunctor _ 1).obj F))) :
    (homologyFunctor (ModuleCat.{u + 1} C₀) 1).map ((Γ).map ((singleFunctor _ 0).map g))
      ((unshift Γ F 2 1 rfl).hom (h.chartBoundary _ z)) =
    (unshift Γ Ω 2 1 rfl).hom (h.chartBoundary _
      ((homologyFunctor (ModuleCat.{u + 1} C₀) 1).map
        ((chartSections Y C₀ Z).map ((singleFunctor _ 1).map g)) z)) :=
  (ConcreteCategory.congr_hom (unshift_natural Γ g) (h.chartBoundary _ z)).symm.trans
    (congrArg (unshift Γ Ω 2 1 rfl).hom
      (ConcreteCategory.congr_hom (h.chartBoundary_natural ((singleFunctor _ 1).map g)) z).symm)

/-- The forms edge on a boundary can be calculated on the single sheaf
of twisted one-forms, with its actual overlap section. -/
theorem formsEdge_boundary (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} C₀))) (hk : K.IsGE 0)
    (w : ∀ j : ℕ, twistedOmega Y j 0 ≅ (homologyFunctor _ j).obj K)
    (hv : ∀ (i : ℤ) (j : ℕ), ¬(i = 0 ∧ j = 0) → ¬(i = 1 ∧ j = 1) → IsZero (formsCohomology Y j 0 i))
    (z : (homologyFunctor (ModuleCat.{u + 1} C₀) 1).obj ((chartSections Y C₀ Z).obj K))
    (s : (Ω).obj.obj (op Z))
    (hs : (toCohomologySheaf Y C₀ K 1).app (op Z) z = (w 1).hom.hom.app (op Z) s) :
    ∃ t, overlapSection Ω Z t = s ∧
      (chartCohomologyIso C₀ W Ω 1).hom
        ((formsEdge Y K hk w hv).hom (h.chartBoundary K z)) = h.singleEdge Ω t := by
  obtain ⟨h₀₂, h₂₀, h₃₀, he⟩ := formsEdge_def Y K hk w hv
  obtain ⟨x, hx, hxy⟩ := h.edge_boundary K hk h₀₂ h₂₀ h₃₀ z
  let F := (homologyFunctor (Sheaf (JEt Y) (ModuleCat.{u + 1} C₀)) 1).obj K
  let H := homologyFunctor (ModuleCat.{u + 1} C₀) 1
  let g := (w 1).inv
  refine ⟨H.map ((chartSections Y C₀ Z).map ((singleFunctor _ 1).map g)) x,
    (overlapSection_map Z g x).trans ?_, ?_⟩
  · exact (congrArg (g.hom.app _) (hx.trans hs)).trans
      (ConcreteCategory.congr_hom (congrArg (sectionsAt (JEt Y) C₀ Z).map
        (w 1).hom_inv_id) s)
  · have ha := (ModuleCat.mono_iff_injective (chartCohomologyIso C₀ W F 1).hom).mp
      inferInstance (show (chartCohomologyIso C₀ W F 1).hom _ =
        (chartCohomologyIso C₀ W F 1).hom ((unshift Γ F 2 1 rfl).hom
          (h.chartBoundary _ x)) from hxy)
    rw [he]
    exact congrArg (chartCohomologyIso C₀ W Ω 1).hom
      ((congrArg (H.map ((Γ).map ((singleFunctor _ 0).map g))) ha).trans
        (h.transport_single F g x))

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
