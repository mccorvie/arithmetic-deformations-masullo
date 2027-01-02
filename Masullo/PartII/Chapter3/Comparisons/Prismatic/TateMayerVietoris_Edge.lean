module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateMayerVietoris_Sign
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateHypercohomology_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Edge

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite DerivedCategory
open Masullo.Foundations.PrismaticSite

universe u
attribute [local instance] HasDerivedCategory.standard

open Masullo.ADIV.TateTwist HodgeTateChart HodgeTate

section Edge

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
  [HasDerivedCategory C] [HasDerivedCategory B]
  (G : DerivedCategory C ⥤ DerivedCategory B) [G.CommShift ℤ] [G.IsTriangulated]
  (K : DerivedCategory C)

private theorem lower_one
    (hg : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (G.obj X).IsGE n) :
    IsIso ((homologyFunctor B 1).map (G.map ((TStructure.t.truncLTι 2).app K))) := by
  have := hg ((TStructure.t.truncGE 2).obj K) 2
    (inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE 2).obj K) 2))
  exact isIso_homology_first (G.map_distinguished _ (TStructure.t.triangleLTGE_distinguished 2 K))
    (i := 0) rfl (isZero_of_isGE (G.obj ((TStructure.t.truncGE 2).obj K)) 2 0 (by decide)) (isZero_of_isGE (G.obj ((TStructure.t.truncGE 2).obj K)) 2 1 (by decide))

private theorem factor_edge
    (hg : ∀ (X : DerivedCategory C) (n : ℤ), X.IsGE n → (G.obj X).IsGE n) (hk : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor B 0).obj (G.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor B 2).obj (G.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor B 3).obj (G.obj ((singleFunctor C 0).obj
      ((homologyFunctor C 0).obj K))))) :
    ∃ g : (TStructure.t.truncLT 2).obj K ⟶ (singleFunctor C 1).obj ((homologyFunctor C 1).obj K),
      (homologyFunctor C 1).map g ≫ (singleFunctorCompHomologyFunctorIso C 1).hom.app _ =
        (homologyFunctor C 1).map ((TStructure.t.truncLTι 2).app K) ∧
      (homologyFunctor B 2).map (G.map ((TStructure.t.truncLTι 2).app K)) ≫
        (edgeIso G hg hk h₀₂ h₂₀ h₃₀).hom =
        (homologyFunctor B 2).map (G.map g) ≫
          (unshift G ((homologyFunctor C 1).obj K) 2 1 rfl).hom := by
  obtain ⟨e, he, hi, hj, hu, hv, hd⟩ := edgeIso_def G hg hk h₀₂ h₂₀ h₃₀
  let u := (TStructure.t.truncGEπ 1).app ((TStructure.t.truncLT 2).obj K)
  let v := (TStructure.t.truncLTι 2).app K
  let p := (asIso ((homologyFunctor C 1).map u)).symm ≪≫ asIso ((homologyFunctor C 1).map v)
  refine ⟨u ≫ (e ≪≫ (singleFunctor C 1).mapIso p).hom, ?_, ?_⟩
  · dsimp only [Iso.trans_hom, Functor.mapIso_hom]
    erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← Functor.comp_map (F := singleFunctor C 1),
      (singleFunctorCompHomologyFunctorIso C 1).hom.naturality, reassoc_of% he]
    exact IsIso.hom_inv_id_assoc _ _
  · erw [hd, G.map_comp u, Functor.map_comp, Category.assoc _ _ (unshift G _ 2 1 rfl).hom]
    exact IsIso.hom_inv_id_assoc _ _

end Edge

section Formal

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
  {S : Type u} [CommRing S] {W V₀ V₁ V₀₁ : FormalEt Y}
  {f₀ : V₀ ⟶ W} {f₁ : V₁ ⟶ W} {a : V₀₁ ⟶ V₀} {b : V₀₁ ⟶ V₁}

local notation "Γ" V:arg => chartSections Y S V

/-- The connecting map for the derived sections of a sheaf complex. -/
@[expose] def chartBoundary (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} S))) :
    (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ V₀₁).obj K) ⟶ (homologyFunctor (ModuleCat.{u + 1} S) 2).obj ((Γ W).obj K) :=
  h.boundaryOne (h.resolved_sections K)

theorem chartBoundary_natural (h : TwoCharts (JEt Y) f₀ f₁ a b)
    {K L : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} S))} (g : K ⟶ L) :
    (homologyFunctor (ModuleCat.{u + 1} S) 1).map ((Γ V₀₁).map g) ≫ h.chartBoundary L =
      h.chartBoundary K ≫ (homologyFunctor (ModuleCat.{u + 1} S) 2).map ((Γ W).map g) :=
  h.boundaryOne_natural (h.resolved_sections K) (h.resolved_sections L)
    ((sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor.map g)

/-- The image in the sheaf of the overlap class on a single sheaf in degree one. -/
@[expose] def overlapSection (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) (U : FormalEt Y) :
    (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ U).obj ((singleFunctor _ 1).obj F)) ⟶ F.obj.obj (op U) :=
  (toCohomologySheaf Y S ((singleFunctor _ 1).obj F) 1).app (op U) ≫
    ((singleFunctorCompHomologyFunctorIso _ 1).hom.app F).hom.app (op U)

/-- The signed edge in the single-sheaf case, including the comparison with classical
right derived sections. -/
@[expose] def singleEdge (h : TwoCharts (JEt Y) f₀ f₁ a b) (F : Sheaf (JEt Y) (ModuleCat.{u + 1} S)) :
    (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ V₀₁).obj ((singleFunctor _ 1).obj F)) ⟶ cohomologyAt W F 1 :=
  h.chartBoundary ((singleFunctor _ 1).obj F) ≫ (unshift (Γ W) F 2 1 rfl).hom ≫
    (chartCohomologyIso S W F 1).hom

/-- The lower truncation lifts every overlap class. Projection to the middle
cohomology carries the boundary to the single-sheaf boundary with the same sign.
Both the overlap section and its image through the classical chart comparison
are tracked. -/
theorem edge_boundary (h : TwoCharts (JEt Y) f₀ f₁ a b)
    (K : DerivedCategory (Sheaf (JEt Y) (ModuleCat.{u + 1} S))) (hk : K.IsGE 0)
    (h₀₂ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 0).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 2).obj K)))))
    (h₂₀ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 2).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 0).obj K)))))
    (h₃₀ : IsZero ((homologyFunctor (ModuleCat.{u + 1} S) 3).obj ((Γ W).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ 0).obj K)))))
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ V₀₁).obj K)) :
    ∃ w : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ V₀₁).obj ((singleFunctor _ 1).obj
      ((homologyFunctor _ 1).obj K))),
      overlapSection _ V₀₁ w = (toCohomologySheaf Y S K 1).app (op V₀₁) z ∧
      (chartCohomologyIso S W _ 1).hom
        ((edgeIso (Γ W) (chartSections_ge Y S W) hk h₀₂ h₂₀ h₃₀).hom (h.chartBoundary K z)) =
          h.singleEdge _ w := by
  let v := (TStructure.t.truncLTι 2).app K
  have hi := lower_one (Γ V₀₁) K (chartSections_ge Y S V₀₁)
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((homologyFunctor (ModuleCat.{u + 1} S) 1).map ((Γ V₀₁).map v))).mp (IsIso.epi_of_iso _) z
  obtain ⟨g, hg, he⟩ := factor_edge (Γ W) K (chartSections_ge Y S W) hk h₀₂ h₂₀ h₃₀
  refine ⟨(homologyFunctor (ModuleCat.{u + 1} S) 1).map ((Γ V₀₁).map g) x, ?_, ?_⟩
  · let F := (homologyFunctor (Sheaf (JEt Y) (ModuleCat.{u + 1} S)) 1).obj K
    have e := congrArg (fun t => (sectionsAt (JEt Y) S V₀₁).map t) hg
    exact (congrArg (((singleFunctorCompHomologyFunctorIso _ 1).hom.app F).hom.app (op V₀₁))
      (toCohomologySheaf_natural_apply Y S g 1 V₀₁ x)).trans
      ((ConcreteCategory.congr_hom e _).trans
        (toCohomologySheaf_natural_apply Y S v 1 V₀₁ x).symm)
  · have hv := ConcreteCategory.congr_hom (h.chartBoundary_natural v) x
    have hw := ConcreteCategory.congr_hom (h.chartBoundary_natural g) x
    let d := edgeIso (Γ W) (chartSections_ge Y S W) hk h₀₂ h₂₀ h₃₀
    let F := (homologyFunctor (Sheaf (JEt Y) (ModuleCat.{u + 1} S)) 1).obj K
    exact congrArg (chartCohomologyIso S W F 1).hom ((congrArg d.hom hv).trans
      ((ConcreteCategory.congr_hom he _).trans
        (congrArg (unshift (Γ W) F 2 1 rfl).hom hw.symm)))

section Comparison

local notation "Ev" V:arg => Functor.mapHomologicalComplex
  (Functor.obj (evaluation (FormalEt Y)ᵒᵖ (ModuleCat S)) (op V)) (ComplexShape.up ℤ)

/-- Comparison on the coefficient sequence. The input and output identifications
are explicit, so the sign does not depend on an arbitrary module isomorphism.
The coefficient comparison is stated on global sections, independently of the cover. -/
theorem singleEdge_eq_of_coefficient (h : TwoCharts (JEt Y) f₀ f₁ a b)
    {T : ShortComplex (Sheaf (JEt Y) (ModuleCat.{u + 1} S))} (ht : T.ShortExact)
    {K : CochainComplex ((FormalEt Y)ᵒᵖ ⥤ (ModuleCat.{u + 1} S)) ℤ}
    (e : (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor.obj ((singleFunctor _ 0).obj T.X₁) ≅ Q.obj K)
    (hk : (h.sequence (K⟦(-1 : ℤ)⟧)).ShortExact)
    (j : T.X₂.obj ⟶ K.X 0) (k : T.X₃.obj ⟶ K.X 1)
    (hd : j ≫ K.d 0 1 = T.g.hom ≫ k)
    (z : (homologyFunctor (ModuleCat.{u + 1} S) 1).obj ((Γ V₀₁).obj ((singleFunctor _ 1).obj T.X₁)))
    (s : T.X₁.obj.obj (op V₀₁)) (q : T.X₃.obj.obj (op W))
    (hs : Represents f₀ f₁ a b T s q)
    (hz : HodgeTateBockstein.Represents ((Ev V₀₁).obj (K⟦(-1 : ℤ)⟧)) 1
      (j.app (op V₀₁) (T.f.hom.app (op V₀₁) s))
      ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel (shiftModel (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor e) V₀₁).hom z))
    {A : CochainComplex (ModuleCat.{u + 1} S) ℤ} (ι : A ⟶ (Ev W).obj K) (t : A.X 1)
    (qt : (homologyFunctor (ModuleCat.{u + 1} S) 0).obj (Q.obj (A⟦(1 : ℤ)⟧)))
    (hrt : HodgeTateBockstein.Represents (A⟦(1 : ℤ)⟧) 0 t qt)
    (hi : ι.f 1 t = k.app (op W) q)
    (hc : (homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel e W).hom
        ((chartCohomologyIso S W T.X₁ 1).inv (connecting W ht q)) =
      (homologyFunctor (ModuleCat.{u + 1} S) 0).shiftMap (triangleOfSESδ (cone_shortExact ι)) 0 1 rfl qt) :
    h.singleEdge T.X₁ z = twoChartClass T.X₁ h s := by
  rw [twoChartClass_eq h ht hs]
  obtain ⟨x, y, hx, hy, he⟩ := hs
  have dh {V : FormalEt Y} (f : V ⟶ W) (a : T.X₂.obj.obj (op V))
      (ha : T.g.hom.app (op V) a = T.X₃.obj.map f.op q) :
      (K.X 1).map f.op (k.app (op W) q) = (K.d 0 1).app (op V) (j.app (op V) a) :=
    (ConcreteCategory.congr_hom (k.naturality f.op) q).symm.trans
      ((congrArg (k.app (op V)) ha.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hd (op V)) a).symm)
  have hh : j.app (op V₀₁) (T.f.hom.app (op V₀₁) s) =
      (K.X 0).map b.op (j.app (op V₁) y) - (K.X 0).map a.op (j.app (op V₀) x) := by
    rw [he, map_sub]
    exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom (j.naturality b.op) y)
      (ConcreteCategory.congr_hom (j.naturality a.op) x)
  rw [hh] at hz
  have hv := h.boundaryOne_unshift (sheafToPresheaf (JEt Y) (ModuleCat.{u + 1} S)).rightDerivedFunctor e
    (h.resolved_sections ((singleFunctor _ 1).obj T.X₁)) hk z _ _ _ (dh f₀ x hx) (dh f₁ y hy) hz
  have hu := coefficient_cocycle ι t qt hrt
  rw [hi, ← hc] at hu
  have eq := HodgeTateBockstein.Represents.unique hv hu
  have hcanc := (ModuleCat.mono_iff_injective ((homologyFunctor (ModuleCat.{u + 1} S) 1).map (atModel e W).hom)).mp
    (@IsIso.mono_of_iso _ _ _ _ _ ((homologyFunctor (ModuleCat.{u + 1} S) 1).map_isIso (atModel e W).hom))
  exact (congrArg (chartCohomologyIso S W T.X₁ 1).hom (hcanc eq)).trans
    (ConcreteCategory.congr_hom (chartCohomologyIso S W T.X₁ 1).inv_hom_id _)

end Comparison

end Formal

end Masullo.ADIV.PrimeComparison.LineCohomology.TwoCharts
