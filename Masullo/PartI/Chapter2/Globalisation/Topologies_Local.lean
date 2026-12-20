module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Masullo.PartI.Chapter2.Globalisation.Topologies_Local_Imports

/-! # Affine étale acyclicity after change of coefficients

On the site of affine étale charts, finite covers suffice. A finite-limit preserving
functor on coefficients therefore preserves sheaves. An exact functor carries
injectives to sheaves acyclic for sections on every chart, by finite Čech descent.
This lets us use the comparison at q = 1 separately from the locus where q − 1
is invertible in Complete I.2.3.3.1. -/

noncomputable section
namespace Masullo.Complete.Globalisation.AffineDescent
open AlgebraicGeometry CategoryTheory Limits Opposite Stacks.CechSite

local notation "Ab" => (AddCommGrpCat : Type 1)
variable {X : Scheme.{0}}
local notation "K" => Scheme.AffineEtale.topology X

open Masullo.Foundations.ChartSite.EtaleChart in
private theorem finite_cover (U : X.AffineEtale) (S : Sieve U) (hS : S ∈ (K) U) :
    ∃ E : PreZeroHypercover.{0} U, Finite E.I₀ ∧ E.sieve₀ ∈ (K) U ∧ E.sieve₀ ≤ S := by
  choose V f hf hx using (mem_affineEtale_topology U S).mp hS
  have ho (x) : IsOpen (Set.range (Spec.map (f x).left.unop)) := by
    let g := (Scheme.AffineEtale.Spec X).map (f x)
    exact g.left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let E : PreZeroHypercover.{0} U := ⟨t, fun i => V i.val, fun i => f i.val⟩
  refine ⟨E, inferInstanceAs (Finite (↥t)), ?_, ?_⟩
  · apply (mem_affineEtale_topology _ _).mpr
    intro x
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨V i, f i, Sieve.ofArrows_mk E.X E.f ⟨i, hi⟩, h⟩
  · rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact fun i => hf i.val

private def finiteFamily (X : Scheme.{0}) :
    GrothendieckTopology.OneHypercoverFamily.{0} (Scheme.AffineEtale.topology X) :=
  fun _ E => Finite E.I₀ ∧ Finite E.I₁'

private theorem finite_generates (X : Scheme.{0}) : (finiteFamily X).IsGenerating := by
  constructor
  intro U S hS
  obtain ⟨E, hE, hm, hl⟩ := finite_cover U S hS
  refine ⟨.mk' E.toPreOneHypercover hm (fun i j => (Scheme.AffineEtale.topology X).superset_covering
    (sieve₁'_toPreOneHypercover_eq_top E i j).ge ((Scheme.AffineEtale.topology X).top_mem _)), ⟨hE, ?_⟩, hl⟩
  exact inferInstanceAs (Finite (Σ _ : E.I₀ × E.I₀, PUnit.{1}))

/-- A left exact change of coefficients preserves sheaves on affine étale charts. -/
public theorem isSheaf_postcompose {A B : Type*} [Category* A] [Category* B]
    (F : X.AffineEtaleᵒᵖ ⥤ A) (hF : Presheaf.IsSheaf K F) (G : A ⥤ B)
    [PreservesFiniteLimits G] : Presheaf.IsSheaf K (F ⋙ G) := by
  classical
  have := finite_generates X
  apply ((finiteFamily X).isSheaf_iff _).mpr
  intro U E hE
  let J := E.multicospanShape
  let : Fintype J.L := @Fintype.ofFinite _ hE.1
  let : Fintype J.R := @Fintype.ofFinite _ hE.2
  have : PreservesLimitsOfShape (WalkingMulticospan J) G := inferInstance
  exact ⟨Multifork.isLimitMapOfPreserves (E.multifork F) G (E.isLimitMultifork ⟨F, hF⟩)⟩

section Cech

open CategoryTheory.Abelian AlgebraicTopology

variable {C : Type 1} [Category.{0} C] {U : C} (E : PreZeroHypercover.{0} U)
  [∀ (n : ℕ) (i : Fin (n+1) → E.I₀), HasProduct (fun a => Over.mk (E.f (i a)))]

/-- The exact Hom argument of Stacks 03OR, as in VanishingOnCofinalCoverings,
with the object universe one larger than the covering-index universe. -/
private theorem cech_injective (I : Cᵒᵖ ⥤ Ab) [Injective I] (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology E I p) := by
  let L := AddCommGrpCat.uliftFunctor.{1,0}
  let D := integralCechComplex.{0,0,1,0} E
  have hd : D.ExactAt p := (HomologicalComplex.exactAt_iff_isZero_homology _ p).2
    (integralCechComplex_homology_isZero.{0,0,1,0} E p hp)
  have : (preadditiveYoneda.obj I).PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).1 inferInstance
  have : (preadditiveYoneda.obj I).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have hHom : ((homComplexFunctor D).obj I).ExactAt p :=
    ShortComplex.Exact.map hd.op (preadditiveYoneda.obj I)
  have hLift := hHom.of_iso ((homIntegralCechComplexIso.{0,0,1,0} E).app I)
  have hMap := hLift.of_iso (cechComplexCompCoefficientsIso E L I).symm
  have hExact : (cechComplex E I).ExactAt p :=
    ((cechComplex E I).sc p |>.exact_map_iff_of_faithful L).1 hMap
  exact hExact.isZero_homology

variable {A : Type 1} [Category.{0} A] [Abelian A] [HasProducts.{0} A]

/-- Variant of Stacks.CechSite.cechComplexCompCoefficientsIso for finite covers.
It suffices for the functor to preserve finite products. -/
private def cechFinite [Finite E.I₀] (G : A ⥤ Ab) [G.Additive] [PreservesFiniteLimits G]
    (F : Cᵒᵖ ⥤ A) :
    (G.mapHomologicalComplex _).obj (cechComplex E F) ≅ cechComplex E (F ⋙ G) := by
  let P := (Over.forget U).op ⋙ F
  let T : CosimplicialObject A := (cechSimplicialObject E).rightOp ⋙
    (FormalCoproduct.evalOp.{0} (Over U) A).obj P
  let V : CosimplicialObject Ab := (cechSimplicialObject E).rightOp ⋙
    (FormalCoproduct.evalOp.{0} (Over U) Ab).obj (P ⋙ G)
  have hfin (n : SimplexCategory) :
      Finite (((cechSimplicialObject E).rightOp.obj n).unop.I) :=
    inferInstanceAs (Finite (Fin (n.len+1) → E.I₀))
  let e : T ⋙ G ≅ V := NatIso.ofComponents (fun n => by
    let Y := ((cechSimplicialObject E).rightOp.obj n).unop
    let : Fintype Y.I := @Fintype.ofFinite _ (hfin n)
    exact PreservesProduct.iso G (fun i => P.obj (op (Y.obj i)))) (by
      intro Y Z f
      apply Pi.hom_ext
      intro i
      dsimp only [T, V, Functor.comp_map, Functor.comp_obj, FormalCoproduct.evalOp]
      simp only [PreservesProduct.iso_hom, Category.assoc, piComparison_comp_π,
        Pi.lift_comp_π, piComparison_comp_π_assoc, ← G.map_comp])
  let e' : (G.mapHomologicalComplex _).obj (cechComplex E F) ≅
      (alternatingCofaceMapComplex Ab).obj (T ⋙ G) := by
    refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun i j hij => ?_
    obtain rfl : i + 1 = j := hij
    change 𝟙 _ ≫ (AlternatingCofaceMapComplex.obj (T ⋙ G)).d i (i + 1) =
      G.map ((AlternatingCofaceMapComplex.obj T).d i (i + 1)) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
      AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl
  exact e' ≪≫ (alternatingCofaceMapComplex Ab).mapIso e

private theorem cech_exact [Finite E.I₀] (F : Cᵒᵖ ⥤ A)
    (V : A ⥤ Ab) [V.Additive] [V.Faithful] [PreservesFiniteLimits V] [V.PreservesHomology]
    (h : Injective (F ⋙ V))
    (G : A ⥤ Ab) [G.Additive] [PreservesFiniteLimits G] [G.PreservesHomology]
    (p : ℕ) (hp : 0 < p) : IsZero (cechCohomology E (F ⋙ G) p) := by
  have h₀ : (cechComplex E (F ⋙ V)).ExactAt p :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ p).2 (cech_injective E _ _ hp)
  have h₁ : (cechComplex E F).ExactAt p :=
    ((cechComplex E F).sc p |>.exact_map_iff_of_faithful V).1
      (h₀.of_iso (cechFinite E V F).symm)
  have h₂ : ((G.mapHomologicalComplex _).obj (cechComplex E F)).ExactAt p :=
    ShortComplex.Exact.map h₁ G
  exact (h₂.of_iso (cechFinite E G F)).isZero_homology

end Cech

/-- Exact change of coefficients on the affine étale site takes a sheaf with
injective underlying presheaf of abelian groups to a sheaf acyclic on each chart. -/
public theorem isZero_after_change {A : Type 1} [Category.{0} A] [Abelian A] [HasProducts.{0} A]
    (F : X.AffineEtaleᵒᵖ ⥤ A) (hF : Presheaf.IsSheaf K F)
    (V : A ⥤ Ab) [V.Additive] [V.Faithful] [PreservesFiniteLimits V] [V.PreservesHomology]
    (h : Injective (F ⋙ V))
    (G : A ⥤ Ab) [G.Additive] [PreservesFiniteLimits G] [G.PreservesHomology]
    [HasExt.{0} (Sheaf K Ab)]
    (U : X.AffineEtale) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H'.{0} (⟨F ⋙ G, isSheaf_postcompose F hF G⟩ : Sheaf K Ab) p U) := by
  have products (T : X.AffineEtale) : HasFiniteProducts (Over T) := by
    have := Over.over_hasTerminal T
    have : HasBinaryProducts (Over T) := Over.ConstructProducts.over_binaryProduct_of_pullback
    exact hasFiniteProducts_of_has_binary_and_terminal
  let Cov := fun T : X.AffineEtale =>
    { E : { E : PreZeroHypercover.{0} T // E.sieve₀ ∈ (K) T } | Finite E.val.I₀ }
  refine sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives.{0,0,0,1}
    K Set.univ Cov (fun _ _ _ _ => by infer_instance)
    (fun _ _ => ⟨trivial, fun _ => trivial, fun _ _ => trivial⟩)
    ?_ _ ?_ U trivial p hp
  · intro T _ R hR
    obtain ⟨E, he, hm, hl⟩ := finite_cover T R hR
    exact ⟨⟨E, hm⟩, he, hl⟩
  · intro T E hE n hn
    have : Finite E.val.I₀ := hE
    exact cech_exact E.val F V h G n hn

end Masullo.Complete.Globalisation.AffineDescent
