module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Square
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheafification_Shift
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyComp

/-!
# Cohomology and squares of exact functors

Complete, Theorem II.3.8.3.1, pp. 209–210. The comparison of an exact functor with cohomology is
compatible with composites and with derived squares. For a square between two adjunctions `L ⊣ U` as
for sheafification, `underlyingHomology_square` compares the natural maps `Hⁿ(RU K) ⟶ U(Hⁿ K)`
before and after applying the exact functors. This is the abstract form of the compatibility of
cohomology sheaves with a change of coefficients.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations.PrismaticSite
open Masullo.Foundations.PrismaticSite.DiagramExtension (square)
open Masullo.ADIV.PrimeComparison.HodgeTateChart
attribute [local instance] HasDerivedCategory.standard

section Exact

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

private theorem complex_comp (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (n : ℤ) (M : CochainComplex A ℤ) :
    ((F ⋙ G).mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app M =
      (G.mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj M) ≫
        G.map ((F.mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app M) :=
  ShortComplex.mapHomologyIso_comp_hom (M.sc n) F G

private theorem comp_paste {X Y : Type*} [Category* X] [Category* Y] (G : X ⥤ Y)
    {x y z w v : X} {a b c d e : Y} {f₁ : x ⟶ y} {k : y ⟶ z} {k' : z ⟶ y} {m : z ⟶ w}
    {n : w ⟶ v} {u : a ⟶ b} {p : b ⟶ c} {i : c ⟶ d} {i' : d ⟶ c} {q : c ⟶ e} {r : e ⟶ G.obj z}
    {h : a ⟶ G.obj x} {θ : b ⟶ G.obj y} {t : a ⟶ d}
    (hi : i ≫ i' = 𝟙 c) (hk : k' ≫ k = 𝟙 z) (ht : t = u ≫ p ≫ i)
    (hn : u ≫ θ = h ≫ G.map f₁) (hθ : θ = p ≫ q ≫ r ≫ G.map k') :
    t ≫ i' ≫ q ≫ (r ≫ G.map m) ≫ G.map n = h ≫ G.map (f₁ ≫ k ≫ m ≫ n) := by
  have e₁ : h ≫ G.map f₁ ≫ G.map k = u ≫ p ≫ q ≫ r := by
    rw [← reassoc_of% hn, hθ]
    simp only [Category.assoc, ← G.map_comp, hk, G.map_id, Category.comp_id]
  simp only [ht, Category.assoc, reassoc_of% hi, G.map_comp]
  rw [reassoc_of% e₁]

/-- The comparison with cohomology of a composite of exact functors. -/
theorem compIso_homology (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (n : ℤ) (K : DerivedCategory A) :
    (DerivedCategory.homologyFunctor D n).map ((Functor.mapDerivedCategoryCompIso F G).hom.app K) ≫
        ((F ⋙ G).mapDerivedCategoryHomologyIso n).hom.app K =
      (G.mapDerivedCategoryHomologyIso n).hom.app (F.mapDerivedCategory.obj K) ≫
        G.map ((F.mapDerivedCategoryHomologyIso n).hom.app K) := by
  suffices h : Functor.whiskerRight (Functor.mapDerivedCategoryCompIso F G).hom
        (DerivedCategory.homologyFunctor D n) ≫ ((F ⋙ G).mapDerivedCategoryHomologyIso n).hom =
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft F.mapDerivedCategory
        (G.mapDerivedCategoryHomologyIso n).hom ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (F.mapDerivedCategoryHomologyIso n).hom G ≫
            (Functor.associator _ _ _).hom by simpa using NatTrans.congr_app h K
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun M => ?_
  let H := DerivedCategory.homologyFunctor D n
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  refine (congrArg (_ ≫ ·) ((F ⋙ G).mapDerivedCategoryHomologyIso_hom_app_Q n M)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => _ ≫ G.map t)
    (F.mapDerivedCategoryHomologyIso_hom_app_Q n M)).symm
  rw [complex_comp]
  refine comp_paste G (i := H.map ((F ⋙ G).mapDerivedCategoryFactors.inv.app M))
    ((H.map_comp _ _).symm.trans ((congrArg H.map (Iso.inv_hom_id_app _ _)).trans (H.map_id _)))
    (Iso.inv_hom_id_app (DerivedCategory.homologyFunctorFactors B n) _)
    ((congrArg H.map (compIso_app_Q F G M)).trans ((H.map_comp _ _).trans
      (congrArg (_ ≫ ·) (H.map_comp _ _))))
    ((G.mapDerivedCategoryHomologyIso n).hom.naturality _)
    (G.mapDerivedCategoryHomologyIso_hom_app_Q n _)

theorem compIso_inv_homology (F : A ⥤ B) (G : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (n : ℤ) (K : DerivedCategory A) :
    (DerivedCategory.homologyFunctor D n).map ((Functor.mapDerivedCategoryCompIso F G).inv.app K) ≫
        (G.mapDerivedCategoryHomologyIso n).hom.app (F.mapDerivedCategory.obj K) ≫
          G.map ((F.mapDerivedCategoryHomologyIso n).hom.app K) =
      ((F ⋙ G).mapDerivedCategoryHomologyIso n).hom.app K := by
  let H := DerivedCategory.homologyFunctor D n
  refine (congrArg (_ ≫ ·) (compIso_homology F G n K).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((H.map_comp _ _).symm.trans
    ((congrArg H.map (Iso.inv_hom_id_app _ _)).trans (H.map_id _)))).trans (Category.id_comp _))

private theorem square_paste₃ {Y : Type*} [Category* Y] {a b c d e f g : Y} {s : a ⟶ d}
    {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ d} {p : d ⟶ e} {q : c ⟶ e} {q' : b ⟶ f} {r : a ⟶ g}
    {r' : g ⟶ f} {t : f ⟶ e} (hs : s = x ≫ y ≫ z) (h₁ : z ≫ p = q)
    (h₂ : y ≫ q = q' ≫ t) (h₃ : x ≫ q' = r ≫ r') : s ≫ p = r ≫ r' ≫ t := by
  rw [hs, Category.assoc, Category.assoc, h₁, h₂, reassoc_of% h₃]

/-- A derived square on cohomology is the square on the cohomology objects. -/
theorem square_homology {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ⟶ L ⋙ S) (n : ℤ) (K : DerivedCategory A) :
    (DerivedCategory.homologyFunctor D n).map ((square a).app K) ≫
        (S.mapDerivedCategoryHomologyIso n).hom.app (L.mapDerivedCategory.obj K) ≫
          S.map ((L.mapDerivedCategoryHomologyIso n).hom.app K) =
      (R.mapDerivedCategoryHomologyIso n).hom.app (T.mapDerivedCategory.obj K) ≫
        R.map ((T.mapDerivedCategoryHomologyIso n).hom.app K) ≫
          a.app ((DerivedCategory.homologyFunctor A n).obj K) := by
  let H := DerivedCategory.homologyFunctor D n
  refine square_paste₃ ?_ (compIso_inv_homology L S n K)
    (exactHomology_transformation a n K) (compIso_homology T R n K)
  unfold square
  rw [NatTrans.comp_app, NatTrans.comp_app]
  exact (H.map_comp _ _).trans (congrArg (_ ≫ ·) (H.map_comp _ _))

end Exact

section Reflection

variable {B D B' D' : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  [Category* B'] [Category* D'] [Abelian B'] [Abelian D']
  {L : B ⥤ D} {U : D ⥤ B} [L.Additive] [U.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [TauCeti.HasKInjectiveResolutions D] (a : L ⊣ U)
  {L' : B' ⥤ D'} {U' : D' ⥤ B'} [L'.Additive] [U'.Additive]
  [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
  [TauCeti.HasKInjectiveResolutions D'] (a' : L' ⊣ U')
  {G : B ⥤ B'} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {H : D ⥤ D'} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (s : G ⋙ L' ⟶ L ⋙ H) (n : ℤ)

omit [PreservesFiniteLimits L] [PreservesFiniteColimits L] [L.Additive] [U.Additive]
  [TauCeti.HasKInjectiveResolutions D] [Abelian B] [Abelian D] [Abelian B'] [Abelian D']
  [L'.Additive] [U'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
  [TauCeti.HasKInjectiveResolutions D'] [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] in
private theorem transpose_right {W Z : B} {Y : D} (h : W ⟶ Z) (u : Z ⟶ U.obj Y) {V : B'}
    (g : V ⟶ G.obj W) :
    (a'.homEquiv _ _).symm (g ≫ G.map (h ≫ u) ≫ (mateEquiv a a' s).app Y) =
      L'.map g ≫ s.app W ≫ H.map (L.map h ≫ (a.homEquiv _ _).symm u) := by
  rw [a'.homEquiv_naturality_left_symm, a'.homEquiv_naturality_left_symm]
  have h₁ : (a'.homEquiv (G.obj (U.obj Y)) (H.obj Y)).symm ((mateEquiv a a' s).app Y) =
      s.app (U.obj Y) ≫ H.map (a.counit.app Y) :=
    (a'.homEquiv_counit _ _ _).trans (mateEquiv_counit a a' s Y)
  have h₂ := s.naturality (h ≫ u)
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₂
  rw [h₁, reassoc_of% h₂, ← H.map_comp, a.homEquiv_counit, L.map_comp, Category.assoc]

private theorem final_paste {X Y : Type*} [Category* X] [Category* Y] (H : X ⥤ Y)
    {a b c c' d e e' : Y} {w x y : X} {m : a ⟶ b} {i' : b ⟶ c} {i : a ⟶ c'} {m' : c' ⟶ c}
    {k : c ⟶ d} {j : d ⟶ H.obj y} {q : c' ⟶ e} {k' : e ⟶ d} {j' : e ⟶ H.obj w} {t : w ⟶ y}
    {p : w ≅ x} {l : c' ≅ a} {g : a ⟶ e'} {s : e' ⟶ H.obj x}
    (hi : i = l.inv) (h₁ : m ≫ i' = i ≫ m') (h₂ : m' ≫ k = q ≫ k') (h₃ : k' ≫ j = j' ≫ H.map t)
    (h₄ : q ≫ j' ≫ H.map p.hom = l.hom ≫ g ≫ s) :
    m ≫ (i' ≫ k) ≫ j = g ≫ s ≫ H.map (p.inv ≫ t) := by
  have h₅ : q ≫ j' = l.hom ≫ g ≫ s ≫ H.map p.inv := by
    rw [← reassoc_of% h₄, ← H.map_comp, p.hom_inv_id, H.map_id, Category.comp_id]
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃, reassoc_of% h₅, hi, l.inv_hom_id_assoc,
    H.map_comp]

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The map from the cohomology of the derived underlying
object to the object underlying the cohomology is compatible with exact functors between the two
adjunctions. -/
theorem underlyingHomology_square (K : DerivedCategory D) :
    (DerivedCategory.homologyFunctor B' n).map
          ((mateEquiv (derivedReflection a) (derivedReflection a') (square s)).app K) ≫
        (underlyingHomology a' n).app (H.mapDerivedCategory.obj K) ≫
          U'.map ((H.mapDerivedCategoryHomologyIso n).hom.app K) =
      (G.mapDerivedCategoryHomologyIso n).hom.app (U.rightDerivedFunctor.obj K) ≫
        G.map ((underlyingHomology a n).app K) ≫
          (mateEquiv a a' s).app ((DerivedCategory.homologyFunctor D n).obj K) := by
  let HD := DerivedCategory.homologyFunctor D' n
  apply (a'.homEquiv _ _).symm.injective
  refine (a'.homEquiv_naturality_left_symm _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((a'.homEquiv_naturality_right_symm _ _).trans
    (congrArg (· ≫ _) (underlyingHomology_transpose a' n _)))).trans ?_
  refine Eq.trans ?_ (congrArg (a'.homEquiv _ _).symm (congrArg (fun t => _ ≫ G.map t ≫ _)
    (Category.id_comp ((underlyingHomology a n).app K))))
  refine Eq.trans ?_ (transpose_right a a' s (𝟙 _) ((underlyingHomology a n).app K) _).symm
  rw [underlyingHomology_transpose, CategoryTheory.Functor.map_id, Category.id_comp,
    reflectHomologyHom_app, reflectHomologyHom_app]
  refine final_paste H (l := (L'.mapDerivedCategoryHomologyIso n).app _)
    (p := (L.mapDerivedCategoryHomologyIso n).app _) rfl
    ((L'.mapDerivedCategoryHomologyIso n).inv.naturality _)
    ((HD.map_comp _ _).symm.trans ((congrArg HD.map (mateEquiv_counit (derivedReflection a)
      (derivedReflection a') (square s) K)).trans (HD.map_comp _ _)))
    ((H.mapDerivedCategoryHomologyIso n).hom.naturality _)
    (square_homology s n (U.rightDerivedFunctor.obj K))

end Reflection

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
