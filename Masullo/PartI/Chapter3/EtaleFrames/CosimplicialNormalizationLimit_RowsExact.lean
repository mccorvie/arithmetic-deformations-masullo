module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Normalized
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Staircase
import Masullo.PartI.Chapter1.TaylorModel.RelativeProjection

/-!
# Acyclic rows of the total complex

Paper: Complete I.2.1.2.1, pp. 55–56. Dold–Kan projection takes primitives in the
Roos complex to normalized primitives. This gives positive-degree exactness
of the coherent total complex for a single acyclic row.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


open Masullo.ADII.Scholze.RelativeTotal

variable (G : J ⥤ ModuleCat.{0} R)
local notation "A" => strings G
local notation "D" => Functor.obj (alternatingCofaceMapComplex (ModuleCat R)) A

theorem roos_d (n : ℕ) (x : (A).obj ⦋n⦌) :
    dₗ G n x = cosimplicialCofaceSum A n x := by
  rw [dₗ, complexFunctor_d]
  rfl

theorem strings_d (n : ℕ) (x : (A).obj ⦋n⦌) :
    ((D).d n (n+1)).hom x = cosimplicialCofaceSum A n x := by
  exact roos_d G n x

theorem primitive (h : RoAcyclic G) (n : ℕ)
    (g : cosimplicialNormSubmodule A (n+1))
    (hg : cosimplicialCofaceSum A (n+1) g.val = 0) :
    ∃ f : cosimplicialNormSubmodule A n, cosimplicialCofaceSum A n f.val = g.val := by
  obtain ⟨y, hy⟩ := h n g.val ((roos_d G _ _).trans hg)
  have he := (strings_d G n y).trans ((roos_d G n y).symm.trans hy)
  let p := (projection R).app A
  let i := (inclusion R).app A
  have hi : i ≫ p = 𝟙 _ := NatTrans.congr_app (inclusion_projection R) A
  have hv : (i.f (n+1)).hom g = g.val := inclusion_val A (n+1) g
  have hp : (p.f (n+1)).hom g.val = g := by
    rw [← hv]
    exact ConcreteCategory.congr_hom (congr_hom hi (n+1)) g
  let f : term A n := (p.f n).hom y
  refine ⟨f, ?_⟩
  have hc := ConcreteCategory.congr_hom ((p ≫ i).comm n (n+1)) y
  change ((D).d n (n+1)).hom ((i.f n).hom f) =
    (i.f (n+1)).hom ((p.f (n+1)).hom (((D).d n (n+1)).hom y)) at hc
  erw [he, hp, hv] at hc
  exact (strings_d G n f.val).symm.trans ((congrArg ((D).d n (n+1)).hom
    (inclusion_val A n f).symm).trans hc)

theorem row_exact (h : RoAcyclic G) (n : ℕ) (y : (zeroSystem G).total ((n : ℤ)+1))
    (hy : (zeroSystem G).diffHom ((n : ℤ)+1) y = 0) :
    ∃ x : (zeroSystem G).total n, (zeroSystem G).diffHom n x = y := by
  obtain ⟨g, rfl⟩ := (stringsTotal G (n+1)).surjective y
  have e := (diffHom_stringsTotal G (n+1) g).symm.trans hy
  have he := (stringsTotal G (n+1+1)).map_eq_zero_iff.mp e
  obtain ⟨f,hf⟩ := primitive G h n g (congrArg Subtype.val he)
  refine ⟨stringsTotal G n f, (diffHom_stringsTotal G n f).trans ?_⟩
  exact congrArg (stringsTotal G (n+1)) (Subtype.ext hf)

end Masullo.Complete.EInfinity.Holim.RowLimit
