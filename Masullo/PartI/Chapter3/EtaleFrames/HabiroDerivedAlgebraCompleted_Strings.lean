module

public import Masullo.PartI.Chapter2.Crystals.SiteMultiplication
public import Masullo.PartI.Chapter3.EtaleFrames.HabiroDerivedAlgebraTaylor_Tower

/-!
# Limits on the full diagram of unpointed strings

Paper: Complete I.3.2.1.4, p. 85. The bar model of cochains commutes
with taking an inverse limit of strict algebra diagrams. The coordinates
of the resulting isomorphism are the original projections on every string.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HabiroFamily.Completed

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Hab Masullo.Complete.CrystallineSite.SiteMultiplication
open Masullo.Complete.EInfinity.PrincipalTower

local notation "Alg" => (CommAlgCat Habiro : Type 1)
local notation "Nerve" => SimplexCategory ⥤ Alg
local notation "H" => algebraMap (Polynomial ℤ) Habiro h

variable {J : Type} [SmallCategory J]

local notation "strings(" a ")" => (Fin (SimplexCategory.len a + 1) ⥤ J)
local notation "last(" a "," s ")" => (Functor.obj s (Fin.last (SimplexCategory.len a)))

theorem coordinate_map {F G : J ⥤ Nerve} (f : F ⟶ G) (a : SimplexCategory)
    (x : (bar F).obj a) (s : strings(a)) :
    (barCoordinate G a s).hom (((barMap f).app a).hom x) =
      ((f.app last(a,s)).app a).hom ((barCoordinate F a s).hom x) :=
  ConcreteCategory.congr_hom (barCoordinate_natural F a f s) x

/-- The diagonal bar construction, as a functor of the coefficients. -/
@[expose] def strings (J : Type) [SmallCategory J] : (J ⥤ Nerve) ⥤ Nerve where
  obj := bar
  map := barMap
  map_id F := by
    apply NatTrans.ext
    funext a
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => (barCoordinate_bijective F a).injective ?_)
    funext s
    exact coordinate_map (𝟙 F) a x s
  map_comp {F G K} f g := by
    apply NatTrans.ext
    funext a
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => (barCoordinate_bijective K a).injective ?_)
    funext s
    exact (coordinate_map (f ≫ g) a x s).trans
      (((coordinate_map g a (((barMap f).app a).hom x) s).trans
        (congrArg ((g.app last(a,s)).app a).hom (coordinate_map f a x s))).symm)

section
variable {I : Type} [SmallCategory I] {D : I ⥤ J ⥤ Nerve} {c : Cone D}

private theorem limit_degree {F : I ⥤ Alg} (C : Cone F) (h : IsLimit C)
    (x : ∀ i, F.obj i)
    (hx : ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f).hom (x i) = x j) :
    ∃! y : C.pt, ∀ i, (C.π.app i).hom y = x i := by
  have : PreservesLimits (forget Alg) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  exact (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (forget Alg) h⟩ x (fun f => hx f)

private theorem strings_degree (hc : IsLimit c) (a : SimplexCategory)
    (x : ∀ i, (bar (D.obj i)).obj a)
    (hx : ∀ ⦃i j⦄ (f : i ⟶ j), ((barMap (D.map f)).app a).hom (x i) = x j) :
    ∃! y : (bar c.pt).obj a, ∀ i, ((barMap (c.π.app i)).app a).hom y = x i := by
  have hs (s : strings(a)) :
      ∃! y : (c.pt.obj last(a,s)).obj a,
        ∀ i, (((c.π.app i).app last(a,s)).app a).hom y =
          (barCoordinate (D.obj i) a s).hom (x i) := by
    let e := (evaluation J (Nerve)).obj last(a,s) ⋙ (evaluation SimplexCategory Alg).obj a
    apply limit_degree (e.mapCone c) (isLimitOfPreserves e hc)
    intro i j f
    exact (coordinate_map (D.map f) a (x i) s).symm.trans
      (congrArg (barCoordinate (D.obj j) a s).hom (hx f))
  choose y hy using fun s => (hs s).exists
  obtain ⟨z, hz⟩ := (barCoordinate_bijective c.pt a).surjective y
  refine ⟨z, fun i => ?_, fun w hw => ?_⟩
  · apply (barCoordinate_bijective (D.obj i) a).injective
    funext s
    exact (coordinate_map (c.π.app i) a z s).trans
      ((congrArg (((c.π.app i).app last(a,s)).app a).hom (congrFun hz s)).trans (hy s i))
  · apply (barCoordinate_bijective c.pt a).injective
    refine Eq.trans ?_ hz.symm
    funext s
    apply (hs s).unique _ (hy s)
    intro i
    exact (coordinate_map (c.π.app i) a w s).symm.trans
      (congrArg (barCoordinate (D.obj i) a s).hom (hw i))

/-- Take the limit of the algebras on each string, or take the limit
of the full cosimplicial algebra. The same cone computes both. -/
def stringsLimit (hc : IsLimit c) : IsLimit ((strings J).mapCone c) := by
  apply evaluationJointlyReflectsLimits
  intro a
  have : PreservesLimits (forget Alg) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  have : (forget Alg).ReflectsIsomorphisms :=
    inferInstanceAs (((commAlgCatEquivUnder (CommRingCat.of Habiro)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat).ReflectsIsomorphisms)
  have : ReflectsLimitsOfShape I (forget Alg) := reflectsLimitsOfShape_of_reflectsIsomorphisms
  apply isLimitOfReflects (forget Alg)
  apply Classical.choice
  rw [Types.isLimit_iff]
  exact fun x hx => strings_degree hc a x (fun {_ _} f => hx f)

end
end Masullo.Complete.EInfinity.HabiroFamily.Completed
