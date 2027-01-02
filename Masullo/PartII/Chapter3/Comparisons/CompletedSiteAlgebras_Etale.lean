module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.FactorialProduct_Rings
public import Masullo.PartII.Chapter2.Globalisation.Cohomologies
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Final

/-!
# The rings of the affine étale site on the chart diagram

Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. For an affine
étale object `U` and a simplicial degree `a`, take the filtered colimit of the factorial rings
over the finite generating sets `V` of `U`. The colimit is taken in cosimplicial algebras, as a
left Kan extension from the presentations `(U, V)` to the affine étale site. The unit of this
extension is the map of cosimplicial algebras behind `C_A^fac(X) → C_A^et(X)`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct

universe u

section Cofinal
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "π" => Chart.toAffineEtale f

-- As in `Cohomologies`, where this inclusion is private.
private def inclusion (U : X.AffineEtale) : GeneratingSet f U ⥤ CostructuredArrow π (op U) where
  obj V := CostructuredArrow.mk (Y := (GeneratingSet.toChart U).obj V) (𝟙 (op U))
  map h := CostructuredArrow.homMk ((GeneratingSet.toChart U).map h) (Category.comp_id _)
  map_id V := CostructuredArrow.hom_ext _ _ ((GeneratingSet.toChart U).map_id V)
  map_comp g h := CostructuredArrow.hom_ext _ _ ((GeneratingSet.toChart U).map_comp g h)

private theorem superset (U : X.AffineEtale) (S : Finset U.left.unop) :
    ∃ V : GeneratingSet f U, S ⊆ V.1 := by
  classical
  obtain ⟨V⟩ : Nonempty (GeneratingSet f U) := (generatingSet_isFiltered U).nonempty
  refine ⟨⟨V.1 ∪ S, fun y => ?_⟩, Finset.subset_union_right⟩
  obtain ⟨x, rfl⟩ := V.2 y
  refine ⟨MvPolynomial.rename
    (fun v : V.1 => (⟨v.val, Finset.mem_union_left _ v.2⟩ : (V.1 ∪ S : Finset _))) x, ?_⟩
  exact MvPolynomial.eval₂Hom_rename _ _ _ _

private theorem inclusion_final (U : X.AffineEtale) : (inclusion (f := f) U).Final := by
  classical
  have := generatingSet_isFiltered (f := f) U
  refine Functor.final_of_exists_of_isFiltered _ (fun d => ?_) (fun {d V} s t => ?_)
  · let g : U ⟶ d.left.U := d.hom.unop
    obtain ⟨V, hV⟩ := superset (f := f) U (d.left.V.image g.left.unop)
    exact ⟨V, ⟨CostructuredArrow.homMk
      ⟨g, fun v hv => hV (Finset.mem_image_of_mem _ hv)⟩ (Category.comp_id d.hom)⟩⟩
  · have he : s = t := by
      refine CostructuredArrow.hom_ext _ _ (Chart.Hom.ext (Quiver.Hom.op_inj ?_))
      exact (Category.comp_id _).symm.trans
        ((CostructuredArrow.w s).trans ((CostructuredArrow.w t).symm.trans (Category.comp_id _)))
    exact ⟨V, 𝟙 V, by rw [he]⟩

end Cofinal

section Rings
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "L" => ℭ × SimplexCategory
local notation "π" => Chart.toAffineEtale f
local notation "R" => rings f N k

private theorem colimits_shape (Y : (X.AffineEtale)ᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow π Y) (SimplexCategory ⥤ CommAlgCat.{u} A) := by
  have : HasColimitsOfShape (CostructuredArrow π Y) (CommAlgCat.{u} A) :=
    hasColimitsOfShape_of_essentiallySmall.{u} _ _
  infer_instance

private theorem extension_exists : (π).HasLeftKanExtension (Functor.curry.obj R) :=
  have := colimits_shape f
  Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit _ _)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The cosimplicial algebra of an affine étale
object `U`, namely the colimit of the factorial rings over all its presentations, functorially
in `U`. -/
def etalePresheaf : (X.AffineEtale)ᵒᵖ ⥤ SimplexCategory ⥤ CommAlgCat.{u} A :=
  have := extension_exists f N k
  (π).leftKanExtension (Functor.curry.obj R)

/-- The colimit inclusions from the factorial rings, over all presentations. -/
def etalePresheafUnit : Functor.curry.obj R ⟶ π ⋙ etalePresheaf f N k :=
  have := extension_exists f N k
  (π).leftKanExtensionUnit (Functor.curry.obj R)

/-- The étale rings are characterized as a pointwise left Kan extension, in cosimplicial
algebras, of the diagram of factorial rings. -/
theorem etalePresheaf_isKan :
    Nonempty ((Functor.LeftExtension.mk (etalePresheaf f N k)
      (etalePresheafUnit f N k)).IsPointwiseLeftKanExtension) :=
  have := colimits_shape f
  have := extension_exists f N k
  ⟨(π).isPointwiseLeftKanExtensionLeftKanExtensionUnit (Functor.curry.obj R)⟩

/-- The étale rings, restricted to the diagram of charts. -/
@[expose] def etaleRings : L ⥤ CommAlgCat.{u} A :=
  Functor.uncurry.obj (π ⋙ etalePresheaf f N k)

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map of rings from the factorial site to
the étale site, for all charts and simplicial degrees. -/
@[expose] def etaleUnit : R ⟶ etaleRings f N k where
  app i := ((etalePresheafUnit f N k).app i.1).app i.2
  naturality i j g := by
    let u := etalePresheafUnit f N k
    let E := π ⋙ etalePresheaf f N k
    let C := Functor.curry.obj R
    have h₁ : (C.obj i.1).map g.2 ≫ (u.app i.1).app j.2 =
        (u.app i.1).app i.2 ≫ (E.obj i.1).map g.2 := (u.app i.1).naturality g.2
    have h₂ : (C.map g.1).app j.2 ≫ (u.app j.1).app j.2 =
        (u.app i.1).app j.2 ≫ (E.map g.1).app j.2 := NatTrans.congr_app (u.naturality g.1) j.2
    have hg : (R).map g = (C.obj i.1).map g.2 ≫ (C.map g.1).app j.2 := by
      let s : i ⟶ (i.1, j.2) := (𝟙 i.1, g.2)
      let t : (i.1, j.2) ⟶ j := (g.1, 𝟙 j.2)
      have hst : g = s ≫ t := Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm
      exact (congrArg (R).map hst).trans ((R).map_comp s t)
    have he : (etaleRings f N k).map g = (E.obj i.1).map g.2 ≫ (E.map g.1).app j.2 :=
      ((E.map g.1).naturality g.2).symm
    rw [hg, he]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))

/-- On a fixed chart, the étale rings are the cosimplicial algebra of the étale object. -/
theorem etaleRings_simplex (c : ℭ) {a a' : SimplexCategory} (θ : a ⟶ a') :
    (etaleRings f N k).map (show (c, a) ⟶ (c, a') from (𝟙 c, θ)) =
      ((etalePresheaf f N k).obj (op c.U)).map θ := by
  have h : ((π ⋙ etalePresheaf f N k).map (𝟙 c)).app a = 𝟙 _ :=
    congrArg (NatTrans.app · a) ((π ⋙ etalePresheaf f N k).map_id c)
  exact (congrArg (· ≫ ((etalePresheaf f N k).obj (op c.U)).map θ) h).trans (Category.id_comp _)

section Elements
variable [Smooth f] (U : X.AffineEtale) (a : SimplexCategory)

local notation "J" => GeneratingSet.toChart (f := f) U
local notation "u(" V ")" =>
  NatTrans.app (NatTrans.app (etalePresheafUnit f N k) (Functor.obj J V)) a
local notation "t(" g ")" =>
  NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.Functor.obj Functor.curry R)
    (CategoryTheory.Functor.map J g)) a

/-- The étale ring does not change when the presentation is enlarged. -/
theorem etale_enlarge {V₀ V₁ : GeneratingSet f U} (g : V₀ ⟶ V₁) : t(g) ≫ u(V₁) = u(V₀) := by
  have h := NatTrans.congr_app ((etalePresheafUnit f N k).naturality ((J).map g)) a
  have hi : ((π ⋙ etalePresheaf f N k).map ((J).map g)).app a = 𝟙 _ :=
    congrArg (NatTrans.app · a) ((etalePresheaf f N k).map_id (op U))
  exact h.trans ((congrArg (u(V₀) ≫ ·) hi).trans (Category.comp_id _))

private def legs : Cocone (J ⋙ Functor.curry.obj R ⋙ (evaluation _ _).obj a ⋙
    forget (CommAlgCat.{u} A)) where
  pt := ((etalePresheaf f N k).obj (op U)).obj a
  ι :=
    { app := fun V => (forget _).map u(V)
      naturality := fun _ _ g => ((forget (CommAlgCat.{u} A)).map_comp _ _).symm.trans
        ((congrArg (forget _).map (etale_enlarge f N k U a g)).trans (Category.comp_id _).symm) }

private theorem legs_colimit : Nonempty (IsColimit (legs f N k U a)) := by
  have := inclusion_final (f := f) U
  have := generatingSet_isFiltered (f := f) U
  have hs := colimits_shape f (op U)
  have hs' : HasColimitsOfShape (CostructuredArrow π (op U)) (CommAlgCat.{u} A) :=
    hasColimitsOfShape_of_essentiallySmall.{u} _ _
  obtain ⟨h⟩ := etalePresheaf_isKan f N k
  let c := isColimitOfPreserves ((evaluation _ _).obj a) (h (op U))
  let d := (Functor.Final.isColimitWhiskerEquiv (inclusion (f := f) U) _).symm c
  have hf : PreservesFilteredColimits (forget (CommAlgCat.{u} A)) :=
    inferInstanceAs (PreservesFilteredColimits ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat.{u}))
  let e := isColimitOfPreserves (forget (CommAlgCat.{u} A)) d
  refine ⟨IsColimit.ofIsoColimit e (Cocone.ext (Iso.refl _) fun V => ?_)⟩
  have hi : ((etalePresheaf f N k).map (𝟙 (op U))).app a = 𝟙 _ :=
    congrArg (NatTrans.app · a) ((etalePresheaf f N k).map_id (op U))
  have hq := (congrArg (((etalePresheafUnit f N k).app ((J).obj V)).app a ≫ ·) hi).trans
    (Category.comp_id _)
  exact (Category.comp_id _).trans (congrArg (forget (CommAlgCat.{u} A)).map hq)

/-- Every element of an étale ring comes from a presentation containing a given one. -/
theorem etale_lift (V : GeneratingSet f U) (x : ((etalePresheaf f N k).obj (op U)).obj a) :
    ∃ (V' : GeneratingSet f U) (_ : V ⟶ V') (y : (R).obj ((J).obj V', a)), u(V').hom y = x := by
  have := generatingSet_isFiltered (f := f) U
  obtain ⟨h⟩ := legs_colimit f N k U a
  obtain ⟨W, y, hy⟩ := Types.jointly_surjective _ h x
  let g := IsFiltered.rightToMax V W
  exact ⟨IsFiltered.max V W, IsFiltered.leftToMax V W, t(g).hom y,
    (ConcreteCategory.congr_hom (etale_enlarge f N k U a g) y).trans hy⟩

/-- An element of a factorial ring which vanishes in the étale ring vanishes on a larger
presentation. -/
theorem etale_zero (V : GeneratingSet f U) (x : (R).obj ((J).obj V, a)) (hx : u(V).hom x = 0) :
    ∃ (V' : GeneratingSet f U) (g : V ⟶ V'), t(g).hom x = 0 := by
  have := generatingSet_isFiltered (f := f) U
  obtain ⟨h⟩ := legs_colimit f N k U a
  obtain ⟨V', g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff' h x
    (0 : (R).obj ((J).obj V, a))).mp (hx.trans (map_zero u(V).hom).symm)
  exact ⟨V', g, Eq.trans e (map_zero t(g).hom)⟩

end Elements
end Rings

end Masullo.ADIV.CompletedSiteAlgebras
