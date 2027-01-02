module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Comparison
import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-!
# Finite disjoint unions and the punctured cochains

Paper: Complete I.3.5.3.2, p. 103. Pass from the geometric decomposition
of a simplex to its product formula on cohomology.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicGeometry
open ShiftedResolution ProperAnalytic
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] complexProducts
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Ch" => CochainComplex Ab ℕ

section
variable {ι : Type} [Finite ι] {K : Ch} {L : ι → Ch} (r : (i : ι) → K ⟶ L i)

private theorem lift_bijective (F : Ch ⥤ Ab)
    [PreservesLimit (Discrete.functor L) (F ⋙ forget Ab)] :
    Function.Bijective (fun z : F.obj K => fun i => F.map (r i) z) ↔ IsIso (F.map (Pi.lift r)) := by
  have hb := ProperAnalytic.Cover.product_bijective (F ⋙ forget Ab) L
  rw [ConcreteCategory.isIso_iff_bijective, ← hb.of_comp_iff']
  apply iff_of_eq
  apply congrArg Function.Bijective
  funext z i
  exact ConcreteCategory.congr_hom ((congrArg F.map (Pi.lift_comp_π r i).symm).trans
    (F.map_comp _ _)) z

private theorem cohomology_product
    (h : ∀ n, Function.Bijective (fun z : K.X n => fun i => (r i).f n z)) (n : ℕ) :
    Function.Bijective (fun z : K.homology n => fun i => homologyMap (r i) n z) := by
  have : ∀ i, IsIso ((Pi.lift r).f i) := fun i =>
    (lift_bijective r (eval Ab (.up ℕ) i)).mp (h i)
  have := HomologicalComplex.Hom.isIso_of_components (Pi.lift r)
  exact (lift_bijective r (homologyFunctor Ab (.up ℕ) n)).mpr (by infer_instance)

private theorem transport {A B : Ab} {X Y : ι → Ab}
    (u : ∀ i, A ⟶ X i) (v : ∀ i, B ⟶ Y i) (e : A ≅ B) (b : ∀ i, X i ≅ Y i)
    (w : ∀ i, u i ≫ (b i).hom = e.hom ≫ v i)
    (h : Function.Bijective (fun z : A => fun i => u i z)) :
    Function.Bijective (fun z : B => fun i => v i z) := by
  let c := AddEquiv.piCongrRight fun i => (b i).addCommGroupIsoToAddEquiv
  apply (Function.Bijective.of_comp_iff _ e.addCommGroupIsoToAddEquiv.bijective).mp
  have he : (fun z : B => fun i => v i z) ∘ e.addCommGroupIsoToAddEquiv =
      c ∘ (fun z : A => fun i => u i z) :=
    funext fun z => funext fun i => ConcreteCategory.congr_hom (w i).symm z
  rw [he]
  exact c.bijective.comp h

end

section
variable {ι : Type} [Finite ι] {X : Scheme.{0}} {Y : ι → Scheme.{0}}
  (f : ∀ i, Y i ⟶ X)

private theorem glue (h : IsColimit (Cofan.mk X f))
    (A : Sheaf Scheme.etaleTopology.{0} Ab) :
    Function.Bijective (fun z : A.obj.obj (op X) => fun i => A.obj.map (f i).op z) := by
  have hs := A.property.of_le Scheme.zariskiTopology_le_etaleTopology
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at hs
  have : PreservesLimitsOfShape (Discrete ι) (A.obj ⋙ forget AddCommGrpCat) :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology (F := A.obj ⋙ forget AddCommGrpCat) hs
  have hl := isLimitFanMkObjOfIsLimit (A.obj ⋙ forget AddCommGrpCat) _ _ (Cofan.IsColimit.op h)
  exact (Types.productLimitCone.{0,1} _).isLimit.conePointUniqueUpToIso hl |>.symm.toEquiv.bijective

/-- Finite coproducts of schemes give products on the cohomology of the
specified torsion complex, through its actual restriction maps. -/
theorem sections_product (h : IsColimit (Cofan.mk X f)) (m : ℕ) (n : ℕ) :
    Function.Bijective (fun z : ((ProperPunctured.sections m).obj (op X)).homology n =>
      fun i => homologyMap ((ProperPunctured.sections m).map (f i).op) n z) := by
  refine cohomology_product (L := fun i => (ProperPunctured.sections m).obj (op (Y i)))
    (fun i => (ProperPunctured.sections m).map (f i).op) (fun j => ?_) n
  let A := (big m).X j
  exact transport (X := fun i => A.obj.obj (op (Y i)))
    (Y := fun i => ((ProperPunctured.sections m).obj (op (Y i))).X j)
    (fun i => A.obj.map (f i).op) (fun i => ((ProperPunctured.sections m).map (f i).op).f j)
    (HomologicalComplex.Hom.isoApp (sectionsIso m (op X)) j) (fun i => HomologicalComplex.Hom.isoApp (sectionsIso m (op (Y i))) j)
    (fun i => HomologicalComplex.congr_hom (sectionsIso_natural m (f i).op) j)
    (glue f h A)

end
/-- A map into a finite product is a quasi-isomorphism when its projections
identify it with the product of quasi-isomorphisms on cohomology. -/
theorem product_quasi {ι : Type} [Finite ι] {K : Ch} {A B : ι → Ch}
    (f : K ⟶ ∏ᶜ B) (r : ∀ i, K ⟶ A i) (u : ∀ i, A i ⟶ B i)
    (hr : ∀ n, Function.Bijective (fun z : K.homology n => fun i => homologyMap (r i) n z))
    (hu : ∀ i, QuasiIso (u i)) (e : ∀ i, f ≫ Pi.π B i = r i ≫ u i) : QuasiIso f := by
  refine (quasiIso_iff _).mpr fun n => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hb := ProperAnalytic.Cover.product_bijective (homologyFunctor Ab (.up ℕ) n ⋙ forget Ab) B
  let b := AddEquiv.piCongrRight fun i => (asIso (homologyMap (u i) n)).addCommGroupIsoToAddEquiv
  have w : (fun z : K.homology n => fun i => homologyMap (Pi.π B i) n (homologyMap f n z)) =
      b ∘ (fun z : K.homology n => fun i => homologyMap (r i) n z) := by
    funext z i
    exact ConcreteCategory.congr_hom ((homologyMap_comp f _ n).symm.trans
      ((congrArg (fun t => homologyMap t n) (e i)).trans (homologyMap_comp _ _ n))) z
  apply Function.Bijective.of_comp_left _ hb.injective
  exact (congrArg Function.Bijective w).mpr (b.bijective.comp (hr n))

end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
