module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Coordinate

/-!
# The formula in operators, restricted to arity one
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar OperatorDescent OperatorTuples Series OperatorSingleton
open CategoryOfOperators
open scoped CategoryTheory.Prod MonObj
attribute [local instance] CochainComplex.symmetricCategory
attribute [local instance high] CochainComplex.braidedCategory resolutionFlatBraided
variable {J : Type 1} [Category.{0} J]
local notation "one" => (FinPointed.mk 1 : (FinPointed : Type 1))
local notation "Flat" T:max => ObjectProperty.FullSubcategory (flatCochains T)
local notation "Fi" T:max => Subcomplex.ι (fiber (derivedArity T) (FinPointed.vertex one))

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "M" p:max a:max => homMk (mapTransformation p a)

attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S]
local notation "ring" T:max => CommRingCat.of T
local notation "alg" T:max => toCAlg (ring T)
local notation "res" T:max => resolution (ring T)
local notation "U" T:max => TotalLoc.underlying T
local notation "Q" T:max => CAlgEndpoint.toSingleton T
local notation "P" T:max => res T ⋙ forgetMon (Flat T)
local notation "aug" T:max => augmentation (ring T)
local notation "fst₁" => lift (SSet.const (FinPointed.vertex (one))) (𝟙 (nerve J))

theorem target_one (G : J ⥤ CommAlgCat.{0} S) :
    Arrow.mk (preArrow (fst₁) (augmentIso (G ⋙ res S) (G ⋙ zeroAlgebra (ring S))
      (Functor.whiskerLeft G (toZero (ring S))) (fun j => augmentation_quasiIso (R := ring S) (G.obj j))).hom) =
      Arrow.mk (postArrow (Fi S) (preArrow (nerveMap G) (coordinate S).hom) ≫
        (anchor (G ⋙ zeroAlgebra (ring S))).hom) := by
  have := TotalLoc.quasicategory_singleton S
  refine (augment_one _ _ _ _).trans ?_
  exact comp_mk (post_congr _ (coordinate_eq G).symm) rfl

variable {φ : R →+* S} {F : J ⥤ CommAlgCat.{0} R} {G : J ⥤ CommAlgCat.{0} S}
  (a : Ordinary (R := ring R) («S» := ring S) φ F G)
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)
local notation "d" => homMk (Exists.choose (singleton_exists φ))
local notation "src" => nerveMap F ≫ alg R ≫ extend φ
local notation "tgt" => nerveMap G ≫ alg S
local notation "op(" h ")" => Arity.run (derivedArity S) h
local notation "A₁" => F ⋙ res R
local notation "A₂" => G ⋙ res S
local notation "A₃" => G ⋙ zeroAlgebra (ring S)
local notation "Rg" => Functor.whiskerLeft G (toZero (ring S))
local notation "hG" => fun j => augmentation_quasiIso (R := ring S) (G.obj j)

local notation "L" => (F ⋙ P R) ⋙ flat φ
local notation "mapA" => Functor.whiskerRight (Functor.whiskerLeft F (aug R)) (E) ≫ zeroMap a
local notation "dF" => preArrow (nerveMap (F ⋙ P R)) (d)

theorem span_formula (h : ∀ j, IsIso ((derived φ).comparison.app (((zeroAlgebra (ring R)).obj (F.obj j)).X)))
    (b : Edge pt(src) pt(tgt)) (e : Edge pt(op(src)) pt(op(tgt)))
    (he : homMk e = (a.comparison h).hom)
    (hp : (ihomEdgeEquiv _ _ b).h ≫ Arity.includeSections (derivedArity S) =
      restrictedPath (𝟙 _) e) :
    Arrow.mk (postArrow (Fi S) (postArrow (U S) (homMk b) ≫
      preArrow (nerveMap G) (coordinate S).hom)) =
    Arrow.mk (postArrow (Fi S) ((dF) ≫ (counit (L)).inv ≫ M (Q S) (mapA))) := by
  refine cancel_mk (v := (anchor (A₃)).hom) (g := (anchor (A₃)).hom) ?_ rfl
  have k := evaluation_one b e hp
  erw [he] at k
  erw [postArrow_comp, Category.assoc (postArrow (Fi S) (postArrow (U S) (homMk b)))]
  refine (comp_mk k (target_one G).symm).trans ?_
  exact span_one φ (A₁) (A₂) (A₃) a.augment (Rg)
    (fun j => a.augment_quasiIso j (h j)) (hG)

end Masullo.Complete.EInfinity.CoherentNormalization
