module

public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_CupOne
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Differential
public import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Replacement
public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models
public import Masullo.PartI.Chapter2.Crystals.SiteMultiplication
import Masullo.PartI.Chapter3.EtaleFrames.ChainAlgebraOperadAction_Imports

/-!
# Normalized operations and the two comparison models

Complete I.2.1.2.1, pp. 55–56. The algebra-valued bar constructions have
strict maps. For the additive model `allAffine` we transport the product
on cohomology along the comparison quasi-isomorphism. This does not
choose an inverse chain map.

The normalized cochain operations cover every arity in degree zero
and the binary chains in degree one. The simplicial replacement of
an ℐ-algebra has a separate binary formula on coproduct summands
before normalization. Higher substitutions remain open.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open IAlgebra IAlgebra.Precision Descent.SmallCharts
open scoped Simplicial

section Bars

local notation "AlgH" => (CommAlgCat Habiro : Type 1)
variable {J K : Type} [SmallCategory J] [SmallCategory K] (u : K ⥤ J)
  (F : J ⥤ SimplexCategory ⥤ AlgH) {G : J ⥤ SimplexCategory ⥤ AlgH}
  {r n : ℕ} (p : Fin r → ℕ) (a : (BarrattEccles.BE Habiro r).X 0)

/-- Restriction of the diagonal bar along a change of indexing category
preserves every degree-zero operation. -/
theorem restrictBar_actionZero (e : ∑ i, p i = n)
    (x : ∀ i, normalized (SiteMultiplication.bar F) (p i)) :
    normMap (SiteMultiplication.restrictBar u F) n
        (actionZero (SiteMultiplication.bar F) p e a x) =
      actionZero (SiteMultiplication.bar (u ⋙ F)) p e a
        (fun i ↦ normMap (SiteMultiplication.restrictBar u F) (p i) (x i)) :=
  actionZero_natural _ _ _ _ _ _

/-- The same for a map of coefficient diagrams. -/
theorem barMap_actionZero (e : ∑ i, p i = n)
    (f : F ⟶ G) (x : ∀ i, normalized (SiteMultiplication.bar F) (p i)) :
    normMap (SiteMultiplication.barMap f) n (actionZero (SiteMultiplication.bar F) p e a x) =
      actionZero (SiteMultiplication.bar G) p e a
        (fun i ↦ normMap (SiteMultiplication.barMap f) (p i) (x i)) :=
  actionZero_natural _ _ _ _ _ _

/-- The same change of index preserves the degree-one binary operations. -/
theorem restrictBar_actionOne {i j : ℕ} (e : i+j = n+1) (b : (BarrattEccles.BE Habiro 2).X 1)
    (x : normalized (SiteMultiplication.bar F) i) (y : normalized (SiteMultiplication.bar F) j) :
    normMap (SiteMultiplication.restrictBar u F) n
        (actionOne (SiteMultiplication.bar F) e b x y) =
      actionOne (SiteMultiplication.bar (u ⋙ F)) e b
        (normMap (SiteMultiplication.restrictBar u F) i x)
        (normMap (SiteMultiplication.restrictBar u F) j y) :=
  actionOne_natural _ _ _ _ _ _

/-- A coefficient map preserves the binary homotopies on the diagonal bar. -/
theorem barMap_actionOne {i j : ℕ} (e : i+j = n+1) (b : (BarrattEccles.BE Habiro 2).X 1)
    (f : F ⟶ G) (x : normalized (SiteMultiplication.bar F) i)
    (y : normalized (SiteMultiplication.bar F) j) :
    normMap (SiteMultiplication.barMap f) n (actionOne (SiteMultiplication.bar F) e b x y) =
      actionOne (SiteMultiplication.bar G) e b (normMap (SiteMultiplication.barMap f) i x)
        (normMap (SiteMultiplication.barMap f) j y) :=
  actionOne_natural _ _ _ _ _ _

end Bars

section BarProduct

local notation "pt" => FintypeCat.of (Fin 1)
variable {R : CommRingCat.{0}} {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D]
  (U : J ⥤ D) (F : Jᵒᵖ ⥤ ChainAlgebra R) {Y Z : Dᵒᵖ}

/-- Pullback on every row of the replacement with ℐ-algebra coefficients
preserves the internal product on singleton cohomology. -/
theorem bar_product (f : Y ⟶ Z) (s : SimplexCategory) (p q : ℤ)
    (x : ((((Bar.bar U F).obj Y).obj s).level pt).homology p)
    (y : ((((Bar.bar U F).obj Y).obj s).level pt).homology q) :
    let g := ((Bar.bar U F).map f).app s
    homologyMap (g.app pt) (p+q)
        (External.singletonProduct (((Bar.bar U F).obj Y).obj s) p q x y) =
      External.singletonProduct (((Bar.bar U F).obj Z).obj s) p q
        (homologyMap (g.app pt) p x) (homologyMap (g.app pt) q y) :=
  External.singletonProduct_natural _ _ _ _ _ _

end BarProduct

local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "glob" => (globalAlgebra ⋙ Ev)

section GlobalReplacement

open InjectionBar BarrattEccles

/-- Apply the normalized simplicial replacement on injections to each
global ℐ-algebra, functorially in the scheme. -/
@[expose] def globalRealization : Scheme.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Habiro) ℤ :=
  globalAlgebra ⋙ realization (CommRingCat.of Habiro)

/-- Strict compatibility of restriction with the binary simplicial formula
on the summands of the global replacement. -/
theorem global_entry {Y Z : Scheme.{0}ᵒᵖ} (f : Y ⟶ Z) {s : SimplexCategory}
    (F G : Flag s) (a : («EΣ» 2).obj (op s)) (p q : ℤ)
    (x : ((globalAlgebra.obj Y).level F.start).X p)
    (y : ((globalAlgebra.obj Y).level G.start).X q) :
    (rowMap (globalAlgebra.map f) s).f (p+q) (entry F G (globalAlgebra.obj Y) a p q x y) =
      entry F G (globalAlgebra.obj Z) a p q
        (((globalAlgebra.map f).app F.start).f p x) (((globalAlgebra.map f).app G.start).f q y) :=
  entry_natural _ _ _ _ _ _ _ _

end GlobalReplacement

section ComparisonMap

open Weighted
attribute [local instance] Replacement.complexProducts
local notation "Aq" => (Hab.commonFunctor habiroData ⋙ RelativeAlgebra.functor Habiro)
local notation "S₀" => Nonempty.some (resolution_exists Habiro)
local notation "F₀" => (equiv.leftOp.functor ⋙ Aq)
local notation "U₀" => Descent.SmallCharts.U
local notation "Tot" => total (simplexChains Habiro)

private def toAffine : (Aq) ⋙ Ev ⟶ habiroCohomologyComplex :=
  Functor.whiskerLeft (Hab.commonFunctor habiroData) (RelativeAlgebra.toAlternating Habiro) ≫
    habiroCohomologyComplexUnit

private theorem affine_weak (A : smoothRings.FullSubcategory) : QuasiIso (toAffine.app A) :=
  quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_toAlternating_app Habiro _)
    (hφ' := CrystallineSite.Comparison.actual_unit A)

private def coefficients : F₀ ⋙ Ev ⟶ equiv.leftOp.functor ⋙ habiroCohomologyComplex :=
  Functor.whiskerLeft equiv.leftOp.functor toAffine

/-- Underlying additive comparison on every scheme, before any restriction
to the affine étale charts. -/
def comparisonMap : globalAlgebra ⋙ Ev ⟶ allAffine where
  app Y := (S₀).compare.app ((Bar.bar U₀ F₀).obj Y) ≫
    (Tot).map (Replacement.changeCoeff U₀ coefficients Y.unop)
  naturality Y Z f := by
    have h := (S₀).compare.naturality ((Bar.bar U₀ F₀).map f)
    erw [← Category.assoc, h, Category.assoc, ← (Tot).map_comp,
      Replacement.changeCoeff_natural U₀ coefficients f.unop, (Tot).map_comp, Category.assoc]
    rfl

theorem comparisonMap_quasiIso (Y : Scheme.{0}ᵒᵖ) : QuasiIso (comparisonMap.app Y) :=
  quasiIso_comp _ _ (hφ := (S₀).weak_compare ((Bar.bar U₀ F₀).obj Y))
    (hφ' := Replacement.changeCoeff_weak U₀ coefficients (fun _ => affine_weak _) Y.unop)


end ComparisonMap

section ComparisonProducts

variable (Y : Scheme.{0}ᵒᵖ) {Z : Scheme.{0}ᵒᵖ} (p q : ℤ)

/-- The additive comparison gives an isomorphism on cohomology in every degree. -/
def comparisonIso : ((glob).obj Y).homology p ≅ (allAffine.obj Y).homology p :=
  letI := comparisonMap_quasiIso Y
  asIso (homologyMap (comparisonMap.app Y) p)

theorem comparisonIso_natural (f : Y ⟶ Z) :
    homologyMap ((glob).map f) p ≫ (comparisonIso Z p).hom =
      (comparisonIso Y p).hom ≫ homologyMap (allAffine.map f) p := by
  have h := congrArg (fun g ↦ homologyMap g p) (comparisonMap.naturality f)
  rw [homologyMap_comp, homologyMap_comp] at h
  exact h

/-- Product on the cohomology of the singleton of the global ℐ-algebra. -/
@[expose] def globalProduct :
    ((glob).obj Y).homology p →ₗ[Habiro] ((glob).obj Y).homology q →ₗ[Habiro]
      ((glob).obj Y).homology (p+q) :=
  External.singletonProduct (globalAlgebra.obj Y) p q

theorem globalProduct_natural (f : Y ⟶ Z)
    (x : ((glob).obj Y).homology p) (y : ((glob).obj Y).homology q) :
    homologyMap ((glob).map f) (p+q) (globalProduct Y p q x y) =
      globalProduct Z p q (homologyMap ((glob).map f) p x) (homologyMap ((glob).map f) q y) :=
  External.singletonProduct_natural _ _ _ (globalAlgebra.map f) x y

/-- Paper: Complete I.2.1.2.1, pp. 55–56. Transport the product via the
comparison with the additive total of the affine replacement. -/
@[expose] def allAffineProduct :
    (allAffine.obj Y).homology p →ₗ[Habiro] (allAffine.obj Y).homology q →ₗ[Habiro]
      (allAffine.obj Y).homology (p+q) :=
  ((globalProduct Y p q).compl₁₂ (comparisonIso Y p).inv.hom (comparisonIso Y q).inv.hom).compr₂
    (comparisonIso Y (p+q)).hom.hom

theorem comparisonIso_product (x : ((glob).obj Y).homology p) (y : ((glob).obj Y).homology q) :
    (comparisonIso Y (p+q)).hom (globalProduct Y p q x y) =
      allAffineProduct Y p q ((comparisonIso Y p).hom x) ((comparisonIso Y q).hom y) := by
  change _ = (comparisonIso Y (p+q)).hom (globalProduct Y p q
    ((comparisonIso Y p).inv ((comparisonIso Y p).hom x))
    ((comparisonIso Y q).inv ((comparisonIso Y q).hom y)))
  rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]

section

private theorem product_on_images (f : Y ⟶ Z)
    (x : ((glob).obj Y).homology p) (y : ((glob).obj Y).homology q) :
    homologyMap (allAffine.map f) (p+q)
        (allAffineProduct Y p q ((comparisonIso Y p).hom x) ((comparisonIso Y q).hom y)) =
      allAffineProduct Z p q
        (homologyMap (allAffine.map f) p ((comparisonIso Y p).hom x))
        (homologyMap (allAffine.map f) q ((comparisonIso Y q).hom y)) := by
  have h (i : ℤ) (a : ((glob).obj Y).homology i) :
      homologyMap (allAffine.map f) i ((comparisonIso Y i).hom a) =
        (comparisonIso Z i).hom (homologyMap ((glob).map f) i a) :=
    ConcreteCategory.congr_hom (comparisonIso_natural Y i f).symm a
  rw [← comparisonIso_product, h, h, h, globalProduct_natural, comparisonIso_product]

end

/-- Restriction along an arbitrary scheme map preserves the product
on the cohomology of the additive model. -/
theorem allAffineProduct_natural (f : Y ⟶ Z)
    (x : (allAffine.obj Y).homology p) (y : (allAffine.obj Y).homology q) :
    homologyMap (allAffine.map f) (p+q) (allAffineProduct Y p q x y) =
      allAffineProduct Z p q (homologyMap (allAffine.map f) p x) (homologyMap (allAffine.map f) q y) := by
  obtain ⟨x, rfl⟩ := (comparisonIso Y p).toLinearEquiv.surjective x
  obtain ⟨y, rfl⟩ := (comparisonIso Y q).toLinearEquiv.surjective y
  exact product_on_images Y p q f x y

/-- The unit class of the affine total, transported by the additive comparison. -/
@[expose] def allAffineUnit : (allAffine.obj Y).homology 0 :=
  (comparisonIso Y 0).hom (External.singletonUnit (globalAlgebra.obj Y))

theorem allAffineUnit_natural (f : Y ⟶ Z) :
    homologyMap (allAffine.map f) 0 (allAffineUnit Y) = allAffineUnit Z := by
  unfold allAffineUnit
  refine (ConcreteCategory.congr_hom (comparisonIso_natural Y 0 f).symm
    (External.singletonUnit (globalAlgebra.obj Y))).trans ?_
  exact congrArg (comparisonIso Z 0).hom (External.singletonUnit_natural _ (globalAlgebra.map f))

section

private theorem comparison_heq {i j : ℤ} (e : i = j)
    {a : ((glob).obj Y).homology i} {b : ((glob).obj Y).homology j} (h : HEq a b) :
    HEq ((comparisonIso Y i).hom a) ((comparisonIso Y j).hom b) := by
  subst j
  rw [eq_of_heq h]

end

theorem allAffineProduct_left (a : (allAffine.obj Y).homology p) :
    HEq (allAffineProduct Y 0 p (allAffineUnit Y) a) a := by
  obtain ⟨a,rfl⟩ := (comparisonIso Y p).toLinearEquiv.surjective a
  unfold allAffineUnit
  erw [← comparisonIso_product]
  exact comparison_heq Y (zero_add p) (External.singletonProduct_left _ p a)

theorem allAffineProduct_right (a : (allAffine.obj Y).homology p) :
    HEq (allAffineProduct Y p 0 a (allAffineUnit Y)) a := by
  obtain ⟨a,rfl⟩ := (comparisonIso Y p).toLinearEquiv.surjective a
  unfold allAffineUnit
  erw [← comparisonIso_product]
  exact comparison_heq Y (add_zero p) (External.singletonProduct_right _ p a)

theorem allAffineProduct_comm (a : (allAffine.obj Y).homology p)
    (b : (allAffine.obj Y).homology q) :
    HEq (allAffineProduct Y p q a b)
      ((if Even (p*q) then (1 : ℤ) else -1) • allAffineProduct Y q p b a) := by
  obtain ⟨a,rfl⟩ := (comparisonIso Y p).toLinearEquiv.surjective a
  obtain ⟨b,rfl⟩ := (comparisonIso Y q).toLinearEquiv.surjective b
  erw [← comparisonIso_product, ← comparisonIso_product, ← map_zsmul]
  exact comparison_heq Y (add_comm p q) (External.singletonProduct_comm _ p q a b)

theorem globalProduct_assoc (r : ℤ) (a : ((glob).obj Y).homology p)
    (b : ((glob).obj Y).homology q) (c : ((glob).obj Y).homology r) :
    HEq (globalProduct Y (p+q) r (globalProduct Y p q a b) c)
      (globalProduct Y p (q+r) a (globalProduct Y q r b c)) :=
  External.singletonProduct_assoc (globalAlgebra.obj Y) p q r a b c

section

private theorem assoc_images (r : ℤ) (a : ((glob).obj Y).homology p)
    (b : ((glob).obj Y).homology q) (c : ((glob).obj Y).homology r) :
    HEq (allAffineProduct Y (p+q) r
        (allAffineProduct Y p q ((comparisonIso Y p).hom a) ((comparisonIso Y q).hom b))
        ((comparisonIso Y r).hom c))
      (allAffineProduct Y p (q+r) ((comparisonIso Y p).hom a)
        (allAffineProduct Y q r ((comparisonIso Y q).hom b) ((comparisonIso Y r).hom c))) := by
  rw [← comparisonIso_product, ← comparisonIso_product, ← comparisonIso_product,
    ← comparisonIso_product]
  exact comparison_heq Y (add_assoc p q r) (globalProduct_assoc Y p q r a b c)

end

theorem allAffineProduct_assoc (r : ℤ) (a : (allAffine.obj Y).homology p)
    (b : (allAffine.obj Y).homology q) (c : (allAffine.obj Y).homology r) :
    HEq (allAffineProduct Y (p+q) r (allAffineProduct Y p q a b) c)
      (allAffineProduct Y p (q+r) a (allAffineProduct Y q r b c)) := by
  obtain ⟨a,rfl⟩ := (comparisonIso Y p).toLinearEquiv.surjective a
  obtain ⟨b,rfl⟩ := (comparisonIso Y q).toLinearEquiv.surjective b
  obtain ⟨c,rfl⟩ := (comparisonIso Y r).toLinearEquiv.surjective c
  exact assoc_images Y p q r a b c

end ComparisonProducts

end Masullo.Complete.EInfinity
