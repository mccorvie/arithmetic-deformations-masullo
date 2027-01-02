module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedEvaluation_Tests

/-!
# The two realizations of the unmarked tests

Paper: Complete Theorem II.3.8.2.1, p. 208. Pushing the points before or
after transport to the prismatic site gives isomorphic diagrams. On each
chart the second diagram uses the actual tests of the rooted comparison.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent

open CategoryTheory AlgebraicGeometry Opposite
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimewiseComparisonUncompleted
open ContinuousForms Prismatic HodgeTateChart CrystallineTower

universe u

section
variable {I C : Type*} [Category* I] [Category* C]
  (K : I ⥤ C) {Y : I → C} (e : ∀ i, K.obj i ≅ Y i)

/-- Carry the substitution maps to specified isomorphic objects. -/
@[expose] def transportTests : I ⥤ C where
  obj := Y
  map {i j} g := (e i).inv ≫ K.map g ≫ (e j).hom
  map_id i := by rw [K.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp g h := by simp only [K.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The comparison from the original diagram. -/
@[expose] def transportTestsIso : K ≅ transportTests K e :=
  NatIso.ofComponents e fun _ => (Iso.hom_inv_id_assoc _ _).symm

end

section
variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]

/-- Transport of an identity through a square of equivalences is invertible. -/
theorem carriedIdentity_isIso (e : C ≌ D) (b : E ≌ H) (Φ : E ⥤ C) (Ψ : H ⥤ D)
    (θ : b.functor ⋙ Ψ ⟶ Φ ⋙ e.functor) (h : IsIso θ) (K : SimplexCategory ⥤ H)
    (a : SimplexCategory) :
    IsIso ((carriedMap e b Φ Ψ θ (K' := K) (𝟙 (K ⋙ Ψ))).app a) := by
  unfold carriedMap
  dsimp only [NatTrans.id_app]
  infer_instance

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G}

local notation "𝐏" => completedBP p N
local notation "Y₀" => adamsOver p N f
local notation "L" => DiagonalChart f × SimplexCategory
local notation "idx" C:arg => op (op (AsSmall.up.obj C))
local notation "Z" => Functor.uncurry.obj (resolution (sourceReference p N f))
local notation "incl" C:arg => adamsMap (IsAffineOpen.fromSpec (DiagonalChart.affine C)) p N f
local notation "aff" C:arg => @affineDiagram A _ G N p _
  (Finite.sections C) _ _ (Finite.chart N C) (IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f)
  (base_map C) (cover p N C)
local notation "push" C:arg => @pushTests A _ G X (Spec (CommRingCat.of (Finite.sections C)))
  f (IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f) N p _
  (IsAffineOpen.fromSpec (DiagonalChart.affine C)) rfl
local notation "localId" C:arg => chosenTestIdentification
  (IsAffineOpen.fromSpec (DiagonalChart.affine C) ≫ f) N p
local notation "globalId" => chosenTestIdentification f N p
local notation "posted" C:arg => tests p N (idx C) ⋙ Functor.op (siteMap (incl C))

section
variable (p N)

omit [Smooth f] in
theorem openTest_covers (C : DiagonalChart f) :
    Covers N p C.affine.fromSpec (incl C) := by
  let := adamsAlgebra p N
  exact fun n => completionHom_proj 𝐏 (g := f) (q := C.affine.fromSpec ≫ f)
    C.affine.fromSpec rfl n

/-- Transport of each affine test followed by postcomposition of its point. -/
@[expose] def openTestArrow (C : DiagonalChart f) :
    ((aff C) ⋙ (push C)) ⋙ (globalId).equivalence.inverse ⟶ posted C :=
  carriedMap (globalId).equivalence (localId C).equivalence (siteMap (incl C)).op
    (push C) (pushComparison _ _ _ rfl (openTest_covers p N C)) (𝟙 ((aff C) ⋙ (push C)))

theorem openTestArrow_isIso (C : DiagonalChart f) (a : SimplexCategory) :
    IsIso ((openTestArrow p N C).app a) := by
  have := pushComparison_isIso (globalId) (localId C) (incl C) rfl (openTest_covers p N C)
  exact carriedIdentity_isIso (globalId).equivalence (localId C).equivalence
    (siteMap (incl C)).op (push C)
    (pushComparison _ _ _ rfl (openTest_covers p N C)) this (aff C) a

/-- On each pair identify the test with the posted affine nerve. -/
@[expose] def openTestIso (i : L) :
    (unmarkedTests f p N).obj i ≅ (posted i.1).obj i.2 :=
  @asIso _ _ _ _ ((openTestArrow p N i.1).app i.2) (openTestArrow_isIso p N i.1 i.2)

/-- On the actual coefficient identifications the change of test acts as the identity. -/
theorem openTestIso_coeff (i : L) :
    (deltaRings 𝐏 Y₀).map (openTestIso p N i).hom ≫
      (coefficients p N (idx i.1)).hom.app i.2 = (unmarkedTestsIso f p N).hom.app i := by
  have h := carried_square (globalId) (localId i.1) (incl i.1) rfl (openTest_covers p N i.1)
    (K' := aff i.1) (𝟙 ((aff i.1) ⋙ (push i.1))) i.2
  refine h.trans ?_
  change _ ≫ 𝟙 _ = (Iso.inverseCompIso (globalId).ringIso).hom.app ((coverFixed f p N).obj i)
  erw [Category.comp_id, Iso.inverseCompIso_hom_app]

end

variable (f p N)

/-- The affine tests followed by the open maps, on all chart-simplex pairs. -/
@[expose] def openTests : L ⥤ (Site 𝐏 Y₀)ᵒᵖ :=
  transportTests (unmarkedTests f p N) (openTestIso p N)

/-- Coherent change of realization, including morphisms changing the chart. -/
@[expose] def toOpenTests : unmarkedTests f p N ≅ openTests f p N :=
  transportTestsIso (unmarkedTests f p N) (openTestIso p N)

/-- Coefficients on the open tests in terms of the fixed cover. -/
@[expose] def openTestsIso : openTests f p N ⋙ deltaRings 𝐏 Y₀ ≅ Z :=
  (Functor.isoWhiskerRight (toOpenTests f p N) (deltaRings 𝐏 Y₀)).symm ≪≫ unmarkedTestsIso f p N

/-- The transported coefficients are exactly those used on the affine nerves. -/
theorem openTestsIso_app (i : L) :
    (openTestsIso f p N).hom.app i = (coefficients p N (idx i.1)).hom.app i.2 := by
  let e := (deltaRings 𝐏 Y₀).mapIso (openTestIso p N i)
  exact (congrArg (e.inv ≫ ·) (openTestIso_coeff p N i).symm).trans (e.inv_hom_id_assoc _)

/-- On a general substitution the fixed coefficient square holds with
the actual chart coefficients at both ends. -/
theorem openTests_map {i j : L} (g : i ⟶ j) :
    (deltaRings 𝐏 Y₀).map ((openTests f p N).map g) ≫
      (coefficients p N (idx j.1)).hom.app j.2 =
    (coefficients p N (idx i.1)).hom.app i.2 ≫ (Z).map g := by
  have h := (openTestsIso f p N).hom.naturality g
  rw [openTestsIso_app, openTestsIso_app] at h
  exact h

variable {f p N} (M : Marked.MarkedFamily p N f)

/-- Evaluation from the posted nerves to the marked Adams tests. -/
@[expose] def openEvaluation : openTests f p N ⟶ M.adamsTests :=
  (toOpenTests f p N).inv ≫ evaluationTests M

section
private theorem precompose_square {I J K : Type*} [Category* I] [Category* J] [Category* K]
    {F H T : I ⥤ J} {G : J ⥤ K} {V W : I ⥤ K}
    (t : T ⟶ F) (a : F ⟶ H) (e : F ⋙ G ⟶ V) (b : H ⋙ G ⟶ W) (g : V ⟶ W)
    (h : Functor.whiskerRight a G ≫ b = e ≫ g) :
    Functor.whiskerRight (t ≫ a) G ≫ b = (Functor.whiskerRight t G ≫ e) ≫ g := by
  rw [Functor.whiskerRight_comp, Category.assoc, h, Category.assoc]
end

/-- The coefficient triangle for the change of tests from the open nerves. -/
theorem openEvaluation_rings :
    Functor.whiskerRight (openEvaluation M) (deltaRings 𝐏 Y₀) ≫ M.adamsTestsIso.hom =
      (openTestsIso f p N).hom ≫ Functor.uncurry.map (sourceEvaluation M) :=
  precompose_square (toOpenTests f p N).inv (evaluationTests M)
    (unmarkedTestsIso f p N).hom M.adamsTestsIso.hom
    (Functor.uncurry.map (sourceEvaluation M)) (evaluationTests_rings M)

end Masullo.ADIV.PrimeComparison.MarkedDescent
