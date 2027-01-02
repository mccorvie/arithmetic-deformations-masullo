module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedCochains_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperIntersections
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperPuncturedModel_Finite

/-!
# Ordered comparison for the punctured model

Paper: Complete I.3.5.3.2–3, pp. 103–104. Use the affine model levels on the
algebraic side and the chosen fibre products of analytic opens on the other.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits HomologicalComplex Opposite AlgebraicGeometry TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport ProperPunctured ProperPuncturedModel ProperAnalytic
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open ShiftedResolution
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic complexProducts
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] AffineCris.cochainSigns
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "Ch" => CochainComplex Ab ℕ
local notation "P(" J ")" => Support.sect (Support.shifted (InjectiveResolution.cocomplex J))

variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)

local notation "q" => p.val
local notation "c" => cyclo d
local notation "D" => ModelCover.genericCover (model d g M.smooth)
local notation "Y" => SchemeCover.space D
local notation "G" => specFunctions Y
local notation "T" => AnalyticEtale.topology Y
local notation "BaseV" => AnalyticEtale.base (locallyNoetherian D)
local notation "U" => modelCover g d M.smooth M.W
local notation "R" => chartRings U ⋙ ProperPuncturedModel.punctured q
local notation "H(" x ")" => M.W.affine_meet (M.labels x)
local notation "A(" x ")" => integralRing g M.smooth H(x)
local notation "j(" x ")" => IsAffineOpen.fromSpec H(x)
local notation "V(" x ")" => ProperAnalytic.obj (locallyNoetherian D) (M.chart H(x))
local notation "L(" x ")" => fibreTest c A(x)
local notation "I(" x ")" => CommRingCat.of (Test.R L(x))
local notation "O(" x ")" => (fun t : Over BaseV => t.left) (@overlap _ _ M.limits BaseV M.cover _ x)

attribute [local instance] Atlas.chart_open

section Tuple
variable (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι)

/-- The ring of the punctured completion of the intersection itself. -/
@[expose] def tupleRing : CommRingCat.{0} :=
  (ProperPuncturedModel.punctured q).obj Γ((intersection U (n := n) x).toScheme, ⊤)

/-- The projection from the full simplex to the punctured tuple. -/
@[expose] def projectRing : (R).obj n ⟶ tupleRing M n x :=
  (ProperPuncturedModel.punctured q).map (tupleRingMap U (n := n) x)

/-- Tensor coordinates on the completed tuple. -/
@[expose] def coordinates : tupleRing M n x ≅ I(x) :=
  (ProperPuncturedModel.punctured q).mapIso (tupleRingIso g d M.smooth M.W (n := n) x)

theorem projectRing_coordinates :
    projectRing M n x ≫ (coordinates M n x).hom =
      (ProperPuncturedModel.punctured q).map (tupleProjection g d M.smooth M.W (n := n) x) :=
  ((ProperPuncturedModel.punctured q).map_comp _ _).symm

/-- Evaluation of analytic functions on the bounded chart. -/
@[expose] def chartPoint : (G).obj V(x) ⟶ Spec I(x) :=
  Spec.map (testFunctions L(x)).inv

/-- The identification with the spectrum on the chart uses restriction of
the ambient functor to the open, evaluated at the identity étale object. -/
theorem chartPoint_open :
    chartPoint M n x =
      eqToHom (congrArg (fun H : AnalyticEtale (affineGeneric c A(x)) ⥤ Scheme.{0} => H.obj (AnalyticEtale.base (fibre_noetherian c A(x))))
        (specFunctions_openChart (M.chart H(x)) (locallyNoetherian D))) ≫
        Spec.map (testFunctions L(x)).inv :=
  (Category.id_comp _).symm

/-- Pull back functions along the actual product isomorphism. -/
@[expose] def tuplePoint : (G).obj O(x) ⟶ Spec (tupleRing M n x) :=
  (G).map (M.orderedIso x).hom ≫ chartPoint M n x ≫ Spec.map (coordinates M n x).hom

/-- The scheme map used on the entire simplex at this projection. -/
@[expose] def levelPoint : (G).obj O(x) ⟶ Spec ((R).obj n) :=
  tuplePoint M n x ≫ Spec.map (projectRing M n x)

end Tuple

local notation "proj(" num "," x ")" => CategoryTheory.Functor.map (ProperPuncturedModel.punctured q)
  (tupleProjection g d M.smooth M.W (n := num) x)

/-- The remaining geometric identity, entirely on rings. Restricting the
punctured simplex to a tuple must commute with the pullback on bounded
charts for every order map, including those with repeated values. -/
@[expose] def Compatible : Prop :=
  ∀ {l n : SimplexCategory} (a : l ⟶ n) (x : Fin (n.len+1) → M.W.ι),
    (R).map a ≫ proj(n,x) =
      proj(l,x ∘ a.toOrderHom) ≫ CommRingCat.ofHom
        (Test.pull (C := L(x ∘ a.toOrderHom)) (B := L(x)) (M.completed.inclusion a x)).toRingHom

section
open Masullo.Foundations.PrismaticSite.ProEtale

private theorem functions_square {A B : Test} (f : B.space ⟶ A.space) :
    Spec.map (globalFunctions.map f.op) ≫ Spec.map (testFunctions A).inv =
      Spec.map (testFunctions B).inv ≫ Spec.map (CommRingCat.ofHom (Test.pull f).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply (cancel_mono (testFunctions B).hom).mp
  rw [Category.assoc, testFunctions_naturality, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem paste {C : Type 1} [Category.{0} C] (F : C ⥤ Scheme.{0})
    {X₁ X₂ Y₁ Y₂ : C} {A₁ A₂ R₁ R₂ : CommRingCat.{0}}
    (i : X₁ ⟶ Y₁) (j : X₂ ⟶ Y₂) (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂)
    (u : F.obj Y₁ ⟶ Spec A₁) (v : F.obj Y₂ ⟶ Spec A₂)
    (r : R₁ ⟶ A₁) (s : R₂ ⟶ A₂) (t : R₂ ⟶ R₁) (w : A₂ ⟶ A₁)
    (hi : i ≫ b = a ≫ j) (he : F.map b ≫ v = u ≫ Spec.map w) (hr : t ≫ r = s ≫ w) :
    (F.map i ≫ u ≫ Spec.map r) ≫ Spec.map t = F.map a ≫ F.map j ≫ v ≫ Spec.map s := by
  rw [Category.assoc, Category.assoc, ← Spec.map_comp, hr, Spec.map_comp, ← Category.assoc u,
    ← he, Category.assoc, ← F.map_comp_assoc, hi, F.map_comp, Category.assoc]

end

theorem levelPoint_eq (n : SimplexCategory) (x : Fin (n.len+1) → M.W.ι) :
    levelPoint M n x = (G).map (M.orderedIso x).hom ≫ chartPoint M n x ≫ Spec.map proj(n,x) := by
  rw [levelPoint, tuplePoint, Category.assoc, Category.assoc, ← Spec.map_comp,
    projectRing_coordinates]

theorem levelPoint_natural (h : Compatible M) {l n : SimplexCategory} (a : l ⟶ n)
    (x : Fin (n.len+1) → M.W.ι) :
    levelPoint M n x ≫ Spec.map ((R).map a) =
      (G).map (M.completed.arrow a x) ≫ levelPoint M l (x ∘ a.toOrderHom) := by
  let y := x ∘ a.toOrderHom
  let b : V(x) ⟶ V(y) := (M.orderedIso x).inv ≫ M.completed.arrow a x ≫ (M.orderedIso y).hom
  have hb : (M.orderedIso x).hom ≫ b = M.completed.arrow a x ≫ (M.orderedIso y).hom :=
    Iso.hom_inv_id_assoc _ _
  have he : (G).map b ≫ chartPoint M l y = chartPoint M n x ≫ Spec.map
      (CommRingCat.ofHom (Test.pull (C := L(y)) (B := L(x)) (M.completed.inclusion a x)).toRingHom) :=
    functions_square (A := L(y)) (B := L(x)) (M.completed.inclusion a x)
  rw [levelPoint_eq, levelPoint_eq]
  exact paste (G) (M.orderedIso x).hom (M.orderedIso y).hom (M.completed.arrow a x) b
    (chartPoint M n x) (chartPoint M l y) proj(n,x) proj(l,y) ((R).map a) _ hb he (h a x)

end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
