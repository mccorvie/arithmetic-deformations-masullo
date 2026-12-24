module

public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Geometry

/-! # The normalized and realized operations on the geometric bar arrow -/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory Opposite AlgebraicGeometry HomologicalComplex MonoidalCategory
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

open SiteMultiplication BarrattEccles

section
variable {R : CommRingCat.{0}} {B D : CosimplicialObject (CommAlgCat.{0} R)}
  {A A' : BEAlgebra R} {f : (totalization R).obj B ⟶ A.X}

/-- The restriction test is stable under strict maps of dg algebras. -/
theorem PreservesVertices.postcomp (h : PreservesVertices B A f) (u : A ⟶ A') :
    PreservesVertices B A' (f ≫ u.map) := by
  intro r n p e a x
  let F : (Σ i : ℤ, ↥(A.X.X i)) → (Σ i : ℤ, ↥(A'.X.X i)) :=
    fun z ↦ ⟨z.1, u.map.f _ z.2⟩
  have t := congrArg F (h p e a x)
  refine Eq.trans ?_ t
  exact congrArg (Sigma.mk (β := fun i ↦ ↥(A'.X.X i)) _)
    (u.action (fun i ↦ (p i : ℤ)) a (fun i ↦ f.f _ (cochain B _ (x i)))).symm

/-- The normalized test is also natural under substitutions of nerves. -/
theorem PreservesVertices.precomp (h : PreservesVertices B A f) (u : D ⟶ B) :
    PreservesVertices D A ((totalization R).map u ≫ f) := by
  intro r n p e a x
  simp only [comp_f, ModuleCat.comp_apply, cochain_natural, actionZero_natural]
  exact h p e a _

end

variable (Y : SmSch)
local notation "B" => siteNerve Y
local notation "D" => chartNerve Y
local notation "u" => geometricBar Y
local notation "v" => geometricBEMap Y
local notation "N" => totalization Habiro

/-- The substitution on the nerves acts on the normalized vertex formulas. -/
theorem geometricBar_vertices {r n : ℕ} (p : Fin r → ℕ) (e : ∑ i, p i = n)
    (a : (BarrattEccles.BE Habiro r).X 0) (x : ∀ i, normalized B (p i)) :
    normMap u n (actionZero B p e a x) =
      actionZero D p e a (fun i ↦ normMap u (p i) (x i)) :=
  actionZero_natural _ _ _ _ _ _

/-- The forward binary edge gives the normalized cup-one formula on both nerves. -/
theorem geometricBar_edge {p q n : ℕ} (e : p+q = n+1)
    (x : normalized B p) (y : normalized B q) :
    normMap u n (actionOne B e (binaryEdge Habiro) x y) =
      cupOne D e (normMap u p x) (normMap u q y) := by
  rw [actionOne_natural, actionOne_edge]

/-- The normalized cup and unit are preserved by the very substitution
whose realization gives the strict arrow. -/
theorem geometricBar_cup {p q n : ℕ} (e : p+q = n)
    (x : ((N).obj B).homology p) (y : ((N).obj B).homology q) :
    homologyMap ((N).map u) n (cup B e x y) =
      cup D e (homologyMap ((N).map u) p x) (homologyMap ((N).map u) q y) ∧
    homologyMap ((N).map u) 0 (cupUnit B) = cupUnit D :=
  ⟨cup_natural _ _ _ _ _, cupUnit_natural _ _⟩

/-- Independent cohomology operations on the two dg realizations. -/
theorem geometricBEMap_product (p q : ℤ)
    (x : (siteBEAlgebra Y).X.homology p) (y : (siteBEAlgebra Y).X.homology q) :
    homologyMap (v).map (p+q) ((siteBEAlgebra Y).product p q x y) =
      (chartBEAlgebra Y).product p q (homologyMap (v).map p x) (homologyMap (v).map q y) ∧
    homologyMap (v).map 0 (siteBEAlgebra Y).unit = (chartBEAlgebra Y).unit :=
  ⟨BEAlgebra.map_product p q (v) x y, BEAlgebra.map_unit (v)⟩

end Masullo.Complete.EInfinity
