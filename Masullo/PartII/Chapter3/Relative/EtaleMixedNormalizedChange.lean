module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCrisNerve
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Rows
public import Masullo.PartII.Chapter3.Relative.EtaleMixedNormalizedChange_Cochains
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Final

/-!
# The alternating row on each fibre chart

Complete II.3.5.2.2, p. 189 and GB Proposition 5.2.1, p. 28.
The precision indexed by `m` in the crystalline nerve is the positive
order `m + 1` in the row. All modules here are small over the base truncation.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.NormalizedChange

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite
open SpecialDiagonal PerfectTower

universe u

local notation "Idx" => SimplexCategory × ℕᵒᵖ

section Orders

/-- Positive factorial order corresponding to a GB tower index. -/
@[expose] def positive : ℕᵒᵖ ⥤ ℕ+ᵒᵈ where
  obj m := OrderDual.toDual m.unop.succPNat
  map t := homOfLE (Nat.succPNat_le_succPNat.mpr (leOfHom t.unop))

theorem positive_initial : positive.Initial := by
  let l (n : ℕᵒᵈ) : ℕ+ᵒᵈ := (OrderDual.ofDual n).succPNat
  let r (p : ℕ+ᵒᵈ) : ℕᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).natPred
  have h : GaloisConnection l r := by
    intro n p
    change (OrderDual.ofDual p).val ≤ OrderDual.ofDual n + 1 ↔
      (OrderDual.ofDual p).natPred ≤ OrderDual.ofDual n
    dsimp only [PNat.natPred]
    omega
  exact Functor.initial_of_adjunction ((orderDualEquivalence ℕ).symm.toAdjunction.comp h.adjunction)

end Orders

section Reindex

variable {K : Type (u+1)} [Category.{u} K] {B : Type u} [CommRing B]
variable (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} B)
  (W : K) (J : Idx ⥤ ModuleCat.{u} B)
  (e : ∀ i : Idx, (levelModules D).obj ((W, i.1), positive.obj i.2) ≅ J.obj i)

local notation "P" => (Functor.obj Functor.curry (levelModules D))
local notation "Q" => (Functor.obj Functor.curry J)

private def towerIso (h : ∀ {i j : Idx} (t : i ⟶ j),
    (levelModules D).map ((𝟙 W, t.1), positive.map t.2) ≫ (e j).hom =
      (e i).hom ≫ J.map t) (b : SimplexCategory) :
    positive ⋙ (P).obj (W, b) ≅ (Q).obj b :=
  NatIso.ofComponents (fun m => e (b, m)) fun {i j} s =>
    h (i := (b, i)) (j := (b, j)) (𝟙 b, s)

attribute [local instance] positive_initial

private def degreeIso (h : ∀ {i j : Idx} (t : i ⟶ j),
    (levelModules D).map ((𝟙 W, t.1), positive.map t.2) ≫ (e j).hom =
      (e i).hom ≫ J.map t) (b : SimplexCategory) :
    limit ((P).obj (W, b)) ≅ limit ((Q).obj b) :=
  asIso (limit.pre ((P).obj (W, b)) positive) ≪≫ lim.mapIso (towerIso D W J e h b)

private theorem degreeIso_proj (h : ∀ {i j : Idx} (t : i ⟶ j),
    (levelModules D).map ((𝟙 W, t.1), positive.map t.2) ≫ (e j).hom =
      (e i).hom ≫ J.map t) (b : SimplexCategory) (m : ℕᵒᵖ) :
    (degreeIso D W J e h b).hom ≫ limit.π ((Q).obj b) m =
      limit.π ((P).obj (W, b)) (positive.obj m) ≫ (e (b, m)).hom := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (limMap_π (towerIso D W J e h b).hom m)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (limit.pre_π _ positive m))

private def reindexIso (h : ∀ {i j : Idx} (t : i ⟶ j),
    (levelModules D).map ((𝟙 W, t.1), positive.map t.2) ≫ (e j).hom =
      (e i).hom ≫ J.map t) :
    (completedLevels D).obj W ≅ Q ⋙ lim :=
  NatIso.ofComponents (degreeIso D W J e h) (by
    intro b d s
    change limMap ((P).map ((𝟙 W, s) : (W, b) ⟶ (W, d))) ≫ _ =
      _ ≫ limMap ((Q).map s)
    refine limit.hom_ext fun m => ?_
    rw [Category.assoc, degreeIso_proj, ← Category.assoc, limMap_π,
      Category.assoc, Category.assoc (degreeIso _ _ _ _ _ _).hom, limMap_π,
      ← Category.assoc (degreeIso _ _ _ _ _ _).hom, degreeIso_proj, Category.assoc]
    exact congrArg (_ ≫ ·) (h (i := (b, m)) (j := (d, m)) (s, 𝟙 m)))

end Reindex

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

section Nerve

variable (M : MixedChart g f) (a : SimplexCategory) (n : ℕ+)

local notation "Dn" => truncation (baseEnvelope M.base a.len) n

/-- Paper: Complete II.3.5.2.2, p. 189. The two-order quotient rings on the
affine nerve, with scalars from the base truncation and no universe change. -/
@[expose] def smallModules : Idx ⥤ ModuleCat.{u} Dn where
  obj i :=
    letI := (CrisNerve.scalars M a n i).toAlgebra
    ModuleCat.of Dn ((CrisNerve.rings M a n).obj i)
  map {i j} t :=
    letI := (CrisNerve.scalars M a n i).toAlgebra
    letI := (CrisNerve.scalars M a n j).toAlgebra
    let h : (CrisNerve.rings M a n).obj i →ₐ[Dn] (CrisNerve.rings M a n).obj j :=
      { __ := ((CrisNerve.rings M a n).map t).hom
        commutes' := CrisNerve.scalars_natural M a n t }
    ModuleCat.ofHom h.toLinearMap
  map_id i :=
    letI := (CrisNerve.scalars M a n i).toAlgebra
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom ((CrisNerve.rings M a n).map_id i) x)
  map_comp {i _ k} t s :=
    letI := (CrisNerve.scalars M a n i).toAlgebra
    letI := (CrisNerve.scalars M a n k).toAlgebra
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      ConcreteCategory.congr_hom ((CrisNerve.rings M a n).map_comp t s) x)

end Nerve

section Rows

variable (f) (C : Chart g) (a : SimplexCategory) (n : ℕ+)

/-- Paper: Complete II.3.5.2.2, p. 189. The alternating row of two-order quotients,
in the small category of modules over the truncation. -/
@[expose] def rowAlternating :
    CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} (levelRing C a n)) :=
  alternatingPlus (algebraOver (rowCone f C a n))

/-- Include the given normalized row into all alternating cochains. -/
@[expose] def rowInclusion : rowTotalization f C a n ⟶ rowAlternating f C a n :=
  inclusionPlus (algebraOver (rowCone f C a n))

/-- This is a quasi-isomorphism of diagrams, before the derived limit over charts. -/
theorem rowInclusion_quasiIso : QuasiIso (rowInclusion f C a n).hom :=
  inclusionPlus_quasiIso (algebraOver (rowCone f C a n))

/-- The comparison commutes with decreasing the base order. -/
theorem rowInclusion_down {q r : ℕ+} (h : r ≤ q) :
    (pullDiagram (𝟭 _) (levelRing C a q)).mapCochainComplexPlus.map (rowInclusion f C a q) ≫
        change (rowDown f C a h) =
      (rowDown f C a h).cochains ≫
        (restrictDiagram (rowDown f C a h).ringHom _).mapCochainComplexPlus.map
          (rowInclusion f C a r) :=
  inclusionPlus_natural (rowDown f C a h)

variable {C a} in
/-- The comparison commutes with transport of fibre charts and base-simplex substitutions. -/
theorem rowInclusion_change {C₁ : Chart g} {a₁ : SimplexCategory} (t : C ⟶ C₁) (θ : a ⟶ a₁) :
    (pullDiagram (transport f t) (levelRing C a n)).mapCochainComplexPlus.map
        (rowInclusion f C a n) ≫ change (rowChange f t θ n) =
      (rowChange f t θ n).cochains ≫
        (restrictDiagram (rowChange f t θ n).ringHom _).mapCochainComplexPlus.map
          (rowInclusion f C₁ a₁ n) :=
  inclusionPlus_natural (rowChange f t θ n)

end Rows

section Evaluation

open HomologicalComplex
local notation "upN" => ComplexShape.embeddingUpNat

private theorem extend_component {B T : Type*} [Category* B] [Category* T] [Abelian B] [Abelian T]
    (P : B ⥤ T) [P.Additive] (X : CochainComplex B ℕ) (Y : CochainComplex T ℕ)
    (e : (P.mapHomologicalComplex (.up ℕ)).obj X ≅ Y) (b : ℕ) :
    ((mapHomologicalComplexExtendIso P X upN).inv ≫ extendMap e.hom upN).f (b : ℤ) ≫
        (Y.extendXIso upN (i := b) rfl).hom =
      P.map (X.extendXIso upN (i := b) rfl).hom ≫ e.hom.f b := by
  rw [← cancel_epi ((mapHomologicalComplexExtendIso P X upN).hom.f (b : ℤ)),
    ← Category.assoc, ← comp_f, Iso.hom_inv_id_assoc,
    extendMap_f _ _ (i := b) (i' := (b : ℤ)) rfl,
    mapHomologicalComplexExtendIso_hom_f _ _ _ (i := b) (i' := (b : ℤ)) rfl,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ← Category.assoc (P.map _), ← P.map_comp, Iso.inv_hom_id, P.map_id, Category.id_comp]

private theorem project_square {T : Type*} [Category* T] {U V A B C D E : T}
    (e : U ≅ V) (g : A ⟶ B) (i : B ⟶ V) (k : V ⟶ C) (p : C ⟶ D) (l : V ⟶ E) (j : E ⟶ D)
    (h : k ≫ p = l ≫ j) :
    (g ≫ i ≫ e.inv) ≫ (e.hom ≫ k) ≫ p = (g ≫ i ≫ l) ≫ j := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h]

end Evaluation

section Fibre

variable (f) (C : Chart g) (a : SimplexCategory) (n : ℕ+) (W : Chart (fibreStructure f C))

local notation "M" => Functor.obj (fibreInclusion f C) W
local notation "D" => algebraOver (rowCone f C a n)

/-- Write the nerve modules over the definitionally equal base ring of the row. -/
@[expose] def fibreModules : Idx ⥤ ModuleCat.{u} (levelRing C a n) :=
  smallModules M a n

local notation "J" => fibreModules f C a n W
local notation "R" => CrisNerve.rings M a n

/-- The scalar map in the row agrees with the one through the relative envelope. -/
theorem row_scalars (i : Idx) (x : levelRing C a n) :
    (show (R).obj i from ((rowCone f C a n).app ((W, i.1), positive.obj i.2)).hom x) =
      CrisNerve.scalars M a n i x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine Eq.trans ?_ (CrisNerve.scalars_mk M a n i x).symm
  exact congrArg (Ideal.Quotient.mk (mixedOrderIdeal (baseToMixedEnvelope M a.len i.1.len) n
    i.2.unop.succPNat)) (specialMap_baseToMixed ((M, a), i.1) x)

/-- The identification at finite order is the identity on quotient classes. -/
@[expose] def finiteIso (i : Idx) :
    (levelModules D).obj ((W, i.1), positive.obj i.2) ≅ (J).obj i :=
  let T : ModuleCat.{u} (levelRing C a n) := (J).obj i
  let P := (levelModules D).obj ((W, i.1), positive.obj i.2)
  LinearEquiv.toModuleIso (show P ≃ₗ[levelRing C a n] T from
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => congrArg (fun y : (R).obj i => y * (show (R).obj i from x))
        (row_scalars f C a n W i r) })

theorem finiteIso_natural {i j : Idx} (t : i ⟶ j) :
    (levelModules D).map ((𝟙 W, t.1), positive.map t.2) ≫ (finiteIso f C a n W j).hom =
      (finiteIso f C a n W i).hom ≫ (J).map t := by
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Limit comparison in the simplex variable, respecting all cofaces and codegeneracies. -/
def completedIso :
    (completedLevels D).obj W ≅ Functor.curry.obj J ⋙ lim :=
  reindexIso D W J (finiteIso f C a n W) (finiteIso_natural f C a n W)

/-- The limit map is determined by its projections in every simplex and order. -/
theorem completedIso_apply (b : SimplexCategory) (m : ℕᵒᵖ) :
    (completedIso f C a n W).hom.app b ≫ limit.π ((Functor.curry.obj J).obj b) m =
      limit.π ((Functor.curry.obj (levelModules D)).obj (W, b)) (positive.obj m) ≫
        (finiteIso f C a n W (b, m)).hom :=
  degreeIso_proj D W J (finiteIso f C a n W) (finiteIso_natural f C a n W) b m

/-- Paper: Complete II.3.5.2.2, p. 189 and GB Proposition 5.2.1, p. 28.
The alternating row at a fibre chart is its small Čech–Alexander complex. -/
@[expose] def cechIso :
    (alternating (completedLevels D)).asFunctor.obj W ≅
      (AffineCris.cechAlexander _).obj J :=
  (alternatingCofaceMapComplex _).mapIso (completedIso f C a n W)

/-- At GB index `m` the comparison projects at the positive order `m + 1`. -/
theorem cechIso_proj (b : ℕ) (m : ℕᵒᵖ) :
    (cechIso f C a n W).hom.f b ≫ limit.π ((Functor.curry.obj J).obj (.mk b)) m =
      limit.π ((Functor.curry.obj (levelModules D)).obj (W, .mk b)) (positive.obj m) ≫
        (finiteIso f C a n W (.mk b, m)).hom :=
  completedIso_apply f C a n W (.mk b) m

local notation "upN" => ComplexShape.embeddingUpNat

/-- The same chart comparison after extension by zero to integer degrees. -/
@[expose] def cechPlusIso :
    (rowAlternating f C a n).obj.asFunctor.obj W ≅
      ((AffineCris.cechAlexander _).obj J).extend upN :=
  (HomologicalComplex.mapHomologicalComplexExtendIso ((evaluation _ _).obj W)
    (alternating (completedLevels D)) upN).symm ≪≫
      ((upN).extendFunctor _).mapIso (cechIso f C a n W)

/-- Read a nonnegative term of the alternating row in the Čech–Alexander complex. -/
@[expose] def cechDegree (b : ℕ) :
    ((rowAlternating f C a n).obj.X (b : ℤ)).obj W ≅
      ((AffineCris.cechAlexander _).obj J).X b :=
  ((alternating (completedLevels D)).extendXIso upN (i := b) rfl).app W ≪≫
    (HomologicalComplex.eval _ _ b).mapIso (cechIso f C a n W)

/-- The chart isomorphism in integer degrees has the stated nonnegative components. -/
theorem cechPlusIso_f (b : ℕ) :
    (cechPlusIso f C a n W).hom.f (b : ℤ) ≫
        (((AffineCris.cechAlexander _).obj J).extendXIso upN (i := b) rfl).hom =
      (cechDegree f C a n W b).hom :=
  extend_component ((evaluation _ _).obj W) (alternating (completedLevels D))
    ((AffineCris.cechAlexander _).obj J) (cechIso f C a n W) b

/-- On normalized row cochains the comparison reads off the original finite quotient class. -/
theorem rowInclusion_proj (b : ℕ) (m : ℕᵒᵖ) :
    ((rowInclusion f C a n).hom.f (b : ℤ)).app W ≫ (cechDegree f C a n W b).hom ≫
        limit.π ((Functor.curry.obj J).obj (.mk b)) m =
      projectDegree D W b (positive.obj m) ≫ (finiteIso f C a n W (.mk b, m)).hom := by
  let E := alternating (completedLevels D)
  let p := limit.π ((Functor.curry.obj J).obj (.mk b)) m
  have h := NatTrans.congr_app (HomologicalComplex.extendMap_f
    (inclusion (completedLevels D)) upN (i := b) (i' := (b : ℤ)) rfl) W
  change _ ≫ ((E.extendXIso upN (i := b) rfl).hom.app W ≫
    (cechIso f C a n W).hom.f b) ≫ p = _
  refine (congrArg (· ≫ _) h).trans ?_
  exact project_square ((E.extendXIso upN (i := b) rfl).app W)
    (((normalizedCochains (completedLevels D)).extendXIso upN (i := b) rfl).hom.app W)
    (((inclusion (completedLevels D)).f b).app W) _ _ _ _ (cechIso_proj f C a n W b m)

end Fibre

end Masullo.PartII.Chapter3.EtaleMixed.NormalizedChange
