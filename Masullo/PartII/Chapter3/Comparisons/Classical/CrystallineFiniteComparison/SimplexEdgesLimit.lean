module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexEdgesMap
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.ProjectionLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Strict product cones. The comparison with the iterated limit takes
place before applying the derived unit, in every cochain degree. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges

open CategoryTheory Limits HomologicalComplex
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns openLimits
local notation "N" => ComplexShape.up ℕ
local notation "Z" => ComplexShape.up ℤ
local notation "E" => ComplexShape.embeddingUpNat
local notation:max "mc" H:arg => Functor.mapHomologicalComplex H N
local notation:max "mz" H:arg => Functor.mapHomologicalComplex H Z
local notation:max "ex" H:arg K:arg => mapHomologicalComplexExtendIso H K E

section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] (F : A ⥤ B) (G : B ⥤ C)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

private theorem exchange_comp (V : CochainComplex A ℕ) :
    (ex (F ⋙ G) V).inv =
      (mz G).map (ex F V).inv ≫ (ex G ((mc F).obj V)).inv := by
  rw [← cancel_epi (ex (F ⋙ G) V).hom, Iso.hom_inv_id, ← Category.assoc, Iso.eq_comp_inv,
    Category.id_comp]
  ext k : 1
  cases h : (E).r k with
  | none => exact (((mc (F ⋙ G)).obj V).isZero_extend_X' E k h).eq_of_src _ _
  | some n =>
    have e := (E).f_eq_of_r_eq_some h
    rw [comp_f, Functor.mapHomologicalComplex_map_f,
      mapHomologicalComplexExtendIso_hom_f _ _ _ e,
      mapHomologicalComplexExtendIso_hom_f _ _ _ e, Functor.comp_map,
      Category.assoc, ← G.map_comp]
    have he : F.map (V.extendXIso E e).inv ≫ (ex F V).inv.f k =
        (((mc F).obj V).extendXIso E e).inv := by
      erw [← cancel_mono ((ex F V).hom.f k), Category.assoc, ← comp_f,
        Iso.inv_hom_id, id_f, Category.comp_id, mapHomologicalComplexExtendIso_hom_f _ _ _ e,
        Iso.inv_hom_id_assoc]
    rw [he]
    rfl

end

universe u
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
local notation "P" => I × SimplexCategory
local notation "p₁" => CategoryTheory.Prod.fst I SimplexCategory
local notation "M" => ModuleCat R
local notation "π₁" => Functor.ran p₁ (H := M)
local notation "F" => lim (J := P) (C := M)
local notation "G" => lim (J := I) (C := M)
local notation "G₁" => lim (J := I)
local notation "ρ" => Functor.ranCompLimIso p₁ (H := M)

/-- The inverse Kan comparison gives exactly the original projection. -/
theorem ran_π (D : P ⥤ M) (x : P) :
    (ρ).inv.app D ≫ limit.π ((π₁).obj D) x.1 ≫ ((p₁).ranCounit.app D).app x =
      limit.π D x :=
  Functor.limitIsoOfIsRightKanExtension_inv_π _ ((p₁).ranCounit.app D) x

variable (V : CochainComplex (I × SimplexCategory ⥤ ModuleCat.{u} R) ℕ)

/-- The cone edge for the counit of the simplex projection. -/
@[expose] def ranEdge : (mc π₁).obj V ⟶ L.obj V :=
  a (X := (mc π₁).obj V) ((NatTrans.mapHomologicalComplex (p₁).ranCounit N).app V)

/-- The strict product limit as a cone over all pairs. -/
@[expose] def productCone : constant P ((mc F).obj V) ⟶ V where
  f q := (limit.cone (V.X q)).π
  comm' q r _ := by
    refine NatTrans.ext (funext fun x => ?_)
    exact (limMap_π (V.d q r) x).symm

/-- Adjunction of the strict cone on the charts after taking the simplex edge. -/
@[expose] def strict : (mc F).obj V ⟶ (mc G).obj (L.obj V) where
  f q := limit.lift _ ⟨_, (coneEdge (productCone V)).f q⟩
  comm' q r _ := by
    apply limit.hom_ext
    intro i
    erw [Category.assoc, Category.assoc (((mc F).obj V).d q r), limMap_π,
      ← Category.assoc, limit.lift_π, limit.lift_π]
    exact NatTrans.congr_app ((coneEdge (productCone V)).comm q r) i

theorem strict_π (q : ℕ) (i : I) :
    (strict V).f q ≫ limit.π ((L.obj V).X q) i =
      limit.π (V.X q) (i, ⦋0⦌) ≫ ((bicomplex V).ιTotal N q 0 q rfl).app i :=
  limit.lift_π ⟨_, (coneEdge (productCone V)).f q⟩ i

/-- Projection and the counit edge together give precisely the cone edge. -/
theorem ran_strict :
    (NatIso.mapHomologicalComplex ρ N).inv.app V ≫ (mc G).map (ranEdge V) = strict V := by
  ext q : 1
  apply limit.hom_ext
  intro i
  rw [comp_f, strict_π, Category.assoc, Functor.mapHomologicalComplex_map_f]
  change (ρ).inv.app (V.X q) ≫ limMap ((ranEdge V).f q) ≫ _ = _
  rw [limMap_π]
  change _ ≫ _ ≫ (((p₁).ranCounit.app (V.X q)).app (i, ⦋0⦌) ≫ _) = _
  erw [← Category.assoc (limit.π _ _), ← Category.assoc, ran_π (V.X q) (i, ⦋0⦌)]
  rfl

/-- Transport the adjoint of the strict cone through extension by zero. -/
@[expose] def strictInt : (mz F).obj (V.extend E) ⟶ (mz G).obj ((L.obj V).extend E) :=
  (ex F V).inv ≫ extendMap (strict V) E ≫ (ex G (L.obj V)).hom

theorem ran_strictInt :
    (NatIso.mapHomologicalComplex ρ Z).inv.app (V.extend E) ≫
      (mz G).map (ex π₁ V).inv ≫ (mz G).map (extendMap (ranEdge V) E) = strictInt V := by
  have h := mapHomologicalComplexExtendIso_inv_naturality_functor F V (ρ).inv E
  rw [exchange_comp] at h
  rw [strictInt, ← cancel_mono (ex G (L.obj V)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  erw [mapHomologicalComplexExtendIso_inv_naturality, ← Category.assoc _ (ex G _).inv,
    ← Category.assoc, h, Category.assoc, ← extendMap_comp, ran_strict]

/-- The strict cone after extension and universe enlargement. -/
@[expose] def raisedStrict :
    (mz (ModuleCat.uliftFunctor.{u+1,u} R)).obj ((mz F).obj (V.extend E)) ⟶
      (mz G₁).obj (largeDiagram (L.obj V)).obj :=
  (mz (ModuleCat.uliftFunctor.{u+1,u} R)).map (strictInt V) ≫
    (NatIso.mapHomologicalComplex (preservesLimitNatIso (J := I)
      (ModuleCat.uliftFunctor.{u+1,u} R)) Z).hom.app ((L.obj V).extend E)

/-- The chart projections of the raised map are the raised strict projections. -/
theorem raisedStrict_π (k : ℤ) (i : I) :
    (raisedStrict V).f k ≫ limit.π ((largeDiagram (L.obj V)).obj.X k) i =
      (ModuleCat.uliftFunctor.{u+1,u} R).map
        ((strictInt V).f k ≫ limit.π (((L.obj V).extend E).X k) i) := by
  let T := ModuleCat.uliftFunctor.{u+1,u} R
  change (T.map ((strictInt V).f k) ≫ (preservesLimitIso T (((L.obj V).extend E).X k)).hom) ≫
    _ = T.map _
  erw [Category.assoc, preservesLimitIso_hom_π, ← T.map_comp]

/-- The actual comparison used by the projection model, before localization. -/
theorem projectionLimit_edge :
    (projectionLimit V).hom ≫ (mz G₁).map (largeMap (ranEdge V)).hom = raisedStrict V := by
  let T := ModuleCat.uliftFunctor.{u+1,u} R
  let e := NatIso.mapHomologicalComplex (preservesLimitNatIso (J := I) T) Z
  let b := (NatIso.mapHomologicalComplex ρ Z).inv.app (V.extend E)
  let c := (mz G).map (ex π₁ V).inv
  let f := extendMap (ranEdge V) E
  have h := e.hom.naturality f
  change ((mz T).map b ≫ (mz T).map c ≫ e.hom.app _) ≫ _ =
    (mz T).map (strictInt V) ≫ e.hom.app _
  erw [Category.assoc, Category.assoc, ← h, ← ran_strictInt, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rfl

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite.SimplexEdges
