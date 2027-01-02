module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Families

/-!
# Derived levels and derived limits of a tower of functors

Complete, Theorem II.3.8.2.1, pp. 208–209.

We read the complex of towers `familyComplex s K` of `CrystallineSiteTower_Families` in the derived
category of towers. Its level `n` is the value of the functor `X n` on `K`, and its transitions are
the given transformations. Suppose that the transitions are surjective and that `L K` is the limit.
Then `L K` is the derived limit, with the given transformations as projections. All identifications
are natural in `K`.

Scope: general homological algebra, applied to the sections over the finite crystalline sites.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {V : Type u} [CommRing V] {C : Type*} [Category* C] [Preadditive C]
  {L : C ⥤ ModuleCat.{u+1} V} {X : ℕ → C ⥤ ModuleCat.{u+1} V}
  (s : (n : ℕ) → (X (n+1) ⟶ X n)) (a : (n : ℕ) → (L ⟶ X n)) [L.Additive] [∀ n, (X n).Additive]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Levels

/-- The derived level `n` of the complex of towers is the value of `X n`. -/
@[expose] def familyDerivedLevel (K : CochainComplex C ℤ) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (Q.obj (familyComplex s K))).obj (op n) ≅
      Q.obj ((mc (X n)).obj K) :=
  ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op n)).mapDerivedCategoryFactors.app
    (familyComplex s K) ≪≫ Q.mapIso (familyLevel s K n)

/-- The derived transitions are the given transformations. -/
theorem familyDerivedLevel_step (K : CochainComplex C ℤ) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (Q.obj (familyComplex s K))).map (stepDown n) ≫
        (familyDerivedLevel s K n).hom =
      (familyDerivedLevel s K (n+1)).hom ≫
        Q.map ((NatTrans.mapHomologicalComplex (s n) (.up ℤ)).app K) := by
  have h₁ : ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj
      (Q.obj (familyComplex s K))).map (stepDown n) ≫
        ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op n)).mapDerivedCategoryFactors.hom.app
          (familyComplex s K) =
      ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op (n+1))).mapDerivedCategoryFactors.hom.app
        (familyComplex s K) ≫ Q.map (levelStep (familyComplex s K) n) := by
    refine (congrArg (· ≫ _) (NatTrans.mapDerivedCategory_app_Q_obj
      ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).map (stepDown n)) (familyComplex s K))).trans ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have h₂ := congrArg (fun t => Q.map t) (familyComplex_step s K n)
  rw [Q.map_comp, Q.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- The derived levels are natural in the complex. -/
theorem familyDerivedLevel_natural {K K' : CochainComplex C ℤ} (x : K ⟶ K') (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).map (Q.map ((mc (familyTower s)).map x))).app (op n) ≫
        (familyDerivedLevel s K' n).hom =
      (familyDerivedLevel s K n).hom ≫ Q.map ((mc (X n)).map x) := by
  have h₁ := ((evaluation ℕᵒᵖ
    (ModuleCat.{u+1} V)).obj (op n)).mapDerivedCategoryFactors.hom.naturality
    ((mc (familyTower s)).map x)
  have h₂ := (Q.map_comp _ _).symm.trans ((congrArg (fun t => Q.map t)
    (familyLevel_natural s x n)).trans (Q.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

end Levels

section Limit

/-- The complex of towers of a bounded below complex. -/
@[expose] def familyPlus (K : CochainComplex.Plus C) :
    CochainComplex.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) :=
  ⟨familyComplex s K.obj, ((familyTower s).mapCochainComplexPlus.obj K).property⟩

/-- If the transitions are surjective and `L K` is the limit, then `L K` is the derived limit. -/
@[expose] def familyDerivedLimit (ha : ∀ n, a (n+1) ≫ s n = a n) (K : CochainComplex.Plus C)
    (hs : SurjectiveSteps (familyComplex s K.obj)) (hK : IsIso (familyLimitMap s a ha K.obj)) :
    Q.obj ((mc L).obj K.obj) ≅
      Plus.ι.obj ((towerLimit (ModuleCat.{u+1} V)).obj (Plus.Q.obj (familyPlus s K))) :=
  Q.mapIso (@asIso _ _ _ _ (familyLimitMap s a ha K.obj) hK) ≪≫
    surjectiveLimitIso (familyPlus s K) hs

private theorem paste_leg {D : Type*} [Category* D] {x l m v v' w : D} {f : x ⟶ l} {e : l ⟶ m}
    {g : m ⟶ v} {i : v ⟶ v'} {j : v' ⟶ w} {c : l ⟶ v'} {r : x ⟶ w}
    (h : e ≫ g ≫ i = c) (h' : f ≫ c ≫ j = r) : (f ≫ e) ≫ g ≫ i ≫ j = r := by
  subst h h'
  simp only [Category.assoc]

/-- The projections of the derived limit are the given transformations. -/
theorem familyDerivedLimit_leg (ha : ∀ n, a (n+1) ≫ s n = a n) (K : CochainComplex.Plus C)
    (hs : SurjectiveSteps (familyComplex s K.obj)) (hK : IsIso (familyLimitMap s a ha K.obj))
    (n : ℕ) :
    (familyDerivedLimit s a ha K hs hK).hom ≫ towerLimitLeg (op n) (Plus.Q.obj (familyPlus s K)) ≫
        (familyDerivedLevel s K.obj n).hom =
      Q.map ((NatTrans.mapHomologicalComplex (a n) (.up ℤ)).app K.obj) := by
  have h := (congrArg (_ ≫ ·) (Q.map_comp _ _).symm).trans ((Q.map_comp _ _).symm.trans
    (congrArg (fun t => Q.map t) (familyLimitMap_level s a ha K.obj n)))
  exact paste_leg (surjectiveLimitIso_leg (familyPlus s K) hs n) h

/-- The identification with the derived limit is natural in the complex. -/
theorem familyDerivedLimit_natural (ha : ∀ n, a (n+1) ≫ s n = a n) {K K' : CochainComplex.Plus C}
    (hs : SurjectiveSteps (familyComplex s K.obj)) (hK : IsIso (familyLimitMap s a ha K.obj))
    (hs' : SurjectiveSteps (familyComplex s K'.obj)) (hK' : IsIso (familyLimitMap s a ha K'.obj))
    (x : K ⟶ K') (y : Plus.Q.obj (familyPlus s K) ⟶ Plus.Q.obj (familyPlus s K'))
    (hy : Plus.ι.map y = Q.map ((mc (familyTower s)).map x.hom)) :
    Q.map ((mc L).map x.hom) ≫ (familyDerivedLimit s a ha K' hs' hK').hom =
      (familyDerivedLimit s a ha K hs hK).hom ≫
        Plus.ι.map ((towerLimit (ModuleCat.{u+1} V)).map y) := by
  let t : familyPlus s K ⟶ familyPlus s K' := ObjectProperty.homMk ((mc (familyTower s)).map x.hom)
  have ht : Plus.Q.map t = y := Plus.ι.map_injective hy.symm
  have h₁ := surjectiveLimitIso_naturality (W := familyPlus s K) (W' := familyPlus s K') hs hs' t
  have h₂ := (Q.map_comp _ _).symm.trans ((congrArg (fun t => Q.map t)
    (familyLimitMap_natural s a ha x.hom)).trans (Q.map_comp _ _))
  rw [← ht]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)))

end Limit

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
