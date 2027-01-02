module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Comparison
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.LaurentUnit

/-!
# The constant section in the value of the fixed points

Complete, Theorem II.3.8.4.1, p. 211. The map `fixedUnit` from the constant sheaf to the fixed points
is given by the section `1`. We evaluate it on a chart with a nerve and follow it through the roof.
Its image under `chartComparison` is the map of complexes given by the section `1` of the localized
alternating complex.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyTotal NearbyCech
open TauCeti

section Abstract

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasCoproducts.{0} B] {P : A ⥤ C} [P.Additive] {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] {M : A} (E : C ⥤ B) [E.Additive] (u : T ⋙ P ⟶ P) (φ : M ⟶ T.obj M)
  (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
  {F : A ⥤ CochainComplex B ℤ} [F.Additive] (ε : (P ⋙ E) ⋙ single B (.up ℤ) 0 ⟶ F) (w : T ⋙ F ⟶ F)

/-- An invariant section, evaluated and followed through the left leg of the roof. -/
theorem evaluated_section (h : ∀ X, ε.app (T.obj X) ≫ w.app X =
      (single B (.up ℤ) 0).map ((evalUntwist E u).app X) ≫ ε.app X) (m : ℕ) {Z : C} (a : Z ⟶ P.obj M)
    (ha : a ≫ P.map φ ≫ u.app M = a) :
    (E.mapHomologicalComplex (.up ℤ)).map
          (finiteSection m (integralPair T I P φ a) _ (integralPair_comp T I J P u φ a ha)) ≫
        fixedValue E u φ I J m ≫ roofLeft ε (evalUntwist E u) w φ I J h m =
      (coneValue E m Z ≫ finiteSection m (cochainSection ε (E.map a)) _
        (cochainSection_fixed ε (evalUntwist E u) w φ (E.map a) h (map_fixed E u φ a ha))) ≫
          roofRight w φ I J m := by
  have e₁ := fixedValue_section E u φ I J a m ha
  have e₄ := roof_section ε (evalUntwist E u) w φ I J (E.map a) h m (map_fixed E u φ a ha)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) e₄

end Abstract

section Constants

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B] (E : C ⥤ B) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (L : AddCommGrpCat.{0} ⥤ C) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

private theorem eqToHom_desc {K K' W : CochainComplex C ℤ} {f f' : K ⟶ K'} (h : f = f') (g : K' ⟶ W)
    (z : f ≫ g = 0) (z' : f' ≫ g = 0) :
    eqToHom (congrArg (fun t => mappingCone t) h) ≫ mappingCone.desc f' 0 g (by simp [z']) =
      mappingCone.desc f 0 g (by simp [z]) := by
  subst h
  exact Category.id_comp _

private theorem scalar_zero (m : ℕ) : (m • 𝟙 ((singleFunctor C 0).obj (L.obj (AddCommGrpCat.of ℤ)))) ≫
    (singleFunctor C 0).map (L.map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)))) = 0 := by
  have h : (m • 𝟙 (AddCommGrpCat.of ℤ)) ≫ AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)) = 0 :=
    (integralSequence m).zero
  have h' := congrArg (L ⋙ singleFunctor C 0).map h
  rw [Functor.map_comp, Functor.map_zero, Functor.map_nsmul, CategoryTheory.Functor.map_id] at h'
  exact h'

/-- The map from the cone of multiplication by `m` to the constants modulo `m`. -/
@[expose] def constantCone (m : ℕ) :
    mappingCone (m • 𝟙 ((singleFunctor C 0).obj (L.obj (AddCommGrpCat.of ℤ)))) ⟶
      (singleFunctor C 0).obj (L.obj (AddCommGrpCat.of (ZMod m))) :=
  mappingCone.desc _ 0 ((singleFunctor C 0).map (L.map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)))))
    (by simp [scalar_zero L m])

theorem constantConeIso_hom (m : ℕ) [NeZero m] :
    (constantConeIso L m).hom = DerivedCategory.Q.map (constantCone L m) := by
  let S := (integralSequence m).map (L ⋙ singleFunctor C 0)
  have he : m • 𝟙 ((singleFunctor C 0).obj (L.obj (AddCommGrpCat.of ℤ))) = S.f := by
    change _ = (L ⋙ singleFunctor C 0).map (m • 𝟙 _)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rfl
  have e := eqToHom_desc he S.g (scalar_zero L m) S.zero
  refine Eq.trans ?_ (congrArg DerivedCategory.Q.map e)
  exact (DerivedCategory.Q.map_comp _ _).symm

private theorem constantCone_f (m : ℕ) (n : ℤ) : (constantCone L m).f n =
    (mappingCone.snd _).v n n (add_zero n) ≫
      ((singleFunctor C 0).map (L.map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m))))).f n := by
  refine (mappingCone.desc_f _ _ _ _ n (n + 1) rfl).trans ?_
  simp

theorem constantCone_value (m : ℕ) :
    (E.mapHomologicalComplex (.up ℤ)).map (constantCone L m) ≫ (singleValue E _).hom =
      coneValue E m (L.obj (AddCommGrpCat.of ℤ)) ≫ constantCone (L ⋙ E) m := by
  let g := L.map (AddCommGrpCat.ofHom (Int.castAddHom (ZMod m)))
  let Z := L.obj (AddCommGrpCat.of ℤ)
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  have h₁ := congrArg E.map (constantCone_f L m n)
  have h₂ := constantCone_f (L ⋙ E) m n
  have s : (coneValue E m Z).f n ≫ (mappingCone.snd _).v n n (add_zero n) =
      E.map ((mappingCone.snd _).v n n (add_zero n)) ≫ (singleValue E Z).hom.f n := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneMap_snd_v _ _ _ _ _ n)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (scalarValue_snd E m _ n))
  have t : E.map (((singleFunctor C 0).map g).f n) ≫ (singleValue E _).hom.f n =
      (singleValue E Z).hom.f n ≫ ((singleFunctor B 0).map (E.map g)).f n :=
    congrArg (fun z => z.f n) ((singleMapHomologicalComplex E (.up ℤ) 0).hom.naturality g)
  refine (congrArg (· ≫ _) (h₁.trans (E.map_comp _ _))).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) t).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) s.symm).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) h₂.symm

/-- The passage from cones to finite constant coefficients commutes with an exact functor. -/
theorem constantConeIso_value (m : ℕ) [NeZero m] :
    E.mapDerivedCategory.map (constantConeIso L m).inv ≫ E.mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map (coneValue E m (L.obj (AddCommGrpCat.of ℤ))) =
      (E.mapDerivedCategorySingleFunctor 0).hom.app _ ≫ (constantConeIso (L ⋙ E) m).inv := by
  let D := E.mapDerivedCategory
  let ν := E.mapDerivedCategoryFactors.hom
  have h := congrArg DerivedCategory.Q.map (constantCone_value E L m)
  rw [DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp, ← constantConeIso_hom] at h
  have n : D.map (constantConeIso L m).hom ≫ ν.app _ = ν.app _ ≫ _ :=
    (congrArg (fun z => D.map z ≫ ν.app _) (constantConeIso_hom L m)).trans
      (ν.naturality (constantCone L m))
  have s : ν.app _ ≫ DerivedCategory.Q.map (singleValue E (L.obj (AddCommGrpCat.of (ZMod m)))).hom =
      (E.mapDerivedCategorySingleFunctor 0).hom.app _ := by
    refine (congrArg (_ ≫ ·) (E.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app
      (L.obj (AddCommGrpCat.of (ZMod m)))).symm).trans ?_
    exact Iso.hom_inv_id_app_assoc E.mapDerivedCategoryFactors _ _
  have k : ν.app _ ≫ DerivedCategory.Q.map (coneValue E m (L.obj (AddCommGrpCat.of ℤ))) ≫
      (constantConeIso (L ⋙ E) m).hom = D.map (constantConeIso L m).hom ≫
        (E.mapDerivedCategorySingleFunctor 0).hom.app _ := by
    refine (congrArg (_ ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) n.symm).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) s
  have i : D.map (constantConeIso L m).inv ≫ D.map (constantConeIso L m).hom = 𝟙 _ := by
    rw [← D.map_comp, Iso.inv_hom_id, D.map_id]
  refine (Iso.eq_comp_inv _).mpr ?_
  rw [Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) k).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) i).trans (Category.id_comp _)

end Constants

section Chart

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)
  (V : AsSmall.{u+1} (Over X)) (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ)

instance instEvalAtLim : PreservesFiniteLimits (evalAt P X V) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ
    AddCommGrpCat.{u+1}).obj (op V)))

instance instEvalAtColim : PreservesFiniteColimits (evalAt P X V) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ
    AddCommGrpCat.{u+1}).obj (op V)))

/-- The section `1` of the localized alternating complex, as a cocycle of degree zero. -/
@[expose] def chartOne : (singleFunctor AddCommGrpCat.{u+1} 0).obj
      ((evalAt P X V).obj ((modelConstant P X).obj (AddCommGrpCat.of ℤ))) ⟶ laurentCechComplex P X V N :=
  cochainSection (chartUnit P X V N) ((evalAt P X V).map (scalarLaurent P X))

theorem chartOne_fixed : chartOne P X V N ≫ (𝟙 _ - laurentCechFrobenius P X V N) = 0 :=
  cochainSection_fixed (chartUnit P X V N) (evalUntwist (evalAt P X V) (untwistFamilies X _
      (denominators P) (liftedFrobenius P) (frob_denominators P))) (chartAction P X V N)
    (deltaOFrob P X) _ (chartUnit_action P X V N)
    (map_fixed (evalAt P X V) _ (deltaOFrob P X) (scalarLaurent P X) (scalarLaurent_fixed P X))

/-- The map from the constants modulo `pʳ` to the fibre of `1 - ψ`, given by the section `1`. -/
@[expose] def cechOne (r : ℕ+) : mappingCone ((p ^ r.val) • 𝟙 ((singleFunctor AddCommGrpCat.{u+1} 0).obj
      ((evalAt P X V).obj ((modelConstant P X).obj (AddCommGrpCat.of ℤ))))) ⟶ cechFibre P X V N r :=
  finiteSection (p ^ r.val) (chartOne P X V N) _ (chartOne_fixed P X V N)

/-- The map of complexes of presheaves underlying `fixedUnit`. -/
@[expose] def presheafOne (r : ℕ+) : mappingCone ((p ^ r.val) • 𝟙 ((singleFunctor _ 0).obj
      ((modelConstant P X).obj (AddCommGrpCat.of ℤ)))) ⟶ fixedPresheaf P X r :=
  finiteSection (p ^ r.val) (integralPair (frobTwist P X) (InjectiveResolution.of (deltaO P X))
      (laurentFamilies X _ (denominators P)) (deltaOFrob P X) (scalarLaurent P X)) _
    (integralPair_comp (frobTwist P X) (InjectiveResolution.of (deltaO P X))
      (InjectiveResolution.of ((frobTwist P X).obj (deltaO P X))) _
      (untwistFamilies X _ (denominators P) (liftedFrobenius P) (frob_denominators P))
      (deltaOFrob P X) (scalarLaurent P X) (scalarLaurent_fixed P X))

theorem chartLeft_unit (r : ℕ+) :
    ((evalAt P X V).mapHomologicalComplex (.up ℤ)).map (presheafOne P X r) ≫ chartLeft P X V N r =
      (coneValue (evalAt P X V) (p ^ r.val) _ ≫ cechOne P X V N r) ≫ chartRight P X V N r :=
  evaluated_section (evalAt P X V) (untwistFamilies X _ (denominators P) (liftedFrobenius P)
      (frob_denominators P)) (deltaOFrob P X) (InjectiveResolution.of (deltaO P X))
    (InjectiveResolution.of ((frobTwist P X).obj (deltaO P X))) (chartUnit P X V N)
    (chartAction P X V N) (chartUnit_action P X V N) (p ^ r.val) (scalarLaurent P X)
    (scalarLaurent_fixed P X)

/-- The comparison sends the section `1` to the section `1`. -/
theorem chartComparison_one {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
    (hp : DeltaRing.IsPerfect p P.obj.carrier) (hN : IsNerve N) (r : ℕ+) :
    DerivedCategory.Q.map (((evalAt P X V).mapHomologicalComplex (.up ℤ)).map (presheafOne P X r)) ≫
        (chartComparison P X hp V hN r).hom =
      DerivedCategory.Q.map (coneValue (evalAt P X V) (p ^ r.val) _) ≫
        DerivedCategory.Q.map (cechOne P X V N r) := by
  have hi : IsIso (DerivedCategory.Q.map (chartRight P X V N r)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_chartRight P X V (N := N) hp r)
  refine (cancel_mono (DerivedCategory.Q.map (chartRight P X V N r))).mp ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (chartComparison_roof P X hp V hN r)).trans ?_)
  refine (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (chartLeft_unit P X V N r)).trans ?_)
  exact (DerivedCategory.Q.map_comp _ _).trans (congrArg (· ≫ _) (DerivedCategory.Q.map_comp _ _))

theorem fixedUnit_eq (r : ℕ+) [NeZero (p ^ r.val)] : fixedUnit P X r =
    (constantConeIso (modelConstant P X) (p ^ r.val)).inv ≫ DerivedCategory.Q.map (presheafOne P X r) :=
  rfl

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On a chart with a nerve, the comparison sends the
value of `fixedUnit` to the map given by the section `1` of the alternating complex. -/
theorem chartComparison_unit {N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ}
    (hp : DeltaRing.IsPerfect p P.obj.carrier) (hN : IsNerve N) (r : ℕ+) [NeZero (p ^ r.val)] :
    (evalAt P X V).mapDerivedCategory.map (fixedUnit P X r) ≫
        (evalAt P X V).mapDerivedCategoryFactors.hom.app _ ≫ (chartComparison P X hp V hN r).hom =
      ((evalAt P X V).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
        (constantConeIso (modelConstant P X ⋙ evalAt P X V) (p ^ r.val)).inv ≫
          DerivedCategory.Q.map (cechOne P X V N r) := by
  let D := (evalAt P X V).mapDerivedCategory
  let ν := (evalAt P X V).mapDerivedCategoryFactors.hom
  have h₁ : D.map (fixedUnit P X r) = D.map (constantConeIso (modelConstant P X) (p ^ r.val)).inv ≫
      D.map (DerivedCategory.Q.map (presheafOne P X r)) :=
    (congrArg D.map (fixedUnit_eq P X r)).trans (D.map_comp _ _)
  have h₂ : D.map (DerivedCategory.Q.map (presheafOne P X r)) ≫ ν.app _ = ν.app _ ≫ _ :=
    ν.naturality (presheafOne P X r)
  have h₃ := chartComparison_one P X V hp hN r
  have h₄ := constantConeIso_value (evalAt P X V) (modelConstant P X) (p ^ r.val)
  refine (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃))))).trans ?_
  have h₅ := congrArg (· ≫ DerivedCategory.Q.map (cechOne P X V N r)) h₄
  simp only [Category.assoc] at h₅
  exact h₅

end Chart

end Masullo.Foundations.PrismaticSite.NearbyRoof
