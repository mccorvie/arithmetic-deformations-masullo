module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsPrecision

/-!
# Exact functors and values of comparisons of derived functors

Complete, Lemma II.2.1.2.1, p. 159 (setup). An exact functor `W` commutes with derived functors
(`derivedLift`), compatibly with change of the category and with maps to an exact functor. The
comparison `RΓ(K) ⟶ RL(P K)` is compatible with the values at a vertex (`comparisonAlong_value`).
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits
open Masullo.Foundations Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F

/-! ### Pasting -/

section Paste
variable {C : Type*} [Category* C]

private theorem csl_change_paste {S X WX S' X' Y WY T : C} (u : S ⟶ X) (θ : X ⟶ WX) (f : S ⟶ S')
    (wu : S' ⟶ WX) (wδ : WX ⟶ WY) (δ : X ⟶ X') (θ' : X' ⟶ WY) (a : S ⟶ T) (u' : T ⟶ X')
    (f' : T ⟶ Y) (wu' : Y ⟶ WY) (wa : S' ⟶ Y) (h₁ : u ≫ θ = f ≫ wu) (h₂ : u' ≫ θ' = f' ≫ wu')
    (h₃ : u ≫ δ = a ≫ u') (h₄ : wu ≫ wδ = wa ≫ wu') (n : a ≫ f' = f ≫ wa) :
    u ≫ θ ≫ wδ = u ≫ δ ≫ θ' := by
  rw [reassoc_of% h₁, h₄, reassoc_of% h₃, h₂, reassoc_of% n]

private theorem csl_value_paste {S X WX S' T WT : C} (u : S ⟶ X) (θ : X ⟶ WX) (f : S ⟶ S')
    (wu : S' ⟶ WX) (wδ : WX ⟶ WT) (δ : X ⟶ T) (a : S ⟶ T) (f' : T ⟶ WT) (wa : S' ⟶ WT)
    (h₁ : u ≫ θ = f ≫ wu) (h₃ : u ≫ δ = a) (h₄ : wu ≫ wδ = wa) (n : a ≫ f' = f ≫ wa) :
    u ≫ θ ≫ wδ = u ≫ δ ≫ f' := by
  rw [reassoc_of% h₁, h₄, reassoc_of% h₃, n]

private theorem csl_along_paste {G G' L L' V V' T T' S S₁ : C} (c : G ⟶ L) (d : L ⟶ V)
    (e : V ⟶ T) (a : G ⟶ T) (g : G ⟶ G') (c' : G' ⟶ L') (m : L ⟶ L') (d' : L' ⟶ V')
    (m₁ : V ⟶ V') (e' : V' ⟶ T') (t : T ⟶ T') (a' : G' ⟶ T') (u : S ⟶ G') (r : S ⟶ S₁)
    (u₁ : S₁ ⟶ L') (l : S₁ ⟶ V') {s : S ⟶ T'} (ht : IsIso t) (hu : IsIso u)
    (n₁ : g ≫ c' = c ≫ m) (n₂ : m ≫ d' = d ≫ m₁) (n₃ : m₁ ≫ e' = e ≫ t) (n₄ : g ≫ a' = a ≫ t)
    (e₁ : u ≫ c' = r ≫ u₁) (e₂ : u₁ ≫ d' = l) (e₃ : u ≫ a' = s) (e₅ : r ≫ l ≫ e' = s) :
    c ≫ d ≫ e = a := by
  have h : c' ≫ d' ≫ e' = a' := by
    rw [← cancel_epi u, reassoc_of% e₁, reassoc_of% e₂, e₅, e₃]
  rw [← cancel_mono t, ← n₄, ← h, reassoc_of% n₁, reassoc_of% n₂, n₃]
  simp only [Category.assoc]

end Paste

/-! ### An exact functor after a derived functor -/

section Exact

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [Abelian C] [Abelian D]
  [Abelian D']

section Factor
variable (W : D ⥤ D') [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

/-- An exact functor on bounded below complexes and on derived categories. -/
@[expose] def exactFactor : W.mapCochainComplexPlus ⋙ Q ≅ Q ⋙ W.mapDerivedCategoryPlus :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ (W.mapDerivedCategoryFactors.app K.obj).symm)
    fun f => ObjectProperty.hom_ext _ (W.mapDerivedCategoryFactors.inv.naturality f.hom)

end Factor

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] (W : D ⥤ D') [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]

private theorem csl_inverts : (CochainComplex.Plus.quasiIso C).IsInvertedBy
    (Q ⋙ R(F) ⋙ W.mapDerivedCategoryPlus) := by
  intro K K' i hi
  have : IsIso (Q.map i) := Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  exact Functor.map_isIso (R(F) ⋙ W.mapDerivedCategoryPlus) _

/-- The comparison `R(W F) ⟶ W RF` for an exact functor `W`. -/
def derivedLift : Q ⋙ R(F ⋙ W) ⟶ Q ⋙ R(F) ⋙ W.mapDerivedCategoryPlus :=
  derivedDesc (F ⋙ W) _ (csl_inverts F W)
    (Functor.whiskerLeft F.mapCochainComplexPlus (exactFactor W).hom ≫
      Functor.whiskerRight η(F) W.mapDerivedCategoryPlus)

/-- Characterizing lemma for `derivedLift`: its value on ordinary sections. -/
theorem derivedLift_fac (K : CochainComplex.Plus C) :
    η(F ⋙ W).app K ≫ (derivedLift F W).app K =
      (exactFactor W).hom.app (F.mapCochainComplexPlus.obj K) ≫
        W.mapDerivedCategoryPlus.map (η(F).app K) :=
  NatTrans.congr_app (derivedDesc_fac (F ⋙ W) _ (csl_inverts F W) _) K

/-- An exact functor commutes with derived functors. -/
theorem derivedLift_isIso (K : CochainComplex.Plus C) : IsIso ((derivedLift F W).app K) := by
  let t := toInjectiveModel K
  have ht : IsIso (Q.map t) := isIso_Q_toInjectiveModel K
  have h₁ := isIso_unit_injectiveModel F K
  have h₂ := isIso_unit_injectiveModel (F ⋙ W) K
  have hX : IsIso ((derivedLift F W).app (injectiveModel K)) := by
    have e := derivedLift_fac F W (injectiveModel K)
    have : IsIso (η(F ⋙ W).app (injectiveModel K) ≫ (derivedLift F W).app (injectiveModel K)) :=
      e ▸ inferInstance
    exact IsIso.of_isIso_comp_left (η(F ⋙ W).app (injectiveModel K)) _
  have n := (derivedLift F W).naturality t
  have h₃ : IsIso ((Q ⋙ R(F ⋙ W)).map t) := Functor.map_isIso R(F ⋙ W) (Q.map t)
  have h₄ : IsIso ((Q ⋙ R(F) ⋙ W.mapDerivedCategoryPlus).map t) :=
    Functor.map_isIso (R(F) ⋙ W.mapDerivedCategoryPlus) (Q.map t)
  have : IsIso ((derivedLift F W).app K ≫ (Q ⋙ R(F) ⋙ W.mapDerivedCategoryPlus).map t) :=
    n ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ ((Q ⋙ R(F) ⋙ W.mapDerivedCategoryPlus).map t)

section Change
variable {C' : Type*} [Category* C'] [Abelian C'] [EnoughInjectives C'] (F' : C' ⥤ D) [F'.Additive]
  (R : C ⥤ C') [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (s : F ⟶ R ⋙ F')

/-- The comparison `R(W F) ⟶ W RF` commutes with change of the category. -/
theorem derivedLift_change (δ : Q ⋙ R(F) ⟶ R.mapCochainComplexPlus ⋙ Q ⋙ R(F'))
    (hδ : ∀ K, η(F).app K ≫ δ.app K = Q.map (s.mapCochainComplexPlus.app K) ≫
      η(F').app (R.mapCochainComplexPlus.obj K)) (K : CochainComplex.Plus C) :
    (derivedLift F W).app K ≫ W.mapDerivedCategoryPlus.map (δ.app K) =
      (derivedChange (F ⋙ W) (F' ⋙ W) R (Functor.whiskerRight s W)).app K ≫
        (derivedLift F' W).app (R.mapCochainComplexPlus.obj K) := by
  let Φ := R.mapCochainComplexPlus ⋙ Q ⋙ R(F') ⋙ W.mapDerivedCategoryPlus
  have hΦ : (CochainComplex.Plus.quasiIso C).IsInvertedBy Φ := by
    intro K K' i hi
    have : IsIso (Q.map (R.mapCochainComplexPlus.map i)) := exact_inverts R i hi
    exact Functor.map_isIso (R(F') ⋙ W.mapDerivedCategoryPlus) _
  let t₁ : Q ⋙ R(F ⋙ W) ⟶ Φ := derivedLift F W ≫ Functor.whiskerRight δ W.mapDerivedCategoryPlus
  let t₂ : Q ⋙ R(F ⋙ W) ⟶ Φ := derivedChange (F ⋙ W) (F' ⋙ W) R (Functor.whiskerRight s W) ≫
    Functor.whiskerLeft R.mapCochainComplexPlus (derivedLift F' W)
  suffices t₁ = t₂ from NatTrans.congr_app this K
  refine derived_ext _ _ hΦ (NatTrans.ext (funext fun K => ?_))
  have h₁ := derivedLift_fac F W K
  have h₂ := derivedLift_fac F' W (R.mapCochainComplexPlus.obj K)
  have h₃ := derivedChange_fac (F ⋙ W) (F' ⋙ W) R (Functor.whiskerRight s W) K
  have h₄ := (W.mapDerivedCategoryPlus.map_comp _ _).symm.trans
    ((congrArg W.mapDerivedCategoryPlus.map (hδ K)).trans (W.mapDerivedCategoryPlus.map_comp _ _))
  have n := (exactFactor W).hom.naturality (s.mapCochainComplexPlus.app K)
  exact csl_change_paste _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ n

end Change

section Value
variable (E : C ⥤ D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] (s : F ⟶ E)

/-- The comparison `R(W F) ⟶ W RF` commutes with maps to an exact functor. -/
theorem derivedLift_value (δ : Q ⋙ R(F) ⟶ E.mapCochainComplexPlus ⋙ Q)
    (hδ : ∀ K, η(F).app K ≫ δ.app K = Q.map (s.mapCochainComplexPlus.app K))
    (K : CochainComplex.Plus C) :
    (derivedLift F W).app K ≫ W.mapDerivedCategoryPlus.map (δ.app K) =
      (derivedValue (F ⋙ W) (E ⋙ W) (Functor.whiskerRight s W)).app K ≫
        (exactFactor W).hom.app (E.mapCochainComplexPlus.obj K) := by
  let Φ := E.mapCochainComplexPlus ⋙ Q ⋙ W.mapDerivedCategoryPlus
  have hΦ : (CochainComplex.Plus.quasiIso C).IsInvertedBy Φ := by
    intro K K' i hi
    have : IsIso (Q.map (E.mapCochainComplexPlus.map i)) := exact_inverts E i hi
    exact Functor.map_isIso W.mapDerivedCategoryPlus _
  let t₁ : Q ⋙ R(F ⋙ W) ⟶ Φ := derivedLift F W ≫ Functor.whiskerRight δ W.mapDerivedCategoryPlus
  let t₂ : Q ⋙ R(F ⋙ W) ⟶ Φ := derivedValue (F ⋙ W) (E ⋙ W) (Functor.whiskerRight s W) ≫
    Functor.whiskerLeft E.mapCochainComplexPlus (exactFactor W).hom
  suffices t₁ = t₂ from NatTrans.congr_app this K
  refine derived_ext _ _ hΦ (NatTrans.ext (funext fun K => ?_))
  have h₁ := derivedLift_fac F W K
  have h₃ := derivedValue_fac (F ⋙ W) (E ⋙ W) (Functor.whiskerRight s W) K
  have h₄ := (W.mapDerivedCategoryPlus.map_comp _ _).symm.trans
    (congrArg W.mapDerivedCategoryPlus.map (hδ K))
  have n := (exactFactor W).hom.naturality (s.mapCochainComplexPlus.app K)
  exact csl_value_paste _ _ _ _ _ _ _ _ _ h₁ h₃ h₄ n

end Value
end Exact

/-! ### Values at a vertex -/

section Along

variable {B E M N : Type*} [Category* B] [Category* E] [Category* M] [Category* N]
  [Abelian B] [Abelian E] [Abelian M] [Abelian N] [EnoughInjectives B] [EnoughInjectives E]
  (Γ : B ⥤ M) (P : B ⥤ E) (L : E ⥤ M) [Γ.Additive] [P.Additive] [L.Additive] (ρ : Γ ⟶ P ⋙ L)
  (V : E ⥤ M) (V' : B ⥤ M) [V.Additive] [V'.Additive] [PreservesFiniteLimits V]
  [PreservesFiniteColimits V] [PreservesFiniteLimits V'] [PreservesFiniteColimits V']
  (l : L ⟶ V) (s : Γ ⟶ V') (w : P ⋙ V ⟶ V')

/-- The comparison `RΓ(K) ⟶ RL(P K)` followed by the value `V` of `P K` is the value `V'` of `K`. -/
theorem comparisonAlong_value (sq : ∀ X, ρ.app X ≫ l.app (P.obj X) ≫ w.app X = s.app X)
    (K : CochainComplex.Plus B) (h : IsIso (η(P).app K)) :
    comparisonAlong Γ P L ρ K h ≫ (derivedValue L V l).app (P.mapCochainComplexPlus.obj K) ≫
      Q.map (w.mapCochainComplexPlus.app K) = (derivedValue Γ V' s).app K := by
  let X := injectiveModel K
  let t := toInjectiveModel K
  let P₁ := P.mapCochainComplexPlus
  have hq : QuasiIso t.hom := (exists_injectiveModel K).choose_spec.choose_spec
  have ht : IsIso (Q.map (V'.mapCochainComplexPlus.map t)) := exact_inverts V' t hq
  have hx : IsIso (η(P).app X) := isIso_unit_injectiveModel P K
  have hu : IsIso (η(Γ).app X) := isIso_unit_injectiveModel Γ K
  have n₁ := comparisonAlong_natural Γ P L ρ t h hx
  have n₂ := (derivedValue L V l).naturality (P₁.map t)
  have n₃ : Q.map (V.mapCochainComplexPlus.map (P₁.map t)) ≫ Q.map (w.mapCochainComplexPlus.app X) =
      Q.map (w.mapCochainComplexPlus.app K) ≫ Q.map (V'.mapCochainComplexPlus.map t) :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (w.mapCochainComplexPlus.naturality t)).trans
      (Q.map_comp _ _))
  have n₄ := (derivedValue Γ V' s).naturality t
  have e₁ := comparisonAlong_unit Γ P L ρ X hx
  have e₂ := derivedValue_fac L V l (P₁.obj X)
  have e₃ := derivedValue_fac Γ V' s X
  have e₄ : ρ.mapCochainComplexPlus.app X ≫ l.mapCochainComplexPlus.app (P₁.obj X) ≫
      w.mapCochainComplexPlus.app X = s.mapCochainComplexPlus.app X :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => sq (X.obj.X n))
  have e₅ : Q.map (ρ.mapCochainComplexPlus.app X) ≫ Q.map (l.mapCochainComplexPlus.app (P₁.obj X)) ≫
      Q.map (w.mapCochainComplexPlus.app X) = Q.map (s.mapCochainComplexPlus.app X) :=
    (congrArg (_ ≫ ·) (Q.map_comp _ _).symm).trans
      ((Q.map_comp _ _).symm.trans (congrArg Q.map e₄))
  exact csl_along_paste _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hu n₁ n₂ n₃ n₄ e₁ e₂ e₃ e₅

end Along
end Masullo.ADIV.StringCobar
