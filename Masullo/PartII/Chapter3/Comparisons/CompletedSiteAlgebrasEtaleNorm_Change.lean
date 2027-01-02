module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Derived

/-!
# Change of the index category in derived limits

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Auxiliary statements for the restriction of
diagrams along a functor of index categories: the map `exactChange` between two derived functors
commutes with a change of both categories (`exactChange_change`), and the extension of complexes
by zero commutes with natural transformations and with composites of functors.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter3.CompletedFunctoriality
open StringCobar PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)

attribute [local instance] HasDerivedCategory.standard

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F

section Plus
variable {B D E : Type*} [Category* B] [Category* D] [Category* E] [Abelian B] [Abelian D]
  [Abelian E]

/-- A natural transformation commutes with the extension by zero. -/
theorem natPlusIso_app {S T : B ⥤ D} [S.Additive] [T.Additive] (s : S ⟶ T)
    (K : CochainComplex B ℕ) :
    s.mapCochainComplexPlus.app (natPlus.obj K) ≫ (natPlusIso T K).hom =
      (natPlusIso S K).hom ≫ natPlus.map ((NatTrans.mapHomologicalComplex s (.up ℕ)).app K) := by
  have h : (NatTrans.mapHomologicalComplex s (.up ℤ)).app (K.extend ComplexShape.embeddingUpNat) ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso T K ComplexShape.embeddingUpNat).inv =
      (HomologicalComplex.mapHomologicalComplexExtendIso S K ComplexShape.embeddingUpNat).inv ≫
        HomologicalComplex.extendMap ((NatTrans.mapHomologicalComplex s (.up ℕ)).app K)
          ComplexShape.embeddingUpNat :=
    HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor _ K s _
  exact ObjectProperty.hom_ext _ h

private theorem extendIso_inv_f (T : B ⥤ D) [T.Additive] (K : CochainComplex B ℕ) {n : ℕ} {j : ℤ}
    (h : ComplexShape.embeddingUpNat.f n = j) :
    (HomologicalComplex.mapHomologicalComplexExtendIso T K ComplexShape.embeddingUpNat).inv.f j =
      T.map (K.extendXIso ComplexShape.embeddingUpNat h).hom ≫
        (((T.mapHomologicalComplex _).obj K).extendXIso ComplexShape.embeddingUpNat h).inv := by
  have t := HomologicalComplex.mapHomologicalComplexExtendIso_hom_f T K
    ComplexShape.embeddingUpNat h
  have z := congrArg (fun f => f.f j)
    (HomologicalComplex.mapHomologicalComplexExtendIso T K ComplexShape.embeddingUpNat).inv_hom_id
  refine (cancel_mono ((HomologicalComplex.mapHomologicalComplexExtendIso T K
    ComplexShape.embeddingUpNat).hom.f j)).mp (z.trans ?_)
  rw [t]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id]
  rfl

private theorem natPlusIso_f (T : B ⥤ D) [T.Additive] (K : CochainComplex B ℕ) {n : ℕ} {j : ℤ}
    (h : ComplexShape.embeddingUpNat.f n = j) : (natPlusIso T K).hom.hom.f j =
      T.map (K.extendXIso ComplexShape.embeddingUpNat h).hom ≫
        (((T.mapHomologicalComplex _).obj K).extendXIso ComplexShape.embeddingUpNat h).inv :=
  extendIso_inv_f T K h

private theorem paste_ext (T : D ⥤ E) {X₀ X₁ X₂ : D} {Y : E} (a : X₀ ⟶ X₁) (e : X₂ ≅ X₁)
    (b : T.obj X₁ ⟶ Y) : T.map (a ≫ e.inv) ≫ T.map e.hom ≫ b = T.map a ≫ b := by
  rw [← T.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The extension by zero for a composite of two functors. -/
theorem natPlusIso_comp (S : B ⥤ D) (T : D ⥤ E) [S.Additive] [T.Additive]
    (K : CochainComplex B ℕ) :
    T.mapCochainComplexPlus.map (natPlusIso S K).hom ≫
        (natPlusIso T ((S.mapHomologicalComplex (.up ℕ)).obj K)).hom =
      (natPlusIso (S ⋙ T) K).hom := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j => ?_)
  by_cases hj : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = j
  · obtain ⟨n, hn⟩ := hj
    refine (congrArg₂ (fun a b => T.map a ≫ b) (natPlusIso_f S K hn)
      (natPlusIso_f T ((S.mapHomologicalComplex (.up ℕ)).obj K) hn)).trans ?_
    exact (paste_ext T _ _ _).trans (natPlusIso_f (S ⋙ T) K hn).symm
  · have hz : IsZero ((natPlus.obj (((S ⋙ T).mapHomologicalComplex (.up ℕ)).obj K)).obj.X j) :=
      HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat j fun i hi => hj ⟨i, hi⟩
    exact hz.eq_of_tgt _ _

private theorem paste_twice {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ : C} (i : X₀ ⟶ X₁)
    (t : X₁ ⟶ X₂)
    (e : X₂ ⟶ X₃) (e' : X₁ ⟶ X₄) (t' : X₄ ⟶ X₃) (c : X₀ ⟶ X₄) (h : t ≫ e = e' ≫ t')
    (h' : i ≫ e' = c) : (i ≫ t) ≫ e = c ≫ t' := by
  rw [Category.assoc, h, reassoc_of% h']

/-- The extension by zero for a composite of two functors, followed by a map. -/
theorem natPlusIso_comp_map (S : B ⥤ D) (T : D ⥤ E) [S.Additive] [T.Additive]
    (K : CochainComplex B ℕ) {K' : CochainComplex D ℕ}
    (t : (S.mapHomologicalComplex (.up ℕ)).obj K ⟶ K') :
    T.mapCochainComplexPlus.map ((natPlusIso S K).hom ≫ natPlus.map t) ≫ (natPlusIso T K').hom =
      (natPlusIso (S ⋙ T) K).hom ≫ natPlus.map ((T.mapHomologicalComplex (.up ℕ)).map t) :=
  (congrArg (· ≫ _) (T.mapCochainComplexPlus.map_comp _ _)).trans
    (paste_twice _ _ _ _ _ _ (natPlusIso_natural T t) (natPlusIso_comp S T K))

/-- The extension by zero for a natural transformation into a composite of two functors. -/
theorem natPlusIso_change (F : B ⥤ E) (S : B ⥤ D) (T : D ⥤ E) [F.Additive] [S.Additive]
    [T.Additive] (s : F ⟶ S ⋙ T) (K : CochainComplex B ℕ) {K' : CochainComplex D ℕ}
    (t : (S.mapHomologicalComplex (.up ℕ)).obj K ⟶ K') :
    s.mapCochainComplexPlus.app (natPlus.obj K) ≫
      T.mapCochainComplexPlus.map ((natPlusIso S K).hom ≫ natPlus.map t) ≫ (natPlusIso T K').hom =
      (natPlusIso F K).hom ≫ natPlus.map ((NatTrans.mapHomologicalComplex s (.up ℕ)).app K ≫
        (T.mapHomologicalComplex (.up ℕ)).map t) := by
  refine (congrArg (_ ≫ ·) (natPlusIso_comp_map S T K t)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (natPlusIso_app s K)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (natPlus.map_comp _ _).symm)

end Plus

section Change
variable {B D E M B' E' : Type*} [Category* B] [Category* D] [Category* E] [Category* M]
  [Category* B'] [Category* E'] [Abelian B] [Abelian D] [Abelian E] [Abelian M] [Abelian B']
  [Abelian E'] [EnoughInjectives B] [EnoughInjectives E] [EnoughInjectives B']
  [EnoughInjectives E']
  (Γ : B ⥤ D) (W : D ⥤ M) (P : B ⥤ E) (Λ : E ⥤ M) [Γ.Additive] [W.Additive] [P.Additive]
  [Λ.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P] (s : Γ ⋙ W ⟶ P ⋙ Λ)
  (Γ' : B' ⥤ D) (P' : B' ⥤ E') (Λ' : E' ⥤ M) [Γ'.Additive] [P'.Additive]
  [Λ'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P'] (s' : Γ' ⋙ W ⟶ P' ⋙ Λ')
  (S : B ⥤ B') (S₁ : E ⥤ E') [S.Additive] [S₁.Additive] [PreservesFiniteLimits S]
  [PreservesFiniteColimits S] [PreservesFiniteLimits S₁] [PreservesFiniteColimits S₁]
  (r : Γ ⟶ S ⋙ Γ') (q : Λ ⟶ S₁ ⋙ Λ') (κ : P ⋙ S₁ ⟶ S ⋙ P')

private theorem paste_left {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} (u : X₀ ⟶ X₁)
    (c : X₁ ⟶ X₂) (c' : X₂ ⟶ X₃) (a : X₀ ⟶ X₄) (u' : X₄ ⟶ X₂) (b : X₄ ⟶ X₅) (u'' : X₅ ⟶ X₃)
    (d : X₁ ⟶ X₆) (d' : X₆ ⟶ X₇) (d'' : X₇ ⟶ X₃) (h₁ : u ≫ c = a ≫ u')
    (h₂ : u' ≫ c' = b ≫ u'') (h₃ : u ≫ d ≫ d' ≫ d'' = a ≫ b ≫ u'') :
    u ≫ c ≫ c' = u ≫ d ≫ d' ≫ d'' := by
  rw [reassoc_of% h₁, h₂, h₃]

private theorem paste_right {C : Type*} [Category* C] {X₀ X₁ Y₀ Y₁ Z₀ Z₁ W₀ W₁ : C} (u : X₀ ⟶ X₁)
    (d : X₁ ⟶ Y₁) (a : X₀ ⟶ Y₀) (v : Y₀ ⟶ Y₁) (d' : Y₁ ⟶ Z₁) (b : Y₀ ⟶ Z₀) (w : Z₀ ⟶ Z₁)
    (e : Z₁ ⟶ W₁) (c : Z₀ ⟶ W₀) (x : W₀ ⟶ W₁) (h₁ : u ≫ d = a ≫ v) (h₂ : v ≫ d' = b ≫ w)
    (h₃ : w ≫ e = c ≫ x) : u ≫ d ≫ d' ≫ e = a ≫ b ≫ c ≫ x := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

private theorem change_square
    (h : ∀ Z, W.map (r.app Z) ≫ s'.app (S.obj Z) = s.app Z ≫ q.app (P.obj Z) ≫ Λ'.map (κ.app Z))
    (K : CochainComplex.Plus B) :
    (derivedChange (Γ ⋙ W) (Γ' ⋙ W) S (Functor.whiskerRight r W)).app K ≫
        (derivedChange (Γ' ⋙ W) Λ' P' s').app (S.mapCochainComplexPlus.obj K) =
      (derivedChange (Γ ⋙ W) Λ P s).app K ≫
        (derivedChange Λ Λ' S₁ q).app (P.mapCochainComplexPlus.obj K) ≫
          R(Λ').map (Q.map (κ.mapCochainComplexPlus.app K)) := by
  let Φ := S.mapCochainComplexPlus ⋙ P'.mapCochainComplexPlus ⋙ Q ⋙ R(Λ')
  have hΦ : (CochainComplex.Plus.quasiIso B).IsInvertedBy Φ := by
    intro K K' i hi
    have hi' : CochainComplex.Plus.quasiIso B' (S.mapCochainComplexPlus.map i) := by
      have : QuasiIso i.hom := hi
      exact (inferInstance : QuasiIso ((S.mapHomologicalComplex (.up ℤ)).map i.hom))
    have : IsIso (Q.map (P'.mapCochainComplexPlus.map (S.mapCochainComplexPlus.map i))) :=
      exact_inverts P' _ hi'
    exact Functor.map_isIso R(Λ') _
  let t₁ : Q ⋙ R(Γ ⋙ W) ⟶ Φ := derivedChange (Γ ⋙ W) (Γ' ⋙ W) S (Functor.whiskerRight r W) ≫
    Functor.whiskerLeft S.mapCochainComplexPlus (derivedChange (Γ' ⋙ W) Λ' P' s')
  let t₂ : Q ⋙ R(Γ ⋙ W) ⟶ Φ := derivedChange (Γ ⋙ W) Λ P s ≫
    Functor.whiskerLeft P.mapCochainComplexPlus (derivedChange Λ Λ' S₁ q) ≫
      Functor.whiskerRight κ.mapCochainComplexPlus (Q ⋙ R(Λ'))
  suffices t₁ = t₂ from NatTrans.congr_app this K
  refine derived_ext _ _ hΦ (NatTrans.ext (funext fun K => ?_))
  have h₁ := derivedChange_fac (Γ ⋙ W) (Γ' ⋙ W) S (Functor.whiskerRight r W) K
  have h₂ := derivedChange_fac (Γ' ⋙ W) Λ' P' s' (S.mapCochainComplexPlus.obj K)
  have h₃ := derivedChange_fac (Γ ⋙ W) Λ P s K
  have h₄ := derivedChange_fac Λ Λ' S₁ q (P.mapCochainComplexPlus.obj K)
  have h₅ := (η(Λ').naturality (κ.mapCochainComplexPlus.app K)).symm
  have hc : (Functor.whiskerRight r W).mapCochainComplexPlus.app K ≫
      s'.mapCochainComplexPlus.app (S.mapCochainComplexPlus.obj K) =
      s.mapCochainComplexPlus.app K ≫
        q.mapCochainComplexPlus.app (P.mapCochainComplexPlus.obj K) ≫
          Λ'.mapCochainComplexPlus.map (κ.mapCochainComplexPlus.app K) :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => h _)
  have h₆ := (Q.map_comp _ _).symm.trans ((congrArg Q.map hc).trans ((Q.map_comp _ _).trans
    (congrArg (_ ≫ ·) (Q.map_comp _ _))))
  refine paste_left _ _ _ _ _ _ _ _ _ _ h₁ h₂ ?_
  refine (paste_right _ _ _ _ _ _ _ _ _ _ h₃ h₄ h₅).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) h₆).symm
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

private theorem paste_change {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : C} (θ : X₀ ⟶ X₁)
    (hθ : IsIso θ) (δ : X₁ ⟶ X₂) (θ' : X₃ ⟶ X₂) (hθ' : IsIso θ') (c : X₀ ⟶ X₃) (c' : X₃ ⟶ X₄)
    (a : X₀ ⟶ X₅) (b : X₅ ⟶ X₆) (x : X₆ ⟶ X₄) (h₁ : θ ≫ δ = c ≫ θ')
    (h₂ : c ≫ c' = a ≫ b ≫ x) : δ ≫ inv θ' ≫ c' = (inv θ ≫ a) ≫ b ≫ x := by
  rw [← cancel_epi θ, reassoc_of% h₁, IsIso.hom_inv_id_assoc, h₂, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- The map `exactChange` commutes with a change of the source categories. -/
theorem exactChange_change
    (h : ∀ Z, W.map (r.app Z) ≫ s'.app (S.obj Z) = s.app Z ≫ q.app (P.obj Z) ≫ Λ'.map (κ.app Z))
    (δ : Q ⋙ R(Γ) ⟶ S.mapCochainComplexPlus ⋙ Q ⋙ R(Γ'))
    (hδ : ∀ K, η(Γ).app K ≫ δ.app K = Q.map (r.mapCochainComplexPlus.app K) ≫
      η(Γ').app (S.mapCochainComplexPlus.obj K)) (K : CochainComplex.Plus B) :
    W.mapDerivedCategoryPlus.map (δ.app K) ≫
        exactChange Γ' W P' Λ' s' (S.mapCochainComplexPlus.obj K) =
      exactChange Γ W P Λ s K ≫
        (derivedChange Λ Λ' S₁ q).app (P.mapCochainComplexPlus.obj K) ≫
          R(Λ').map (Q.map (κ.mapCochainComplexPlus.app K)) :=
  paste_change _ (derivedLift_isIso Γ W K) _ _
    (derivedLift_isIso Γ' W (S.mapCochainComplexPlus.obj K)) _ _ _ _ _
    (derivedLift_change Γ W Γ' S r δ hδ K) (change_square Γ W P Λ s Γ' P' Λ' s' S S₁ r q κ h K)

end Change

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
