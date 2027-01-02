module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Kan
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Under
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The derived limit of normalized cochains and the cochains on strings

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Let `F` be a diagram of cosimplicial
modules on `C`. The derived limit over `C` of its normalized cochains maps to the cochains on
strings of `C × Δ`: move the normalized cochains along the last vertices of the strings under a
chart (`normalizedUnder`), and use that the cochains on strings under the charts are acyclic for the
limit, with limit the cochains on strings (`underArrow_isIso`). The map `stringComparison` involves
no choice of an isomorphism and is natural in `F`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Masullo.Foundations Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open StringCobar PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] ChartSite.instHasLimitsModule ChartSite.instGrothendieckDiagram
  ChartSite.instLimAdditive

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F

variable {A : Type u} [CommRing A] {C : Type (u + 1)} [Category.{u} C]

/-! ### The cochains on strings under the charts -/

section Under
variable (G : C × SimplexCategory ⥤ ModuleCat.{u + 1} A)

/-- The complex of cochains on the strings under the objects of `C`. -/
@[expose] def underComplex : CochainComplex (C ⥤ ModuleCat.{u + 1} A) ℕ :=
  (alternatingCofaceMapComplex _).obj (underCosimp G)

private theorem alt_leg {B E : Type*} [Category* B] [Category* E] [Preadditive B] [Preadditive E]
    (F : B ⥤ E) [F.Additive] {X : CosimplicialObject E} {Y : CosimplicialObject B}
    (φ : X ⟶ Y ⋙ F) (n : ℕ) :
    φ.app ⦋n⦌ ≫ F.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) =
      (AlternatingCofaceMapComplex.obj X).d n (n+1) ≫ φ.app ⦋n+1⦌ := by
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (φ.naturality _).symm

/-- The limit of the cochains on strings under the charts is the complex of cochains on
strings. -/
@[expose] def underLimit :
    stringComplex G ≅ (lim.mapHomologicalComplex (.up ℕ)).obj (underComplex G) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (underConeIsLimit G n).conePointUniqueUpToIso (limit.isLimit (underObj G n))) (by
      rintro n _ rfl
      refine limit.hom_ext fun c => ?_
      have h (m : ℕ) : ((underConeIsLimit G m).conePointUniqueUpToIso
          (limit.isLimit (underObj G m))).hom ≫ limit.π (underObj G m) c = (underLeg G c).app ⦋m⦌ :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ c
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limit.map_π _ c)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h n)).trans ?_)
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (h (n + 1))).symm.trans (Category.assoc _ _ _).symm)
      exact alt_leg ((evaluation C (ModuleCat.{u + 1} A)).obj c) (underLeg G c) n)

/-- The components of the comparison with the limit. -/
theorem underLimit_π (n : ℕ) (c : C) :
    (underLimit G).hom.f n ≫ limit.π (underObj G n) c = (underLeg G c).app ⦋n⦌ :=
  IsLimit.conePointUniqueUpToIso_hom_comp (underConeIsLimit G n) (limit.isLimit (underObj G n)) c

/-- The bounded below form of `underLimit`. -/
@[expose] def underLimitPlus :
    (lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _).mapCochainComplexPlus.obj (natPlus.obj (underComplex G)) ≅
      stringPlus G :=
  natPlusIso lim (underComplex G) ≪≫ natPlus.mapIso (underLimit G).symm

section
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

private theorem under_acyclic (n : ℤ) :
    (lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A).rightAcyclic
      ((natPlus.obj (underComplex G)).obj.X n) := by
  by_cases h : ∃ m : ℕ, ComplexShape.embeddingUpNat.f m = n
  · obtain ⟨m, hm⟩ := h
    exact (lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A).rightAcyclic.prop_of_iso
      ((underComplex G).extendXIso ComplexShape.embeddingUpNat hm).symm (coRep_acyclic _ _)
  · have hz : IsZero ((natPlus.obj (underComplex G)).obj.X n) :=
      (underComplex G).isZero_extend_X ComplexShape.embeddingUpNat n fun i hi => h ⟨i, hi⟩
    have : Injective ((natPlus.obj (underComplex G)).obj.X n) :=
      ⟨fun _ _ _ => ⟨0, hz.eq_of_tgt _ _⟩⟩
    exact Functor.rightAcyclic_of_injective _ _

/-- The cochains on strings under the charts compute the derived limit. -/
theorem under_unit_isIso :
    IsIso (η((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _)).app (natPlus.obj (underComplex G))) := by
  let K := natPlus.obj (underComplex G)
  let i := toInjectiveModel K
  have hi : QuasiIso i.hom := (exists_injectiveModel _).choose_spec.choose_spec
  refine unit_isIso_of_resolution _ i hi (isIso_unit_injectiveModel _ _) ?_
  exact Functor.quasiIso_mapHomologicalComplex_of_rightAcyclic _ i.hom K.property
    (injectiveModel _).property (under_acyclic G) fun n =>
      have := injectiveModel_injective K n
      Functor.rightAcyclic_of_injective _ _

end

/-- The derived limit of the cochains on strings under the charts is the complex of cochains on
strings. -/
@[expose] def underArrow :
    R((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _)).obj (Q.obj (natPlus.obj (underComplex G))) ⟶
      Q.obj (stringPlus G) :=
  @inv _ _ _ _ _ (under_unit_isIso G) ≫ Q.map (underLimitPlus G).hom

theorem underArrow_isIso : IsIso (underArrow G) := by
  have := under_unit_isIso G
  unfold underArrow
  infer_instance

/-- On ordinary sections the comparison is the identification of the limit. -/
theorem underArrow_unit :
    η((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _)).app (natPlus.obj (underComplex G)) ≫ underArrow G =
      Q.map (underLimitPlus G).hom := by
  have := under_unit_isIso G
  exact IsIso.hom_inv_id_assoc _ _

variable {G} {D : C × SimplexCategory ⥤ ModuleCat.{u + 1} A} (t : G ⟶ D)

/-- A map of diagrams on the cochains on strings under the charts. -/
@[expose] def underComplexMap : underComplex G ⟶ underComplex D :=
  (alternatingCofaceMapComplex _).map (underChange t)

/-- A map of diagrams on cochains on strings. -/
@[expose] def stringComplexMap : stringComplex G ⟶ stringComplex D :=
  (alternatingCofaceMapComplex _).map (stringMap t)

private theorem underLimit_natural : stringComplexMap t ≫ (underLimit D).hom =
    (underLimit G).hom ≫ (lim.mapHomologicalComplex (.up ℕ)).map (underComplexMap t) := by
  refine HomologicalComplex.hom_ext _ _ fun n => limit.hom_ext fun c => ?_
  have h₁ := congrArg ((stringComplexMap t).f n ≫ ·) (underLimit_π D n c)
  have h₂ := congrArg (· ≫ ((underComplexMap t).f n).app c) (underLimit_π G n c)
  have h₃ : lim.map ((underComplexMap t).f n) ≫ limit.π (underObj D n) c =
      limit.π (underObj G n) c ≫ ((underComplexMap t).f n).app c := limit.map_π _ c
  refine (Category.assoc _ _ _).trans (h₁.trans ?_)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) h₃).symm.trans (Category.assoc _ _ _).symm)
  exact Eq.trans rfl (h₂.symm.trans (Category.assoc _ _ _))

private theorem underLimitPlus_natural :
    lim.mapCochainComplexPlus.map (natPlus.map (underComplexMap t)) ≫ (underLimitPlus D).hom =
      (underLimitPlus G).hom ≫ natPlus.map (stringComplexMap t) := by
  have h : (lim.mapHomologicalComplex (.up ℕ)).map (underComplexMap t) ≫ (underLimit D).inv =
      (underLimit G).inv ≫ stringComplexMap t :=
    (Iso.comp_inv_eq _).mpr (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (underLimit_natural t)).trans (Iso.inv_hom_id_assoc _ _))).symm)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (natPlusIso_natural lim (underComplexMap t))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (natPlus.map_comp _ _).symm.trans ((congrArg natPlus.map h).trans (natPlus.map_comp _ _))

/-- The comparison is natural in the diagram. -/
theorem underArrow_natural :
    R((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _)).map (Q.map (natPlus.map (underComplexMap t))) ≫
      underArrow D = underArrow G ≫ Q.map (natPlus.map (stringComplexMap t)) := by
  have := under_unit_isIso G
  refine (cancel_epi (η((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _)).app
    (natPlus.obj (underComplex G)))).mp ?_
  have hn := η((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _)).naturality
    (natPlus.map (underComplexMap t))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (underArrow_unit D)).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _) (underArrow_unit G)).symm.trans (Category.assoc _ _ _))
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (underLimitPlus_natural t)).trans
    (Q.map_comp _ _))

end Under

/-! ### An exact functor and a change of categories -/

section Exact
variable {B D E M : Type*} [Category* B] [Category* D] [Category* E] [Category* M] [Abelian B]
  [Abelian D] [Abelian E] [Abelian M] [EnoughInjectives B] [EnoughInjectives E]
  (Γ : B ⥤ D) (W : D ⥤ M) (P : B ⥤ E) (Λ : E ⥤ M) [Γ.Additive] [W.Additive] [P.Additive]
  [Λ.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P] (s : Γ ⋙ W ⟶ P ⋙ Λ)

/-- The map `W RΓ(K) ⟶ RΛ(P K)` for exact functors `W` and `P` and a map `W Γ ⟶ Λ P`. -/
@[expose] def exactChange (K : CochainComplex.Plus B) :
    W.mapDerivedCategoryPlus.obj (R(Γ).obj (Q.obj K)) ⟶
      R(Λ).obj (Q.obj (P.mapCochainComplexPlus.obj K)) :=
  @inv _ _ _ _ _ (derivedLift_isIso Γ W K) ≫ (derivedChange (Γ ⋙ W) Λ P s).app K

/-- The map `W RΓ(K) ⟶ RΛ(P K)` is natural in the complex. -/
theorem exactChange_natural {K K' : CochainComplex.Plus B} (g : K ⟶ K') :
    W.mapDerivedCategoryPlus.map (R(Γ).map (Q.map g)) ≫ exactChange Γ W P Λ s K' =
      exactChange Γ W P Λ s K ≫ R(Λ).map (Q.map (P.mapCochainComplexPlus.map g)) := by
  have h₁ := derivedLift_isIso Γ W K
  have h₂ := derivedLift_isIso Γ W K'
  have n₁ : R(Γ ⋙ W).map (Q.map g) ≫ (derivedLift Γ W).app K' = (derivedLift Γ W).app K ≫
      W.mapDerivedCategoryPlus.map (R(Γ).map (Q.map g)) := (derivedLift Γ W).naturality g
  have n₂ : R(Γ ⋙ W).map (Q.map g) ≫ (derivedChange (Γ ⋙ W) Λ P s).app K' =
      (derivedChange (Γ ⋙ W) Λ P s).app K ≫
        R(Λ).map (Q.map (P.mapCochainComplexPlus.map g)) :=
    (derivedChange (Γ ⋙ W) Λ P s).naturality g
  refine (cancel_epi ((derivedLift Γ W).app K)).mp ?_
  unfold exactChange
  rw [← reassoc_of% n₁]
  have e₁ := @IsIso.hom_inv_id_assoc _ _ _ _ _ h₂ _ ((derivedChange (Γ ⋙ W) Λ P s).app K')
  have e₂ := @IsIso.hom_inv_id_assoc _ _ _ _ _ h₁ _ ((derivedChange (Γ ⋙ W) Λ P s).app K)
  refine (congrArg (_ ≫ ·) e₁).trans (n₂.trans ?_)
  exact (congrArg (· ≫ _) e₂.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) rfl))

/-- The map is an isomorphism if `W Γ ≃ Λ P` and `P` carries injectives to injectives. -/
theorem exactChange_isIso [IsIso s] (hP : ∀ X, Injective X → Injective (P.obj X))
    (K : CochainComplex.Plus B) : IsIso (exactChange Γ W P Λ s K) := by
  let d := derivedChange (Γ ⋙ W) Λ P s
  let i := toInjectiveModel K
  let I := injectiveModel K
  have hi : IsIso (Q.map i) := isIso_Q_toInjectiveModel K
  have h₁ : IsIso (η(Γ ⋙ W).app I) := isIso_unit_injectiveModel _ K
  have h₂ : IsIso (η(Λ).app (P.mapCochainComplexPlus.obj I)) :=
    unit_isIso_of_injective _ _ fun n => hP _ (injectiveModel_injective K n)
  have h₃ : IsIso (s.mapCochainComplexPlus.app I) :=
    ⟨(inv s).mapCochainComplexPlus.app I,
      ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
        (asIso s).hom_inv_id_app _),
      ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
        (asIso s).inv_hom_id_app _)⟩
  have h₄ : IsIso (d.app I) := by
    have h := derivedChange_fac (Γ ⋙ W) Λ P s I
    have h' : IsIso (η(Γ ⋙ W).app I ≫ d.app I) := by
      refine h.symm ▸ ?_
      infer_instance
    exact IsIso.of_isIso_comp_left (η(Γ ⋙ W).app I) _
  have hq : IsIso (Q.map (P.mapCochainComplexPlus.map i)) :=
    exact_inverts P i (exists_injectiveModel _).choose_spec.choose_spec
  have hn : R(Γ ⋙ W).map (Q.map i) ≫ d.app I =
      d.app K ≫ R(Λ).map (Q.map (P.mapCochainComplexPlus.map i)) := d.naturality i
  have h₅ : IsIso (d.app K ≫ R(Λ).map (Q.map (P.mapCochainComplexPlus.map i))) :=
    hn ▸ IsIso.comp_isIso' inferInstance h₄
  have h₆ : IsIso (d.app K) :=
    IsIso.of_isIso_comp_right _ (R(Λ).map (Q.map (P.mapCochainComplexPlus.map i)))
  have h₇ := derivedLift_isIso Γ W K
  exact IsIso.comp_isIso' (@IsIso.inv_isIso _ _ _ _ _ h₇) h₆

end Exact

/-! ### The next universe -/

section Raise

variable (A C) in
/-- Diagrams of modules in the next universe. -/
@[expose] def liftDiagrams : (C ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u + 1} A :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.uliftFunctor.{u + 1, u} A)

instance liftDiagrams_additive : (liftDiagrams A C).Additive where
  map_add := by intros; exact NatTrans.ext (funext fun _ => rfl)

instance liftDiagrams_limits : PreservesFiniteLimits (liftDiagrams A C) :=
  ⟨fun J _ _ => inferInstanceAs (PreservesLimitsOfShape J
    ((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u + 1, u} A)))⟩

instance liftDiagrams_colimits : PreservesFiniteColimits (liftDiagrams A C) :=
  ⟨fun J _ _ => inferInstanceAs (PreservesColimitsOfShape J
    ((Functor.whiskeringRight C _ _).obj (ModuleCat.uliftFunctor.{u + 1, u} A)))⟩

variable [EssentiallySmall.{u} C]

variable (A C) in
/-- The limit in the next universe. -/
@[expose] def liftLimit : (lim : (C ⥤ ModuleCat.{u} A) ⥤ _) ⋙ ModuleCat.uliftFunctor.{u + 1, u} A ⟶
    liftDiagrams A C ⋙ lim where
  app F := limit.post F (ModuleCat.uliftFunctor.{u + 1, u} A)
  naturality _ _ f := limit.map_post f (ModuleCat.uliftFunctor.{u + 1, u} A)

instance liftLimit_isIso : IsIso (liftLimit A C) := by
  have (F : C ⥤ ModuleCat.{u} A) : IsIso ((liftLimit A C).app F) := by
    have : PreservesLimitsOfShape C (ModuleCat.uliftFunctor.{u + 1, u} A) :=
      preservesLimitsOfShape_of_equiv (equivSmallModel.{u} C).symm _
    exact (preservesLimitIso (ModuleCat.uliftFunctor.{u + 1, u} A) F).isIso_hom
  exact NatIso.isIso_of_isIso_app _

variable (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A))

/-- The derived limit, lifted to the next universe, is the derived limit of the diagram in the next
universe. -/
@[expose] def raiseLimit : (raisePlus A).obj
      (R((lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)).obj (Q.obj K)) ⟶
    R((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)).obj
      (Q.obj ((liftDiagrams A C).mapCochainComplexPlus.obj K)) :=
  exactChange lim (ModuleCat.uliftFunctor.{u + 1, u} A) (liftDiagrams A C) lim (liftLimit A C) K

theorem raiseLimit_isIso : IsIso (raiseLimit K) :=
  exactChange_isIso _ _ _ _ _ (fun _ h => lift_injective _ h) K

variable {K} in
theorem raiseLimit_natural {K' : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)} (g : K ⟶ K') :
    (raisePlus A).map (R((lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)).map (Q.map g)) ≫
        raiseLimit K' =
      raiseLimit K ≫ R((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)).map
        (Q.map ((liftDiagrams A C).mapCochainComplexPlus.map g)) :=
  exactChange_natural _ _ _ _ _ g

end Raise

/-! ### The comparison -/

section Comparison
variable (F : C ⥤ CosimplicialObject (ModuleCat.{u} A))

/-- A diagram of cosimplicial modules as a diagram on `C × Δ`, in the next universe. -/
@[expose] def flatten : C × SimplexCategory ⥤ ModuleCat.{u + 1} A :=
  Functor.uncurry.obj F ⋙ projectionLift A

local notation "flat(" F ")" => Functor.flip (Functor.obj Functor.curry (flatten F))

private theorem coface_eq (X : CosimplicialObject (ModuleCat.{u} A)) (n : ℕ) (x : X.obj ⦋n⦌) :
    ChartSite.cosimplicialCofaceSum X n x =
      (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x := by
  have e : ((alternatingCofaceMapComplex _).obj X).d n (n + 1) =
      AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) n
  have e' : ChartSite.cosimplicialCofaceSum X n = (AlternatingCofaceMapComplex.objD X n).hom := by
    simp only [ChartSite.cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul, CosimplicialObject.δ]
  exact (LinearMap.congr_fun e' x).trans (ConcreteCategory.congr_hom e x).symm

private def flatAt (c : C) : F.obj c ⋙ ModuleCat.uliftFunctor.{u + 1, u} A ⟶
    flat(F) ⋙ (evaluation C _).obj c where
  app a := 𝟙 ((ModuleCat.uliftFunctor.{u + 1, u} A).obj ((F.obj c).obj a))
  naturality a _ θ := ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up
    (congrArg ((F.obj c).map θ).hom (ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.map_id c) a) x.down)).symm)

/-- The alternating differential of a diagram on `C × Δ` is computed at each object of `C`. -/
theorem flatten_d (n : ℕ) (c : C) (x : ((flat(F)).obj ⦋n⦌).obj c) :
    ((((alternatingCofaceMapComplex _).obj flat(F)).d n (n + 1)).app c).hom x =
      ULift.up ((((alternatingCofaceMapComplex _).obj (F.obj c)).d n (n + 1)).hom x.down) :=
  (ConcreteCategory.congr_hom (alt_leg ((evaluation C _).obj c) (flatAt F c) n) x).trans
    (ConcreteCategory.congr_hom (alt_leg (ModuleCat.uliftFunctor.{u + 1, u} A)
      (𝟙 (F.obj c ⋙ ModuleCat.uliftFunctor.{u + 1, u} A)) n) x).symm

/-- The normalized cochains as a subcomplex of all cochains, in the next universe. -/
@[expose] def normalizedInclusion :
    ((liftDiagrams A C).mapHomologicalComplex (.up ℕ)).obj (normalizedCochains F) ⟶
      (alternatingCofaceMapComplex _).obj flat(F) where
  f n :=
    { app := fun c => (ModuleCat.uliftFunctor.{u + 1, u} A).map
        (ModuleCat.ofHom (ChartSite.cosimplicialNormSubmodule (F.obj c) n).subtype)
      naturality := fun c c' h => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up ?_)
        exact (ConcreteCategory.congr_hom ((F.obj c').map_id ⦋n⦌)
          (((F.map h).app ⦋n⦌).hom x.down.val)).symm }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    have h := (normalizedCochains_d F c n x.down).trans (coface_eq (F.obj c) n x.down.val)
    exact (flatten_d F n c (ULift.up x.down.val)).trans (congrArg ULift.up h).symm

/-- The normalized cochains at a chart, moved along the last vertices of the strings under it. -/
@[expose] def normalizedUnder :
    ((liftDiagrams A C).mapHomologicalComplex (.up ℕ)).obj (normalizedCochains F) ⟶
      underComplex (flatten F) :=
  normalizedInclusion F ≫ (alternatingCofaceMapComplex _).map (toUnder (flatten F))

/-- The bounded below form of `normalizedUnder`. -/
@[expose] def normalizedUnderPlus :
    (liftDiagrams A C).mapCochainComplexPlus.obj (natPlus.obj (normalizedCochains F)) ⟶
      natPlus.obj (underComplex (flatten F)) :=
  (natPlusIso (liftDiagrams A C) (normalizedCochains F)).hom ≫ natPlus.map (normalizedUnder F)

variable [EssentiallySmall.{u} C]

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). The comparison of the derived limit of
normalized cochains with cochains on strings. -/
@[expose] def stringComparison : (raisePlus A).obj
      (R((lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)).obj
        (Q.obj (natPlus.obj (normalizedCochains F)))) ⟶
    Q.obj (stringPlus (flatten F)) :=
  raiseLimit (natPlus.obj (normalizedCochains F)) ≫
    R((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)).map
      (Q.map (normalizedUnderPlus F)) ≫ underArrow (flatten F)

section Natural
variable {F} {F' : C ⥤ CosimplicialObject (ModuleCat.{u} A)} (t : F ⟶ F')

/-- A map of diagrams of cosimplicial modules, on `C × Δ`. -/
@[expose] def flattenMap : flatten F ⟶ flatten F' :=
  Functor.whiskerRight (Functor.uncurry.map t) (projectionLift A)

omit [EssentiallySmall.{u} C] in
private theorem normalizedUnder_natural :
    ((liftDiagrams A C).mapHomologicalComplex (.up ℕ)).map (normalizedMap t) ≫ normalizedUnder F' =
      normalizedUnder F ≫ underComplexMap (flattenMap t) := by
  have h₁ : ((liftDiagrams A C).mapHomologicalComplex (.up ℕ)).map (normalizedMap t) ≫
      normalizedInclusion F' = normalizedInclusion F ≫
        (alternatingCofaceMapComplex _).map (flipMap (flattenMap t)) := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => rfl))
  have h₂ := congrArg (alternatingCofaceMapComplex (C ⥤ ModuleCat.{u + 1} A)).map
    (toUnder_natural (flattenMap t))
  rw [Functor.map_comp, Functor.map_comp] at h₂
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans ?_)
  exact (Category.assoc _ _ _).symm

omit [EssentiallySmall.{u} C] in
private theorem normalizedUnderPlus_natural :
    (liftDiagrams A C).mapCochainComplexPlus.map (natPlus.map (normalizedMap t)) ≫
        normalizedUnderPlus F' =
      normalizedUnderPlus F ≫ natPlus.map (underComplexMap (flattenMap t)) := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (natPlusIso_natural (liftDiagrams A C) (normalizedMap t))).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (natPlus.map_comp _ _).symm.trans
    ((congrArg natPlus.map (normalizedUnder_natural t)).trans (natPlus.map_comp _ _))

private theorem paste_three {D : Type*} [Category* D] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : D}
    {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {a' : Y₀ ⟶ Y₁} {b' : Y₁ ⟶ Y₂} {c' : Y₂ ⟶ Y₃}
    {v₀ : X₀ ⟶ Y₀} {v₁ : X₁ ⟶ Y₁} {v₂ : X₂ ⟶ Y₂} {v₃ : X₃ ⟶ Y₃} (h₁ : v₀ ≫ a' = a ≫ v₁)
    (h₂ : v₁ ≫ b' = b ≫ v₂) (h₃ : v₂ ≫ c' = c ≫ v₃) :
    v₀ ≫ a' ≫ b' ≫ c' = (a ≫ b ≫ c) ≫ v₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The comparison with cochains on strings is natural in the diagram of cosimplicial modules. -/
theorem stringComparison_natural :
    (raisePlus A).map (R((lim : (C ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)).map
        (Q.map (natPlus.map (normalizedMap t)))) ≫ stringComparison F' =
      stringComparison F ≫ Q.map (natPlus.map (stringComplexMap (flattenMap t))) := by
  refine paste_three (raiseLimit_natural (natPlus.map (normalizedMap t))) ?_
    (underArrow_natural (flattenMap t))
  refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
  refine congrArg _ ((Q.map_comp _ _).symm.trans (Eq.trans ?_ (Q.map_comp _ _)))
  exact congrArg Q.map (normalizedUnderPlus_natural t)

end Natural
end Comparison

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
