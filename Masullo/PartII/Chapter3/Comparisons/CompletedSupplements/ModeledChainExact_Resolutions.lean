module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctorPullbacks
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedResidueFactor

/-!
# Resolutions and restriction to presentations

Paper: Complete §II.2.3.1, p. 164 and Theorem II.3.7.1.4, pp. 205–206.
These are the derived functor calculations for the first restriction square.
The site comparison uses a strict square of resolutions. For the fixed étale
resolutions a square up to homotopy suffices.
-/

noncomputable section

namespace Masullo.PartII.Chapter3.EtaleRestriction.Resolutions

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 Foundations CompletedFunctoriality

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A]

section

variable {B E M : Type*} [Category* B] [Category* E] [Category* M]
  [Abelian B] [Abelian E] [Abelian M] [EnoughInjectives B] [EnoughInjectives E]
  (P : B ⥤ M) (T : E ⥤ M) (R : B ⥤ E) [P.Additive] [T.Additive] [R.Additive]
  (ρ : P ⟶ R ⋙ T) {K : CochainComplex.Plus B} {L : CochainComplex.Plus E}

private theorem restriction_computes (a : R.mapCochainComplexPlus.obj K ⟶ L)
    [IsIso (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K)))]
    (b : P.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      T.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L))
    (hb : b = (derivedByModel P K).hom ≫
      DerivedCategory.Plus.Q.map (ρ.mapCochainComplexPlus.app (injectiveModel K)) ≫
      T.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj (injectiveModel K)) ≫
      T.rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K))) ≫
          DerivedCategory.Plus.Q.map a))
    {J : CochainComplex.Plus E} (j : L ⟶ J)
    (l : R.mapCochainComplexPlus.obj (injectiveModel K) ⟶ J)
    (h : DerivedCategory.Plus.Q.map a ≫ DerivedCategory.Plus.Q.map j =
      DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K)) ≫
      DerivedCategory.Plus.Q.map l) :
    b ≫ T.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map j) =
      (derivedByModel P K).hom ≫ DerivedCategory.Plus.Q.map (ρ.mapCochainComplexPlus.app (injectiveModel K) ≫
        T.mapCochainComplexPlus.map l) ≫ T.rightDerivedFunctorPlusUnit.app J := by
  have n := T.rightDerivedFunctorPlusUnit.naturality l
  simp only [Functor.comp_map] at n
  rw [hb, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, Category.assoc,
    h, IsIso.inv_hom_id_assoc, ← n, Functor.map_comp, Category.assoc]

/-- The map on derived sections computed with a lift between the fixed resolutions. -/
public theorem restrictResolved (a : R.mapCochainComplexPlus.obj K ⟶ L)
    [IsIso (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K)))]
    (b : P.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      T.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L))
    (hb : b = (derivedByModel P K).hom ≫
      DerivedCategory.Plus.Q.map (ρ.mapCochainComplexPlus.app (injectiveModel K)) ≫
      T.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj (injectiveModel K)) ≫
      T.rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K))) ≫
          DerivedCategory.Plus.Q.map a))
    (l : R.mapCochainComplexPlus.obj (injectiveModel K) ⟶ injectiveModel L)
    (hl : Homotopy (R.mapCochainComplexPlus.map (toInjectiveModel K) ≫ l).hom
      (a ≫ toInjectiveModel L).hom) :
    b ≫ (derivedByModel T L).hom = (derivedByModel P K).hom ≫ DerivedCategory.Plus.Q.map
      (ρ.mapCochainComplexPlus.app (injectiveModel K) ≫ T.mapCochainComplexPlus.map l) := by
  have hc := restriction_computes P T R ρ a b hb (toInjectiveModel L) l (by
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply DerivedCategory.Plus.ι.map_injective
    exact (DerivedCategory.Q_map_eq_of_homotopy _ hl).symm)
  have hu := isIso_unit_injectiveModel T L
  let e := @asIso _ _ _ _ (T.rightDerivedFunctorPlusUnit.app (injectiveModel L)) hu
  have hd : (derivedByModel T L).hom =
      T.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map (toInjectiveModel L)) ≫ e.inv := rfl
  rw [hd, ← Category.assoc, hc, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) e.hom_inv_id |>.trans (Category.comp_id _))

end

section

variable {B E : Type*} [Category* B] [Category* E] [Abelian B] [Abelian E]
  [EnoughInjectives B] [EnoughInjectives E]
  {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

/-- Resolve the restricted injective model again to get a strict square. The coefficient
isomorphism gives the new resolution map on the target. -/
public theorem restrictionLift (P : B ⥤ S ⥤ ModuleCat.{u} A) (P' : E ⥤ T ⥤ ModuleCat.{u} A)
    [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S) (R : B ⥤ E)
    [R.Additive] [R.PreservesHomology]
    (η : P ⋙ (Functor.whiskeringLeft _ _ _).obj v ⟶ R ⋙ P')
    (ρ : P ⋙ lim ⟶ R ⋙ P' ⋙ lim)
    (hρ : ∀ X t, ρ.app X ≫ limit.π (P'.obj (R.obj X)) t =
      limit.π (P.obj X) (v.obj t) ≫ (η.app X).app t)
    {K : CochainComplex.Plus B} {L : CochainComplex.Plus E}
    (a : R.mapCochainComplexPlus.obj K ⟶ L) [IsIso a]
    [IsIso (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K)))]
    (b : (P ⋙ lim).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      (P' ⋙ lim).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L))
    (hb : b = (derivedByModel (P ⋙ lim) K).hom ≫
      DerivedCategory.Plus.Q.map (ρ.mapCochainComplexPlus.app (injectiveModel K)) ≫
      (P' ⋙ lim).rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj (injectiveModel K)) ≫
      (P' ⋙ lim).rightDerivedFunctorPlus.map
        (inv (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map (toInjectiveModel K))) ≫
          DerivedCategory.Plus.Q.map a)) :
    ∃ t : ChartSite.RestrictionLift P P' v K L, t.pull = b ∧
      ∀ n, t.base n = η.app _ ≫ P'.map (a.hom.f n) := by
  let i := toInjectiveModel K
  let I := injectiveModel K
  let Z := R.mapCochainComplexPlus.obj I
  let l := toInjectiveModel Z
  let j := inv a ≫ R.mapCochainComplexPlus.map i ≫ l
  have hi : QuasiIso i.hom := (exists_injectiveModel K).choose_spec.choose_spec
  have hl : QuasiIso l.hom := (exists_injectiveModel Z).choose_spec.choose_spec
  have hj : QuasiIso j.hom := by
    have hR : QuasiIso (R.mapCochainComplexPlus.map i).hom :=
      inferInstanceAs (QuasiIso ((R.mapHomologicalComplex _).map i.hom))
    have : IsIso (inv a).hom := (CochainComplex.Plus.ι _).map_isIso (inv a)
    dsimp only [j, ObjectProperty.FullSubcategory.comp_hom]
    infer_instance
  have sq : a ≫ j = R.mapCochainComplexPlus.map i ≫ l := IsIso.hom_inv_id_assoc _ _
  let s := ρ.mapCochainComplexPlus.app I ≫ (P' ⋙ lim).mapCochainComplexPlus.map l
  have nat {X Y : B} (f : X ⟶ Y) : Functor.whiskerLeft v (P.map f) ≫ η.app Y =
      η.app X ≫ P'.map (R.map f) := η.naturality f
  have := isIso_Q_toInjectiveModel K
  have := isIso_unit_injectiveModel (P ⋙ lim) K
  refine ⟨{
    base := fun n => η.app _ ≫ P'.map (a.hom.f n)
    base_chain := fun m n => ?_
    I := I, J := injectiveModel Z, i := i, j := j, qi := hi, qj := hj
    injI := injectiveModel_injective K
    injJ := injectiveModel_injective Z
    lift := fun n => η.app _ ≫ P'.map (l.hom.f n)
    chain := fun m n => ?_
    square := fun n => ?_
    sections := s
    projections := fun n t => ?_
    pull := b
    invertible := inferInstance
    computes := ?_ }, rfl, fun _ => rfl⟩
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (a.hom.comm m n).symm
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (l.hom.comm m n).symm
  · rw [← Category.assoc, nat, Category.assoc, Category.assoc, ← P'.map_comp, ← P'.map_comp]
    exact congrArg (fun g => η.app _ ≫ P'.map g) (congrArg (fun g => g.hom.f n) sq.symm)
  · suffices (ρ.app (I.obj.X n) ≫ lim.map (P'.map (l.hom.f n))) ≫
        limit.π (P'.obj ((injectiveModel Z).obj.X n)) t =
        limit.π (P.obj (I.obj.X n)) (v.obj t) ≫ (η.app _ ≫ P'.map (l.hom.f n)).app t from this
    rw [Category.assoc, limit.map_π, ← Category.assoc, hρ, Category.assoc, NatTrans.comp_app]
    rfl
  · have e := restriction_computes _ _ R ρ a b hb j l
      (by rw [← Functor.map_comp, sq, Functor.map_comp])
    rw [e]
    simp only [i, I, derivedByModel, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id_assoc, IsIso.hom_inv_id_assoc]
    rfl

end

section
variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

/-- The restriction of derived limits is represented by a strict lift on diagrams. -/
public theorem chartRestrictionLift (v : T ⥤ S)
    {F : CochainComplex.Plus (S ⥤ ModuleCat.{u} A)}
    {F' : CochainComplex.Plus (T ⥤ ModuleCat.{u} A)}
    (a : (reindex A v).mapCochainComplexPlus.obj F ⟶ F') [IsIso a] :
    ∃ t : ChartSite.RestrictionLift (𝟭 _) (𝟭 _) v F F',
      t.pull = (limitPullback A v).app F ≫ (derivedLimit A T).map (DerivedCategory.Plus.Q.map a) ∧
      ∀ n, t.base n = a.hom.f n := by
  let R := (reindex A v).mapCochainComplexPlus
  let i := toInjectiveModel F
  let L := (lim : (S ⥤ ModuleCat.{u} A) ⥤ _)
  let L' := (lim : (T ⥤ ModuleCat.{u} A) ⥤ _)
  have hR : IsIso (DerivedCategory.Plus.Q.map (R.map i)) :=
    exact_inverts (reindex A v) i (exists_injectiveModel F).choose_spec.choose_spec
  have hu : IsIso (L.rightDerivedFunctorPlusUnit.app (injectiveModel F)) :=
    isIso_unit_injectiveModel L F
  have h₁ : (derivedLimit A S).map (DerivedCategory.Plus.Q.map i) ≫ (limitPullback A v).app (injectiveModel F) =
      (limitPullback A v).app F ≫ (derivedLimit A T).map (DerivedCategory.Plus.Q.map (R.map i)) :=
    (limitPullback A v).naturality i
  have h₂ : L.rightDerivedFunctorPlusUnit.app (injectiveModel F) ≫
      (limitPullback A v).app (injectiveModel F) =
      DerivedCategory.Plus.Q.map ((limitRestriction v).mapCochainComplexPlus.app (injectiveModel F)) ≫
        L'.rightDerivedFunctorPlusUnit.app (R.obj (injectiveModel F)) :=
    NatTrans.congr_app (limitPullback_fac A v) _
  have e : (limitPullback A v).app F ≫ (derivedLimit A T).map (DerivedCategory.Plus.Q.map a) =
      (derivedByModel L F).hom ≫ DerivedCategory.Plus.Q.map ((limitRestriction v).mapCochainComplexPlus.app
        (injectiveModel F)) ≫ L'.rightDerivedFunctorPlusUnit.app (R.obj (injectiveModel F)) ≫
      (derivedLimit A T).map (inv (DerivedCategory.Plus.Q.map (R.map i)) ≫ DerivedCategory.Plus.Q.map a) := by
    have hd : (derivedByModel L F).hom = (derivedLimit A S).map (DerivedCategory.Plus.Q.map i) ≫
        @inv _ _ _ _ (L.rightDerivedFunctorPlusUnit.app (injectiveModel F)) hu := rfl
    erw [hd, ← Category.assoc (DerivedCategory.Plus.Q.map _), ← h₂, Category.assoc, Category.assoc,
      IsIso.inv_hom_id_assoc, ← Category.assoc, h₁, Category.assoc,
      ← Functor.map_comp, IsIso.hom_inv_id_assoc]
    rfl
  obtain ⟨t, ht, h⟩ := restrictionLift (𝟭 _) (𝟭 _) v (reindex A v) (𝟙 _) (limitRestriction v)
    (fun X t => (limit.pre_π X v t).trans (Category.comp_id _).symm) a _ e
  exact ⟨t, ht, fun n => (h n).trans (Category.id_comp _)⟩
end

/-- An additive functor followed by localization identifies homotopic maps. -/
public theorem map_homotopy {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
    (V : B ⥤ D) [V.Additive] {K L : CochainComplex.Plus B} {g h : K ⟶ L}
    (H : Homotopy g.hom h.hom) :
    DerivedCategory.Plus.Q.map (V.mapCochainComplexPlus.map g) =
      DerivedCategory.Plus.Q.map (V.mapCochainComplexPlus.map h) := by
  apply DerivedCategory.Plus.ι.map_injective
  exact DerivedCategory.Q_map_eq_of_homotopy _ (V.mapHomotopy H)

/-- Lift the coefficient map through an exact restriction, up to homotopy. -/
public theorem liftToInjectives {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
    [EnoughInjectives B] [EnoughInjectives D] (R : B ⥤ D) [R.Additive] [R.PreservesHomology]
    {K : CochainComplex.Plus B} {L : CochainComplex.Plus D}
    (a : R.mapCochainComplexPlus.obj K ⟶ L) :
    ∃ l : R.mapCochainComplexPlus.obj (injectiveModel K) ⟶ injectiveModel L,
      Nonempty (Homotopy (R.mapCochainComplexPlus.map (toInjectiveModel K) ≫ l).hom
        (a ≫ toInjectiveModel L).hom) := by
  have hi : QuasiIso (toInjectiveModel K).hom := (exists_injectiveModel K).choose_spec.choose_spec
  have hq : QuasiIso (R.mapCochainComplexPlus.map (toInjectiveModel K)).hom :=
    HomologicalComplex.quasiIso_map_of_preservesHomology (toInjectiveModel K).hom R
  have : (injectiveModel L).obj.IsKInjective := by
    have := injectiveModel_injective L
    obtain ⟨n, hn⟩ := (injectiveModel L).property
    exact CochainComplex.isKInjective_of_injective _ n
  obtain ⟨l, hl⟩ := ADIV.Interpolation.NearbyCycles.Descent.FixedResidue.factor
    (a ≫ toInjectiveModel L).hom (R.mapCochainComplexPlus.map (toInjectiveModel K)).hom
  exact ⟨ObjectProperty.homMk l, hl⟩

/-- Restriction of compatible families around a commuting square of index functors. -/
public theorem limit_square {S T U D : Type*} [Category* S] [Category* T] [Category* U]
    [Category* D] [HasLimitsOfShape S (ModuleCat.{u} A)] [HasLimitsOfShape T (ModuleCat.{u} A)]
    [HasLimitsOfShape U (ModuleCat.{u} A)] [HasLimitsOfShape D (ModuleCat.{u} A)]
    (p : T ⥤ S) (q : D ⥤ U) (v : U ⥤ S) (w : D ⥤ T)
    (X : S ⥤ ModuleCat.{u} A) (Y : U ⥤ ModuleCat.{u} A) (l : v ⋙ X ⟶ Y)
    (h : ∀ d, p.obj (w.obj d) = v.obj (q.obj d))
    (m : w ⋙ p ⋙ X ⟶ q ⋙ Y) (hm : ∀ d, m.app d = X.map (eqToHom (h d)) ≫ l.app (q.obj d)) :
    (limit.pre X v ≫ lim.map l) ≫ limit.pre Y q =
      limit.pre X p ≫ limit.pre (p ⋙ X) w ≫ lim.map m := by
  refine limit.hom_ext fun d => ?_
  simp only [Category.assoc, limit.pre_π, limit.map_π, limit.pre_π_assoc, hm, limit.w_assoc]

section
variable {S T : Type (u + 1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]

/-- A commuting square of ordinary sections on resolutions gives the corresponding
square for restriction of derived limits. -/
public theorem derivedLimitSquare (v : T ⥤ S)
    {M M' : DerivedCategory.Plus (ModuleCat.{u} A)}
    {B B' : CochainComplex.Plus (ModuleCat.{u} A)}
    {Z : CochainComplex.Plus (S ⥤ ModuleCat.{u} A)}
    {Z' : CochainComplex.Plus (T ⥤ ModuleCat.{u} A)}
    (r : M ⟶ M') (d : M ⟶ DerivedCategory.Plus.Q.obj B)
    (d' : M' ⟶ DerivedCategory.Plus.Q.obj B')
    (s : B ⟶ B')
    (x : B ⟶ (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj Z)
    (y : B' ⟶ (lim : (T ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj Z')
    (m : (reindex A v).mapCochainComplexPlus.obj Z ⟶ Z')
    (hb : r ≫ d' = d ≫ DerivedCategory.Plus.Q.map s)
    (sq : s ≫ y = x ≫ (limitRestriction v).mapCochainComplexPlus.app Z ≫
        (lim : (T ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.map m) :
    r ≫ d' ≫ DerivedCategory.Plus.Q.map y ≫
          (lim : (T ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app Z' =
      (d ≫ DerivedCategory.Plus.Q.map x ≫
        (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app Z) ≫
        (limitPullback A v).app Z ≫ (derivedLimit A T).map (DerivedCategory.Plus.Q.map m) := by
  let D := (lim : (T ⥤ ModuleCat.{u} A) ⥤ _)
  let D₀ := (lim : (S ⥤ ModuleCat.{u} A) ⥤ _)
  let z := (limitRestriction (V := ModuleCat.{u} A) v).mapCochainComplexPlus.app Z
  have hf : D₀.rightDerivedFunctorPlusUnit.app Z ≫ (limitPullback A v).app Z =
      DerivedCategory.Plus.Q.map z ≫ D.rightDerivedFunctorPlusUnit.app
        ((reindex A v).mapCochainComplexPlus.obj Z) :=
    NatTrans.congr_app (limitPullback_fac A v) Z
  have hn : D.rightDerivedFunctorPlusUnit.app ((reindex A v).mapCochainComplexPlus.obj Z) ≫
      (derivedLimit A T).map (DerivedCategory.Plus.Q.map m) =
      DerivedCategory.Plus.Q.map (D.mapCochainComplexPlus.map m) ≫
        D.rightDerivedFunctorPlusUnit.app Z' :=
    (D.rightDerivedFunctorPlusUnit.naturality m).symm
  erw [← Category.assoc, hb, Category.assoc, ← Category.assoc (DerivedCategory.Plus.Q.map s),
    ← Functor.map_comp, sq, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← Category.assoc (D₀.rightDerivedFunctorPlusUnit.app Z), hf, Category.assoc, hn]
  rfl

end

section

variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : ADIV.AllOrders.Normalized G)
  (k : ADIV.AllOrders.Choice)

/-- Paper: Complete §II.2.3.1, p. 164. The presentation formula for the canonical map,
with the same injective model displayed in both maps. Keeping these terms together avoids
repeatedly expanding the chosen resolutions when comparing the two schemes. -/
public theorem facToEt_spec [Smooth f] :
    let K := etaleSheafComplex f N k
    let P := globalSections A (Scheme.AffineEtale.topology X)
    let H := (sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus
    let U := (restrictToPresentations f).mapCochainComplexPlus
    let B := H.obj (injectiveModel K)
    let Z := U.obj B
    let D := derivedLimit A (Chart f)
    let e := (derivedByModel P K).hom ≫ DerivedCategory.Plus.Q.map
        ((limitRestriction (V := ModuleCat.{u} A) (Chart.toAffineEtale f)).mapCochainComplexPlus.app B) ≫
      (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app Z
    let g := chartsToAffine f (completedLevels f N k) ≫ U.map
      (affineToEtaleSheaf f (completedLevels f N k) ≫ H.map (toInjectiveModel K))
    IsIso e ∧ facToEt f N k ≫ e =
      ((comparison_natural N k).choose f).hom ≫ D.map (DerivedCategory.Plus.Q.map g) := by
  exact ⟨etaleToPresentations_isIso f N k, facToEt_comp_etaleToPresentations f N k⟩

end

end Masullo.PartII.Chapter3.EtaleRestriction.Resolutions
