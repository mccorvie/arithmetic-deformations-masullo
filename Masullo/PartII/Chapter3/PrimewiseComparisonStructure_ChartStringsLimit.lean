module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Precision
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsCobar
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsLimit_Imports

/-!
# The limit of the cobar resolution

Complete, Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.2, p. 202 (setup). The limit of the cobar
resolution of a diagram `G` of modules is the complex of cochains on strings (`stringLimit`), and
the terms of the resolution are acyclic for the limit (`coRep_acyclic`), being products of
coinduced diagrams.
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.PrimewiseComparisonUncompleted AlgebraicTopology HomologicalComplex
open scoped Simplicial
universe u

section Limit

variable {A : Type u} [CommRing A] {L : Type (u + 1)} [Category.{u} L]

/-- Limits of modules in the next universe over an index category of charts. -/
instance hasLimitsOfShape : HasLimitsOfShape L (ModuleCat.{u + 1} A) :=
  ModuleCat.hasLimitsOfShape

/-- The limit functor is additive. -/
instance lim_additive : (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A).Additive :=
  ⟨by
    intro F H f g
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, NatTrans.app_add, Preadditive.comp_add]⟩

variable (G : L ⥤ ModuleCat.{u + 1} A)

/-- A cochain on strings, as a constant family on the strings under `k`. -/
@[expose] def leg (k : L) :
    chartStrings G ⟶ cbCosimp G ⋙ (evaluation L (ModuleCat.{u + 1} A)).obj k where
  app a := ModuleCat.ofHom (Y := (cbObj G a.len).obj k)
    { toFun := fun x σ _ => x σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The cochains on strings with the constant families. -/
@[expose] def stringCone (n : ℕ) : Cone (cbObj G n) where
  pt := (chartStrings G).obj ⦋n⦌
  π :=
    { app := fun k => (leg G k).app ⦋n⦌
      naturality := fun _ _ _ => rfl }

/-- The cochains on strings are the limit of the cobar term. -/
@[expose] def stringConeIsLimit (n : ℕ) : IsLimit (stringCone G n) where
  lift s := ModuleCat.ofHom (Y := (chartStrings G).obj ⦋n⦌)
    { toFun := fun a σ => cbEv G σ (𝟙 (σ.obj 0)) ((s.π.app (σ.obj 0)).hom a)
      map_add' := fun a b => funext fun σ => by
        rw [map_add, map_add]
        rfl
      map_smul' := fun a b => funext fun σ => by
        rw [map_smul, map_smul]
        rfl }
  fac s k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => cbObj_ext G fun σ g => ?_)
    refine Eq.trans ?_ (congrArg (fun z : s.pt ⟶ _ => cbEv G σ (𝟙 (σ.obj 0)) (z.hom a)) (s.w g)).symm |>.trans ?_
    · rfl
    · exact congrArg (fun h => cbEv G σ h ((s.π.app k).hom a)) (Category.comp_id g)
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun σ => ?_)
    exact congrArg (fun z : s.pt ⟶ _ => cbEv G σ (𝟙 (σ.obj 0)) (z.hom a)) (hm (σ.obj 0))

private theorem csl_alt {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] (F : C ⥤ E) [F.Additive]
    {X : CosimplicialObject E} {Y : CosimplicialObject C} (φ : X ⟶ Y ⋙ F) (n : ℕ) :
    φ.app ⦋n⦌ ≫ F.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) =
      (AlternatingCofaceMapComplex.obj X).d n (n+1) ≫ φ.app ⦋n+1⦌ := by
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (φ.naturality (SimplexCategory.δ i)).symm

/-- The complex of cochains on strings. -/
@[expose] def stringComplex : CochainComplex (ModuleCat.{u + 1} A) ℕ :=
  AlternatingCofaceMapComplex.obj (chartStrings G)

/-- The limit of the cobar resolution is the complex of cochains on strings. -/
@[expose] def stringLimit :
    stringComplex G ≅ (lim.mapHomologicalComplex (.up ℕ)).obj (cobar G) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (stringConeIsLimit G n).conePointUniqueUpToIso (limit.isLimit (cbObj G n))) (by
      rintro n _ rfl
      refine limit.hom_ext fun k => ?_
      have h (m : ℕ) : ((stringConeIsLimit G m).conePointUniqueUpToIso
          (limit.isLimit (cbObj G m))).hom ≫ limit.π (cbObj G m) k = (leg G k).app ⦋m⦌ :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ k
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limit.map_π _ k)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h n)).trans ?_)
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (h (n + 1))).symm.trans (Category.assoc _ _ _).symm)
      exact csl_alt ((evaluation L (ModuleCat.{u + 1} A)).obj k) (leg G k) n)

/-- The components of the comparison at the vertices. -/
theorem stringLimit_π (n : ℕ) (k : L) :
    (stringLimit G).hom.f n ≫ limit.π (cbObj G n) k = (leg G k).app ⦋n⦌ :=
  IsLimit.conePointUniqueUpToIso_hom_comp (stringConeIsLimit G n) (limit.isLimit (cbObj G n)) k

end Limit

section Acyclic
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] HasDerivedCategory.standard
variable {A : Type u} [CommRing A] {L : Type (u + 1)} [Category.{u} L]
  {S : Type (u + 1)} (b : S → L)

private def csl_pts (S : Type (u + 1)) : Type (u + 1) := S

private instance csl_cat (S : Type (u + 1)) : Category.{u} (csl_pts S) where
  Hom a b := ULift.{u} (PLift (a = b))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

private def csl_fam (M : S → ModuleCat.{u + 1} A) : csl_pts S ⥤ ModuleCat.{u + 1} A where
  obj s := M s
  map h := eqToHom (congrArg M h.down.down)
  map_id _ := rfl
  map_comp _ _ := (eqToHom_trans _ _).symm

private def csl_coind : (csl_pts S ⥤ ModuleCat.{u + 1} A) ⥤ L ⥤ ModuleCat.{u + 1} A where
  obj N := coRep b fun s => N.obj s
  map t :=
    { app := fun k => ModuleCat.ofHom
        (X := (coRep b fun _ => _).obj k) (Y := (coRep b fun _ => _).obj k)
        { toFun := fun x s h => (t.app s).hom (x s h)
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private instance csl_coind_additive : (csl_coind (A := A) b).Additive where
  map_add := rfl

private def csl_prod : (csl_pts S ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A where
  obj N := ModuleCat.of A (∀ s, N.obj s)
  map t := ModuleCat.ofHom
        { toFun := fun x s => (t.app s).hom (x s)
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_id _ := rfl
  map_comp _ _ := rfl

private instance csl_prod_additive : (csl_prod (A := A) (S := S)).Additive where
  map_add := rfl

private def csl_cone (N : (csl_pts S ⥤ ModuleCat.{u + 1} A)) : Cone ((csl_coind b).obj N) where
  pt := csl_prod.obj N
  π :=
    { app := fun k => ModuleCat.ofHom (Y := (coRep b fun s => N.obj s).obj k)
        { toFun := fun x s _ => x s
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ _ => rfl }

private def csl_isLimit (N : (csl_pts S ⥤ ModuleCat.{u + 1} A)) : IsLimit (csl_cone b N) where
  lift s := ModuleCat.ofHom (Y := csl_prod.obj N)
    { toFun := fun a t => evₗ (j := b) (M := fun s => N.obj s) t (𝟙 (b t)) ((s.π.app (b t)).hom a)
      map_add' := fun x y => funext fun t =>
        (congrArg (evₗ (j := b) (M := fun s => N.obj s) t (𝟙 (b t)))
          (map_add (s.π.app (b t)).hom x y)).trans (map_add (evₗ (j := b) t (𝟙 (b t))) _ _)
      map_smul' := fun r x => funext fun t =>
        (congrArg (evₗ (j := b) (M := fun s => N.obj s) t (𝟙 (b t)))
          (map_smul (s.π.app (b t)).hom r x)).trans (map_smul (evₗ (j := b) t (𝟙 (b t))) r _) }
  fac s k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun t g => ?_)
    refine Eq.trans ?_ (congrArg (fun z : s.pt ⟶ _ => evₗ (j := b) (M := fun s => N.obj s) t
      (𝟙 (b t)) (z.hom a)) (s.w g)).symm |>.trans ?_
    · rfl
    · exact congrArg (fun h => evₗ (j := b) (M := fun s => N.obj s) t h ((s.π.app k).hom a))
        (Category.comp_id g)
  uniq s m hm := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => funext fun t => ?_)
    exact congrArg (fun z : s.pt ⟶ _ => evₗ (j := b) (M := fun s => N.obj s) t
      (𝟙 (b t)) (z.hom a)) (hm (b t))

private def csl_lim : csl_prod ≅ csl_coind (A := A) b ⋙ lim :=
  NatIso.ofComponents (fun N => (csl_isLimit b N).conePointUniqueUpToIso (limit.isLimit _)) (by
    intro N M t
    refine limit.hom_ext fun k => ?_
    have h (N : (csl_pts S ⥤ ModuleCat.{u + 1} A)) : ((csl_isLimit b N).conePointUniqueUpToIso (limit.isLimit _)).hom ≫
        limit.π _ k = (csl_cone b N).π.app k := IsLimit.conePointUniqueUpToIso_hom_comp _ _ k
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h M)).trans ?_)
    refine Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (limit.map_π ((csl_coind b).map t) k)).trans ?_))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((csl_coind b).map t).app k) (h N)))

private theorem csl_exact {T : ShortComplex (csl_pts S ⥤ ModuleCat.{u + 1} A)} (hT : T.Exact) (s : csl_pts S)
    (x : T.X₂.obj s)
    (hx : (T.g.app s).hom x = 0) : ∃ y, (T.f.app s).hom y = x := by
  let E := (evaluation (csl_pts S) (ModuleCat.{u + 1} A)).obj s
  have : E.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  exact
  (ShortComplex.moduleCat_exact_iff _).mp (hT.map E) x hx

private theorem csl_coind_exact {T : ShortComplex (csl_pts S ⥤ ModuleCat.{u + 1} A)} (hT : T.Exact) :
    (T.map (csl_coind b)).Exact := by
  refine shortComplex_exact_of_pointwise _ fun k x hx => ?_
  have h (s : S) (h : k ⟶ b s) := csl_exact hT s (evₗ (j := b) s h x)
    (congrArg (evₗ (j := b) (M := fun s => T.X₃.obj s) s h) hx)
  choose y hy using h
  exact ⟨y, coRep_ext hy⟩

private theorem csl_prod_exact {T : ShortComplex (csl_pts S ⥤ ModuleCat.{u + 1} A)} (hT : T.Exact) :
    (T.map csl_prod).Exact := by
  refine (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => ?_
  have h (s : S) := csl_exact hT s (x s) (congrFun hx s)
  choose y hy using h
  exact ⟨y, funext hy⟩

private theorem csl_preserves {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] (h : ∀ T : ShortComplex C, T.Exact → (T.map F).Exact) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  ((Functor.exact_tfae F).out 2 4).mp h

/-- A product of coinduced diagrams is acyclic for the limit. -/
theorem coRep_acyclic (M : S → ModuleCat.{u + 1} A) :
    (lim : (L ⥤ ModuleCat.{u + 1} A) ⥤ _).rightAcyclic (coRep b M) := by
  let N : (csl_pts S ⥤ ModuleCat.{u + 1} A) := csl_fam M
  obtain ⟨_, _⟩ := csl_preserves (csl_coind (A := A) b) fun _ => csl_coind_exact b
  obtain ⟨_, _⟩ := csl_preserves (csl_prod (A := A) (S := S)) fun _ => csl_prod_exact
  let P : InjectiveResolution N := InjectiveResolution.of N
  let U := csl_coind (A := A) b
  let e := HomologicalComplex.singleMapHomologicalComplex U (.up ℕ) 0
  have hq : QuasiIso ((U.mapHomologicalComplex (.up ℕ)).map P.ι) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology P.ι U
  let P' : InjectiveResolution (U.obj N) :=
    { cocomplex := (U.mapHomologicalComplex (.up ℕ)).obj P.cocomplex
      injective := fun n => by
        have := P.injective n
        have (s : S) : Injective ((P.cocomplex.X n).obj s) := injective_obj_of_injective _ _
        exact injective_coRep
      ι := e.inv.app N ≫ (U.mapHomologicalComplex (.up ℕ)).map P.ι
      quasiIso := inferInstance }
  refine (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat _ _).mpr fun n hn => ?_
  refine IsZero.of_iso ?_ (P'.isoRightDerivedObj lim n)
  let V := csl_prod (A := A) (S := S)
  have hz : IsZero (((V.mapHomologicalComplex (.up ℕ)).obj P.cocomplex).homology n) := by
    have hq : QuasiIso ((V.mapHomologicalComplex (.up ℕ)).map P.ι) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology P.ι V
    have h0 : IsZero (((V.mapHomologicalComplex (.up ℕ)).obj
        ((CochainComplex.single₀ _).obj N)).homology n) :=
      IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology (.up ℕ) 0 (V.obj N) n hn.ne')
        ((homologyFunctor _ _ n).mapIso
          ((HomologicalComplex.singleMapHomologicalComplex V (.up ℕ) 0).app N))
    exact h0.of_iso (asIso (homologyMap ((V.mapHomologicalComplex (.up ℕ)).map P.ι) n)).symm
  exact hz.of_iso ((homologyFunctor _ _ n).mapIso
    ((NatIso.mapHomologicalComplex (csl_lim (A := A) b) (.up ℕ)).app P.cocomplex)).symm

end Acyclic
end Masullo.ADIV.StringCobar
