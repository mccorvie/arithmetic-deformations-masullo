module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Koszul
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Summation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Presheaf_Imports

/-!
# The continuous Koszul comparison for presheaves of representations

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii). The comparison map from continuous
inhomogeneous cochains to the Koszul complex is natural in the representation. For a presheaf of
representations of a product of procyclic groups we therefore get a quasi-isomorphism between
complexes of presheaves. The coefficients are raised to the large universe and restricted along a
map of rings, as in the period complexes on a site.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite AOmega TopRep PeriodChart

section Natural

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (γ : Fin r → G) {X Y : TopRep.{0} k G}

/-- Paper: BMS Lemma 7.3(ii). The comparison map with the Koszul complex is natural in the
representation. -/
theorem continuousKoszulMap_natural (f : X ⟶ Y)
    (hX : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hY : Continuous fun z : G × Y.V => Y.ρ z.1 z.2) (n : ℕ) (x : C(Fin n → G, X.V))
    (y : C(Fin n → G, Y.V)) (h : ∀ t, y t = f.hom (x t)) (I : Fin n ↪o Fin r) :
    (show (Fin n ↪o Fin r) → Y.V from ((continuousKoszulMap γ Y hY).f n).hom y) I =
      f.hom ((show (Fin n ↪o Fin r) → X.V from ((continuousKoszulMap γ X hX).f n).hom x) I) := by
  have hc := DirectComparison.Inflation.comparison (d := r) (m := 0) (MonoidHom.id G)
    f.hom.toContinuousLinearMap.toLinearMap (fun v z => TopRep.hom_comm_apply f v z) γ γ
    (fun _ => rfl) (fun i hi => absurd i.isLt (by omega)) hX hY n x y h
  exact (DirectComparison.Inflation.values_zero _ _).mp (hc.coord I)

end Natural

section Raise

variable {k : Type} [CommRing k] {A : Type 1} [CommRing A] (a : A →+* k)

/-- Modules over `k` in the large universe, as modules over a ring `A` mapping to `k`. For
`A = LargeRing k` this is `largeMod k`. -/
@[expose] def raiseModules : ModuleCat.{0} k ⥤ ModuleCat.{1} A :=
  ModuleCat.uliftFunctor.{1, 0} k ⋙ ModuleCat.restrictScalars a

instance raiseModules_additive : (raiseModules a).Additive :=
  inferInstanceAs (ModuleCat.uliftFunctor.{1, 0} k ⋙ ModuleCat.restrictScalars a).Additive

instance raiseModules_finiteLimits : PreservesFiniteLimits (raiseModules a) :=
  comp_preservesFiniteLimits _ _

instance raiseModules_finiteColimits : PreservesFiniteColimits (raiseModules a) :=
  comp_preservesFiniteColimits _ _

/-- A map from the raised module applied to every value of a finite family. -/
private def collect {M : ModuleCat.{0} k} {N : ModuleCat.{1} A} (u : (raiseModules a).obj M ⟶ N)
    (ι : Type) : (raiseModules a).obj (ModuleCat.of k (ι → M)) ⟶ ModuleCat.of A (ι → N) :=
  ConcreteCategory.ofHom (C := ModuleCat.{1} A)
    (X := (raiseModules a).obj (ModuleCat.of k (ι → M))) (Y := ModuleCat.of A (ι → N))
    (LinearMap.pi fun i => ((raiseModules a).map
      (ModuleCat.ofHom (LinearMap.proj (R := k) (φ := fun _ => M) i)) ≫ u).hom)

private theorem collect_apply {M : ModuleCat.{0} k} {N : ModuleCat.{1} A}
    (u : (raiseModules a).obj M ⟶ N) (ι : Type) (x : ι → M) (i : ι) :
    (show ι → N from (collect a u ι).hom (ULift.up x)) i = u.hom (ULift.up (x i)) := rfl

private theorem collect_isIso {M : ModuleCat.{0} k} {N : ModuleCat.{1} A}
    (u : (raiseModules a).obj M ⟶ N) (hu : Function.Bijective u.hom) (ι : Type) :
    IsIso (collect a u ι) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg ULift.up (funext fun i => congrArg ULift.down (hu.1 (congrFun h i)))
  · intro y
    choose x hx using fun i => hu.2 ((show ι → N from y) i)
    exact ⟨ULift.up fun i => (x i).down, funext hx⟩

end Raise

section Presheaf

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A]
  (a : A →+* k) (F : Bᵒᵖ ⥤ TopRep.{0} k G)

/-- The presheaf of large modules underlying a presheaf of representations. -/
@[expose] def raisedPresheaf : Bᵒᵖ ⥤ ModuleCat.{1} A where
  obj V := (raiseModules a).obj (ModuleCat.of k (F.obj V).V)
  map i := (raiseModules a).map
    (ModuleCat.ofHom (F.map i).hom.toContinuousLinearMap.toLinearMap)
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up
    (congrArg (fun f => f.hom x.down) (F.map_id V)))
  map_comp i j := ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up
    (congrArg (fun f => f.hom x.down) (F.map_comp i j)))

/-- Restriction of continuous cochains along an arrow, acting on their values. -/
@[expose] def cochainsRestriction
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2) {V W : Bᵒᵖ} (i : V ⟶ W) :
    continuousInhomogeneousCochains (F.obj V) (hF V) ⟶
      continuousInhomogeneousCochains (F.obj W) (hF W) :=
  equivariantPullback (F.obj V) (F.obj W) (hF V) (hF W) (MonoidHom.id G)
    (F.map i).hom.toContinuousLinearMap.toLinearMap continuous_id
    (F.map i).hom.toContinuousLinearMap.continuous (fun t x => TopRep.hom_comm_apply (F.map i) t x)

/-- Restriction of a continuous cochain is restriction of its values. -/
theorem cochainsRestriction_apply
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2) {V W : Bᵒᵖ} (i : V ⟶ W)
    (n : ℕ) (x : C(Fin n → G, (F.obj V).V)) (t : Fin n → G) :
    (show C(Fin n → G, (F.obj W).V) from ((cochainsRestriction F hF i).f n).hom x) t =
      (F.map i).hom (x t) :=
  equivariantPullback_apply _ _ _ _ _ _ _ _ _ n x t

/-- The complexes of continuous inhomogeneous cochains of a presheaf of representations. -/
@[expose] def cochainsPresheaf
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2) :
    Bᵒᵖ ⥤ CochainComplex (ModuleCat.{0} k) ℕ where
  obj V := continuousInhomogeneousCochains (F.obj V) (hF V)
  map i := cochainsRestriction F hF i
  map_id V := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ContinuousMap.ext fun t => (cochainsRestriction_apply F hF (𝟙 V) n x t).trans
      (congrArg (fun f => f.hom ((show C(Fin n → G, (F.obj V).V) from x) t)) (F.map_id V)))
  map_comp i j := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    ContinuousMap.ext fun t => (cochainsRestriction_apply F hF (i ≫ j) n x t).trans
      ((congrArg (fun f => f.hom ((show C(Fin n → G, (F.obj _).V) from x) t))
        (F.map_comp i j)).trans ((cochainsRestriction_apply F hF j n _ t).trans
          (congrArg (F.map j).hom (cochainsRestriction_apply F hF i n x t))).symm))

/-- Paper: BMS Lemma 7.3(ii). The complex of presheaves of continuous inhomogeneous cochains. In
degree `n` its value at `V` consists of the continuous functions from `Gⁿ` to the representation at
`V`. -/
@[expose] def continuousPresheaf
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2) :
    CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ where
  X n := cochainsPresheaf F hF ⋙
    HomologicalComplex.eval _ _ n ⋙ raiseModules a
  d i j :=
    { app := fun V => (raiseModules a).map
        ((continuousInhomogeneousCochains (F.obj V) (hF V)).d i j)
      naturality := fun V W f => by
        refine ((raiseModules a).map_comp _ _).symm.trans
          (Eq.trans ?_ ((raiseModules a).map_comp _ _))
        exact congrArg (raiseModules a).map
          (((cochainsPresheaf F hF).map f).comm i j) }
  shape i j h := NatTrans.ext (funext fun V =>
    (congrArg (raiseModules a).map
      ((continuousInhomogeneousCochains (F.obj V) (hF V)).shape i j h)).trans
        ((raiseModules a).map_zero _ _))
  d_comp_d' i j l _ _ := NatTrans.ext (funext fun V =>
    ((raiseModules a).map_comp _ _).symm.trans ((congrArg (raiseModules a).map
      ((continuousInhomogeneousCochains (F.obj V) (hF V)).d_comp_d i j l)).trans
        ((raiseModules a).map_zero _ _)))

variable (γ : Fin r → G) {P : Bᵒᵖ ⥤ ModuleCat.{1} A} (e : raisedPresheaf a F ≅ P)
  (δ : Fin r → (P ⟶ P))

/-- The condition that the operators `δᵢ` on a presheaf of modules are the operators `γᵢ - 1` of the
presheaf of representations. -/
@[expose] def ActsAs : Prop :=
  ∀ (i : Fin r) (V : Bᵒᵖ) (x : (F.obj V).V),
    ((δ i).app V).hom ((e.hom.app V).hom (ULift.up x)) =
      (e.hom.app V).hom (ULift.up (generatorDiff γ (F.obj V) i x))

/-- The complex of values at `V` of the Koszul complex of presheaves. -/
private def koszulValue (hδ : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (V : Bᵒᵖ) :
    CochainComplex (ModuleCat.{1} A) ℕ :=
  (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj V).mapHomologicalComplex _).obj (koszulPresheaf P δ hδ)

private theorem collect_d (h : ActsAs a F γ e δ) (V : Bᵒᵖ) (n : ℕ)
    (x : (Fin n ↪o Fin r) → (F.obj V).V) :
    koszulDifferential (fun j => ((δ j).app V).hom) n
        ((collect a (e.hom.app V) (Fin n ↪o Fin r)).hom (ULift.up x)) =
      (collect a (e.hom.app V) (Fin (n + 1) ↪o Fin r)).hom
        (ULift.up (differential (generatorDiff γ (F.obj V)) n x)) := by
  funext I
  refine (koszulDifferential_apply _ n _ I).trans ?_
  let u : (F.obj V).V →+ P.obj V :=
    { toFun := fun y => (e.hom.app V).hom (ULift.up y)
      map_zero' := map_zero (e.hom.app V).hom
      map_add' := fun y z => map_add (e.hom.app V).hom (ULift.up y) (ULift.up z) }
  refine Eq.trans ?_ (congrArg u (show _ = differential (generatorDiff γ (F.obj V)) n x I from by
    simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]; rfl))
  refine Eq.trans ?_ (map_sum u (fun j : Fin (n + 1) => ((-1 : ℤ) ^ j.val) •
    generatorDiff γ (F.obj V) (I j) (x (j.succAboveOrderEmb.trans I))) Finset.univ).symm
  exact Finset.sum_congr rfl fun j _ => ((map_zsmul u _ _).trans
    (congrArg (((-1 : ℤ) ^ j.val) • ·) (h (I j) V _).symm)).symm

/-- The raised Koszul complex of the representation at `V` is the value of the Koszul complex. -/
private def collectMap (hδ : ∀ i j, δ i ≫ δ j = δ j ≫ δ i)
    (h : ActsAs a F γ e δ) (V : Bᵒᵖ) :
    ((raiseModules a).mapHomologicalComplex _).obj
      (koszul (generatorDiff γ (F.obj V)) (generatorDiff_commute γ (F.obj V))) ⟶
        koszulValue δ hδ V :=
  CochainComplex.ofHom (fun n => collect a (e.hom.app V) (Fin n ↪o Fin r)) fun n => by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h₁ : (koszulValue δ hδ V).d n (n + 1) =
        ModuleCat.ofHom (koszulDifferential (fun j => ((δ j).app V).hom) n) :=
      congrArg (fun f : (koszulPresheaf P δ hδ).X n ⟶ (koszulPresheaf P δ hδ).X (n + 1) => f.app V)
        (CochainComplex.of_d _ _ n)
    have h₂ : (koszul (generatorDiff γ (F.obj V)) (generatorDiff_commute γ (F.obj V))).d n (n + 1) =
        ModuleCat.ofHom (differential (generatorDiff γ (F.obj V)) n) :=
      CochainComplex.of_d (fun i => ModuleCat.of k ((Fin i ↪o Fin r) → (F.obj V).V))
        (fun i => ModuleCat.ofHom (differential (generatorDiff γ (F.obj V)) i)) n
    have h₃ := collect_d a F γ e δ h V n x.down
    refine Eq.symm ((congrArg (fun f => f.hom
      ((collect a (e.hom.app V) (Fin n ↪o Fin r)).hom x)) h₁).trans (h₃.trans ?_))
    exact congrArg (fun f => (collect a (e.hom.app V) (Fin (n + 1) ↪o Fin r)).hom
      (((raiseModules a).map f).hom x)) h₂.symm

private theorem collectMap_isIso (hδ : ∀ i j, δ i ≫ δ j = δ j ≫ δ i)
    (h : ActsAs a F γ e δ) (V : Bᵒᵖ) :
    IsIso (collectMap a F γ e δ hδ h V) := by
  have (n : ℕ) : IsIso ((collectMap a F γ e δ hδ h V).f n) :=
    collect_isIso a (e.hom.app V) (ConcreteCategory.bijective_of_isIso (e.hom.app V)) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The comparison map at `V`. -/
private def comparisonAt
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2)
    (hδ : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (h : ActsAs a F γ e δ) (V : Bᵒᵖ) :
    ((raiseModules a).mapHomologicalComplex _).obj
      (continuousInhomogeneousCochains (F.obj V) (hF V)) ⟶ koszulValue δ hδ V :=
  ((raiseModules a).mapHomologicalComplex _).map (continuousKoszulMap γ (F.obj V) (hF V)) ≫
    collectMap a F γ e δ hδ h V

/-- Paper: BMS Lemma 7.3(ii). The comparison map from the complex of presheaves of continuous
cochains to the Koszul complex, for operators `δᵢ` corresponding to `γᵢ - 1`. -/
def presheafComparison
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2)
    (hδ : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (h : ActsAs a F γ e δ) :
    continuousPresheaf a F hF ⟶ koszulPresheaf P δ hδ where
  f n :=
    { app := fun V => (comparisonAt a F γ e δ hF hδ h V).f n
      naturality := fun V W i => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun I => ?_)
        have hn := continuousKoszulMap_natural γ (F.map i) (hF V) (hF W) n x.down _
          (cochainsRestriction_apply F hF i n x.down) I
        exact (congrArg (fun y => (e.hom.app W).hom (ULift.up y)) hn).trans
          (ConcreteCategory.congr_hom (e.hom.naturality i) (ULift.up _)) }
  comm' i j _ := NatTrans.ext (funext fun V => (comparisonAt a F γ e δ hF hδ h V).comm i j)

/-- The value at `V` of the comparison map is the comparison map for the representation at `V`. -/
theorem presheafComparison_apply
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2)
    (hδ : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (h : ActsAs a F γ e δ) (V : Bᵒᵖ) (n : ℕ)
    (x : C(Fin n → G, (F.obj V).V)) (I : Fin n ↪o Fin r) :
    (show (Fin n ↪o Fin r) → P.obj V from
      (((presheafComparison a F γ e δ hF hδ h).f n).app V).hom (ULift.up x)) I =
      (e.hom.app V).hom (ULift.up ((show (Fin n ↪o Fin r) → (F.obj V).V from
        ((continuousKoszulMap γ (F.obj V) (hF V)).f n).hom x) I)) := by rfl

/-- Paper: BMS Lemma 7.3(ii). For a product of procyclic groups, and representations which are
limits of discrete groups killed by powers of `p`, the comparison map is a quasi-isomorphism of
complexes of presheaves. -/
theorem presheafComparison_quasiIso [CompactSpace G] {p : ℕ}
    (hF : ∀ V, Continuous fun z : G × (F.obj V).V => (F.obj V).ρ z.1 z.2)
    (hδ : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (h : ActsAs a F γ e δ)
    (S : ProcyclicBasis p γ) (L : ∀ V, DiscreteLimit p (F.obj V).V) :
    QuasiIso (presheafComparison a F γ e δ hF hδ h) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun V => ?_
  have h₁ := continuousKoszulMap_quasiIso (F.obj V) (hF V) S (L V)
  have h₂ := collectMap_isIso a F γ e δ hδ h V
  have h₃ : QuasiIso (comparisonAt a F γ e δ hF hδ h V) := by
    unfold comparisonAt; infer_instance
  exact h₃

end Presheaf

end Masullo.Foundations.PrismaticSite.LocalizedTower
