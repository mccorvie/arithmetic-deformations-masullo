module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Etale
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Strings
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Enlargement
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Filtered

/-!
# The étale rings modulo the regular pair

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). The étale rings on the chart diagram are
regular for the pair `(b, p)`, where `b` generates `I`. On string cochains the map from the
factorial rings to the étale rings is an isomorphism on the derived fibre, since enlarging the
generating set changes the alternating cochains modulo `(b, p)` by a quasi-isomorphism.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "L" => ℭ × SimplexCategory
local notation "π" => Chart.toAffineEtale f
local notation "R" => rings f N k
local notation "E" => etaleRings f N k
local notation "W" => projectionLift A
local notation "Md" => algebraModule A
local notation "b" => UncompletedSiteCompletion.generator N
local notation "ϖ" => ((Subtype.val p : ℕ) : A)
local notation "Fib" => fibre b ϖ

/-- The underlying modules of the étale rings, in the universe of the string cochains. -/
@[expose] def etaleModules : L ⥤ ModuleCat.{u+1} A := E ⋙ Md ⋙ W

/-- The map from the factorial limits to the étale rings, on underlying modules. -/
@[expose] def etaleModuleUnit : origDiagram f N k ⟶ etaleModules f N k :=
  Functor.whiskerRight (underlying f N k).inv W ≫ Functor.whiskerRight (etaleUnit f N k) (Md ⋙ W)

theorem etaleModuleUnit_apply (i : L) (x : (R).obj i) :
    ((etaleModuleUnit f N k).app i).hom (ULift.up (((underlying f N k).hom.app i).hom x)) =
      ULift.up (((etaleUnit f N k).app i).hom x) := by
  have h := ConcreteCategory.congr_hom ((underlying f N k).hom_inv_id_app i) x
  exact congrArg (fun y : (R).obj i => ULift.up (((etaleUnit f N k).app i).hom y)) h

section Stage
variable [Smooth f] (U : X.AffineEtale)

local notation "𝒥" => GeneratingSet.toChart (f := f) U
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat A)
local notation "C" => Functor.obj Functor.curry R
local notation "target" => Functor.obj (etalePresheaf f N k) (op U) ⋙ Md

private def stage : GeneratingSet f U ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  𝒥 ⋙ C ⋙ (Functor.whiskeringRight _ _ _).obj (Md ⋙ Fib) ⋙ Alt

private def toTarget (V : GeneratingSet f U) :
    (stage f N k p U).obj V ⟶ (Alt).obj ((target) ⋙ Fib) :=
  (Alt).map (Functor.whiskerRight ((etalePresheafUnit f N k).app ((𝒥).obj V)) (Md ⋙ Fib))

include J in
private theorem stage_quasiIso {V V' : GeneratingSet f U} (g : V ⟶ V') :
    QuasiIso ((stage f N k p U).map g) := by
  let e (V₀ : GeneratingSet f U) : (completedLevels f N k).obj ((𝒥).obj V₀) ⋙ Fib ≅
      (C).obj ((𝒥).obj V₀) ⋙ Md ⋙ Fib :=
    NatIso.ofComponents (fun a => (Fib).mapIso ((underlying f N k).symm.app ((𝒥).obj V₀, a)))
      (fun {a a'} θ => by
        refine ((Fib).map_comp _ _).symm.trans (Eq.trans ?_ ((Fib).map_comp _ _))
        exact congrArg (Fib).map ((underlying f N k).inv.naturality
          (show ((𝒥).obj V₀, a) ⟶ ((𝒥).obj V₀, a') from (𝟙 _, θ))))
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((Alt).mapIso (e V)) ((Alt).mapIso (e V')) ?_)).mp (enlargement_fibre f N k p J U g)
  refine ((Alt).map_comp _ _).symm.trans (Eq.trans ?_ ((Alt).map_comp _ _))
  refine congrArg (Alt).map (NatTrans.ext (funext fun a => ?_))
  refine ((Fib).map_comp _ _).symm.trans (Eq.trans ?_ ((Fib).map_comp _ _))
  exact congrArg (Fib).map ((underlying f N k).inv.naturality
    (show ((𝒥).obj V, a) ⟶ ((𝒥).obj V', a) from ((𝒥).map g, 𝟙 _))).symm

private theorem unit_linear (V : GeneratingSet f U) (a : SimplexCategory)
    (x y z : (R).obj ((𝒥).obj V, a)) :
    (((etalePresheafUnit f N k).app ((𝒥).obj V)).app a).hom (x - (ϖ • y + b • z)) =
      (((etalePresheafUnit f N k).app ((𝒥).obj V)).app a).hom x -
        (ϖ • (((etalePresheafUnit f N k).app ((𝒥).obj V)).app a).hom y +
          b • (((etalePresheafUnit f N k).app ((𝒥).obj V)).app a).hom z) := by
  rw [map_sub, map_add, map_smul, map_smul]

include J in
private theorem target_quasiIso (V : GeneratingSet f U) : QuasiIso (toTarget f N k p U V) := by
  refine filtered_quasiIso (stage f N k p U) _ (toTarget f N k p U) (fun {V₀ V₁} g => ?_)
    (fun g => stage_quasiIso f N k p J U g) ?_ ?_ V
  · refine ((Alt).map_comp _ _).symm.trans (congrArg (Alt).map ?_)
    refine NatTrans.ext (funext fun a => ?_)
    exact ((Md ⋙ Fib).map_comp _ _).symm.trans
      (congrArg (Md ⋙ Fib).map (etale_enlarge f N k U a g))
  · intro n V₀ y
    obtain ⟨y, rfl⟩ := toFibre_surjective b ϖ ((Md).obj
      (((etalePresheaf f N k).obj (op U)).obj ⦋n⦌)) y
    obtain ⟨V₁, g, x, hx⟩ := etale_lift f N k U ⦋n⦌ V₀ y
    refine ⟨V₁, g, toFibre b ϖ ((Md).obj ((R).obj ((𝒥).obj V₁, ⦋n⦌))) x, ?_⟩
    exact (toFibre_natural b ϖ ((Md).map
      (((etalePresheafUnit f N k).app ((𝒥).obj V₁)).app ⦋n⦌)) x).trans (congrArg _ hx)
  · intro n V₀ x hx
    obtain ⟨x, rfl⟩ := toFibre_surjective b ϖ ((Md).obj ((R).obj ((𝒥).obj V₀, ⦋n⦌))) x
    obtain ⟨y, z, h⟩ := (toFibre_zero b ϖ ((Md).obj
      (((etalePresheaf f N k).obj (op U)).obj ⦋n⦌)) _).mp
        ((toFibre_natural b ϖ ((Md).map
          (((etalePresheafUnit f N k).app ((𝒥).obj V₀)).app ⦋n⦌)) x).symm.trans hx)
    obtain ⟨V₁, g₁, y, rfl⟩ := etale_lift f N k U ⦋n⦌ V₀ y
    obtain ⟨V₂, g₂, z, rfl⟩ := etale_lift f N k U ⦋n⦌ V₁ z
    let t {V V' : GeneratingSet f U} (g : V ⟶ V') :
        (R).obj ((𝒥).obj V, ⦋n⦌) ⟶ (R).obj ((𝒥).obj V', ⦋n⦌) := ((C).map ((𝒥).map g)).app ⦋n⦌
    have ht {V V' : GeneratingSet f U} (g : V ⟶ V') (x) :=
      ConcreteCategory.congr_hom (etale_enlarge f N k U ⦋n⦌ g) x
    obtain ⟨V₃, g₃, hz⟩ := etale_zero f N k U ⦋n⦌ V₂
      ((t (g₁ ≫ g₂)).hom x - (ϖ • (t g₂).hom y + b • z)) (by
        rw [unit_linear, sub_eq_zero]
        exact (ht (g₁ ≫ g₂) x).trans (h.trans (congrArg (ϖ • · + b • _) (ht g₂ y).symm)))
    refine ⟨V₃, (g₁ ≫ g₂) ≫ g₃, ?_⟩
    rw [Functor.map_comp]
    have h₁ : ((Fib).map ((Md).map (t (g₁ ≫ g₂)))).hom (toFibre b ϖ _ x) =
        toFibre b ϖ ((Md).obj ((R).obj ((𝒥).obj V₂, ⦋n⦌))) ((t (g₁ ≫ g₂)).hom x) :=
      toFibre_natural b ϖ ((Md).map (t (g₁ ≫ g₂))) x
    have h₂ : ((Fib).map ((Md).map (t g₃))).hom (toFibre b ϖ
        ((Md).obj ((R).obj ((𝒥).obj V₂, ⦋n⦌))) ((t (g₁ ≫ g₂)).hom x)) =
        toFibre b ϖ ((Md).obj ((R).obj ((𝒥).obj V₃, ⦋n⦌))) ((t g₃).hom ((t (g₁ ≫ g₂)).hom x)) :=
      toFibre_natural b ϖ ((Md).map (t g₃)) _
    refine (congrArg ((Fib).map ((Md).map (t g₃))).hom h₁).trans (h₂.trans ?_)
    refine (toFibre_zero b ϖ _ _).mpr ⟨(t g₃).hom ((t g₂).hom y), (t g₃).hom z, ?_⟩
    have hz' : (t g₃).hom ((t (g₁ ≫ g₂)).hom x) - (t g₃).hom (ϖ • (t g₂).hom y + b • z) = 0 :=
      (map_sub (t g₃).hom _ _).symm.trans hz
    refine (sub_eq_zero.mp hz').trans ?_
    rw [map_add, map_smul, map_smul]
    rfl

end Stage

variable [Smooth f]

include J in
/-- The étale rings are regular for the pair `(b, p)`. -/
theorem etale_regular (i : L) : JointRegular b ϖ ((etaleModules f N k).obj i) := by
  obtain ⟨⟨U, V, hV⟩, a⟩ := i
  let V₀ : GeneratingSet f U := ⟨V, hV⟩
  let 𝒱 := GeneratingSet.toChart (f := f) U
  let u (V : GeneratingSet f U) := ((etalePresheafUnit f N k).app ((𝒱).obj V)).app a
  have hc (V) : JointRegular b ϖ ((Md).obj ((R).obj ((𝒱).obj V, a))) :=
    jointRegular_of_iso ((underlying f N k).app ((𝒱).obj V, a))
      (levels_regular f N k p J ((𝒱).obj V) a)
  have ht {V V' : GeneratingSet f U} (g : V ⟶ V') (x) :=
    ConcreteCategory.congr_hom (etale_enlarge f N k U a g) x
  constructor
  · refine or_iff_not_imp_left.mpr fun hb => isSMulRegular_iff_right_eq_zero_of_smul.mpr ?_
    rintro ⟨x⟩ hx
    obtain ⟨V₁, g, x, rfl⟩ := etale_lift f N k U a V₀ x
    have hx' : (u V₁).hom (b • x) = 0 := (map_smul (u V₁).hom b x).trans (congrArg ULift.down hx)
    obtain ⟨V₂, h, hz⟩ := etale_zero f N k U a V₁ _ hx'
    rw [map_smul] at hz
    have h0 := isSMulRegular_iff_right_eq_zero_of_smul.mp ((hc V₂).first.resolve_left hb) _ hz
    exact congrArg ULift.up ((ht h x).symm.trans
      ((congrArg (u V₂).hom h0).trans (map_zero (u V₂).hom)))
  · rintro ⟨y⟩ ⟨z⟩ h
    obtain ⟨V₁, g₁, y, rfl⟩ := etale_lift f N k U a V₀ y
    obtain ⟨V₂, g₂, z, rfl⟩ := etale_lift f N k U a V₁ z
    let t {V V' : GeneratingSet f U} (g : V ⟶ V') :
        (R).obj ((𝒱).obj V, a) ⟶ (R).obj ((𝒱).obj V', a) :=
      ((Functor.curry.obj R).map ((𝒱).map g)).app a
    have h' : (u V₂).hom (ϖ • (t g₂).hom y - b • z) = 0 := by
      rw [map_sub, map_smul, map_smul, sub_eq_zero]
      exact (congrArg (ϖ • ·) (ht g₂ y)).trans (congrArg ULift.down h)
    obtain ⟨V₃, g₃, hz⟩ := etale_zero f N k U a V₂ _ h'
    rw [map_sub, map_smul, map_smul, sub_eq_zero] at hz
    obtain ⟨w, hw⟩ := (hc V₃).second _ _ hz
    refine ⟨ULift.up ((u V₃).hom w), congrArg ULift.up ?_⟩
    refine (ht g₂ y).symm.trans ((ht g₃ _).symm.trans ((congrArg (u V₃).hom hw).trans ?_))
    exact map_smul (u V₃).hom b w

include J in
private theorem chart_quasiIso (c : ℭ) :
    QuasiIso ((alternatingCofaceMapComplex _).map
      ((Functor.curry.map (Functor.whiskerRight (etaleModuleUnit f N k) Fib)).app c)) := by
  obtain ⟨U, V, hV⟩ := c
  let V₀ : GeneratingSet f U := ⟨V, hV⟩
  let c : ℭ := ⟨U, V, hV⟩
  let m : (completedLevels f N k).obj c ⟶ (etalePresheaf f N k).obj (op U) ⋙ Md :=
    { app := fun a => (underlying f N k).inv.app (c, a) ≫
        (Md).map (((etalePresheafUnit f N k).app c).app a)
      naturality := fun a a' θ => by
        have h := (underlying f N k).inv.naturality (show (c, a) ⟶ (c, a') from (𝟙 _, θ))
        have h' := ((etalePresheafUnit f N k).app c).naturality θ
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (_ ≫ ·) ?_
        exact ((Md).map_comp _ _).symm.trans ((congrArg (Md).map h').trans ((Md).map_comp _ _)) }
  have hm : QuasiIso ((alternatingCofaceMapComplex _).map (Functor.whiskerRight m Fib)) := by
    have hq := target_quasiIso f N k p J U V₀
    let e : (completedLevels f N k).obj c ⋙ Fib ≅ (Functor.curry.obj R).obj c ⋙ Md ⋙ Fib :=
      NatIso.ofComponents (fun a => (Fib).mapIso ((underlying f N k).symm.app (c, a)))
        (fun {a a'} θ => by
          refine ((Fib).map_comp _ _).symm.trans (Eq.trans ?_ ((Fib).map_comp _ _))
          exact congrArg (Fib).map ((underlying f N k).inv.naturality
            (show (c, a) ⟶ (c, a') from (𝟙 _, θ))))
    let g := Functor.whiskerRight ((etalePresheafUnit f N k).app c) (Md ⋙ Fib)
    have he : Functor.whiskerRight m Fib = e.hom ≫ g :=
      NatTrans.ext (funext fun a => (Fib).map_comp _ _)
    let T := alternatingCofaceMapComplex (ModuleCat.{u} A)
    have hT : T.map (Functor.whiskerRight m Fib) = T.map e.hom ≫ T.map g :=
      (congrArg T.map he).trans (T.map_comp e.hom g)
    exact (congrArg (fun g => QuasiIso g) hT).mpr
      ((quasiIso_iff_comp_left (T.map e.hom) (T.map g)).mpr hq)
  let F₁ := (Functor.curry.obj (etaleModules f N k ⋙ Fib)).obj c
  let F₂ := (((etalePresheaf f N k).obj (op U) ⋙ Md) ⋙ W) ⋙ Fib
  let e : F₁ ≅ F₂ := NatIso.ofComponents (fun _ => Iso.refl _) (fun {a a'} θ =>
    (Category.comp_id _).trans ((congrArg (Md ⋙ W ⋙ Fib).map
      (etaleRings_simplex f N k c θ)).trans (Category.id_comp _).symm))
  let t : (Functor.curry.obj (origDiagram f N k ⋙ Fib)).obj c ⟶ F₁ :=
    (Functor.curry.map (Functor.whiskerRight (etaleModuleUnit f N k) Fib)).app c
  have he : t ≫ e.hom = Functor.whiskerRight (Functor.whiskerRight m W) Fib :=
    NatTrans.ext (funext fun a => (Category.comp_id _).trans
      (congrArg (Fib).map ((W).map_comp _ _).symm))
  let T := alternatingCofaceMapComplex (ModuleCat.{u+1} A)
  have hT : T.map t ≫ T.map e.hom =
      T.map (Functor.whiskerRight (Functor.whiskerRight m W) Fib) :=
    (T.map_comp t e.hom).symm.trans (congrArg T.map he)
  refine (quasiIso_iff_comp_right (T.map t) (T.map e.hom)).mp ?_
  exact (congrArg (fun g => QuasiIso g) hT).mpr (fibre_raise b ϖ m hm)

include J in
/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). On string cochains, the map from the
factorial rings to the étale rings is an isomorphism on the derived fibre. -/
theorem etaleModuleUnit_closed :
    ClosedFibreIso b ϖ ((stringTotal A).map (stringMap (etaleModuleUnit f N k))) :=
  stringMap_closed _ (orig_regular f N k p J) (etale_regular f N k p J)
    (chart_quasiIso f N k p J)

end Masullo.ADIV.CompletedSiteAlgebras
