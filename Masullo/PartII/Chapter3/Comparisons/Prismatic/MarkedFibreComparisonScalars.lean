module

public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Masullo.ForMathlib.CategoryTheory.Limits.Roos.Compare
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Homology.Linear
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Derived reduction on regular cochains in both module universes

Complete, Theorem II.3.8.2.1, p. 208. The two-term quotient calculation in
Classical.DiagonalFibre.Principal, with independent module universe and the
zero ideal included. The map in both cases is the derived comparison itself.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre

open CategoryTheory HomologicalComplex
open CochainComplex.DerivedExtensionScalars
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard
universe u v

section Principal
variable {S : Type u} [CommRing S] (I : Ideal S) (d : S)
local notation "qI" => Ideal.Quotient.mk I
local notation "extI" => Functor.mapHomologicalComplex (ModuleCat.extendScalars qI) (ComplexShape.up ℤ)
local notation "resI" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars qI) (ComplexShape.up ℤ)
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj qI)

private theorem unit_exact (hI : I = Ideal.span {d}) (M : ModuleCat.{max u v} S) :
    Function.Exact (fun x : M => d • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  let e : ((ModuleCat.extendScalars qI ⋙ ModuleCat.restrictScalars qI).obj M) ≃ₗ[S]
      (M ⧸ (I • (⊤ : Submodule S M))) :=
    TensorProduct.quotTensorEquivQuotSMul M I
  have he (x : M) : e ((η).app M x) = Submodule.Quotient.mk x :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul I x
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, hI,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def reductionUnit (K : CochainComplex (ModuleCat.{max u v} S) ℤ) :
    K ⟶ (resI).obj ((extI).obj K) where
  f i := (η).app (K.X i)
  comm' i j _ := ((η).naturality (K.d i j)).symm

private theorem reduction_shortExact (hI : I = Ideal.span {d})
    (K : CochainComplex (ModuleCat.{max u v} S) ℤ) (hK : ∀ i, IsSMulRegular (K.X i) d) :
    ∃ w : (d • 𝟙 K) ≫ reductionUnit I K = 0,
      (ShortComplex.mk (d • 𝟙 K) (reductionUnit I K) w).ShortExact := by
  have w : (d • 𝟙 K) ≫ reductionUnit I K = 0 := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((unit_exact I d hI (K.X i)).1 _).mpr ⟨x, rfl⟩
  refine ⟨w, shortExact_of_degreewise_shortExact _ ?_⟩
  intro i
  obtain ⟨hex, hs⟩ := unit_exact I d hI (K.X i)
  exact ModuleCat.shortComplex_shortExact _ hex (hK i) hs

/-- A quasi-isomorphism between complexes of d-regular modules stays a
quasi-isomorphism modulo d. Compare the two multiplication triangles after
restriction to S, which detects quasi-isomorphisms. -/
private theorem quasiIso_extendScalars_of_regular (hI : I = Ideal.span {d})
    {P K : CochainComplex (ModuleCat.{max u v} S) ℤ} (f : P ⟶ K) [QuasiIso f]
    (hP : ∀ i, IsSMulRegular (P.X i) d) (hK : ∀ i, IsSMulRegular (K.X i) d) :
    QuasiIso ((extI).map f) := by
  obtain ⟨wP, sP⟩ := reduction_shortExact I d hI P hP
  obtain ⟨wK, sK⟩ := reduction_shortExact I d hI K hK
  let a : ShortComplex.mk _ _ wP ⟶ ShortComplex.mk _ _ wK :=
    { τ₁ := f
      τ₂ := f
      τ₃ := (resI).map ((extI).map f)
      comm₁₂ := by
        change f ≫ (d • 𝟙 K) = (d • 𝟙 P) ≫ f
        rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
      comm₂₃ := by
        ext i : 1
        exact ((η).naturality (f.f i)).symm }
  have hf : IsIso (DerivedCategory.Q.map f) := inferInstance
  apply (quasiIso_map_iff_of_preservesHomology _ (ModuleCat.restrictScalars qI)).mp
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    (Pretriangulated.isIso₃_of_isIso₁₂ (DerivedCategory.triangleOfSES.map sP sK a)
      (DerivedCategory.triangleOfSES_distinguished sP)
      (DerivedCategory.triangleOfSES_distinguished sK) hf hf)

end Principal

variable {S : Type u} [CommRing S] (H : Ideal S)
local notation "q" => Ideal.Quotient.mk H

/-- The canonical comparison is invertible on a complex of regular terms.
For a zero ideal extension of scalars is already exact. -/
theorem comparison_regular (K : CochainComplex (ModuleCat.{max u v} S) ℤ)
    (hr : H = ⊥ ∨ ∃ d : S, IsLeftRegular d ∧ H = Ideal.span {d} ∧
      ∀ n, IsSMulRegular (K.X n) d) :
    IsIso ((totalDerivedExtensionScalars.{u,u,v} q).comparison.app K) := by
  let L := totalDerivedExtensionScalars.{u,u,v} q
  obtain ⟨P, f, hP, hflat, hf, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,v} K
  have : (ModuleCat.extendScalars.{u,u,max u v} q).Additive :=
    (ModuleCat.extendRestrictScalarsAdj q).left_adjoint_additive
  have hq : QuasiIso (((ModuleCat.extendScalars q).mapHomologicalComplex _).map f) := by
    rcases hr with hb | ⟨d, hd, h, hK⟩
    · have he : Function.Bijective q :=
        ⟨(injective_iff_map_eq_zero _).mpr (fun _ hx => by
          simpa only [hb, Ideal.mem_bot] using Ideal.Quotient.eq_zero_iff_mem.mp hx),
          Ideal.Quotient.mk_surjective⟩
      have : (ModuleCat.restrictScalars.{max u v,u,u} q).IsEquivalence :=
        ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.ofBijective _ he)
      have : (ModuleCat.extendScalars.{u,u,max u v} q).IsEquivalence :=
        (ModuleCat.extendRestrictScalarsAdj q).isEquivalence_left_of_isEquivalence_right
      exact quasiIso_map_of_preservesHomology f (ModuleCat.extendScalars q)
    · have hreg (i : ℤ) : IsSMulRegular (P.X i) d :=
        let := hflat i
        Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp hd)
      exact quasiIso_extendScalars_of_regular H d h f hreg hK
  have : IsIso (L.comparison.app P) := L.comparison_isIso_of_kFlat P hP
  have : IsIso ((extensionOfScalarsComplexGeneral.{u,v,u} q).map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f) :=
    L.functor.map_isIso (DerivedCategory.Q.map f)
  have : IsIso ((DerivedCategory.Q ⋙ L.functor).map f ≫ L.comparison.app K) := by
    rw [L.comparison.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L.functor).map f) _

section Products

open Masullo.Roos

variable {I : Type u} [SmallCategory I] (V : I ⥤ ModuleCat.{u} S)
local notation "E" => ModuleCat.extendScalars q
local notation "adj" => ModuleCat.extendRestrictScalarsAdj q
local notation "C" => complexFunctor
local notation "emb" => ComplexShape.embeddingUpNat

private instance scalarAdditive : (ModuleCat.extendScalars.{u,u,u} q).Additive :=
  (adj).left_adjoint_additive

private def reduceDegree (n : ℕ) :
    ((C).obj V).X n ⟶ (ModuleCat.restrictScalars.{u,u,u} q).obj (((C).obj (V ⋙ E)).X n) :=
  ((C).map (Functor.whiskerLeft V (adj).unit)).f n

private theorem reduce_comm (n : ℕ) :
    ((C).obj V).d n (n + 1) ≫ reduceDegree H V (n + 1) =
      reduceDegree H V n ≫ (ModuleCat.restrictScalars.{u,u,u} q).map
        (((C).obj (V ⋙ E)).d n (n + 1)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a := Functor.whiskerLeft V (adj).unit
  refine (ConcreteCategory.congr_hom (((C).map a).comm n (n + 1)).symm x).trans ?_
  funext σ
  exact (dₗ_apply (V ⋙ E ⋙ ModuleCat.restrictScalars q) n (reduceDegree H V n x) σ).trans
    (dₗ_apply (V ⋙ E) n (reduceDegree H V n x) σ).symm

/-- Send a tensor to the family of its images at the last vertices of the strings. -/
def reduceProducts :
    ((ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (.up ℕ)).obj ((C).obj V) ⟶
      (C).obj (V ⋙ E) where
  f n := ((adj).homEquiv _ _).symm (reduceDegree H V n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} q
    exact (a.homEquiv_naturality_right_symm (reduceDegree H V i)
      (((C).obj (V ⋙ E)).d i (i+1))).symm.trans
      ((congrArg (a.homEquiv _ _).symm (reduce_comm H V i).symm).trans
        (a.homEquiv_naturality_left_symm (((C).obj V).d i (i+1)) (reduceDegree H V (i+1))))

/-- Coordinatewise reduction commutes with the Roos map. -/
theorem reduceProducts_natural {V W : I ⥤ ModuleCat.{u} S} (φ : V ⟶ W) :
    ((ModuleCat.extendScalars.{u,u,u} q).mapHomologicalComplex (.up ℕ)).map ((C).map φ) ≫
      reduceProducts H W = reduceProducts H V ≫ (C).map (Functor.whiskerRight φ (E)) := by
  apply HomologicalComplex.hom_ext
  intro n
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} q
  let f := ((C).map φ).f n
  let g := ((C).map (Functor.whiskerRight φ (E))).f n
  refine (a.homEquiv_naturality_left_symm f (reduceDegree H W n)).symm.trans
    ((congrArg (a.homEquiv _ _).symm ?_).trans
      (a.homEquiv_naturality_right_symm (reduceDegree H V n) g))
  exact ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ =>
    ConcreteCategory.congr_hom (a.unit.naturality (φ.app (σ.obj (Fin.last n)))) (x σ))

private theorem adjoint_iso (t : S) (ht : H = Ideal.span {t})
    {X : ModuleCat.{u} S} {Y : ModuleCat.{u} (S ⧸ H)}
    (p : X ⟶ (ModuleCat.restrictScalars.{u,u,u} q).obj Y)
    (hp : Function.Exact (fun x : X => t • x) p) (hs : Function.Surjective p) :
    IsIso (((adj).homEquiv X Y).symm p) := by
  let a := ModuleCat.extendRestrictScalarsAdj.{u,u,u} q
  let g := (a.homEquiv X Y).symm p
  have e : a.unit.app X ≫ (ModuleCat.restrictScalars.{u,u,u} q).map g = p :=
    (a.homEquiv_unit X Y g).symm.trans ((a.homEquiv X Y).apply_symm_apply p)
  have he (x : X) : g (a.unit.app X x) = p x := ConcreteCategory.congr_hom e x
  obtain ⟨hex, hsur⟩ := unit_exact.{u,0} H t ht X
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y h
    obtain ⟨v, rfl⟩ := hsur x
    obtain ⟨w, rfl⟩ := hsur y
    have hz : p (v - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (he v).symm.trans (h.trans (he w))
    have hu := (hex (v - w)).mpr ((hp _).mp hz)
    rwa [map_sub, sub_eq_zero] at hu
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨a.unit.app X x, he x⟩

/-- A principal quotient commutes with products, including for generator zero. -/
theorem reduceProducts_isIso (h : ∃ d : S, H = Ideal.span {d}) :
    IsIso (reduceProducts H V) := by
  obtain ⟨d, hd⟩ := h
  have hi (n : ℕ) : IsIso ((reduceProducts H V).f n) := by
    refine adjoint_iso H d hd (reduceDegree H V n) ?_ ?_
    · intro x
      constructor
      · intro hx
        have hσ (σ : Fin (n + 1) ⥤ I) :=
          (unit_exact.{u,0} H d hd (V.obj (σ.obj (Fin.last n)))).1 (x σ)
        choose y hy using fun σ => (hσ σ).mp (congrFun hx σ)
        exact ⟨y, funext hy⟩
      · rintro ⟨y, rfl⟩
        exact funext fun σ => ((unit_exact.{u,0} H d hd
          (V.obj (σ.obj (Fin.last n)))).1 _).mpr ⟨y σ, rfl⟩
    · intro z
      choose x hx using fun σ : Fin (n + 1) ⥤ I =>
        (unit_exact.{u,0} H d hd (V.obj (σ.obj (Fin.last n)))).2 (z σ)
      exact ⟨x, funext hx⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Regularity passes to each product and to the extension by zero. -/
theorem cochains_regular (d : S) (h : ∀ i, IsSMulRegular (V.obj i) d) (n : ℤ) :
    IsSMulRegular ((((C).obj V).extend emb).X n) d := by
  rcases lt_or_ge n 0 with hn | hn
  · have : Subsingleton ((((C).obj V).extend emb).X n) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_extend_X_neg _ n hn)
    exact fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  apply ((((C).obj V).extendXIso emb (i := k) rfl).toLinearEquiv.isSMulRegular_congr d).mpr
  exact fun _ _ e => funext fun σ => h (σ.obj (Fin.last k)) (congrFun e σ)

/-- The product map is the adjoint of the coordinatewise unit. -/
theorem reduceProducts_f (n : ℕ) :
    (reduceProducts H V).f n = ((adj).homEquiv ((C).obj V |>.X n)
        ((C).obj (V ⋙ E) |>.X n)).symm
      (((C).map (Functor.whiskerLeft V (adj).unit)).f n) := by rfl

end Products
end Masullo.ADIV.PrimeComparison.MarkedDescent.Fibre
