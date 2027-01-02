module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Values
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The Čech complex of `𝔸_inf` and the continuous cochains of the Kummer group

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii) and Proposition 9.14. We form the
alternating complex of the sections of `𝔸_inf`, before sheafification, on the Čech powers of the
localized Kummer tower. It is a complex of presheaves of modules on the principal opens. Evaluation
at tuples is an isomorphism with the complex of continuous inhomogeneous cochains of the Kummer group
with values in the localized Kummer representations. The first term of the differential contains the
Kummer action, by `ainfEval_first`.

* `cechAinfModules`: the sections as a cosimplicial presheaf of modules.
* `cechAinfComplex`: the alternating complex.
* `cechCochains`, `cechCochainsIso`: the comparison with `continuousPresheaf`.
* `cechCochains_apply`: its values.
* `cechContinuousIso`: the same comparison for the complexes in integral degrees, whose target is
  the complex `ainfContinuous`.
* `cechKoszul`, `cechKoszul_quasiIso`, `cechKoszulIso`: the quasi-isomorphism with the Koszul
  complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Ideal Topology AlgebraicTopology
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open Masullo.ADI.Scholze AOmega.FormalLeg TopRep
open KummerTorus EtaleKummerTower EnlargedKummer LocalizedTower AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic scalarTopology scalarDiscrete

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "Γ" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "𝓡" => localizedRepresentations c (VerySmallFrame.d F) (VerySmallFrame.torus F)
local notation "h𝓡" =>
  localizedRepresentation_continuous c (VerySmallFrame.d F) (VerySmallFrame.torus F)

variable {A : Type 1} [CommRing A] (a : A →+* WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ)))

section Modules

theorem cechAinfModules_restrict (n : SimplexCategory) {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((cechAinf c F n).map i).hom.comp ((cechAinfConstants c F n b).comp a) =
      (cechAinfConstants c F n V).comp a :=
  congrArg (fun r => r.comp a) (cechAinfConstants_restrict c F n i)

theorem cechAinfModules_map {n m : SimplexCategory} (σ : n ⟶ m) (b : (BasisOpens 𝓑)ᵒᵖ) :
    ((cechAinfMap c F σ).app b).hom.comp ((cechAinfConstants c F n b).comp a) =
      (cechAinfConstants c F m b).comp a :=
  congrArg (fun r => r.comp a) (cechAinfConstants_map c F σ b)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The sections of `𝔸_inf` on the Čech powers, as a
cosimplicial presheaf of modules on the principal opens. -/
@[expose] def cechAinfModules : CosimplicialObject ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) where
  obj n := constantModules (cechAinf c F n) _ (cechAinfModules_restrict c F a n)
  map σ := constantModulesMap (cechAinfModules_restrict c F a _) (cechAinfModules_restrict c F a _)
    (cechAinfMap c F σ) (cechAinfModules_map c F a σ)
  map_id n := NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((cechAinfCosimplicial c F).map_id n) b) x.down)))
  map_comp σ τ := NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((cechAinfCosimplicial c F).map_comp σ τ) b) x.down)))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The alternating Čech
complex of the sections of `𝔸_inf`, before sheafification, on the localized Kummer towers. -/
@[expose] def cechAinfComplex : CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℕ :=
  (alternatingCofaceMapComplex _).obj (cechAinfModules c F a)

theorem cechAinfComplex_d (n : ℕ) : (cechAinfComplex c F a).d n (n+1) =
    ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • (cechAinfModules c F a).δ i :=
  CochainComplex.of_d (fun n => (cechAinfModules c F a).obj (SimplexCategory.mk n))
    (AlternatingCofaceMapComplex.objD (cechAinfModules c F a)) n

end Modules

section Comparison

/-- A section of `𝔸_inf` on the Čech power as a continuous cochain. -/
def cochainOf (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ) (x : (cechAinf c F (SimplexCategory.mk n)).obj b) :
    C(Fin n → Γ, ((𝓡).obj b).V) :=
  ⟨fun y => ainfEval c F (SimplexCategory.mk n) b y x,
    (ainfEval_table c F (SimplexCategory.mk n) b).admissible x⟩

theorem cochainOf_apply (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (cechAinf c F (SimplexCategory.mk n)).obj b) (y : Fin n → Γ) :
    cochainOf c F n b x y = ainfEval c F (SimplexCategory.mk n) b y x := by rfl

theorem cochainOf_bijective (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ) :
    Function.Bijective (cochainOf c F n b) := by
  have h := ainfEval_table c F (SimplexCategory.mk n) b
  refine ⟨fun x y e => h.separates x y fun t => ?_, fun φ => ?_⟩
  · exact (cochainOf_apply c F n b x t).symm.trans
      ((DFunLike.congr_fun e t).trans (cochainOf_apply c F n b y t))
  · obtain ⟨x, hx⟩ := h.fill φ φ.continuous
    exact ⟨x, ContinuousMap.ext fun t => (cochainOf_apply c F n b x t).trans (hx t)⟩

/-- The comparison map in one degree on one principal open. -/
private def cochainValue (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ) :
    ((cechAinfModules c F a).obj (SimplexCategory.mk n)).obj b ⟶
      ((continuousPresheaf a 𝓡 h𝓡).X n).obj b :=
  ConcreteCategory.ofHom (C := ModuleCat.{1} A)
    (X := ((cechAinfModules c F a).obj (SimplexCategory.mk n)).obj b)
    (Y := ((continuousPresheaf a 𝓡 h𝓡).X n).obj b)
    { toFun := fun x => ULift.up (cochainOf c F n b x.down)
      map_add' := fun x y => congrArg ULift.up (ContinuousMap.ext fun t =>
        map_add (ainfEval c F (SimplexCategory.mk n) b t) x.down y.down)
      map_smul' := fun r x => congrArg ULift.up (ContinuousMap.ext fun t =>
        (map_mul (ainfEval c F (SimplexCategory.mk n) b t) _ x.down).trans
          (congrArg (· * ainfEval c F (SimplexCategory.mk n) b t x.down)
            (DFunLike.congr_fun (ainfEval_constants c F (SimplexCategory.mk n) b t) (a r)))) }

private theorem cochainValue_apply (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (cechAinf c F (SimplexCategory.mk n)).obj b) :
    (cochainValue c F a n b).hom (ULift.up x) = ULift.up (cochainOf c F n b x) := by rfl

private theorem cochainValue_isIso (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ) :
    IsIso (cochainValue c F a n b) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    exact congrArg ULift.up ((cochainOf_bijective c F n b).injective (congrArg ULift.down h))
  · rintro ⟨φ⟩
    obtain ⟨x, hx⟩ := (cochainOf_bijective c F n b).surjective φ
    exact ⟨ULift.up x, congrArg ULift.up hx⟩

/-- The comparison map in one degree. -/
private def cochainDegree (n : ℕ) : (cechAinfComplex c F a).X n ⟶ (continuousPresheaf a 𝓡 h𝓡).X n where
  app b := cochainValue c F a n b
  naturality b _ i := ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up
    (ContinuousMap.ext fun t => (ainfEval_restrict c F i t x.down).trans
      (cochainsRestriction_apply 𝓡 h𝓡 i n (cochainOf c F n b x.down) t).symm))

/-- The value at a tuple of a map of presheaves of modules, as an additive function of the map. -/
private def valueAdd (n m : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (cechAinf c F (SimplexCategory.mk n)).obj b) (y : Fin m → Γ) :
    ((cechAinfModules c F a).obj (SimplexCategory.mk n) ⟶
      (cechAinfModules c F a).obj (SimplexCategory.mk m)) →+ ((𝓡).obj b).V where
  toFun u := ainfEval c F (SimplexCategory.mk m) b y ((u.app b).hom (ULift.up x)).down
  map_zero' := map_zero (ainfEval c F (SimplexCategory.mk m) b y)
  map_add' u v := map_add (ainfEval c F (SimplexCategory.mk m) b y)
    ((u.app b).hom (ULift.up x)).down ((v.app b).hom (ULift.up x)).down

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii). The differential of the Čech
complex on values: the first face contributes the Kummer action, and the other faces multiply
adjacent elements of the tuple. -/
theorem cechAinf_differential (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (cechAinf c F (SimplexCategory.mk n)).obj b) (y : Fin (n+1) → Γ) :
    ainfEval c F (SimplexCategory.mk (n+1)) b y
      ((((cechAinfComplex c F a).d n (n+1)).app b).hom (ULift.up x)).down =
        ((ainfAction c F.d F.torus (y 0)).app b).hom
          (ainfEval c F (SimplexCategory.mk n) b (Fin.tail y) x) +
        ∑ j : Fin (n+1), (-1 : ℤ) ^ ((j : ℕ) + 1) •
          ainfEval c F (SimplexCategory.mk n) b (j.contractNth (· * ·) y) x := by
  refine (congrArg (valueAdd c F a n (n+1) b x y) (cechAinfComplex_d c F a n)).trans ?_
  rw [map_sum, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
  · rw [Fin.val_zero, pow_zero, one_zsmul]
    exact ainfEval_first c F b y x
  · rw [map_zsmul, Fin.val_succ]
    exact congrArg (((-1 : ℤ) ^ ((j : ℕ) + 1)) • ·) (ainfEval_face c F b y j x)

private theorem cochainDegree_comm (n : ℕ) :
    cochainDegree c F a n ≫ (continuousPresheaf a 𝓡 h𝓡).d n (n+1) =
      (cechAinfComplex c F a).d n (n+1) ≫ cochainDegree c F a (n+1) :=
  NatTrans.ext (funext fun b => ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up
    (ContinuousMap.ext fun y => (continuousInhomogeneousCochains_d_apply (h𝓡 b) n
      (cochainOf c F n b x.down) y).trans (cechAinf_differential c F a n b x.down y).symm)))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii) and Proposition 9.14. The map
from the Čech complex of `𝔸_inf` to the complex of presheaves of continuous cochains of the Kummer
group, given by the values at tuples. -/
def cechCochains : cechAinfComplex c F a ⟶ continuousPresheaf a 𝓡 h𝓡 where
  f n := cochainDegree c F a n
  comm' i j h := by
    obtain rfl : i + 1 = j := h
    exact cochainDegree_comm c F a i

/-- The cochain of a section takes a tuple to the pullback of the section along `cechPoint`. -/
theorem cechCochains_apply (n : ℕ) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (cechAinf c F (SimplexCategory.mk n)).obj b) (y : Fin n → Γ) :
    (show C(Fin n → Γ, ((𝓡).obj b).V) from
      ((((cechCochains c F a).f n).app b).hom (ULift.up x)).down) y =
        ainfEval c F (SimplexCategory.mk n) b y x := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii) and Proposition 9.14. The Čech
complex of `𝔸_inf`, before sheafification, is isomorphic to the complex of continuous cochains of the
Kummer group with values in the localized Kummer representations, on all principal opens and
compatibly with restriction. -/
instance cechCochains_isIso : IsIso (cechCochains c F a) := by
  have (n : ℕ) : IsIso ((cechCochains c F a).f n) := by
    have (b : (BasisOpens 𝓑)ᵒᵖ) : IsIso (((cechCochains c F a).f n).app b) :=
      cochainValue_isIso c F a n b
    exact NatIso.isIso_of_isIso_app _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The isomorphism of complexes. -/
@[expose] def cechCochainsIso : cechAinfComplex c F a ≅ continuousPresheaf a 𝓡 h𝓡 :=
  asIso (cechCochains c F a)

/-- The Čech complex of `𝔸_inf` in integral degrees, zero in negative degrees. -/
@[expose] def cechAinfCochains : CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  (cechAinfComplex c F a).extend ComplexShape.embeddingUpNat

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii). In integral degrees the Čech
complex of `𝔸_inf` is isomorphic to `ainfContinuous`. -/
@[expose] def cechContinuousIso : cechAinfCochains c F a ≅ ainfContinuous c F.d F.torus a :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (cechCochainsIso c F a)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii) and Proposition 9.14. The map
from the Čech complex of `𝔸_inf` to the Koszul complex of the localized Kummer limit. -/
@[expose] def cechKoszul : cechAinfCochains c F a ⟶ ainfKoszul c F.d F.torus a (direction c F.d) :=
  (cechContinuousIso c F a).hom ≫ ainfComparison c F.d F.torus a (direction c F.d)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii) and Proposition 9.14. The map
from the Čech complex to the Koszul complex is a quasi-isomorphism of complexes of presheaves. -/
theorem cechKoszul_quasiIso : QuasiIso (cechKoszul c F a) := by
  have := ainfComparison_quasiIso c F.d F.torus a
  exact quasiIso_comp _ _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii) and Proposition 9.14. The Čech
complex of `𝔸_inf` and the Koszul complex agree in the derived category of presheaves. -/
@[expose] def cechKoszulIso : DerivedCategory.Q.obj (cechAinfCochains c F a) ≅
    DerivedCategory.Q.obj (ainfKoszul c F.d F.torus a (direction c F.d)) :=
  haveI := cechKoszul_quasiIso c F a
  asIso (DerivedCategory.Q.map (cechKoszul c F a))

end Comparison

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
