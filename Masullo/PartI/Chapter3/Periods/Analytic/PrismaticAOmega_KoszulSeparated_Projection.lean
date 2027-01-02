module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparated_Weight
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparated_Value

/-!
# The weight projections as maps of presheaves

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2, pp. 70–72. For each fractional exponent vector
`z` the coordinate with exponent `z` is a map from `𝔸_inf` of the localized Kummer limit to the integral
summand. These maps commute with restriction to smaller principal opens. Here they are maps of presheaves
of modules over any ring mapping to `𝔸_inf(𝒪_C)`.

* `weightModules` is the presheaf of integral summands.
* `weightOperator` are the operators `χ_z(γᵢ) γᵢ - 1` on it.
* `weightProjection` is the coordinate with exponent `z`. By `weightProjection_operator` it transforms the
  operators `γᵢ - 1` into the operators `weightOperator`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower TauCeti
open LocalizedTower AOmega AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze AOmega.ModMuBypass
open PeriodChart DerivedCategory
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic localWittAlgebra

section Lifted

variable {A : Type 1} [CommRing A] {k : Type} [CommRing k] (a : A →+* k)

/-- A `k`-linear map of `k`-algebras, on the modules in the large universe over a ring mapping to
`k`. -/
@[expose] def liftedLinear {S S' : Type} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S']
    (φ : S →ₗ[k] S') :
    liftedModule ((algebraMap k S).comp a) ⟶ liftedModule ((algebraMap k S').comp a) :=
  letI : Module A S := Module.compHom S ((algebraMap k S).comp a)
  letI : Module A S' := Module.compHom S' ((algebraMap k S').comp a)
  ModuleCat.ofHom
    { toFun := fun x => ULift.up (φ x.down)
      map_add' := fun x y => congrArg ULift.up (map_add φ x.down y.down)
      map_smul' := fun t x => congrArg ULift.up
        ((congrArg φ (Algebra.smul_def (a t) x.down).symm).trans
          ((map_smul φ (a t) x.down).trans (Algebra.smul_def (a t) (φ x.down)))) }

theorem liftedLinear_apply {S S' : Type} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S']
    (φ : S →ₗ[k] S') (x : S) : (liftedLinear a φ).hom (ULift.up x) = ULift.up (φ x) := by rfl

end Lifted

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "α" n:max => (fractionalCharacter c n - 1)
local notation "d" => VerySmallFrame.d F
local notation "g" => VerySmallFrame.torus F
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "N" => LiftAway I
local notation "𝕎" f:max => WittVector q (SpecialTilt q (LocalLimit c d g f))
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))

variable {A : Type 1} [CommRing A] (a : A →+* WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p))
  [PeriodPair c]

/-- Restriction of principal opens in terms of the chosen equations. -/
theorem equation_mono {b V : BasisOpens 𝓑} (i : V ⟶ b) :
    principalOpen ψ (equation c V) ≤ principalOpen ψ (equation c b) := by
  rw [equation_open, equation_open]; exact basis_le i

section Presheaf

/-- The operators on the summands commute with restriction to a smaller principal open. -/
theorem weightDifference_restrict {b V : BasisOpens 𝓑} (i : V ⟶ b) (z : J) (k : Fin F.d)
    (y : N (openLift c F b)) :
    weightDifference c F (openLift_isLift c F V) z k (summandRestrict c F (openLift_isLift c F b)
        (openLift_isLift c F V) (equation_mono c i) y) =
      summandRestrict c F (openLift_isLift c F b) (openLift_isLift c F V) (equation_mono c i)
        (weightDifference c F (openLift_isLift c F b) z k y) := by
  rw [weightDifference_apply, weightDifference_apply, map_sub, map_smul, summandRestrict_gamma]

/-- The constants of the integral summands are compatible with restriction. -/
theorem weightModules_constants {V W : (BasisOpens 𝓑)ᵒᵖ} (i : V ⟶ W) :
    ((integralPresheaf c F).map i).hom.comp ((integralConstants c F V.unop).comp a) =
      (integralConstants c F W.unop).comp a :=
  RingHom.ext fun r => (summandRestrict c F (openLift_isLift c F V.unop)
    (openLift_isLift c F W.unop) (equation_mono c i.unop)).commutes (a r)

/-- The integral summands over the principal opens, as a presheaf of modules over a ring mapping to
`𝔸_inf(𝒪_C)`. -/
@[expose] def weightModules : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (integralPresheaf c F) _ (weightModules_constants c F a)

/-- Paper: BMS §9.2, pp. 70–72. The operator `χ_z(γᵢ) γᵢ - 1` on the presheaf of integral summands, for
a fractional exponent vector `z`. -/
@[expose] def weightOperator (z : J) (i : Fin F.d) : weightModules c F a ⟶ weightModules c F a where
  app V := liftedLinear (S := N (openLift c F V.unop)) (S' := N (openLift c F V.unop)) a
    (weightDifference c F (openLift_isLift c F V.unop) z i)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun y => congrArg ULift.up
    (weightDifference_restrict c F f.unop z i y.down))

theorem weightOperator_apply (z : J) (i : Fin F.d) (b : BasisOpens 𝓑)
    (y : (integralPresheaf c F).obj (op b)) :
    ((weightOperator c F a z i).app (op b)).hom (ULift.up y) =
      ULift.up (weightDifference c F (openLift_isLift c F b) z i y) := by rfl

theorem weightOperator_comm (z : J) (i j : Fin F.d) :
    weightOperator c F a z i ≫ weightOperator c F a z j =
      weightOperator c F a z j ≫ weightOperator c F a z i :=
  NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun y => congrArg ULift.up
    (weightDifference_commute c F (openLift_isLift c F V.unop) z j i y.down)))

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: BMS §9.2, pp. 70–72. The coordinate with fractional exponent vector `z`, as a map from the
presheaf `𝔸_inf` to the presheaf of integral summands. -/
@[expose] def weightProjection (z : J) : ainfModules c d g a ⟶ weightModules c F a where
  app V := liftedLinear (S := 𝕎 (equation c V.unop)) (S' := N (openLift c F V.unop)) a
    (localCoordinate c F (openLift_isLift c F V.unop) z)
  naturality V W f := ModuleCat.hom_ext (LinearMap.ext fun y => congrArg ULift.up
    (localCoordinate_restrict c F (openLift_isLift c F V.unop) (openLift_isLift c F W.unop)
      (equation_mono c f.unop) z y.down))

theorem weightProjection_apply (z : J) (b : BasisOpens 𝓑) (w : (ainfPresheaf c d g).obj (op b)) :
    ((weightProjection c F a z).app (op b)).hom (ULift.up w) =
      ULift.up (localCoordinate c F (openLift_isLift c F b) z w) := by rfl

/-- The coordinate with exponent vector `z` transforms the operators `γᵢ - 1` into the operators
`χ_z(γᵢ) γᵢ - 1`. -/
theorem weightProjection_operator (z : J) (i : Fin F.d) :
    constantDifference (ainfModules_constants c d g a) (fun i => ainfAction c d g (direction c d i))
        (fun i => ainfModules_action c d g a (direction c d i)) i ≫ weightProjection c F a z =
      weightProjection c F a z ≫ weightOperator c F a z i :=
  NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun y =>
    (fun w : 𝕎 (equation c V.unop) => congrArg ULift.up
      ((congrArg (fun v => localCoordinate c F (openLift_isLift c F V.unop) z (v - w))
        (DFunLike.congr_fun (ainfAction_equation c F (direction c d i) V.unop) w)).trans
          (localCoordinate_difference c F (openLift_isLift c F V.unop) z i w))) y.down))

end Presheaf

end Masullo.Foundations.PrismaticSite.LocalizedWeights
