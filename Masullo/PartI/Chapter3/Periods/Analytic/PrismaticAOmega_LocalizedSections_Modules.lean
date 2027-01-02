module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Presheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Descent

/-!
# The geometric presheaf of period rings as a presheaf of modules

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–80. The presheaf
`overAinf` of values of `𝔸_inf` on the localized pro-objects of a very small frame is a presheaf of
modules over every ring mapping to `𝔸_inf(𝒪_C)`. We identify it with the presheaf of modules
`ainfModules` of the localized Kummer tower, with the Kummer action.

* `overAinfModules`, `overAinfModulesIso`, `overAinfModulesIso_action`: the general form.
* `overPeriodModules`, `overPeriodModulesIso`: the form over `LargeRing (Ainf c)`, the coefficient
  ring of `principalSections` and of `SeparatedModel`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite KummerTorus EtaleKummerTower EnlargedKummer
open Masullo.ADI.Scholze AOmega AOmega.GlobalComparison AOmega.FormalLeg
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))

section Modules

variable {A : Type 1} [CommRing A] (a : A →+* WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ)))

theorem overAinfModules_constants {V W : (BasisOpens 𝓑)ᵒᵖ} (i : V ⟶ W) :
    ((overAinf c F).map i).hom.comp ((overAinfConstants c F V.unop).comp a) =
      (overAinfConstants c F W.unop).comp a :=
  congrArg (fun r => r.comp a) (overAinfConstants_restrict c F i)

/-- The geometric presheaf `𝔸_inf` as a presheaf of modules over a ring mapping to `𝔸_inf(𝒪_C)`. -/
@[expose] def overAinfModules : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A :=
  constantModules (overAinf c F) _ (overAinfModules_constants c F a)

theorem overAinfIso_inv_constants (V : (BasisOpens 𝓑)ᵒᵖ) :
    ((overAinfIso c F).inv.app V).hom.comp (ainfConstants c F.d F.torus V.unop) =
      overAinfConstants c F V.unop := by
  refine RingHom.ext fun x => ?_
  have h := DFunLike.congr_fun (overAinfIso_constants c F V.unop) x
  exact (congrArg ((overAinfIso c F).inv.app V).hom h).symm.trans
    (ConcreteCategory.congr_hom ((overAinfIso c F).hom_inv_id_app V) (overAinfConstants c F V.unop x))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The linear comparison of
the geometric presheaf `𝔸_inf` with `𝔸_inf` of the localized Kummer tower. -/
@[expose] def overAinfModulesIso : overAinfModules c F a ≅ ainfModules c F.d F.torus a where
  hom := constantModulesMap (overAinfModules_constants c F a) (ainfModules_constants c F.d F.torus a)
    (overAinfIso c F).hom
    (fun V => congrArg (fun r => r.comp a) (overAinfIso_constants c F V.unop))
  inv := constantModulesMap (ainfModules_constants c F.d F.torus a) (overAinfModules_constants c F a)
    (overAinfIso c F).inv
    (fun V => congrArg (fun r => r.comp a) (overAinfIso_inv_constants c F V))
  hom_inv_id := (constantModulesMap_comp _ _ _ _ _ _ _ _ (fun _ => rfl)
    (overAinfIso c F).hom_inv_id.symm).symm.trans (constantModulesMap_id _ _ _ rfl)
  inv_hom_id := (constantModulesMap_comp _ _ _ _ _ _ _ _ (fun _ => rfl)
    (overAinfIso c F).inv_hom_id.symm).symm.trans (constantModulesMap_id _ _ _ rfl)

/-- The Kummer action fixes the constants of the geometric presheaf. -/
theorem overAinfConstants_action (t : gamma q F.d O) (V : (BasisOpens 𝓑)ᵒᵖ) :
    ((overAinfAction c F t).app V).hom.comp (overAinfConstants c F V.unop) =
      overAinfConstants c F V.unop := by
  refine RingHom.ext fun x =>
    ((overAinfIso c F).app V).commRingCatIsoToRingEquiv.injective ?_
  have h := DFunLike.congr_fun (overAinfIso_constants c F V.unop) x
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (overAinfIso_action c F t) V)
    (overAinfConstants c F V.unop x)).trans ?_
  refine (congrArg ((ainfAction c F.d F.torus t).app V).hom h).trans ?_
  exact (DFunLike.congr_fun (ainfConstants_action c F.d F.torus t V.unop) x).trans h.symm

/-- The linear Kummer action on the geometric presheaf. -/
@[expose] def overAinfModulesAction (t : gamma q F.d O) :
    overAinfModules c F a ⟶ overAinfModules c F a :=
  constantModulesMap (overAinfModules_constants c F a) (overAinfModules_constants c F a)
    (overAinfAction c F t)
    (fun V => congrArg (fun r => r.comp a) (overAinfConstants_action c F t V))

/-- The linear comparison is equivariant for the Kummer action. -/
theorem overAinfModulesIso_action (t : gamma q F.d O) :
    overAinfModulesAction c F a t ≫ (overAinfModulesIso c F a).hom =
      (overAinfModulesIso c F a).hom ≫ ainfModulesAction c F.d F.torus a t :=
  NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up
    (ConcreteCategory.congr_hom (NatTrans.congr_app (overAinfIso_action c F t) V) x.down)))

end Modules

section Period

/-- The coefficient ring of `principalSections`, mapping to `𝔸_inf(𝒪_C)`. -/
@[expose] def periodCoefficients :
    LargeRing (Ainf c) →+* WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] (p : ℕ)) :=
  (ULift.ringEquiv (R := Ainf c)).toRingHom

/-- The geometric presheaf `𝔸_inf` over the coefficient ring of `principalSections`. -/
@[expose] def overPeriodModules : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf c)) :=
  overAinfModules c F (periodCoefficients c)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The part of degree zero
of a map from the group cohomology model to pro-étale cohomology: the module of the localized
Kummer tower is the module of values of the completed integral presheaf on the localized
pro-objects. -/
@[expose] def overPeriodModulesIso :
    overPeriodModules c F ≅ ainfModules c F.d F.torus (periodCoefficients c) :=
  overAinfModulesIso c F (periodCoefficients c)

end Period

end Masullo.Foundations.PrismaticSite.LocalizedTower
