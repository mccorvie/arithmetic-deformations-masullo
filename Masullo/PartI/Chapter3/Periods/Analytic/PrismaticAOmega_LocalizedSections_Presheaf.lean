module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt

/-!
# The completed integral presheaf on all principal opens

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(v)–(vi), p. 46, and Proposition
9.14, pp. 77–80. Let `F` be a very small frame of `E`. We evaluate the completed integral presheaf
of the pro-étale site of the affine generic fibre, before sheafification, on the localized
pro-objects of all principal formal opens of `𝒪_C ⊗ E`.

* `overPresheaf`, `overPresheafIso`: the presheaf of values and its isomorphism with
  `limitPresheaf`.
* `overTilt`, `overWitt`, `overAinf` with `overTiltIso`, `overWittIso`, `overAinfIso`: the tilt,
  the Witt vectors of finite length and `𝔸_inf`, identified with `tiltPresheaf`, `wittPresheaf` and
  `ainfPresheaf`.
* The isomorphisms are equivariant for the Kummer action, compatible with the constants from `𝒪_C`
  and `𝔸_inf(𝒪_C)`, and compatible with truncation of Witt vectors. The empty open is allowed.
* `overSections_presheaf`: the values at an arbitrary `f` and at the open `D(f)` agree.

This is the part of degree zero. Fibre powers of the tower, sheafification and almost acyclicity
are not considered.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower EnlargedKummer
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open Masullo.ADI.Scholze AOmega AOmega.GlobalComparison AOmega.FormalLeg
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Lp" => limitPresheaf c (VerySmallFrame.d F) (VerySmallFrame.torus F)
local notation "W₀" => WittVector q (PreTilt O q)

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance presheafFibreLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Integral

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The completed integral presheaf, before
sheafification, on the localized pro-objects of all principal opens. -/
@[expose] def overPresheaf : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  (overObjects c F).op ⋙ completedColimit Dₓ Γₓ q

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The completed integral
presheaf on the localized pro-objects is the presheaf of completed localizations of the Kummer
tower, on all principal opens and with all restriction maps. -/
@[expose] def overPresheafIso : overPresheaf c F ≅ Lp :=
  NatIso.ofComponents
    (fun b => (overSections c F (equation c b.unop)).toCommRingCatIso)
    (fun i => CommRingCat.hom_ext (RingHom.ext fun x =>
      overSections_restrict c F (equation_le c i.unop) x))

theorem overPresheafIso_app (b : BasisOpens 𝓑) (x : (overPresheaf c F).obj (op b)) :
    ((overPresheafIso c F).hom.app (op b)).hom x = overSections c F (equation c b) x := by rfl

/-- The Kummer action on the presheaf of values. -/
@[expose] def overPresheafAction (t : gamma q F.d O) : overPresheaf c F ⟶ overPresheaf c F :=
  Functor.whiskerRight (NatTrans.op (overObjectsTwist c F t)) (completedColimit Dₓ Γₓ q)

/-- The isomorphism with the completed localizations is equivariant. -/
theorem overPresheafIso_action (t : gamma q F.d O) :
    overPresheafAction c F t ≫ (overPresheafIso c F).hom =
      (overPresheafIso c F).hom ≫ limitPresheafAction c F.d F.torus t := by
  refine NatTrans.ext (funext fun b => CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  refine (overSections_twist c F (f := equation c b.unop) t x).trans ?_
  exact DFunLike.congr_fun (localLimitAction_eq c F.d F.torus (equation c b.unop) t) _

/-- The scalars from `𝒪_C` in the presheaf of values. -/
@[expose] def overConstants (b : BasisOpens 𝓑) : O →+* (overPresheaf c F).obj (op b) :=
  (algebraMap _ PComp(q, (integralPresheaf Dₓ Γₓ).obj (op (overObject c F (equation c b))))).comp
    ((integralBase Dₓ Γₓ c (analyticScalars c (affineGenericScalars c E) hX)).app
      (op (overObject c F (equation c b)))).hom

/-- The isomorphism with the completed localizations preserves the scalars. -/
theorem overPresheafIso_constants (b : BasisOpens 𝓑) :
    ((overPresheafIso c F).hom.app (op b)).hom.comp (overConstants c F b) =
      limitConstants c F.d F.torus b :=
  RingHom.ext fun a => overSections_scalars c F (f := equation c b) a

theorem overPresheafIso_injective (b : (BasisOpens 𝓑)ᵒᵖ) :
    Function.Injective ((overPresheafIso c F).hom.app b).hom :=
  ((overPresheafIso c F).app b).commRingCatIsoToRingEquiv.injective

theorem overConstants_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((overPresheaf c F).map i).hom.comp (overConstants c F b.unop) = overConstants c F V.unop := by
  refine RingHom.ext fun a => overPresheafIso_injective c F V ?_
  refine (ConcreteCategory.congr_hom ((overPresheafIso c F).hom.naturality i)
    (overConstants c F b.unop a)).trans ?_
  refine (congrArg ((Lp).map i).hom
    (DFunLike.congr_fun (overPresheafIso_constants c F b.unop) a)).trans ?_
  exact (DFunLike.congr_fun (limitConstants_restrict c F.d F.torus (basis_le i.unop)) a).trans
    (DFunLike.congr_fun (overPresheafIso_constants c F V.unop) a).symm

/-- On the empty open the value is the zero ring. -/
theorem overPresheaf_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    Subsingleton ((overPresheaf c F).obj (op b)) :=
  have := (presheaf_empty c F.d F.torus h).2
  (overPresheafIso_injective c F (op b)).subsingleton

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

/-- The chosen equation of `D(f)` defines the same open as `f`. -/
theorem equation_principal :
    principalOpen ψ (equation c (principalObj ψ f)) = principalOpen ψ f :=
  equation_open c (principalObj ψ f)

/-- Restriction from `f` to the chosen equation of `D(f)` is the identification of the localized
limit with the value of `limitPresheaf`. -/
theorem limitRestrict_principal (x : LocalLimit c F.d F.torus f) :
    limitRestrict c F.d F.torus (equation_principal c f).le x =
      limitPresheafEquiv c F.d F.torus f x := by
  have : IsAdicComplete (span {(q : (Lp).obj (op (principalObj ψ f)))})
      ((Lp).obj (op (principalObj ψ f))) :=
    openRingComplete c (limitMapS c F.d F.torus) (principalObj ψ f)
  suffices e : (show LocalLimit c F.d F.torus f →+* (Lp).obj (op (principalObj ψ f)) from
      limitRestrict c F.d F.torus (equation_principal c f).le) =
        (limitPresheafEquiv c F.d F.torus f).toRingHom from DFunLike.congr_fun e x
  refine localLimit_ext c F.d F.torus f fun y => ?_
  exact (limitRestrict_apply c F.d F.torus (equation_principal c f).le y).trans
    (limitPresheafEquiv_apply c F.d F.torus f y).symm

/-- The values at an arbitrary `f` and at the principal open `D(f)` agree. -/
theorem overSections_presheaf
    (x : (completedColimit Dₓ Γₓ q).obj (op (overObject c F f))) :
    ((overPresheafIso c F).hom.app (op (principalObj ψ f))).hom
      ((completedColimit Dₓ Γₓ q).map (overRestrict c F (equation_principal c f).le).op x) =
        limitPresheafEquiv c F.d F.torus f (overSections c F f x) :=
  (overSections_restrict c F (equation_principal c f).le x).trans
    (limitRestrict_principal c F f (overSections c F f x))

end Integral

section Period

/-- Paper: BMS Definition 5.4(v), p. 46. The tilt of the completed integral presheaf on the
localized pro-objects. -/
@[expose] def overTilt : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} := overPresheaf c F ⋙ specialTilt q

/-- Witt vectors of length `n` of the tilt. -/
@[expose] def overWitt (n : ℕ) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  overTilt c F ⋙ truncatedWitt q n

/-- Paper: BMS Definition 5.4(vi), p. 46. The presheaf `𝔸_inf` of the completed integral presheaf on
the localized pro-objects. -/
@[expose] def overAinf : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} := overTilt c F ⋙ fullWitt q

/-- The tilt of the geometric presheaf is the tilt of the localized Kummer tower. -/
@[expose] def overTiltIso : overTilt c F ≅ tiltPresheaf c F.d F.torus :=
  Functor.isoWhiskerRight (overPresheafIso c F) (specialTilt q)

/-- The same comparison on Witt vectors of finite length. -/
@[expose] def overWittIso (n : ℕ) : overWitt c F n ≅ wittPresheaf c F.d F.torus n :=
  Functor.isoWhiskerRight (overTiltIso c F) (truncatedWitt q n)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The geometric presheaf
`𝔸_inf` on the localized pro-objects is `𝔸_inf` of the localized Kummer tower. -/
@[expose] def overAinfIso : overAinf c F ≅ ainfPresheaf c F.d F.torus :=
  Functor.isoWhiskerRight (overTiltIso c F) (fullWitt q)

/-- The Kummer action on the tilt. -/
@[expose] def overTiltAction (t : gamma q F.d O) : overTilt c F ⟶ overTilt c F :=
  Functor.whiskerRight (overPresheafAction c F t) (specialTilt q)

/-- The Kummer action on Witt vectors of finite length. -/
@[expose] def overWittAction (n : ℕ) (t : gamma q F.d O) : overWitt c F n ⟶ overWitt c F n :=
  Functor.whiskerRight (overTiltAction c F t) (truncatedWitt q n)

/-- The Kummer action on `𝔸_inf`. -/
@[expose] def overAinfAction (t : gamma q F.d O) : overAinf c F ⟶ overAinf c F :=
  Functor.whiskerRight (overTiltAction c F t) (fullWitt q)

private theorem whisker_square {B : Type*} [Category* B] {G H : B ⥤ CommRingCat.{0}} {a : G ⟶ G}
    {b : H ⟶ H} {e : G ⟶ H} (h : a ≫ e = e ≫ b) (T : CommRingCat.{0} ⥤ CommRingCat.{0}) :
    Functor.whiskerRight a T ≫ Functor.whiskerRight e T =
      Functor.whiskerRight e T ≫ Functor.whiskerRight b T :=
  (Functor.whiskerRight_comp _ _ _).symm.trans
    ((congrArg (fun u => Functor.whiskerRight u T) h).trans (Functor.whiskerRight_comp _ _ _))

theorem overTiltIso_action (t : gamma q F.d O) : overTiltAction c F t ≫ (overTiltIso c F).hom =
    (overTiltIso c F).hom ≫ tiltAction c F.d F.torus t :=
  whisker_square (overPresheafIso_action c F t) (specialTilt q)

theorem overWittIso_action (n : ℕ) (t : gamma q F.d O) :
    overWittAction c F n t ≫ (overWittIso c F n).hom =
      (overWittIso c F n).hom ≫ wittPresheafAction c F.d F.torus n t :=
  whisker_square (overTiltIso_action c F t) (truncatedWitt q n)

/-- The comparison on `𝔸_inf` is equivariant for the Kummer action. -/
theorem overAinfIso_action (t : gamma q F.d O) : overAinfAction c F t ≫ (overAinfIso c F).hom =
    (overAinfIso c F).hom ≫ ainfAction c F.d F.torus t :=
  whisker_square (overTiltIso_action c F t) (fullWitt q)

/-- The restriction from `𝔸_inf` to Witt vectors of finite length. -/
@[expose] def overTruncation (n : ℕ) : overAinf c F ⟶ overWitt c F n :=
  Functor.whiskerLeft (overTilt c F) (wittTruncation q n)

/-- The comparison commutes with truncation of Witt vectors. -/
theorem overAinfIso_truncation (n : ℕ) : overTruncation c F n ≫ (overWittIso c F n).hom =
    (overAinfIso c F).hom ≫ ainfTruncation c F.d F.torus n :=
  NatTrans.ext (funext fun b => ((wittTruncation q n).naturality ((overTiltIso c F).hom.app b)).symm)

/-- The constants from the tilt of `𝒪_C`. -/
@[expose] def overTiltConstants (b : BasisOpens 𝓑) : PreTilt O q →+* (overTilt c F).obj (op b) :=
  (tiltMap q (overConstants c F b)).comp (tiltEquiv q O).symm.toRingHom

/-- The constants from `𝔸_inf(𝒪_C)`. -/
@[expose] def overAinfConstants (b : BasisOpens 𝓑) : W₀ →+* (overAinf c F).obj (op b) :=
  WittVector.map (overTiltConstants c F b)

theorem overTiltIso_constants (b : BasisOpens 𝓑) :
    ((overTiltIso c F).hom.app (op b)).hom.comp (overTiltConstants c F b) =
      tiltConstants c F.d F.torus b :=
  congrArg (fun u => u.comp (tiltEquiv q O).symm.toRingHom) ((tiltMap_comp _ _).symm.trans
    (congrArg (tiltMap q) (overPresheafIso_constants c F b)))

/-- The comparison on `𝔸_inf` is linear over `𝔸_inf(𝒪_C)`. -/
theorem overAinfIso_constants (b : BasisOpens 𝓑) :
    ((overAinfIso c F).hom.app (op b)).hom.comp (overAinfConstants c F b) =
      ainfConstants c F.d F.torus b := by
  change (WittVector.map ((overTiltIso c F).hom.app (op b)).hom).comp
    (WittVector.map (overTiltConstants c F b)) = _
  rw [← WittVector.map_comp, overTiltIso_constants, ainfConstants]

theorem overTiltConstants_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((overTilt c F).map i).hom.comp (overTiltConstants c F b.unop) =
      overTiltConstants c F V.unop :=
  congrArg (fun u => u.comp (tiltEquiv q O).symm.toRingHom) ((tiltMap_comp _ _).symm.trans
    (congrArg (tiltMap q) (overConstants_restrict c F i)))

theorem overAinfConstants_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((overAinf c F).map i).hom.comp (overAinfConstants c F b.unop) =
      overAinfConstants c F V.unop := by
  change (WittVector.map ((overTilt c F).map i).hom).comp
    (WittVector.map (overTiltConstants c F b.unop)) = _
  rw [← WittVector.map_comp, overTiltConstants_restrict, overAinfConstants]

/-- On the empty open the tilt and its Witt vectors are zero. -/
theorem overAinf_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    Subsingleton ((overTilt c F).obj (op b)) ∧ (∀ n, Subsingleton ((overWitt c F n).obj (op b))) ∧
      Subsingleton ((overAinf c F).obj (op b)) := by
  obtain ⟨h₁, h₂, h₃⟩ := tilt_empty c F.d F.torus h
  exact ⟨((overTiltIso c F).app (op b)).commRingCatIsoToRingEquiv.injective.subsingleton,
    fun n => have := h₂ n
      ((overWittIso c F n).app (op b)).commRingCatIsoToRingEquiv.injective.subsingleton,
    ((overAinfIso c F).app (op b)).commRingCatIsoToRingEquiv.injective.subsingleton⟩

end Period

section Values

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj)

/-- If `p` is not a unit in the localized limit at `f`, the value on `D(f)` of the geometric
presheaf `𝔸_inf` is the ring of Witt vectors of Mathlib's tilt of the localized limit. -/
@[expose] def overAinfEquiv [Fact ¬IsUnit (p.val : LocalLimit c F.d F.torus f)] :
    WittVector q (PreTilt (LocalLimit c F.d F.torus f) q) ≃+*
    (overAinf c F).obj (op (principalObj ψ f)) :=
  (ainfPresheafEquiv c F.d F.torus f).trans
    ((overAinfIso c F).app (op (principalObj ψ f))).commRingCatIsoToRingEquiv.symm

theorem overAinfIso_equiv [Fact ¬IsUnit (p.val : LocalLimit c F.d F.torus f)]
    (x : WittVector q (PreTilt (LocalLimit c F.d F.torus f) q)) :
    ((overAinfIso c F).hom.app (op (principalObj ψ f))).hom (overAinfEquiv c F f x) =
      ainfPresheafEquiv c F.d F.torus f x :=
  ((overAinfIso c F).app (op (principalObj ψ f))).commRingCatIsoToRingEquiv.apply_symm_apply _

end Values

end Masullo.Foundations.PrismaticSite.LocalizedTower
