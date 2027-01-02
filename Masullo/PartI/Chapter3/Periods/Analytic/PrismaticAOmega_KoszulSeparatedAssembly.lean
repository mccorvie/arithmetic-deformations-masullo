module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SeparatedAlmost
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# The separated model on the Koszul presheaf: what remains

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Propositions 9.13 and 9.14. Let `F` be a very small
frame of `E`. We take the Koszul complex `periodKoszul` of `𝔸_inf` on the localized Kummer limit as the
complex of a `SeparatedModel`. Its map to `principalSections` is the inverse of `cechKoszulIso` followed by
`cechAinfArrow`. The fields `descent` and `complete` are known for this complex, and the field `almost`
follows from `PerfectoidCechObligation`. The fields `separated` and `detected` remain.

* `periodConstants_eq`: the two names of the coefficient map agree.
* `cechAinf_descent`, `cechAinf_complete`: the transport to the Čech complex along `cechKoszulIso`.
* `koszulArrow`, `koszulArrow_almost`: the map from the Koszul complex, and the field `almost`.
* `koszulSeparated_iff`, `koszulDetected_iff`: the two remaining fields have content only on nonempty
  opens, and the second only for coverings in which neither member is the whole open.
* `koszulModel`: the separated model.
* `koszul_principalMayerVietoris`, `koszul_formalSections_isIso`, `koszul_frameMap_isIso`: the conclusions.
* `koszul_principalMayerVietoris_iff`: without `detected`, Mayer–Vietoris is equivalent to the condition on
  killed classes for the Koszul complex.

Scope: `PerfectoidCechObligation`, `KoszulSeparated` and `KoszulDetected` are hypotheses. None of them is
proved here.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace DerivedCategory
open Masullo.ADI.Scholze AnalyticSite EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower affineGeneric
open ModMuBypass AlmostCech FixedCech
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Zero

variable {K : Type 1} [CommRing K] (f : K)

/-- Cohomology modulo `f` of a zero object vanishes. -/
private theorem modHomology_zero {X : DerivedCategory (ModuleCat.{1} K)} (h : IsZero X) (i : ℤ)
    (x : (modHomology f i).obj X) : x = 0 := by
  have hz (j : ℤ) : Subsingleton ((homologyFunctor (ModuleCat.{1} K) j).obj X) :=
    ModuleCat.subsingleton_of_isZero ((homologyFunctor (ModuleCat.{1} K) j).map_isZero h)
  have hx := Coefficient.modConeKilled (fun _ => (1 : K)) f X (fun j _ y => (hz j).elim _ _) i 0 x
  rwa [one_pow, one_smul] at hx

end Zero

section Trivial

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
  {R : Type} [CommRing R] {φ : 𝒪[c.C] →+* R}

local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens φ
local notation "Hμ" => @modHomology (LargeRing (Ainf c)) _ (periodMu c)

/-- Restriction to an equal open is injective on cohomology modulo `μ`. -/
private theorem modHomology_restrict (P : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A))
    {b V : BasisOpens 𝓑} (hV : V.open ≤ b.open) (hb : b.open ≤ V.open) (i : ℤ)
    (x : (Hμ i).obj ((valueAt b).obj P))
    (hx : (Hμ i).map ((restrictValue (basisHom hV)).app P) x = 0) : x = 0 := by
  have hi : IsIso (basisHom hV) := ⟨basisHom hb, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hr := restrictValue_isIso (basisHom hV) hi P
  exact (ConcreteCategory.bijective_of_isIso ((Hμ i).map
    ((restrictValue (basisHom hV)).app P))).1 (hx.trans (map_zero _).symm)

/-- Detection on two-element coverings has content only if neither member contains the whole open. In
particular both members, and the open itself, may be taken nonempty. -/
theorem detectedOnPairs_iff (P : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A)) :
    DetectedOnPairs c P ↔
      ∀ (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open),
        b.open ≤ V.open ⊔ W.open → ¬ b.open ≤ V.open → ¬ b.open ≤ W.open →
          ∀ (i : ℤ) (x : (Hμ i).obj ((valueAt b).obj P)),
            (Hμ i).map ((restrictValue (basisHom hV)).app P) x = 0 →
            (Hμ i).map ((restrictValue (basisHom hW)).app P) x = 0 → x = 0 := by
  refine ⟨fun h b V W hV hW hb _ _ => h b V W hV hW hb, fun h b V W hV hW hb i x h₁ h₂ => ?_⟩
  by_cases hv : b.open ≤ V.open
  · exact modHomology_restrict c P hV hv i x h₁
  · by_cases hw : b.open ≤ W.open
    · exact modHomology_restrict c P hW hw i x h₂
    · exact h b V W hV hW hb hv hw i x h₁ h₂

end Trivial

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "α" => almostElement c
local notation "Hμ" => @modHomology (LargeRing (Ainf c)) _ (periodMu c)

section Transport

omit [PeriodPair c] in
/-- The coefficient map used for the Koszul complex is the coefficient map used for the Čech complex. -/
theorem periodConstants_eq : periodConstants c = periodCoefficients c := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3 and Proposition 9.14. The Koszul complex
of `𝔸_inf` on the localized Kummer limit of the frame, for the chosen generators of the Kummer group. It is
an object of the derived category of presheaves on the principal opens. -/
@[expose] def periodKoszul : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) :=
  Q.obj (ainfKoszul c F.d F.torus (periodConstants c) (direction c F.d))

/-- The isomorphism `cechKoszulIso` over the coefficient ring of `principalSections`. -/
@[expose] def periodKoszulIso :
    Q.obj (cechAinfCochains c F (periodCoefficients c)) ≅ periodKoszul c F :=
  cechKoszulIso c F (periodCoefficients c)

theorem periodKoszul_descent (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) : DescentAt (pairSieve b V W) (periodKoszul c F) :=
  ainfKoszul_period_descent c F.d F.torus F.torus_etale (direction c F.d) b V W hV hW hb

theorem periodKoszul_complete (b : BasisOpens 𝓑) :
    completeCohomology (p.val : A) ((valueAt b).obj (periodKoszul c F)) :=
  ainfKoszul_period_complete c F.d F.torus (direction c F.d) b

/-- On the empty open the Koszul complex is zero. -/
theorem periodKoszul_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    IsZero ((valueAt b).obj (periodKoszul c F)) :=
  ainfKoszul_empty c F.d F.torus (periodConstants c) (direction c F.d) h

/-- Paper: BMS Proposition 9.14, pp. 77–80. Descent for the Čech complex of `𝔸_inf` and coverings by two
principal opens. -/
theorem cechAinf_descent (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W) (Q.obj (cechAinfCochains c F (periodCoefficients c))) :=
  (periodKoszul_descent c F b V W hV hW hb).of_iso (periodKoszulIso c F).symm

/-- Paper: BMS Lemma 7.3 and Proposition 9.14. The Čech complex of `𝔸_inf` has derived `p`-complete
cohomology on every principal open. -/
theorem cechAinf_complete (b : BasisOpens 𝓑) : completeCohomology (p.val : A)
    ((valueAt b).obj (Q.obj (cechAinfCochains c F (periodCoefficients c)))) := fun i =>
  (periodKoszul_complete c F b i).of_linearEquiv
    ((homologyFunctor _ i).mapIso ((valueAt b).mapIso (periodKoszulIso c F).symm)).toLinearEquiv

end Transport

section Arrow

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The map from the Koszul complex to
`principalSections`: the inverse of `cechKoszulIso` followed by `cechAinfArrow`. -/
@[expose] def koszulArrow : periodKoszul c F ⟶ principalSections c (smoothModel c E) :=
  (periodKoszulIso c F).inv ≫ cechAinfArrow c F

theorem periodKoszulIso_arrow : (periodKoszulIso c F).hom ≫ koszulArrow c F = cechAinfArrow c F :=
  Iso.hom_inv_id_assoc _ _

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47, and Proposition 9.14. The field
`almost` of `SeparatedModel` for the Koszul complex, from almost exactness modulo `p` of coverings by
affinoid perfectoid objects. -/
theorem koszulArrow_almost (h : PerfectoidCechObligation c hX (affineGenericBase c E))
    (b : BasisOpens 𝓑) : Coefficient.Almost q α ((valueAt b).map (koszulArrow c F)) := by
  rw [koszulArrow, Functor.map_comp]
  exact Coefficient.almost_pre q α _ _ inferInstance (cechAinfArrow_almost_of_obligation c F h b)

end Arrow

section Remaining

/-- The field `separated` of `SeparatedModel` for the Koszul complex. This is a hypothesis below. -/
@[expose] def KoszulSeparated : Prop :=
  ∀ b i, Coefficient.Separated α ((Hμ i).obj ((valueAt b).obj (periodKoszul c F)))

/-- The field `detected` of `SeparatedModel` for the Koszul complex. This is a hypothesis below. -/
@[expose] def KoszulDetected : Prop := DetectedOnPairs c (periodKoszul c F)

/-- The empty open satisfies `separated`, so this field has content only on nonempty opens. -/
theorem koszulSeparated_iff : KoszulSeparated c F ↔ ∀ b : BasisOpens 𝓑, b.open ≠ ⊥ → ∀ i,
    Coefficient.Separated α ((Hμ i).obj ((valueAt b).obj (periodKoszul c F))) := by
  refine ⟨fun h b _ => h b, fun h b i => ?_⟩
  by_cases hb : b.open = ⊥
  · exact fun x _ => modHomology_zero (periodMu c) (periodKoszul_empty c F hb) i x
  · exact h b hb i

/-- The field `detected` has content only for coverings in which neither member contains the whole open.
For such a covering the open and both members are nonempty. -/
theorem koszulDetected_iff : KoszulDetected c F ↔
    ∀ (b V W : BasisOpens 𝓑) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open),
      b.open ≤ V.open ⊔ W.open → ¬ b.open ≤ V.open → ¬ b.open ≤ W.open →
        ∀ (i : ℤ) (x : (Hμ i).obj ((valueAt b).obj (periodKoszul c F))),
          (Hμ i).map ((restrictValue (basisHom hV)).app (periodKoszul c F)) x = 0 →
          (Hμ i).map ((restrictValue (basisHom hW)).app (periodKoszul c F)) x = 0 → x = 0 :=
  detectedOnPairs_iff c (periodKoszul c F)

end Remaining

section Assembly

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Propositions 9.13 and 9.14. The separated model on
the Koszul complex, from the obligation modulo `p` and the two remaining fields. -/
@[expose] def koszulModel (h : PerfectoidCechObligation c hX (affineGenericBase c E))
    (hs : KoszulSeparated c F) (hd : KoszulDetected c F) : SeparatedModel c (smoothModel c E) where
  complex := periodKoszul c F
  map := koszulArrow c F
  descent := periodKoszul_descent c F
  complete := periodKoszul_complete c F
  almost := koszulArrow_almost c F h
  separated := hs
  detected := hd

/-- Paper: BMS Proposition 9.14, pp. 77–80; Complete I.3.5.3.1, pp. 102–103. Mayer–Vietoris on the principal
formal opens of `E`, from the obligation modulo `p` and the two remaining fields. -/
theorem koszul_principalMayerVietoris (h : PerfectoidCechObligation c hX (affineGenericBase c E))
    (hs : KoszulSeparated c F) (hd : KoszulDetected c F) :
    PrincipalMayerVietoris c (smoothModel c E) :=
  (koszulModel c F h hs hd).principalMayerVietoris c (smoothModel c E)

/-- Paper: BMS Theorem 9.4(iii), p. 70, and Proposition 9.14. Under the same hypotheses the arrow from the
décalage of pro-étale cohomology to the sections of `AΩ` is an isomorphism. -/
theorem koszul_formalSections_isIso (h : PerfectoidCechObligation c hX (affineGenericBase c E))
    (hs : KoszulSeparated c F) (hd : KoszulDetected c F) :
    IsIso (proEtaleToFormalSections c (smoothModel c E)) :=
  smooth_formalSections_isIso_of_model c E (koszulModel c F h hs hd)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Under the same hypotheses the
comparison map of the fixed chart with the formal model is an isomorphism. -/
theorem koszul_frameMap_isIso [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
    (h : PerfectoidCechObligation c hX (affineGenericBase c E))
    (hs : KoszulSeparated c F) (hd : KoszulDetected c F) :
    IsIso (DirectComparison.FrameMap.map c F) :=
  DirectComparison.FrameMap.map_iso_of_descent c F h (koszul_principalMayerVietoris c F h hs hd)

/-- Paper: BMS Proposition 9.14, pp. 77–80. The exact condition when only `separated` is assumed: then
Mayer–Vietoris holds if and only if the classes of the Koszul complex modulo `μ` which vanish on both
members of a covering form an acyclic complex under the Bockstein. The field `detected` says that these
classes are zero. -/
theorem koszul_principalMayerVietoris_iff
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) (hs : KoszulSeparated c F) :
    PrincipalMayerVietoris c (smoothModel c E) ↔ KilledClassesExact c (periodKoszul c F) :=
  principalMayerVietoris_iff_of_model c (smoothModel c E) (periodKoszul c F) (koszulArrow c F)
    (periodKoszul_descent c F) fun b =>
      Coefficient.isIso_of_separated q α (periodMu c) (almostElement_rec c) (almostElement_dvd c) _
        (periodKoszul_complete c F b) (principalSections_complete c (smoothModel c E) b)
        (koszulArrow_almost c F h b) (hs b)

end Assembly

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
