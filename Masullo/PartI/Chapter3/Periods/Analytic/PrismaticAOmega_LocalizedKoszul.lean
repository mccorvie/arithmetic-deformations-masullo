module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Complete
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Presheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Action
public import Masullo.ForMathlib.Algebra.Homology.Embedding.MapExtend
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul_Imports

/-!
# The Koszul complex and the continuous cochains of the localized Kummer limit

Paper: Complete Theorems I.3.5.3.1 and I.3.5.3.2, pp. 102–103; BMS Lemma 7.3 and Proposition 9.14.
On every principal open `b` the value of the complex `ainfKoszul` for the chosen generators
`direction c d` of the Kummer group is represented by the continuous inhomogeneous cochains of the
Kummer group with values in `𝔸_inf` of the localized limit at `b`. The comparison is a
quasi-isomorphism of complexes of presheaves. The representation has the weak topology, in which the
quotients `W_n(T/p)` are discrete. It is not the `p`-adic topology.

Together with `ainfKoszul_period_complete` this shows that the continuous cochains have derived
`p`-complete cohomology. The empty principal open is included. The file proves neither of the
properties `separated` and `detected` of `SeparatedModel`, and it does not compare the complex with
`principalSections`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower
open Masullo.ADI.Scholze AOmega AOmega.FormalLeg DerivedCategory TopRep PeriodChart
open scoped TensorProduct NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic scalarTopology scalarDiscrete

section Extend

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A]

/-- The derived value at `b` of a complex of presheaves in nonnegative degrees is represented by the
complex of its values. -/
@[expose] def extendValueIso (b : B) (K : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℕ) :
    (valueAt b).obj (Q.obj (K.extend ComplexShape.embeddingUpNat)) ≅
      Q.obj ((((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapHomologicalComplex _ |>.obj
        K).extend ComplexShape.embeddingUpNat) :=
  valueComplexIso b _ ≪≫ Q.mapIso (HomologicalComplex.mapExtendIso _ K _)

end Extend

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "Γ" => gamma q d O
local notation "W₀" => WittVector q (PreTilt O q)

section Comparison

variable {A : Type 1} [CommRing A] {r : ℕ}

/-- The presheaf of modules `𝔸_inf` is the presheaf underlying the localized Kummer
representations. The components are the identity. -/
@[expose] def ainfModulesIso (a : A →+* W₀) :
    raisedPresheaf a (localizedRepresentations c d g) ≅ ainfModules c d g a :=
  NatIso.ofComponents (fun b => show (raisedPresheaf a (localizedRepresentations c d g)).obj b ≅
    (ainfModules c d g a).obj b from Iso.refl ((ainfModules c d g a).obj b)) fun _ => rfl

theorem ainfModulesIso_apply (a : A →+* W₀) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (ainfPresheaf c d g).obj b) :
    ((ainfModulesIso c d g a).hom.app b).hom (ULift.up x) = ULift.up x := by rfl

/-- The operators of `ainfKoszul` are the operators `γᵢ - 1` of the localized Kummer
representations. -/
theorem ainfModulesIso_actsAs (a : A →+* W₀) (γ : Fin r → Γ) :
    ActsAs a (localizedRepresentations c d g) γ (ainfModulesIso c d g a)
      (constantDifference (ainfModules_constants c d g a) (fun i => ainfAction c d g (γ i))
        fun i => ainfModules_action c d g a (γ i)) := by
  intro i b x
  rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii). The complex of presheaves of
continuous cochains of the Kummer group with values in `𝔸_inf` of the localized limit. -/
@[expose] def ainfContinuous (a : A →+* W₀) :
    CochainComplex ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) ℤ :=
  (continuousPresheaf a (localizedRepresentations c d g)
    (localizedRepresentation_continuous c d g)).extend ComplexShape.embeddingUpNat

/-- Paper: BMS Lemma 7.3(ii). The comparison map from continuous cochains to the Koszul complex. -/
@[expose] def ainfComparison (a : A →+* W₀) (γ : Fin r → Γ) :
    ainfContinuous c d g a ⟶ ainfKoszul c d g a γ :=
  HomologicalComplex.extendMap
    (presheafComparison a (localizedRepresentations c d g) γ (ainfModulesIso c d g a)
      (constantDifference (ainfModules_constants c d g a) (fun i => ainfAction c d g (γ i))
        fun i => ainfModules_action c d g a (γ i))
      (localizedRepresentation_continuous c d g)
      (constantDifference_comm _ _ _ fun i j => ainfAction_comm c d g (γ i) (γ j))
      (ainfModulesIso_actsAs c d g a γ)) ComplexShape.embeddingUpNat

/-- Paper: BMS Lemma 7.3(ii). For procyclic generators the comparison map is a quasi-isomorphism of
complexes of presheaves on the principal opens. -/
theorem ainfComparison_quasiIso_of_basis (a : A →+* W₀) {γ : Fin r → Γ}
    (S : ProcyclicBasis q γ) : QuasiIso (ainfComparison c d g a γ) := by
  have := compactGroup c d
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
    (presheafComparison_quasiIso a _ γ _ _ _ _ _ S (localizedRepresentation_limit c d g))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii) and Proposition 9.14. For the
generators of the Kummer group given by the chosen roots of unity the comparison map is a
quasi-isomorphism. -/
theorem ainfComparison_quasiIso (a : A →+* W₀) :
    QuasiIso (ainfComparison c d g a (direction c d)) :=
  ainfComparison_quasiIso_of_basis c d g a (kummerBasis c d)

/-- The comparison in the derived category of presheaves. -/
@[expose] def ainfComparisonIso (a : A →+* W₀) :
    Q.obj (ainfContinuous c d g a) ≅ Q.obj (ainfKoszul c d g a (direction c d)) :=
  haveI := ainfComparison_quasiIso c d g a
  asIso (Q.map (ainfComparison c d g a (direction c d)))

theorem ainfComparisonIso_hom (a : A →+* W₀) :
    (ainfComparisonIso c d g a).hom = Q.map (ainfComparison c d g a (direction c d)) := by rfl

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Lemma 7.3(ii) and Proposition 9.14. The value at
`b` of the Koszul complex is represented by the continuous cochains of the Kummer group with values
in the localized representation at `b`. -/
@[expose] def ainfKoszulValueIso (a : A →+* W₀) (b : BasisOpens 𝓑) :
    (valueAt b).obj (Q.obj (ainfKoszul c d g a (direction c d))) ≅
      Q.obj ((((raiseModules a).mapHomologicalComplex _).obj
        (continuousInhomogeneousCochains (localizedRepresentation c d g (op b))
          (localizedRepresentation_continuous c d g (op b)))).extend
            ComplexShape.embeddingUpNat) :=
  (valueAt b).mapIso (ainfComparisonIso c d g a).symm ≪≫
    extendValueIso b (continuousPresheaf a (localizedRepresentations c d g)
      (localizedRepresentation_continuous c d g))

end Comparison

section Period

variable [PeriodPair c]

/-- Paper: Complete Theorems I.3.5.3.1 and I.3.5.3.2, pp. 102–103; BMS Lemma 7.3(ii) and Proposition
9.14. Over `𝔸_inf(𝒪_C)` in the large universe, the value at `b` of the Koszul complex is the complex
of continuous cochains of the Kummer group with values in the localized representation at `b`, with
coefficients raised by `largeModD`. -/
@[expose] def ainfKoszulPeriodIso (b : BasisOpens 𝓑) :
    (valueAt b).obj (Q.obj (ainfKoszul c d g (periodConstants c) (direction c d))) ≅
      (largeModD (Ainf c)).obj (Q.obj
        ((continuousInhomogeneousCochains (localizedRepresentation c d g (op b))
          (localizedRepresentation_continuous c d g (op b))).extend
            ComplexShape.embeddingUpNat)) :=
  ainfKoszulValueIso c d g (periodConstants c) b ≪≫
    Q.mapIso (HomologicalComplex.mapExtendIso (largeMod (Ainf c)) _ _).symm ≪≫
      ((largeMod (Ainf c)).mapDerivedCategoryFactors.app _).symm

/-- Paper: BMS Lemma 7.3 and Proposition 9.14. The continuous cochains of the Kummer group with
values in the localized representation at `b` have derived `p`-complete cohomology. The empty
principal open is included. -/
theorem localizedCochains_complete (b : BasisOpens 𝓑) :
    completeCohomology (p.val : LargeRing (Ainf c)) ((largeModD (Ainf c)).obj (Q.obj
      ((continuousInhomogeneousCochains (localizedRepresentation c d g (op b))
        (localizedRepresentation_continuous c d g (op b))).extend
          ComplexShape.embeddingUpNat))) := fun i =>
  (ainfKoszul_period_complete c d g (direction c d) b i).of_linearEquiv
    ((homologyFunctor _ i).mapIso (ainfKoszulPeriodIso c d g b)).toLinearEquiv

end Period

end Masullo.Foundations.PrismaticSite.LocalizedTower
