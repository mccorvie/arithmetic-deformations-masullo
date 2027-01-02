module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalMayerVietoris
import Mathlib.RingTheory.WittVector.Complete

/-!
# Derived completeness of the Koszul complex on the localized Kummer limit

Paper: Complete Theorems I.3.5.3.1 and I.3.5.3.2, pp. 102–103; BMS Lemma 7.3 and Proposition 9.14.
The tilt of any ring is perfect and `p` vanishes in it. Hence its Witt vectors are `p`-adically
complete. The zero ring is allowed, and it has to be treated separately because it does not have
characteristic `p`. Derived completeness, that is, bijectivity of the telescope of `p`, passes to
finite products, kernels and cokernels, hence to the cohomology of the Koszul complex.

The values here are the values of the Koszul complex on every principal open, also on the empty
one. Nothing is said on cohomology modulo `μ`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Ideal KummerTorus
open EtaleKummerTower Masullo.ADI.Scholze AOmega AOmega.FormalLeg DerivedCategory
open scoped TensorProduct NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Terms

universe u

variable {A : Type u} [CommRing A]

/-- Paper: BMS Lemma 7.3. If every term of a complex is derived `a`-complete, then so is every
cohomology module. -/
theorem completeCohomology_of_terms (a : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (h : ∀ i, TauCeti.IsDerivedComplete (span {a}) (K.X i)) : completeCohomology a (Q.obj K) := by
  intro i
  have hk := (h _).ker (h _) (K.sc i).g.hom
  have hq := (h _).quotient_range hk (K.sc i).moduleCatToCycles
  exact hq.of_linearEquiv ((homologyFunctorFactors _ i).app K ≪≫
    (K.sc i).moduleCatHomologyIso).symm.toLinearEquiv

/-- A zero module is derived complete. -/
theorem derivedComplete_of_subsingleton (a : A) (M : Type*) [AddCommGroup M] [Module A M]
    [Subsingleton M] : TauCeti.IsDerivedComplete (span {a}) M :=
  TauCeti.isDerivedComplete_span_singleton_iff.mpr
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end Terms

section Witt

variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]

/-- Paper: BMS Lemma 7.3. The Witt vectors of a perfect ring in which `p = 0` are derived
`p`-complete. The zero ring is allowed. -/
theorem witt_derivedComplete (h₀ : (p : B) = 0) (hb : Function.Bijective fun x : B => x ^ p) :
    TauCeti.IsDerivedComplete (span {(p : WittVector p B)}) (WittVector p B) := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton (WittVector p B) := ⟨fun _ _ => WittVector.ext fun _ => hB.elim _ _⟩
    exact derivedComplete_of_subsingleton _ _
  · have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h₀
    have : PerfectRing B p := ⟨hb⟩
    exact TauCeti.IsDerivedComplete.of_isAdicComplete

/-- Derived completeness over any ring of constants, in the large universe. The telescope of `p`
only depends on the additive group. -/
theorem liftedWitt_derivedComplete {A : Type 1} [CommRing A] (h₀ : (p : B) = 0)
    (hb : Function.Bijective fun x : B => x ^ p) (a : A →+* WittVector p B) :
    TauCeti.IsDerivedComplete (span {(p : A)}) (liftedModule a) := by
  have h := TauCeti.isDerivedComplete_span_singleton_iff.mp (witt_derivedComplete h₀ hb)
  rw [TauCeti.isDerivedComplete_span_singleton_iff]
  let e : (ℕ → WittVector p B) ≃ (ℕ → liftedModule a) :=
    ⟨fun v n => ULift.up (v n), fun v n => (v n).down, fun _ => rfl, fun _ => rfl⟩
  have he : ⇑(TauCeti.telescope (liftedModule a) (p : A)) =
      e ∘ TauCeti.telescope (WittVector p B) (p : WittVector p B) ∘ e.symm := by
    funext x n
    simp only [Function.comp_apply, TauCeti.telescope_apply]
    refine congrArg ULift.up ?_
    refine Eq.trans ?_ (TauCeti.telescope_apply (p : WittVector p B) (e.symm x) n).symm
    exact congrArg (fun t => (x n).down - t * (x (n + 1)).down) (map_natCast a p)
  rw [he]
  exact e.bijective.comp (h.comp e.symm.bijective)

/-- The Witt vectors of the tilt of any ring are derived `p`-complete, over any ring of
constants. -/
theorem tiltWitt_derivedComplete {A : Type 1} [CommRing A] (R : Type) [CommRing R]
    (a : A →+* WittVector p (SpecialTilt p R)) :
    TauCeti.IsDerivedComplete (span {(p : A)}) (liftedModule a) :=
  liftedWitt_derivedComplete specialTilt_prime specialTilt_perfect a

end Witt

section Koszul

variable {B : Type 1} [Category.{0} B] {A : Type 1} [CommRing A] {n : ℕ}

/-- If the value of the presheaf at `b` is derived complete, then so are the values at `b` of the
terms of the Koszul complex. -/
theorem koszulCochains_derivedComplete (a : A) (F : Bᵒᵖ ⥤ ModuleCat.{1} A) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (b : Bᵒᵖ)
    (hF : TauCeti.IsDerivedComplete (span {a}) (F.obj b)) (i : ℤ) :
    TauCeti.IsDerivedComplete (span {a}) (((koszulCochains F δ h).X i).obj b) := by
  by_cases hi : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = i
  · obtain ⟨k, hk⟩ := hi
    have hP : TauCeti.IsDerivedComplete (span {a}) ((Fin k ↪o Fin n) → F.obj b) := .pi fun _ => hF
    exact hP.of_linearEquiv (((koszulPresheaf F δ h).extendXIso
      ComplexShape.embeddingUpNat hk).symm.app b).toLinearEquiv
  · have hz := (((koszulPresheaf F δ h).isZero_extend_X ComplexShape.embeddingUpNat i
      fun k hk => hi ⟨k, hk⟩)).obj b
    have : Subsingleton (((koszulCochains F δ h).X i).obj b) :=
      ModuleCat.subsingleton_of_isZero hz
    exact derivedComplete_of_subsingleton _ _

/-- If the value of the presheaf at `b` is zero, then so are the values at `b` of the terms of the
Koszul complex. -/
theorem koszulCochains_subsingleton (F : Bᵒᵖ ⥤ ModuleCat.{1} A) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (b : Bᵒᵖ) (hF : Subsingleton (F.obj b)) (i : ℤ) :
    Subsingleton (((koszulCochains F δ h).X i).obj b) := by
  by_cases hi : ∃ k : ℕ, ComplexShape.embeddingUpNat.f k = i
  · obtain ⟨k, hk⟩ := hi
    exact (((koszulPresheaf F δ h).extendXIso
      ComplexShape.embeddingUpNat hk).app b).toLinearEquiv.toEquiv.subsingleton_congr.mpr
        (inferInstanceAs (Subsingleton ((Fin k ↪o Fin n) → F.obj b)))
  · exact ModuleCat.subsingleton_of_isZero ((((koszulPresheaf F δ h).isZero_extend_X
      ComplexShape.embeddingUpNat i fun k hk => hi ⟨k, hk⟩)).obj b)

/-- The value at `b` of a complex of presheaves, as a complex of modules. -/
@[expose] def valueComplex (b : Bᵒᵖ) (K : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    CochainComplex (ModuleCat.{1} A) ℤ :=
  (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj b).mapHomologicalComplex _).obj K

/-- The derived value at `b` is represented by the complex of values. -/
@[expose] def valueComplexIso (b : B) (K : CochainComplex (Bᵒᵖ ⥤ ModuleCat.{1} A) ℤ) :
    (valueAt b).obj (Q.obj K) ≅ Q.obj (valueComplex (op b) K) :=
  (((evaluation Bᵒᵖ (ModuleCat.{1} A)).obj (op b)).mapDerivedCategoryFactors).app K

/-- Paper: BMS Lemma 7.3 and Proposition 9.14. If the value of the presheaf at `b` is derived
complete, then the value at `b` of the Koszul complex has derived complete cohomology. -/
theorem koszulCochains_complete (a : A) (F : Bᵒᵖ ⥤ ModuleCat.{1} A) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (b : B)
    (hF : TauCeti.IsDerivedComplete (span {a}) (F.obj (op b))) :
    completeCohomology a ((valueAt b).obj (Q.obj (koszulCochains F δ h))) := fun i =>
  (completeCohomology_of_terms a (valueComplex (op b) (koszulCochains F δ h))
    (koszulCochains_derivedComplete a F δ h (op b) hF) i).of_linearEquiv
      ((homologyFunctor _ i).mapIso (valueComplexIso b (koszulCochains F δ h))).symm.toLinearEquiv

/-- If the value of the presheaf at `b` is zero, then the value at `b` of the Koszul complex is
zero in the derived category. -/
theorem koszulCochains_isZero (F : Bᵒᵖ ⥤ ModuleCat.{1} A) (δ : Fin n → (F ⟶ F))
    (h : ∀ i j, δ i ≫ δ j = δ j ≫ δ i) (b : B) (hF : Subsingleton (F.obj (op b))) :
    IsZero ((valueAt b).obj (Q.obj (koszulCochains F δ h))) := by
  have hz : IsZero (valueComplex (op b) (koszulCochains F δ h)) :=
    (IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.hom_ext _ _ fun i =>
      (@ModuleCat.isZero_of_subsingleton _ _ _
        (koszulCochains_subsingleton F δ h (op b) hF i)).eq_of_src _ _)
  exact (Q.map_isZero hz).of_iso (valueComplexIso b (koszulCochains F δ h))

end Koszul

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "Γ" => gamma q d O
local notation "W₀" => WittVector q (PreTilt O q)

section Values

variable {A : Type 1} [CommRing A] {k : ℕ}

/-- Paper: BMS Definition 5.4(vi), p. 46. The values of `𝔸_inf` of the localized Kummer limit are
derived `p`-complete, on every principal open and over every ring of constants. -/
theorem ainfModules_complete (a : A →+* W₀) (b : (BasisOpens 𝓑)ᵒᵖ) :
    TauCeti.IsDerivedComplete (span {(q : A)}) ((ainfModules c d g a).obj b) :=
  tiltWitt_derivedComplete ((limitPresheaf c d g).obj b) ((ainfConstants c d g b.unop).comp a)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3 and Proposition 9.14. On every
principal open the Koszul complex on `𝔸_inf` has derived `p`-complete cohomology. The map `g` is
not assumed to be étale. -/
theorem ainfKoszul_complete (a : A →+* W₀) (γ : Fin k → Γ) (b : BasisOpens 𝓑) :
    completeCohomology (q : A) ((valueAt b).obj (Q.obj (ainfKoszul c d g a γ))) :=
  koszulCochains_complete _ _ _ _ b (ainfModules_complete c d g a (op b))

/-- On the empty open every value of the Koszul complex is zero. -/
theorem ainfKoszul_empty (a : A →+* W₀) (γ : Fin k → Γ) {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    IsZero ((valueAt b).obj (Q.obj (ainfKoszul c d g a γ))) := by
  have := (tilt_empty c d g h).2.2
  exact koszulCochains_isZero _ _ _ b
    (inferInstanceAs (Subsingleton (ULift.{1} ((ainfPresheaf c d g).obj (op b)))))

end Values

section Period

variable [PeriodPair c] {k : ℕ}

/-- Paper: Complete Theorems I.3.5.3.1 and I.3.5.3.2, pp. 102–103; BMS Proposition 9.14. The Koszul
complex over `𝔸_inf(𝒪_C)` has the property required by the field `complete` of `SeparatedModel`, on
every principal open, including the empty one. -/
theorem ainfKoszul_period_complete (γ : Fin k → Γ) (b : BasisOpens 𝓑) :
    completeCohomology (p.val : LargeRing (Ainf c))
      ((valueAt b).obj (Q.obj (ainfKoszul c d g (periodConstants c) γ))) :=
  ainfKoszul_complete c d g (periodConstants c) γ b

/-- The case `f = 0` of `ainfKoszul_period_complete`. The value there is the zero complex. -/
theorem ainfKoszul_period_complete_zero (γ : Fin k → Γ) :
    completeCohomology (p.val : LargeRing (Ainf c)) ((valueAt (principalObj ψ 0)).obj
      (Q.obj (ainfKoszul c d g (periodConstants c) γ))) :=
  ainfKoszul_period_complete c d g γ _

end Period

end Masullo.Foundations.PrismaticSite.LocalizedTower
