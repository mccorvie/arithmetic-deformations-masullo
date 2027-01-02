module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparated_Projection
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_KoszulSeparatedAssembly

/-!
# The Koszul complex of a localized frame is separated modulo `μ`

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 9.13, pp. 76–77, and Proposition 9.14. We prove
the property `KoszulSeparated` of the Koszul complex of `𝔸_inf` on the localized Kummer limit, which was a
hypothesis of `PrismaticAOmega_KoszulSeparatedAssembly`.

* `periodKoszul_separated` is this property. It has no hypothesis on the frame, so the case in which the
  localized limit is zero is included.
* `periodWeight` is the coordinate with a given fractional exponent vector, as an arrow from the Koszul
  complex to the Koszul complex `weightKoszul` of an integral summand.
* `periodWeight_injective`: these arrows are jointly injective on the cohomology modulo `μ`, in all
  degrees, also in degree zero. `periodWeight_restrict`: they commute with restriction.
* `koszulDetected_of_weights` reduces the property `KoszulDetected` to the integral summands. That
  property of the summands is not proved here.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open CategoryTheory CategoryTheory.Limits Opposite Ideal KummerTorus EtaleKummerTower TauCeti
open LocalizedTower AOmega AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze AOmega.ModMuBypass
open PeriodChart DerivedCategory AOmega.PrincipalCech
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic localWittAlgebra

section Transfer

variable {A : Type 1} [CommRing A] {k : Type} [CommRing k]

/-- Boundaries modulo an element only depend on the underlying groups and operators. -/
private theorem boundary_transfer {V : ModuleCat.{1} A} {S : Type} [AddCommGroup S] [Module k S]
    (t : A) (u : k) (e : V ≃+ S) (he : ∀ v, e (t • v) = u • e v) {n : ℕ}
    (δ : Fin n → Module.End A V) (D : Fin n → Module.End k S) (hD : ∀ j v, e (δ j v) = D j (e v))
    (m : ℕ) (x : (Fin (m + 1) ↪o Fin n) → V) :
    (∃ v y, x = koszulDifferential δ m v + t • y) ↔
      Boundary u (differential D m) (fun I => e (x I)) := by
  have hd (v : (Fin m ↪o Fin n) → V) (I) :
      e (koszulDifferential δ m v I) = differential D m (fun K => e (v K)) I := by
    rw [koszulDifferential_apply, map_sum]
    simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, map_zsmul, hD]
  constructor
  · rintro ⟨v, y, rfl⟩
    refine ⟨fun K => e (v K), fun I => e (y I), funext fun I => ?_⟩
    rw [Pi.add_apply, map_add, hd, Pi.smul_apply, he]; rfl
  · rintro ⟨v, y, h⟩
    refine ⟨fun K => e.symm (v K), fun I => e.symm (y I), funext fun I => e.injective ?_⟩
    rw [Pi.add_apply, map_add, hd, Pi.smul_apply, he, e.apply_symm_apply]
    simp only [e.apply_symm_apply]
    exact congrFun h I

end Transfer

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "α" n:max => (fractionalCharacter c n - 1)
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "N" => LiftAway I
local notation "𝔞" => periodConstants c
local notation "Hμ" => @modHomology (LargeRing (Ainf c)) _ (periodMu c)

private theorem constants_mu : 𝔞 (periodMu c) = μ := by rfl

private theorem constants_almost (k : ℕ) : 𝔞 (almostElement c k) = α k := by rfl

section Value

variable {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "d" => VerySmallFrame.d F
local notation "g" => VerySmallFrame.torus F
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "𝕎" f:max => WittVector q (SpecialTilt q (LocalLimit c d g f))
local notation "P" => ainfModules c d g 𝔞
local notation "δ" => constantDifference (ainfModules_constants c d g 𝔞)
  (fun i => ainfAction c d g (direction c d i)) (fun i => ainfModules_action c d g 𝔞 (direction c d i))

/-- The value at `b` without the universe lift. -/
private def downValue (b : BasisOpens 𝓑) : (P).obj (op b) ≃+ 𝕎 (equation c b) :=
  (AddEquiv.ulift : ULift.{1} (𝕎 (equation c b)) ≃+ 𝕎 (equation c b))

private theorem downValue_smul (b : BasisOpens 𝓑) (t : LargeRing (Ainf c)) (v : (P).obj (op b)) :
    downValue c F b (t • v) = 𝔞 t • downValue c F b v :=
  (Algebra.smul_def (𝔞 t) (downValue c F b v)).symm

private theorem downValue_difference (b : BasisOpens 𝓑) (i : Fin d) (v : (P).obj (op b)) :
    downValue c F b (((δ i).app (op b)).hom v) =
      localDifference c F (equation c b) i (downValue c F b v) :=
  congrArg (fun w => w - v.down)
    (DFunLike.congr_fun (ainfAction_equation c F (direction c d i) b) v.down)

variable {t : LargeRing (Ainf c)} {s : ℕ → LargeRing (Ainf c)}

private theorem downValue_mu (ht : 𝔞 t = μ) (b : BasisOpens 𝓑) (v : (P).obj (op b)) :
    downValue c F b (t • v) = μ • downValue c F b v := by
  rw [downValue_smul, ht]

private theorem downValue_almost (hs : ∀ k, 𝔞 (s k) = α k) (b : BasisOpens 𝓑) (k : ℕ)
    (v : (P).obj (op b)) : downValue c F b ((s k) ^ 2 • v) = (α k) ^ 2 • downValue c F b v := by
  rw [downValue_smul, map_pow, hs]

private theorem ainf_boundary (ht : 𝔞 t = μ) (b : BasisOpens 𝓑) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin d) → (P).obj (op b)) :
    KoszulBoundary t b δ m x ↔ Boundary μ
      (differential (localDifference c F (equation c b)) m) (fun K => downValue c F b (x K)) :=
  boundary_transfer t μ (downValue c F b) (downValue_mu c F ht b)
    (fun i => ((δ i).app (op b)).hom) _ (downValue_difference c F b) m x

/-- The value of the presheaf of integral summands at `b` without the universe lift. -/
private def downWeight (b : BasisOpens 𝓑) : (weightModules c F 𝔞).obj (op b) ≃+ N (openLift c F b) :=
  (AddEquiv.ulift : ULift.{1} (N (openLift c F b)) ≃+ N (openLift c F b))

private theorem downWeight_mu (ht : 𝔞 t = μ) (b : BasisOpens 𝓑)
    (v : (weightModules c F 𝔞).obj (op b)) :
    downWeight c F b (t • v) = μ • downWeight c F b v := by
  rw [← ht]; exact (Algebra.smul_def (𝔞 t) (downWeight c F b v)).symm

private theorem weight_boundary (ht : 𝔞 t = μ) (b : BasisOpens 𝓑) (z : J) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin d) → (weightModules c F 𝔞).obj (op b)) :
    KoszulBoundary t b (weightOperator c F 𝔞 z) m x ↔ Boundary μ
      (differential (weightDifference c F (openLift_isLift c F b) z) m)
        (fun K => downWeight c F b (x K)) :=
  boundary_transfer t μ (downWeight c F b) (downWeight_mu c F ht b)
    (fun i => ((weightOperator c F 𝔞 z i).app (op b)).hom) _ (fun _ _ => rfl) m x

private theorem ainf_empty (b : BasisOpens 𝓑) (h : Subsingleton (LocalLimit c d g (equation c b))) :
    Subsingleton ((P).obj (op b)) := by
  have h₁ : Subsingleton (SpecialTilt q (LocalLimit c d g (equation c b))) := inferInstance
  have h₂ : Subsingleton (𝕎 (equation c b)) :=
    ⟨fun _ _ => WittVector.ext fun _ => h₁.elim _ _⟩
  exact (downValue c F b).injective.subsingleton

section Nonunit

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

private theorem ainf_regular (ht : 𝔞 t = μ) (b : BasisOpens 𝓑) :
    IsSMulRegular ((P).obj (op b)) t := fun x y h =>
  (downValue c F b).injective ((localWitt_coefficients c F (equation c b)).regular
    ((downValue_mu c F ht b x).symm.trans
      ((congrArg (downValue c F b) h).trans (downValue_mu c F ht b y))))

private theorem ainf_division (ht : 𝔞 t = μ) (hs : ∀ k, 𝔞 (s k) = α k) (b : BasisOpens 𝓑)
    (x : (P).obj (op b)) (hx : ∀ k, ∃ y, t • y = (s k) ^ 2 • x) : ∃ y, t • y = x := by
  obtain ⟨y, hy⟩ := muDivision c (localWitt_coefficients c F (equation c b)) (downValue c F b x)
    fun k => by
      obtain ⟨y, hy⟩ := hx k
      exact ⟨downValue c F b y, (downValue_mu c F ht b y).symm.trans
        ((congrArg (downValue c F b) hy).trans (downValue_almost c F hs b k x))⟩
  refine ⟨(downValue c F b).symm y, (downValue c F b).injective ?_⟩
  rw [downValue_mu c F ht, AddEquiv.apply_symm_apply, hy]

private theorem ainf_saturated (ht : 𝔞 t = μ) (hs : ∀ k, 𝔞 (s k) = α k) (b : BasisOpens 𝓑) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin d) → (P).obj (op b))
    (hx : ∀ k, KoszulBoundary t b δ m ((s k) ^ 2 • x)) : KoszulBoundary t b δ m x :=
  (ainf_boundary c F ht b m x).mpr (localBoundary_saturated c F (equation c b) m _ fun k => by
    have h := (ainf_boundary c F ht b m _).mp (hx k)
    have e : (fun K => downValue c F b (((s k) ^ 2 • x) K)) =
        (α k) ^ 2 • fun K => downValue c F b (x K) :=
      funext fun K => downValue_almost c F hs b k (x K)
    rwa [e] at h)

private theorem ainf_mu_detect (ht : 𝔞 t = μ) (b : BasisOpens 𝓑) (x : (P).obj (op b))
    (hx : ∀ z : J, ∃ y, t • y = ((weightProjection c F 𝔞 z).app (op b)).hom x) :
    ∃ y, t • y = x := by
  obtain ⟨y, hy⟩ := localWitt_mu_detect c F (openLift_isLift c F b) (downValue c F b x) fun z => by
    obtain ⟨y, hy⟩ := hx z
    exact ⟨downWeight c F b y,
      (downWeight_mu c F ht b y).symm.trans (congrArg (downWeight c F b) hy)⟩
  refine ⟨(downValue c F b).symm y, (downValue c F b).injective ?_⟩
  rw [downValue_mu c F ht, AddEquiv.apply_symm_apply, hy]

private theorem ainf_boundary_detect (ht : 𝔞 t = μ) (b : BasisOpens 𝓑) (m : ℕ)
    (x : (Fin (m + 1) ↪o Fin d) → (P).obj (op b))
    (hx : ∀ z : J, KoszulBoundary t b (weightOperator c F 𝔞 z) m
      (fun K => ((weightProjection c F 𝔞 z).app (op b)).hom (x K))) : KoszulBoundary t b δ m x :=
  (ainf_boundary c F ht b m x).mpr (localBoundary_detect c F (openLift_isLift c F b) m _ fun z =>
    (weight_boundary c F ht b z m _).mp (hx z))

end Nonunit

end Value

section Main

variable {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))

/-- Paper: BMS Lemma 9.13, pp. 76–77. If the localized Kummer limit over `b` is zero, then so is the
cohomology modulo `μ` of the value at `b` of the Koszul complex. -/
private theorem periodKoszul_zero (b : BasisOpens 𝓑)
    (h : Subsingleton (LocalLimit c F.d F.torus (equation c b))) (i : ℤ)
    (x : (Hμ i).obj ((valueAt b).obj (periodKoszul c F))) : x = 0 := by
  have h₀ := ainf_empty c F b h
  exact koszulValue_detect _ (periodMu c) b (ι := Empty) (fun z => z.elim) (fun z => z.elim) _
    (fun z => z.elim) (fun z => z.elim) (fun z => z.elim) (fun _ _ _ => h₀.elim _ _)
    (fun _ _ => ⟨0, h₀.elim _ _⟩) (fun _ _ _ => ⟨0, 0, funext fun _ => h₀.elim _ _⟩) i x fun z => z.elim

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 9.13, pp. 76–77, and Proposition 9.14. On
every principal open, no nonzero cohomology class modulo `μ` of the Koszul complex of the localized frame
is killed by all the squares `([ε^{1/pⁿ}] - 1)²`. All degrees are included. This is the field `separated`
of `SeparatedModel`. -/
theorem periodKoszul_separated : KoszulSeparated c F := by
  intro b i
  rcases localized_zero_or_nonunit c F (equation c b) with h | h
  · exact fun x _ => periodKoszul_zero c F b h i x
  · exact koszulValue_separated _ (periodMu c) b (almostElement c) _ (ainf_regular c F (constants_mu c) b)
      (ainf_division c F (constants_mu c) (constants_almost c) b)
      (ainf_saturated c F (constants_mu c) (constants_almost c) b) i

/-- Paper: BMS §9.2, pp. 70–72. The Koszul complex of the operators `χ_z(γᵢ) γᵢ - 1` on the integral
summands, for a fractional exponent vector `z`, as an object of the derived category of presheaves on
the principal opens. -/
@[expose] def weightKoszul (z : J) :
    DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} (LargeRing (Ainf c))) :=
  Q.obj (koszulCochains (weightModules c F 𝔞) (weightOperator c F 𝔞 z) (weightOperator_comm c F 𝔞 z))

section Weights

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: BMS §9.2, pp. 70–72. The coordinate with fractional exponent vector `z` as an arrow on Koszul
complexes. It is an arrow of presheaves, so it commutes with restriction. -/
@[expose] def periodWeight (z : J) : periodKoszul c F ⟶ weightKoszul c F z :=
  Q.map (koszulCochainsMap _ (weightOperator c F 𝔞 z) _ (weightOperator_comm c F 𝔞 z)
    (weightProjection c F 𝔞 z) (weightProjection_operator c F 𝔞 z))

/-- Paper: BMS Lemma 9.13, pp. 76–77. On every principal open the coordinates with all fractional
exponent vectors are jointly injective on the cohomology modulo `μ`. All degrees are included, in
particular degree zero. -/
theorem periodWeight_injective (b : BasisOpens 𝓑) (i : ℤ)
    (x : (Hμ i).obj ((valueAt b).obj (periodKoszul c F)))
    (hx : ∀ z, (Hμ i).map ((valueAt b).map (periodWeight c F z)) x = 0) : x = 0 :=
  koszulValue_detect _ (periodMu c) b (fun _ => weightModules c F 𝔞) (weightOperator c F 𝔞) _
    (weightOperator_comm c F 𝔞) (weightProjection c F 𝔞) (weightProjection_operator c F 𝔞)
    (ainf_regular c F (constants_mu c) b) (ainf_mu_detect c F (constants_mu c) b)
    (ainf_boundary_detect c F (constants_mu c) b) i x hx

/-- The coordinates commute with restriction on cohomology modulo `μ`. -/
theorem periodWeight_restrict {b V : BasisOpens 𝓑} (j : V ⟶ b) (z : J) (i : ℤ)
    (x : (Hμ i).obj ((valueAt b).obj (periodKoszul c F))) :
    (Hμ i).map ((restrictValue j).app (weightKoszul c F z))
        ((Hμ i).map ((valueAt b).map (periodWeight c F z)) x) =
      (Hμ i).map ((valueAt V).map (periodWeight c F z))
        ((Hμ i).map ((restrictValue j).app (periodKoszul c F)) x) := by
  have h := congrArg (fun r => (Hμ i).map r) ((restrictValue j).naturality (periodWeight c F z))
  have h' := ((Hμ i).map_comp _ _).symm.trans (h.trans ((Hμ i).map_comp _ _))
  exact ConcreteCategory.congr_hom h' x

end Weights

/-- Paper: BMS Proposition 9.14, pp. 77–80. The field `detected` for the Koszul complex follows from the
same property of the Koszul complex of every integral summand. The latter is a hypothesis here. -/
theorem koszulDetected_of_weights (h : ∀ z, DetectedOnPairs c (weightKoszul c F z)) :
    KoszulDetected c F := by
  rw [koszulDetected_iff]
  intro b V W hV hW hb hV' hW' i x h₁ h₂
  rcases localized_zero_or_nonunit c F (equation c b) with h₀ | h₀
  · exact periodKoszul_zero c F b h₀ i x
  · refine periodWeight_injective c F b i x fun z => ?_
    refine (detectedOnPairs_iff c (weightKoszul c F z)).mp (h z) b V W hV hW hb hV' hW' i _ ?_ ?_
    · rw [periodWeight_restrict, h₁, map_zero]
    · rw [periodWeight_restrict, h₂, map_zero]

end Main

end Masullo.Foundations.PrismaticSite.LocalizedWeights
