module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights_Expansion

/-!
# Integral summand and fractional-weight expansion on all principal formal opens

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Lemma 9.6, pp. 70–72. For a
very small frame `F` on `R` we assemble the integral summands over the principal formal opens of
`𝒪_C ⊗ R` into a presheaf of rings and compare it with the presheaf `ainfPresheaf`, whose values
are the Witt vectors of the tilt of the localized Kummer limit. An equation of a principal open is
an arbitrary function in `𝒪_C ⊗ R`. It does not need to come from `R`.

* `integralPresheaf` is the presheaf of integral summands. `integralPresheafEquiv` computes its
  value on `D(f)` from any lift of `f`.
* `integralInclusion` is the map to `ainfPresheaf`. It is injective by
  `integralInclusion_injective`.
* `integralGamma` is the action of the topological generators of the Kummer group. It is trivial
  modulo `μ` by `integralGamma_mod`.
* `presheafExpansion` is the fractional-weight expansion of every value of `ainfPresheaf`, and
  `presheafCoordinate_restrict`, `presheafCoordinate_action` describe restriction and the Kummer
  action on the coordinates.
* `integral_empty` treats the empty open. `localized_zero_or_nonunit` treats the case in which the
  completed model is zero, where the tilt of the global tower is not defined.

BMS state the decomposition over `R`. The version over a principal open with an arbitrary equation
is an extension made here.

These are statements on rings. Nothing is said on the cohomology of the Kummer action, in
particular not on the cohomology modulo `μ`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower TauCeti LocalizedTower AOmega
open AOmega.FormalLeg EnlargedKummer Masullo.ADI.Scholze
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic localWittAlgebra

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Q" => WittVector.teichmuller q (Cyclo.ε c)
local notation "μ" => Q - 1
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "d" => VerySmallFrame.d F
local notation "g" => VerySmallFrame.torus F
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "N" => LiftAway I
local notation "ι" => toLiftAway I

section Empty

variable {f : 𝒪[Cyclo.C c] ⊗[ℤ] R}

/-- The integral summand is zero if the localized limit is zero, for example on the empty open. -/
theorem summand_empty [PeriodPair c] {x : M} (h : IsLift c F x f)
    [Subsingleton (LocalLimit c d g f)] : Subsingleton (N x) := by
  have := localStage_empty c d g f F.torus_etale
  have hu : IsUnit (0 : N x) := summand_unit c F h (isUnit_of_subsingleton _)
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hu)

variable (f) in
/-- Either the localized limit is zero, or the tilt of the normalized tower of the frame is
defined. Hence the nonunit hypothesis below only excludes the zero model. -/
theorem localized_zero_or_nonunit : Subsingleton (LocalLimit c d g f) ∨
    Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F)) := by
  by_cases h : IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))
  · left
    have h₁ := h.map (frameRestrict c F f)
    rw [map_natCast] at h₁
    exact subsingleton_of_unit h₁
  · exact Or.inr ⟨h⟩

end Empty

section Presheaf

variable [PeriodPair c]

/-- A lift of an equation of a principal open to the framed period algebra. -/
def openLift (b : BasisOpens 𝓑) : M := (exists_lift c F (equation c b)).choose

theorem openLift_isLift (b : BasisOpens 𝓑) : IsLift c F (openLift c F b) (equation c b) :=
  (exists_lift c F (equation c b)).choose_spec

private theorem equation_le {b V : BasisOpens 𝓑} (h : V.open ≤ b.open) :
    principalOpen ψ (equation c V) ≤ principalOpen ψ (equation c b) := by
  rwa [equation_open, equation_open]

/-- Paper: BMS §9.2, pp. 70–72. The integral summands over all principal formal
opens, as a presheaf of rings. -/
@[expose] def integralPresheaf : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} where
  obj b := CommRingCat.of (N (openLift c F b.unop))
  map {b V} i := CommRingCat.ofHom (summandRestrict c F (openLift_isLift c F b.unop)
    (openLift_isLift c F V.unop) (by
      rw [equation_open, equation_open]; exact basis_le i.unop)).toRingHom
  map_id b := CommRingCat.hom_ext (congrArg AlgHom.toRingHom
    (summandRestrict_id c F (openLift_isLift c F b.unop) _ _))
  map_comp {b V W} i i' := CommRingCat.hom_ext (congrArg AlgHom.toRingHom
    (summandRestrict_comp c F (openLift_isLift c F b.unop) (openLift_isLift c F V.unop)
      (openLift_isLift c F W.unop) _ _)).symm

/-- The map from the framed period algebra to the integral summand of a principal open. -/
@[expose] def toIntegral (b : BasisOpens 𝓑) : M →+* (integralPresheaf c F).obj (op b) :=
  (ι (openLift c F b)).toRingHom

theorem toIntegral_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) (y : M) :
    ((integralPresheaf c F).map i).hom (toIntegral c F b.unop y) = toIntegral c F V.unop y :=
  summandRestrict_apply c F (openLift_isLift c F b.unop) (openLift_isLift c F V.unop) _ y

/-- Paper: BMS §9.2, pp. 70–72. The value of the presheaf on `D(f)` is the integral
summand of any lift of `f`. -/
def integralPresheafEquiv {f : 𝒪[Cyclo.C c] ⊗[ℤ] R} {x : M} (h : IsLift c F x f) :
    N x ≃+* (integralPresheaf c F).obj (op (principalObj ψ f)) :=
  (summandChange c F h (openLift_isLift c F (principalObj ψ f))
    (equation_open c (principalObj ψ f)).symm).toRingEquiv

theorem integralPresheafEquiv_apply {f : 𝒪[Cyclo.C c] ⊗[ℤ] R} {x : M} (h : IsLift c F x f)
    (y : M) : integralPresheafEquiv c F h (ι x y) = toIntegral c F (principalObj ψ f) y :=
  (summandChange_apply c F h (openLift_isLift c F (principalObj ψ f))
    (equation_open c (principalObj ψ f)).symm (ι x y)).trans
      (summandRestrict_apply c F h (openLift_isLift c F (principalObj ψ f)) _ y)

/-- The integral summand of the empty open is zero. -/
theorem integral_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    Subsingleton ((integralPresheaf c F).obj (op b)) := by
  have : Subsingleton (LocalLimit c d g (equation c b)) := (presheaf_empty c d g h).2
  exact summand_empty c F (openLift_isLift c F b)

/-- The constants in the integral summand of a principal open. -/
@[expose] def integralConstants (b : BasisOpens 𝓑) : W₀ →+* (integralPresheaf c F).obj (op b) :=
  algebraMap W₀ (N (openLift c F b))

/-- Paper: BMS §9.2, pp. 70–72. The action of the topological generator `γᵢ` of the
Kummer group on the presheaf of integral summands. -/
def integralGamma (i : Fin F.d) : integralPresheaf c F ⟶ integralPresheaf c F where
  app b := CommRingCat.ofHom (summandGamma c F (openLift_isLift c F b.unop) i).toRingHom
  naturality b V _ := CommRingCat.hom_ext (RingHom.ext fun y =>
    (summandRestrict_gamma c F (openLift_isLift c F b.unop) (openLift_isLift c F V.unop)
      _ i y).symm)

theorem integralGamma_apply (i : Fin F.d) (b : BasisOpens 𝓑) (y : M) :
    ((integralGamma c F i).app (op b)).hom (toIntegral c F b y) =
      toIntegral c F b (frameGamma c F i y) :=
  summandGamma_apply c F (openLift_isLift c F b) i y

/-- Paper: BMS §9.2, pp. 70–72. On the integral summand of every principal open the
Kummer action is trivial modulo `μ`. -/
theorem integralGamma_mod (i : Fin F.d) (b : BasisOpens 𝓑)
    (y : (integralPresheaf c F).obj (op b)) :
    ∃ z, ((integralGamma c F i).app (op b)).hom y - y = integralConstants c F b (μ) * z := by
  obtain ⟨z, hz⟩ := summandGamma_mod c F (openLift_isLift c F b) i y
  exact ⟨z, hz.trans (Algebra.smul_def _ _)⟩

end Presheaf

section Comparison

private theorem scalars_eq (b : BasisOpens 𝓑) :
    localScalars c F (equation c b) = ainfConstants c d g b := by rfl

/-- The Kummer action on the values of `ainfPresheaf`, on the localized limit at an equation. -/
theorem ainfAction_equation (t : gamma q F.d O) (b : BasisOpens 𝓑) :
    ((ainfAction c d g t).app (op b)).hom = localWittAction c F (equation c b) t :=
  congrArg (fun u => WittVector.map (tiltMap q u))
    (localLimitAction_eq c d g (equation c b) t).symm

variable [PeriodPair c] [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]

/-- Paper: BMS §9.2, pp. 70–72. The inclusion of the integral summand in the Witt
vectors of the tilt of the localized Kummer limit, over all principal formal opens. -/
def integralInclusion : integralPresheaf c F ⟶ ainfPresheaf c d g where
  app b := CommRingCat.ofHom (summandToWitt c F (openLift_isLift c F b.unop)).toRingHom
  naturality b V i := CommRingCat.hom_ext (RingHom.ext fun y =>
    (summandToWitt_restrict c F (openLift_isLift c F b.unop) (openLift_isLift c F V.unop)
      (equation_le c (basis_le i.unop)) y).symm)

/-- The inclusion extends the map given by the Teichmüller coordinates. -/
theorem integralInclusion_apply (b : BasisOpens 𝓑) (y : M) :
    ((integralInclusion c F).app (op b)).hom (toIntegral c F b y) =
      frameLocalWitt c F (equation c b) y :=
  summandToWitt_apply c F (openLift_isLift c F b) y

theorem integralInclusion_constants (b : BasisOpens 𝓑) (a : W₀) :
    ((integralInclusion c F).app (op b)).hom (integralConstants c F b a) =
      ainfConstants c d g b a :=
  (summandToWitt c F (openLift_isLift c F b)).commutes a

/-- Paper: BMS §9.2, pp. 70–72. The integral summand is a subring, over every
principal open. -/
theorem integralInclusion_injective (b : BasisOpens 𝓑) :
    Function.Injective ((integralInclusion c F).app (op b)).hom :=
  summandToWitt_injective c F (openLift_isLift c F b)

/-- Paper: BMS §9.2, pp. 70–72. The inclusion is equivariant for the topological
generators of the Kummer group. -/
theorem integralInclusion_action (i : Fin F.d) :
    integralGamma c F i ≫ integralInclusion c F =
      integralInclusion c F ≫ ainfAction c d g (direction c F.d i) := by
  refine NatTrans.ext (funext fun b => CommRingCat.hom_ext (RingHom.ext fun y => ?_))
  refine (summandToWitt_action c F (openLift_isLift c F b.unop) i y).symm.trans ?_
  exact (DFunLike.congr_fun (ainfAction_equation c F (direction c F.d i) b.unop) _).symm

/-- The Teichmüller monomial with a fractional exponent vector over a principal open. -/
def presheafMonomial (b : BasisOpens 𝓑) (z : J) : (ainfPresheaf c d g).obj (op b) :=
  localMonomial c F (equation c b) z

omit [PeriodPair c] in
theorem presheafMonomial_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) (z : J) :
    ((ainfPresheaf c d g).map i).hom (presheafMonomial c F b.unop z) =
      presheafMonomial c F V.unop z :=
  localMonomial_restrict c F (equation_le c (basis_le i.unop)) z

omit [PeriodPair c] in
theorem presheafMonomial_action (i : Fin F.d) (b : BasisOpens 𝓑) (z : J) :
    ((ainfAction c d g (direction c F.d i)).app (op b)).hom (presheafMonomial c F b z) =
      ainfConstants c d g b (frameCharacter c F z i) * presheafMonomial c F b z :=
  (DFunLike.congr_fun (ainfAction_equation c F (direction c F.d i) b) _).trans
    (localMonomial_action c F i z)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Lemma 9.6, pp. 70–72.
The fractional-weight expansion of the value of `𝔸_inf` on an arbitrary principal formal open. -/
def presheafExpansion (b : BasisOpens 𝓑) :
    letI : Algebra W₀ ((ainfPresheaf c d g).obj (op b)) := (ainfConstants c d g b).toAlgebra
    AdicCompletion I (J →₀ N (openLift c F b)) ≃ₗ[W₀] (ainfPresheaf c d g).obj (op b) :=
  localExpansion c F (openLift_isLift c F b)

theorem presheafExpansion_single (b : BasisOpens 𝓑) (z : J)
    (y : (integralPresheaf c F).obj (op b)) :
    presheafExpansion c F b (AdicCompletion.of I (J →₀ N (openLift c F b)) (Finsupp.single z y)) =
      ((integralInclusion c F).app (op b)).hom y * presheafMonomial c F b z :=
  localExpansion_single c F (openLift_isLift c F b) z y

/-- The coordinates of the fractional-weight expansion over a principal open. -/
def presheafCoordinate (z : J) (b : BasisOpens 𝓑) :
    (ainfPresheaf c d g).obj (op b) →+ (integralPresheaf c F).obj (op b) :=
  (localCoordinate c F (openLift_isLift c F b) z).toAddMonoidHom

theorem presheafCoordinate_term (z z' : J) (b : BasisOpens 𝓑)
    (y : (integralPresheaf c F).obj (op b)) :
    presheafCoordinate c F z b (((integralInclusion c F).app (op b)).hom y *
      presheafMonomial c F b z') = Finsupp.single z' y z :=
  (congrArg (localCoordinate c F (openLift_isLift c F b) z)
    (localTerm_apply c F (openLift_isLift c F b) z' y).symm).trans
      (localCoordinate_term c F (openLift_isLift c F b) z z' y)

/-- An element over a principal open is determined by its coordinates. -/
theorem presheafCoordinate_ext (b : BasisOpens 𝓑) {v w : (ainfPresheaf c d g).obj (op b)}
    (h : ∀ z, presheafCoordinate c F z b v = presheafCoordinate c F z b w) : v = w :=
  localCoordinate_ext c F (openLift_isLift c F b) h

/-- The coordinate with exponent zero is a projection to the integral summand. -/
theorem presheafCoordinate_origin (b : BasisOpens 𝓑) (y : (integralPresheaf c F).obj (op b)) :
    presheafCoordinate c F (origin q F.d) b (((integralInclusion c F).app (op b)).hom y) = y :=
  localCoordinate_origin c F (openLift_isLift c F b) y

/-- Paper: BMS §9.2, pp. 70–72. The expansions commute with restriction between
arbitrary principal opens. -/
theorem presheafCoordinate_restrict (z : J) {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V)
    (w : (ainfPresheaf c d g).obj b) :
    presheafCoordinate c F z V.unop (((ainfPresheaf c d g).map i).hom w) =
      ((integralPresheaf c F).map i).hom (presheafCoordinate c F z b.unop w) :=
  localCoordinate_restrict c F (openLift_isLift c F b.unop) (openLift_isLift c F V.unop)
    (equation_le c (basis_le i.unop)) z w

/-- Paper: BMS §9.2, pp. 70–72. On the coordinate with exponent `z` the topological
generator `γᵢ` acts by its action on the integral summand, multiplied by the character of `z`. -/
theorem presheafCoordinate_action (i : Fin F.d) (z : J) (b : BasisOpens 𝓑)
    (w : (ainfPresheaf c d g).obj (op b)) :
    presheafCoordinate c F z b (((ainfAction c d g (direction c F.d i)).app (op b)).hom w) =
      integralConstants c F b (frameCharacter c F z i) *
        ((integralGamma c F i).app (op b)).hom (presheafCoordinate c F z b w) :=
  (congrArg (presheafCoordinate c F z b)
    (DFunLike.congr_fun (ainfAction_equation c F (direction c F.d i) b) w)).trans
    ((localCoordinate_action c F (openLift_isLift c F b) i z w).trans (Algebra.smul_def _ _))

/-- The identification of the value on `D(f)` with the integral summand of a lift `x` of `f`
commutes with the inclusions in the Witt vectors. -/
theorem integralPresheafEquiv_inclusion {f : 𝒪[Cyclo.C c] ⊗[ℤ] R} {x : M} (h : IsLift c F x f)
    (y : N x) :
    ((integralInclusion c F).app (op (principalObj ψ f))).hom (integralPresheafEquiv c F h y) =
      localWittRestrict c F (equation_open c (principalObj ψ f)).le (summandToWitt c F h y) :=
  (congrArg (summandToWitt c F (openLift_isLift c F (principalObj ψ f)))
    (summandChange_apply c F h (openLift_isLift c F (principalObj ψ f))
      (equation_open c (principalObj ψ f)).symm y)).trans
        (summandToWitt_restrict c F h (openLift_isLift c F (principalObj ψ f)) _ y).symm

end Comparison

end Masullo.Foundations.PrismaticSite.LocalizedWeights
