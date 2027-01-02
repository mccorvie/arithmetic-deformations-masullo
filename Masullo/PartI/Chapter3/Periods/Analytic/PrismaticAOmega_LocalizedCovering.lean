module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedWeights
public import Mathlib.RingTheory.QuotSMulTop
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedCovering_Ring
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedCovering_Lift
import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Expansion

/-!
# Joint injectivity of the integral summands on principal coverings, modulo divisors of `μ`

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2, Lemma 9.13, pp. 76–77, and Proposition
9.14. Let `F` be a very small frame on `R`. For a principal formal open `b` of `𝒪_C ⊗ R` we write
`M_b` for the integral summand over `b`. Let `b` be covered by two principal opens `V` and `W`, and
let `a` in `𝔸_inf` divide `μ`. Then `M_b/a ⟶ M_V/a × M_W/a` is injective.

* `summand_relation`: the Koszul relations of `(p, ξ)` on an integral summand are trivial.
* `frameIdeal_pow_le`: the cube of `(p, ξ)` is contained in `(p, a)`.
* `summand_quotient_regular`, `summand_quotient_complete`: the quotient of an integral summand by `a`
  is `p`-regular and `p`-adically complete, in particular `p`-separated.
* `summand_coprime`: lifts of the equations of `V` and `W` generate the unit ideal of `M_b`.
* `summand_cover_mod`: joint injectivity modulo `(p, a)`. Here the completion plays no role.
* `summand_cover_injective`, `summand_cover_dvd`: joint injectivity modulo `a`, for arbitrary lifts
  of the equations and the restriction maps `summandRestrict`.
* `integralReduction`: the presheaf of the quotients `M_b/a`. For it joint injectivity is
  `integralReduction_cover`, and `integral_cover_dvd` is the statement on elements of
  `integralPresheaf`.
* `integralReduction_empty`, `integralReduction_cover_empty`: the cases in which the open itself or
  one member of the covering is empty. No nonemptiness is assumed in the results above.

These are statements on the integral summands, for coverings of principal opens by two principal
opens. Nothing is said on other étale coverings, on the fractional summands, or on the cohomology of
the Kummer action.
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
local notation "N" => LiftAway I
local notation "ι" => toLiftAway I

section Scalars

/-- Paper: BMS §9.2. The cube of `(p, ξ)` is contained in `(p, a)` for every divisor `a` of `μ`. -/
theorem frameIdeal_pow_le {a : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)} (ha : a ∣ μ) :
    I ^ 3 ≤ Ideal.span {(q : W₀), a} := by
  rw [Ideal.span_insert, Ideal.span_insert, ← frameXi]
  exact (cyclotomic_ideal_pow_le c).trans
    (sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr ha) _)

private theorem xi_pow {a : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)} (ha : a ∣ μ) :
    c.ξ ^ 3 ∈ Ideal.span {(q : W₀), a} :=
  frameIdeal_pow_le c ha (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 3)

end Scalars

section Summand

variable {f f' f'' : 𝒪[Cyclo.C c] ⊗[ℤ] R} [PeriodPair c]
  {x x' x'' : AdicCompletion (Ideal.map (algebraMap (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R))
      (Ideal.span {((p : ℕ) : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)), Cyclo.ξ c}))
    (WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p) ⊗[ℤ] R)}
  {a : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p)}

/-- Paper: BMS §9.2 and Lemma 9.13, pp. 76–77. The Koszul relations of `p` and `ξ` on the integral
summand over an arbitrary principal open are trivial. The summand can be zero. -/
theorem summand_relation (h : IsLift c F x f) (y z : N x) (e : (q : W₀) • y + c.ξ • z = 0) :
    ∃ w, y = c.ξ • w ∧ z = -((q : W₀) • w) := by
  rcases localized_zero_or_nonunit c F f with h₀ | h₀
  · have := summand_empty c F h
    exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · obtain ⟨w, hy, hz⟩ := localWitt_relation c F f (summandToWitt c F h y) (summandToWitt c F h z)
      (by rw [← map_smul, ← map_smul, ← map_add, e, map_zero])
    refine ⟨localCoordinate c F h (origin q F.d) w, ?_, ?_⟩
    · rw [← map_smul, ← hy, localCoordinate_origin]
    · rw [← map_smul, ← map_neg, ← hz, localCoordinate_origin]

/-- Paper: BMS Lemma 9.13, pp. 76–77. For every divisor `a` of `μ` the quotient of the integral
summand by `a` is `p`-regular. -/
theorem summand_quotient_regular (h : IsLift c F x f) (ha : a ∣ μ) :
    IsSMulRegular (QuotSMulTop a (N x)) (q : W₀) := by
  have := summand_complete c x
  exact quotient_regular (summand_relation c F h) (xi_pow c ha)

/-- Paper: BMS Lemma 9.13, pp. 76–77. For every divisor `a` of `μ` the quotient of the integral
summand by `a` is `p`-adically complete, in particular separated. -/
theorem summand_quotient_complete (h : IsLift c F x f) (ha : a ∣ μ) :
    IsAdicComplete (Ideal.span {(q : W₀)}) (QuotSMulTop a (N x)) := by
  have := summand_complete c x
  exact quotient_complete (summand_relation c F h) (xi_pow c ha)

/-- Paper: BMS Proposition 9.14. If `D(f)` is covered by `D(f')` and `D(f'')`, then lifts of `f'`
and `f''` generate the unit ideal of the integral summand over `D(f)`. -/
theorem summand_coprime (h : IsLift c F x f) (h' : IsLift c F x' f') (h'' : IsLift c F x'' f'')
    (hc : principalOpen ψ f ≤ principalOpen ψ f' ⊔ principalOpen ψ f'') :
    IsCoprime (ι x x') (ι x x'') := by
  have := summand_complete c x
  refine coprime_of_residue («I» := I) (summandResidue c F h) (summandResidue_surjective c F h)
    (fun y => (summandResidue_kernel c F h y).mp) ?_
  rw [summandResidue_apply, summandResidue_apply, h', h'', modMap_apply, modMap_apply]
  have hs : IsCoprime (toLocalStage c d g f 0 (stageMapS c d g 0 f'))
      (toLocalStage c d g f 0 (stageMapS c d g 0 f'')) :=
    away_coprime_of_cover c (stageMapS c d g 0) hc
  exact hs.map (Ideal.Quotient.mk (span {(q : LocalStage c d g f 0) ^ 1}))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Joint injectivity of the
integral summands modulo `(p, a)` for a divisor `a` of `μ` and a covering of a principal open by two
principal opens. -/
theorem summand_cover_mod (h : IsLift c F x f) (h' : IsLift c F x' f') (h'' : IsLift c F x'' f'')
    (i : principalOpen ψ f' ≤ principalOpen ψ f) (i' : principalOpen ψ f'' ≤ principalOpen ψ f)
    (hc : principalOpen ψ f ≤ principalOpen ψ f' ⊔ principalOpen ψ f'') (ha : a ∣ μ) (y : N x)
    (hy : summandRestrict c F h h' i y ∈
      Ideal.span {(q : W₀), a} • (⊤ : Submodule W₀ (N x')))
    (hy' : summandRestrict c F h h'' i' y ∈
      Ideal.span {(q : W₀), a} • (⊤ : Submodule W₀ (N x''))) :
    y ∈ Ideal.span {(q : W₀), a} • (⊤ : Submodule W₀ (N x)) :=
  liftAway_cover (frameIdeal_fg c) (frameIdeal_pow_le c ha) _ (summandRestrict_apply c F h h' i) _
    (summandRestrict_apply c F h h'' i') (summand_coprime c F h h' h'' hc) hy hy'

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 9.13, pp. 76–77, and Proposition 9.14.
Let `D(f)` be covered by `D(f')` and `D(f'')`, and let `a` divide `μ`. The map from the quotient by
`a` of the integral summand over `D(f)` to the product of those over `D(f')` and `D(f'')` is
injective. -/
theorem summand_cover_injective (h : IsLift c F x f) (h' : IsLift c F x' f')
    (h'' : IsLift c F x'' f'') (i : principalOpen ψ f' ≤ principalOpen ψ f)
    (i' : principalOpen ψ f'' ≤ principalOpen ψ f)
    (hc : principalOpen ψ f ≤ principalOpen ψ f' ⊔ principalOpen ψ f'') (ha : a ∣ μ) :
    Function.Injective ((QuotSMulTop.map a (summandRestrict c F h h' i).toLinearMap).prod
      (QuotSMulTop.map a (summandRestrict c F h h'' i').toLinearMap)) := by
  have := summand_quotient_complete c F h ha
  exact pair_injective (q : W₀) a _ _ (summand_quotient_regular c F h' ha)
    (summand_quotient_regular c F h'' ha) (summand_cover_mod c F h h' h'' i i' hc ha)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The statement on elements:
an element of the integral summand which is a multiple of `a` over both members of the covering is a
multiple of `a`. -/
theorem summand_cover_dvd (h : IsLift c F x f) (h' : IsLift c F x' f')
    (h'' : IsLift c F x'' f'') (i : principalOpen ψ f' ≤ principalOpen ψ f)
    (i' : principalOpen ψ f'' ≤ principalOpen ψ f)
    (hc : principalOpen ψ f ≤ principalOpen ψ f' ⊔ principalOpen ψ f'') (ha : a ∣ μ) (y : N x)
    (hy : ∃ z, summandRestrict c F h h' i y = a • z)
    (hy' : ∃ z, summandRestrict c F h h'' i' y = a • z) : ∃ z, y = a • z := by
  have hm {P : Type} [AddCommGroup P] [Module W₀ P] (z : P) :
      (Submodule.Quotient.mk z : QuotSMulTop a P) = 0 ↔ ∃ w, z = a • w := by
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨w, _, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, Submodule.mem_top, hw.symm⟩⟩
  refine (hm y).mp (summand_cover_injective c F h h' h'' i i' hc ha ?_)
  rw [map_zero]
  exact Prod.ext ((hm _).mpr hy) ((hm _).mpr hy')

end Summand

section Presheaf

variable [PeriodPair c] (a : WittVector (p : ℕ) (PreTilt 𝒪[Cyclo.C c] p))

theorem integralPresheaf_constants {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) (t : W₀) :
    ((integralPresheaf c F).map i).hom (integralConstants c F b.unop t) =
      integralConstants c F V.unop t :=
  (summandRestrict c F (openLift_isLift c F b.unop) (openLift_isLift c F V.unop) _).commutes t

/-- Restriction between the quotients of the integral summands by a constant. -/
def reductionMap {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    (integralPresheaf c F).obj b ⧸ Ideal.span {integralConstants c F b.unop a} →+*
      (integralPresheaf c F).obj V ⧸ Ideal.span {integralConstants c F V.unop a} :=
  Ideal.quotientMap _ ((integralPresheaf c F).map i).hom (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton,
      integralPresheaf_constants])

theorem reductionMap_mk {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) (y : (integralPresheaf c F).obj b) :
    reductionMap c F a i (Ideal.Quotient.mk _ y) =
      Ideal.Quotient.mk _ (((integralPresheaf c F).map i).hom y) :=
  Ideal.quotientMap_mk

/-- Paper: BMS §9.2. The quotients of the integral summands by a constant `a`, as a presheaf of rings
on the principal formal opens. -/
@[expose] def integralReduction : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} where
  obj b := CommRingCat.of
    ((integralPresheaf c F).obj b ⧸ Ideal.span {integralConstants c F b.unop a})
  map i := CommRingCat.ofHom (reductionMap c F a i)
  map_id b := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun y =>
    (reductionMap_mk c F a (𝟙 b) y).trans (congrArg (Ideal.Quotient.mk _)
      (ConcreteCategory.congr_hom ((integralPresheaf c F).map_id b) y))))
  map_comp i j := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun y =>
    ((reductionMap_mk c F a (i ≫ j) y).trans (congrArg (Ideal.Quotient.mk _)
      (ConcreteCategory.congr_hom ((integralPresheaf c F).map_comp i j) y))).trans
        ((congrArg (reductionMap c F a j) (reductionMap_mk c F a i y)).trans
          (reductionMap_mk c F a j _)).symm))

/-- The projection from the integral summands to their quotients. -/
@[expose] def integralReductionMap : integralPresheaf c F ⟶ integralReduction c F a where
  app b := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {integralConstants c F b.unop a}))
  naturality _ _ i := CommRingCat.hom_ext (RingHom.ext fun y => (reductionMap_mk c F a i y).symm)

theorem integralReductionMap_surjective (b : (BasisOpens 𝓑)ᵒᵖ) :
    Function.Surjective ((integralReductionMap c F a).app b).hom :=
  Ideal.Quotient.mk_surjective

theorem integralReductionMap_zero (b : (BasisOpens 𝓑)ᵒᵖ) (y : (integralPresheaf c F).obj b) :
    ((integralReductionMap c F a).app b).hom y = 0 ↔ integralConstants c F b.unop a ∣ y :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

/-- On the empty open the quotient is zero. -/
theorem integralReduction_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    Subsingleton ((integralReduction c F a).obj (op b)) := by
  have := integral_empty c F h
  exact (integralReductionMap_surjective c F a (op b)).subsingleton

variable {a} {b V W : BasisOpens (principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)))}

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Let the principal open `b`
be covered by the principal opens `V` and `W`, and let `a` divide `μ`. A section of the presheaf of
integral summands over `b` is a multiple of `a` if its restrictions to `V` and `W` are. -/
theorem integral_cover_dvd (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) (ha : a ∣ μ) (y : (integralPresheaf c F).obj (op b))
    (hy : integralConstants c F V a ∣ ((integralPresheaf c F).map (basisHom hV).op).hom y)
    (hy' : integralConstants c F W a ∣ ((integralPresheaf c F).map (basisHom hW).op).hom y) :
    integralConstants c F b a ∣ y := by
  have hs (V : BasisOpens 𝓑) (z : N (openLift c F V)) :
      (∃ w, z = a • w) ↔ ∃ w, z = algebraMap W₀ (N (openLift c F V)) a * w :=
    exists_congr fun w => by rw [Algebra.smul_def]
  exact (hs b y).mp (summand_cover_dvd c F (openLift_isLift c F b) (openLift_isLift c F V)
    (openLift_isLift c F W) (by rwa [equation_open, equation_open])
    (by rwa [equation_open, equation_open]) (by rwa [equation_open, equation_open, equation_open])
    ha y ((hs V _).mpr hy) ((hs W _).mpr hy'))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 9.13, pp. 76–77, and Proposition 9.14.
Joint injectivity of `M_b/a ⟶ M_V/a × M_W/a` for a principal open `b` covered by two principal opens
`V` and `W` and every divisor `a` of `μ`. Each of the opens can be empty. -/
theorem integralReduction_cover (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) (ha : a ∣ μ) :
    Function.Injective (((integralReduction c F a).map (basisHom hV).op).hom.prod
      ((integralReduction c F a).map (basisHom hW).op).hom) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨y, rfl⟩ := integralReductionMap_surjective c F a (op b) y
  have hn {V : BasisOpens 𝓑} (hV : V.open ≤ b.open)
      (h : ((integralReduction c F a).map (basisHom hV).op).hom
        (((integralReductionMap c F a).app (op b)).hom y) = 0) :
      integralConstants c F V a ∣ ((integralPresheaf c F).map (basisHom hV).op).hom y :=
    (integralReductionMap_zero c F a (op V) _).mp ((ConcreteCategory.congr_hom
      ((integralReductionMap c F a).naturality (basisHom hV).op) y).trans h)
  exact (integralReductionMap_zero c F a (op b) y).mpr (integral_cover_dvd c F hV hW hb ha y
    (hn hV (congrArg Prod.fst hy)) (hn hW (congrArg Prod.snd hy)))

/-- If one member of the covering is empty, then restriction to the other member is injective modulo
every divisor of `μ`. -/
theorem integralReduction_cover_empty (hV : V.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open)
    (hW : W.open = ⊥) (ha : a ∣ μ) :
    Function.Injective ((integralReduction c F a).map (basisHom hV).op).hom := by
  have := integralReduction_empty c F a hW
  intro y z h
  exact integralReduction_cover c F hV (hW ▸ bot_le) hb ha
    (Prod.ext h (Subsingleton.elim _ _))

end Presheaf

end Masullo.Foundations.PrismaticSite.LocalizedWeights
