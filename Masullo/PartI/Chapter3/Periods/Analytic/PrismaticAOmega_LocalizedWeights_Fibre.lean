module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Principal
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Lattice

/-!
# The fractional monomial basis of the localized Kummer limit modulo `p`

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §9.2 and Lemma 9.6, pp. 70–72. Fix a
chart `g : ℤ[T₁^±, …, T_d^±] ⟶ R` and an arbitrary `f` in `𝒪_C ⊗ R`. Modulo `p`, which is the
reduction modulo `(p, ξ)` of the Witt vectors of the tilt, the localized limit over `D(f)` is free
over the localized level zero. A basis is given by the monomials with exponents in the box
`[0, 1)^d`.

* `localLimitFrameSquare` is the completed base change which gives the basis `localBasis`.
* `localBasis_reduction` identifies the basis with the localization of the global monomials.
* `localBasis_action` computes the Kummer action, which is diagonal.
* `localStage_zero_injective` embeds the localized level zero as the integral summand.
* `localBasis_restrict` and `localBasis_coordinates` treat restriction to a smaller open.
* `localStage_empty` treats the empty open.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedWeights

open Ideal KummerTorus EtaleKummerTower TauCeti LocalizedTower AOmega AOmega.FormalLeg
open Masullo.ADI.Scholze
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Torus

variable (p d : ℕ) [hp : Fact p.Prime] (V : Type) [CommRing V]

private theorem torus_action (t : gamma p d V) (z : lattice p d) :
    action p t (algebraMap (AddMonoidAlgebra V (lattice p d)) Torus(p, V, lattice p d)
        (AddMonoidAlgebra.single z 1)) =
      algebraMap V Torus(p, V, lattice p d) (limitChar p t (Multiplicative.ofAdd z)) *
        algebraMap (AddMonoidAlgebra V (lattice p d)) Torus(p, V, lattice p d)
          (AddMonoidAlgebra.single z 1) := by
  obtain ⟨n, y, rfl⟩ := exists_frac p d z
  have hs : algebraMap (AddMonoidAlgebra V (lattice p d)) Torus(p, V, lattice p d)
      (AddMonoidAlgebra.single (frac p d n y) 1) = toLimit p d V n
        (algebraMap (AddMonoidAlgebra V (stage p d n)) Torus(p, V, stage p d n)
          (AddMonoidAlgebra.single (numerators p d n y) 1)) := by
    rw [toLimit, push_of, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl
  have hχ : limitChar p t (Multiplicative.ofAdd (frac p d n y)) =
      finiteChar p n (t.val n) (Multiplicative.ofAdd (numerators p d n y)) :=
    DFunLike.congr_fun (limitChar_into p t n) (Multiplicative.ofAdd (numerators p d n y))
  rw [hs, action_toLimit, finiteAction, MonoidHom.comp_apply, twists_apply, twist_single, hχ,
    ← AlgHom.commutes (toLimit p d V n), ← map_mul,
    IsScalarTower.algebraMap_apply V (AddMonoidAlgebra V (stage p d n)), ← map_mul]
  refine congrArg _ (congrArg _ ?_)
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
    zero_add]
  rfl

end Torus

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "U" => Limit(q, c, d, g)
local notation "Γ" => gamma q d O
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q d)

section Monomial

/-- The monomial with a fractional exponent vector in the completed limit of the Kummer tower. -/
def limitMonomial (z : lattice q d) : U :=
  toric q (limitMap c d) g
    (algebraMap (AddMonoidAlgebra O (lattice q d)) Torus(q, O, lattice q d)
      (AddMonoidAlgebra.single z 1))

theorem limitMonomial_def (z : lattice q d) : limitMonomial c d g z =
    toric q (limitMap c d) g
      (algebraMap (AddMonoidAlgebra O (lattice q d)) Torus(q, O, lattice q d)
        (AddMonoidAlgebra.single z 1)) := by rfl

/-- The Kummer action multiplies a fractional monomial by the value of its character. -/
theorem limitMonomial_action (t : Γ) (z : lattice q d) :
    onLimit c d g t (limitMonomial c d g z) =
      limitMapS c d g (ψ (limitChar q t (Multiplicative.ofAdd z) : O)) * limitMonomial c d g z := by
  have h : ψ (limitChar q t (Multiplicative.ofAdd z) : O) =
      (limitChar q t (Multiplicative.ofAdd z) : O) ⊗ₜ[ℤ] (1 : R) := rfl
  rw [h, limitMapS_tmul, map_one, mul_one, limitMonomial, onLimit_toric, ← map_mul]
  exact congrArg _ (torus_action q d O t z)

end Monomial

section Basis

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] R)

/-- Paper: BMS §9.2, pp. 70–72. Over `D(f)` the limit is the completed base change of
level zero along the map of the torus to its completed perfect cover. -/
theorem localLimitFrameSquare :
    Square q ((toLocalStage c d g f 0).comp (toric q (stageMap c d 0) g))
      (toLimit q d O 0).toRingHom (localInto c d g f 0)
      ((toLocalLimit c d g f).comp (toric q (limitMap c d) g)) :=
  square_away (limitSquare c d g) (stageMapS c d g 0 f) (intoLimit_image c d g f 0)

/-- The localized limit modulo `p` is an algebra over the localized level zero modulo `p`. -/
@[expose, instance_reducible] def fibreAlgebra :
    Algebra ModK(q, 1, LocalStage c d g f 0) ModK(q, 1, LocalLimit c d g f) :=
  (modMap q 1 (localInto c d g f 0)).toAlgebra

attribute [local instance] fibreAlgebra

private theorem basis_exists :
    ∃ b : Module.Basis J ModK(q, 1, LocalStage c d g f 0) ModK(q, 1, LocalLimit c d g f),
      ∀ z, b z = Ideal.Quotient.mk _ (toLocalLimit c d g f (limitMonomial c d g z.val)) :=
  FrameLift.reducedBasis q O d ((toLocalStage c d g f 0).comp (toric q (stageMap c d 0) g))
    (localInto c d g f 0) ((toLocalLimit c d g f).comp (toric q (limitMap c d) g))
    (localLimitFrameSquare c d g f)

/-- Paper: BMS §9.2 and Lemma 9.6, pp. 70–72. The fractional monomials form a basis of
the localized limit modulo `p` over the localized level zero modulo `p`, for every `f`. -/
def localBasis : Module.Basis J ModK(q, 1, LocalStage c d g f 0) ModK(q, 1, LocalLimit c d g f) :=
  (basis_exists c d g f).choose

theorem localBasis_apply (z : J) : localBasis c d g f z =
    Ideal.Quotient.mk _ (toLocalLimit c d g f (limitMonomial c d g z.val)) :=
  (basis_exists c d g f).choose_spec z

/-- The basis consists of the images of the global fractional monomials under the localization of
the reduction of the limit. -/
theorem localBasis_reduction (z : J) :
    localLimitReduction c d g f 1 (localBasis c d g f z) =
      algebraMap ModK(q, 1, U) _ (Ideal.Quotient.mk _ (limitMonomial c d g z.val)) := by
  rw [localBasis_apply, localLimitReduction_apply]

theorem fibre_smul (x : ModK(q, 1, LocalStage c d g f 0)) (y : ModK(q, 1, LocalLimit c d g f)) :
    x • y = modMap q 1 (localInto c d g f 0) x * y := by rfl

/-- The class of a constant in the localized level zero modulo `p`. -/
@[expose] def fibreConstant (a : O) : ModK(q, 1, LocalStage c d g f 0) :=
  Ideal.Quotient.mk _ (toLocalStage c d g f 0 (stageMapS c d g 0 (ψ a)))

theorem localInto_base (x : 𝒪[Cyclo.C c] ⊗[ℤ] R) :
    localInto c d g f 0 (toLocalStage c d g f 0 (stageMapS c d g 0 x)) =
      toLocalLimit c d g f (limitMapS c d g x) := by
  rw [localInto_apply, intoLimit_image]

private theorem modMap_mk {A B : Type} [CommRing A] [CommRing B] (v : A →+* B) (x : A) :
    modMap q 1 v (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (v x) := modMap_apply _ _ _ _

/-- The Kummer action fixes the localized level zero. -/
theorem localAction_zero (t : Γ) (x : LocalStage c d g f 0) :
    localLimitAction c d g f t (localInto c d g f 0 x) = localInto c d g f 0 x := by
  have h := localStageAction_localStep c d g f 0 (t.val 0) x
  rw [localStep_id, RingHom.id_apply] at h
  rw [localLimitAction_into, h]

/-- Paper: BMS §9.2, pp. 70–72. On the reduction modulo `p` the Kummer action is
diagonal for the fractional monomial basis. It is linear over the localized level zero and
multiplies each monomial by the value of its character. -/
theorem localBasis_action (t : Γ) (z : J) (x : ModK(q, 1, LocalStage c d g f 0)) :
    modMap q 1 (localLimitAction c d g f t).toAlgHom.toRingHom (x • localBasis c d g f z) =
      (fibreConstant c d g f (limitChar q t (Multiplicative.ofAdd z.val) : O) * x) •
        localBasis c d g f z := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [fibre_smul, fibre_smul, localBasis_apply, fibreConstant, modMap_mk, ← map_mul, ← map_mul,
    modMap_mk, modMap_mk, ← map_mul]
  refine congrArg _ ?_
  change localLimitAction c d g f t _ = _
  rw [map_mul, localAction_zero, localLimitAction_apply, limitMonomial_action, map_mul, map_mul,
    localInto_base]
  ring

/-- Paper: BMS §9.2, pp. 70–72. The integral summand of the reduction: the localized
level zero modulo `p` embeds into the localized limit modulo `p`, which is the union of the
localized levels. -/
theorem localStage_zero_injective (hg : g.Etale) :
    Function.Injective (modMap q 1 (localInto c d g f 0)) :=
  (local_reduction_union c d g f hg 1).1 0

/-- If the localized limit is zero, for example on the empty open, then so is the localized level
zero modulo `p`. -/
theorem localStage_empty (hg : g.Etale) [h : Subsingleton (LocalLimit c d g f)] :
    Subsingleton ModK(q, 1, LocalStage c d g f 0) := by
  have : Subsingleton ModK(q, 1, LocalLimit c d g f) := Ideal.Quotient.mk_surjective.subsingleton
  exact (localStage_zero_injective c d g f hg).subsingleton

end Basis

section Restriction

variable {f f' f'' : 𝒪[Cyclo.C c] ⊗[ℤ] R}

/-- Restriction of a localized finite level to a smaller principal open. -/
@[expose] def stageRestrict (h : principalOpen ψ f' ≤ principalOpen ψ f) (n : ℕ) :
    LocalStage c d g f n →+* LocalStage c d g f' n :=
  restrict (away_unit_of_le c (stageMapS c d g n) h)

/-- Restriction of the localized limit to a smaller principal open. -/
@[expose] def limitRestrict (h : principalOpen ψ f' ≤ principalOpen ψ f) :
    LocalLimit c d g f →+* LocalLimit c d g f' :=
  restrict (away_unit_of_le c (limitMapS c d g) h)

theorem stageRestrict_apply (h : principalOpen ψ f' ≤ principalOpen ψ f) (n : ℕ)
    (x : Stage(q, c, d, g, n)) :
    stageRestrict c d g h n (toLocalStage c d g f n x) = toLocalStage c d g f' n x :=
  restrict_apply _ x

theorem limitRestrict_apply (h : principalOpen ψ f' ≤ principalOpen ψ f) (x : U) :
    limitRestrict c d g h (toLocalLimit c d g f x) = toLocalLimit c d g f' x :=
  restrict_apply _ x

theorem limitRestrict_id (h : principalOpen ψ f ≤ principalOpen ψ f) :
    limitRestrict c d g h = RingHom.id _ := restrict_id _

theorem limitRestrict_comp (h : principalOpen ψ f' ≤ principalOpen ψ f)
    (i : principalOpen ψ f'' ≤ principalOpen ψ f') :
    (limitRestrict c d g i).comp (limitRestrict c d g h) = limitRestrict c d g (i.trans h) :=
  restrict_comp _ _ _

theorem limitRestrict_into (h : principalOpen ψ f' ≤ principalOpen ψ f) (n : ℕ)
    (x : LocalStage c d g f n) : limitRestrict c d g h (localInto c d g f n x) =
      localInto c d g f' n (stageRestrict c d g h n x) := by
  suffices e : (limitRestrict c d g h).comp (localInto c d g f n) =
      (localInto c d g f' n).comp (stageRestrict c d g h n) from DFunLike.congr_fun e x
  refine localStage_ext c d g f fun y => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, localInto_apply, limitRestrict_apply,
    stageRestrict_apply, localInto_apply]

/-- The Kummer action commutes with restriction. -/
theorem limitRestrict_action (h : principalOpen ψ f' ≤ principalOpen ψ f) (t : Γ)
    (x : LocalLimit c d g f) : limitRestrict c d g h (localLimitAction c d g f t x) =
      localLimitAction c d g f' t (limitRestrict c d g h x) := by
  suffices e : (limitRestrict c d g h).comp (localLimitAction c d g f t).toAlgHom.toRingHom =
      (localLimitAction c d g f' t).toAlgHom.toRingHom.comp (limitRestrict c d g h) from
    DFunLike.congr_fun e x
  refine localLimit_ext c d g f fun y => ?_
  change limitRestrict c d g h (localLimitAction c d g f t _) =
    localLimitAction c d g f' t (limitRestrict c d g h _)
  rw [localLimitAction_apply, limitRestrict_apply, limitRestrict_apply, localLimitAction_apply]

attribute [local instance] fibreAlgebra

/-- Restriction maps the fractional monomial basis to the fractional monomial basis. -/
theorem localBasis_restrict (h : principalOpen ψ f' ≤ principalOpen ψ f) (z : J) :
    modMap q 1 (limitRestrict c d g h) (localBasis c d g f z) = localBasis c d g f' z := by
  rw [localBasis_apply, modMap_mk, limitRestrict_apply, localBasis_apply]

private theorem restrict_smul (h : principalOpen ψ f' ≤ principalOpen ψ f)
    (x : ModK(q, 1, LocalStage c d g f 0)) (y : ModK(q, 1, LocalLimit c d g f)) :
    modMap q 1 (limitRestrict c d g h) (x • y) =
      modMap q 1 (stageRestrict c d g h 0) x • modMap q 1 (limitRestrict c d g h) y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [fibre_smul, fibre_smul, map_mul, modMap_mk, modMap_mk, modMap_mk, modMap_mk,
    limitRestrict_into]

/-- Paper: BMS §9.2, pp. 70–72. Restriction to a smaller principal open is computed
on the coordinates for the fractional monomial basis. -/
theorem localBasis_coordinates (h : principalOpen ψ f' ≤ principalOpen ψ f)
    (x : ModK(q, 1, LocalLimit c d g f)) (z : J) :
    (localBasis c d g f').repr (modMap q 1 (limitRestrict c d g h) x) z =
      modMap q 1 (stageRestrict c d g h 0) ((localBasis c d g f).repr x z) := by
  obtain ⟨v, rfl⟩ := (localBasis c d g f).repr.symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, map_add,
      hx, hy]
  | single y a =>
    rw [Module.Basis.repr_symm_single, restrict_smul, localBasis_restrict, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h' : y = z
    · subst h'; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne' h', Finsupp.single_eq_of_ne' h', map_zero]

end Restriction

end Masullo.Foundations.PrismaticSite.LocalizedWeights
