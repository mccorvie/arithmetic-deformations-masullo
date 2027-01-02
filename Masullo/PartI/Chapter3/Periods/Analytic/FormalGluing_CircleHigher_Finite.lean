module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Affinoid
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Etale
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_CircleHigher_Finite_Imports
import Mathlib.RingTheory.Smooth.Flat

/-!
# Finite étale algebras over a strongly noetherian Tate ring

Paper: Complete Theorem I.3.5.3.2, p. 103. A finite étale algebra over the ring of a strongly
noetherian affinoid is the ring of an affinoid, finite étale over the given one, and morphisms to
it are the maps of algebras. We also show that the open and closed subsets of the adic spectrum are
the inverse images of those of the spectrum.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec)
open PreAdicSpace TopologicalSpace Polynomial

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)

/-- An affinoid over `D` whose ring is the algebra `S`, with its universal property. -/
structure FiniteModel (D : Test) (S : Type) [CommRing S] [Algebra D.R S] where
  W : Test
  π : W.space ⟶ D.space
  finite : AdicSpace.IsFiniteEtale π
  tate : IsTateRing W.R
  noetherian : IsStronglyNoetherian W.R
  iso : S ≃+* W.R
  comm : iso.toRingHom.comp (algebraMap D.R S) = ρ(π)
  lift {B : Test} (a : B.space ⟶ D.space) (l : S →+* B.R) (h : l.comp (algebraMap D.R S) = ρ(a)) :
    ∃ g : B.space ⟶ W.space, g ≫ π = a ∧ ρ(g).comp iso.toRingHom = l

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A finite étale algebra over the ring of a strongly
noetherian affinoid is the ring of a finite étale affinoid. -/
theorem finiteModel_exists (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] (S : Type)
    [CommRing S] [Algebra D.R S] [Module.Finite D.R S] [Algebra.Etale D.R S] :
    Nonempty (FiniteModel D S) := by
  have : IsNoetherianRing D.R := isNoetherianRing_of_isStronglyNoetherian (by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance)
  have : Module.FinitePresentation D.R S := Module.finitePresentation_of_finite D.R S
  have : Module.Flat D.R S := Algebra.Smooth.flat D.R S
  have : Module.Projective D.R S := Module.Flat.projective_of_finitePresentation
  let _ : TopologicalSpace S := moduleTopology D.R S
  have : IsModuleTopology D.R S := ⟨rfl⟩
  have : IsTopologicalRing S := IsModuleTopology.isTopologicalRing D.R S
  have : IsTateRing S := IsTateRing.of_isModuleTopology (A := D.R)
  let _ : UniformSpace S := IsTopologicalAddGroup.rightUniformSpace S
  have : IsUniformAddGroup S := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp
    (IsNaturallyComplete.of_projective (A := D.R) (M := S))
  let a := Pair.finiteAlgebra.algebraHom D.pair S
  have ha := Pair.finiteAlgebra.isFiniteEtale_algebraHom D.pair S
  have he : a.toRingHom = algebraMap D.R S := Pair.finiteAlgebra.algebraHom_toRingHom D.pair S
  have hS : IsStronglyNoetherian S :=
    ha.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  let V := Test.ofStrong (D.pair.finiteAlgebra S)
  let π : V.space ⟶ D.space := Test.map a
  have hπ : ρ(π) = algebraMap D.R S := by
    rw [show Test.pull π = a from Test.pull_map (B := V) (C := D) a]
    exact he
  refine ⟨V, π, AdicSpace.isFiniteEtale_comapOfPair D.sheaf V.sheaf a ha, ‹IsTateRing S›, hS,
    RingEquiv.refl S, hπ.symm, ?_⟩
  intro B b l hl
  obtain ⟨m, hm⟩ := ha.exists_hom (Test.pull b) l (by rw [he, hl])
  let g : B.space ⟶ V.space := Test.map m
  have hg : ρ(g) = l := by
    rw [show Test.pull g = m from Test.pull_map (B := B) (C := V) m]
    exact hm
  refine ⟨g, ?_, hg⟩
  apply Test.pull_injective
  apply Pair.Hom.ext
  erw [Test.pull_comp, Pair.Hom.toRingHom_comp, hg, hπ, hl]

/-- Morphisms to the affinoid are determined by the maps of rings. -/
theorem FiniteModel.hom_ext {D : Test} {S : Type} [CommRing S] [Algebra D.R S]
    (M : FiniteModel D S) {B : Test} {g g' : B.space ⟶ M.W.space}
    (h : ρ(g).comp M.iso.toRingHom = ρ(g').comp M.iso.toRingHom) : g = g' := by
  apply Test.pull_injective
  apply Pair.Hom.ext
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := M.iso.surjective x
  exact RingHom.congr_fun h y

section Clopen
variable (D : Test)

private theorem mem_basic (e : D.R) (x : D.space.obj) :
    supportPoint D x ∈ PrimeSpectrum.basicOpen e ↔ e ∉ (D.valuations x).val.supp := Iff.rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every nonempty open and closed subset of the spectrum
contains the support of an adic point. -/
theorem support_hits (O : Set (Spec (CommRingCat.of D.R))) (hO : IsClopen O) (h : O.Nonempty) :
    ∃ x : D.space.obj, supportPoint D x ∈ O := by
  obtain ⟨e, f, hef, hs, rfl⟩ := PrimeSpectrum.isClopen_iff_mul_add.mp hO
  by_contra hx
  have hx' (x : D.space.obj) : e ∈ (D.valuations x).val.supp := by
    by_contra he
    exact hx ⟨x, he⟩
  have hu : IsUnit f := (isUnit_iff_forall_mem_spa_notMem_supp D.pair.plus
    D.pair.isRingOfIntegralElements _).mpr fun v hv hf ↦ by
      obtain ⟨x, hv'⟩ := D.valuations.surjective ⟨v, hv⟩
      have he := hx' x
      rw [hv'] at he
      have h₁ : (1 : D.R) ∈ v.supp := hs ▸ add_mem he hf
      exact (inferInstance : v.supp.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h₁)
  have he : e = 0 := hu.mul_left_eq_zero.mp hef
  obtain ⟨y, hy⟩ := h
  subst he
  exact hy (zero_mem y.asIdeal)

/-- The equation of idempotents. -/
private def idem (R : Type) [CommRing R] : R[X] := Polynomial.X ^ 2 - Polynomial.X

private theorem idem_monic (R : Type) [CommRing R] : (idem R).Monic := by
  nontriviality R
  exact Polynomial.monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one_lt_two)

private theorem idem_separable (R : Type) [CommRing R] : (idem R).Separable := by
  refine ⟨-4, 2 * Polynomial.X - 1, ?_⟩
  simp only [idem, derivative_sub, derivative_X_pow, derivative_X]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

private theorem idem_eval {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : S) :
    ((idem R).map f).eval x = x ^ 2 - x := by
  simp only [idem, Polynomial.map_sub, Polynomial.map_pow, map_X, eval_sub, eval_pow, eval_X]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every open and closed subset of the adic spectrum of
a strongly noetherian Tate ring is the inverse image of an open and closed subset of the
spectrum. -/
theorem support_lifts [IsTateRing D.R] [IsStronglyNoetherian D.R] (U : Set D.space.obj)
    (hU : IsClopen U) :
    ∃ O : Set (Spec (CommRingCat.of D.R)), IsClopen O ∧ supportPoint D ⁻¹' O = U := by
  obtain ⟨W⟩ := rootChart_exists D (idem D.R) (idem_monic _) (idem_separable _)
  let side : Bool → Set D.space.obj := fun c ↦ if c then U else Uᶜ
  have side_open (c : Bool) : IsOpen (side c) := by
    cases c
    · exact hU.compl.isOpen
    · exact hU.isOpen
  let I := Σ' (B : Test) (u : B.space ⟶ D.space) (c : Bool),
    IsOpenImmersion u.hom ∧ Set.range u.hom.base ⊆ side c
  let val (c : Bool) (R : Type) [CommRing R] : R := if c then 1 else 0
  have val_map (c : Bool) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
      f (val c R) = val c S := by
    cases c
    · exact map_zero f
    · exact map_one f
  have root (c : Bool) {B : Test} (u : B.space ⟶ D.space) :
      ((idem D.R).map ρ(u)).eval (val c B.R) = 0 := by
    rw [idem_eval]
    cases c
    · change (0 : B.R) ^ 2 - 0 = 0
      ring
    · change (1 : B.R) ^ 2 - 1 = 0
      ring
  choose v hv hv' using fun i : I ↦ (W.lift i.2.1 _ (root i.2.2.1 i.2.1)).exists
  have : ∀ i : I, IsOpenImmersion i.2.1.hom := fun i ↦ i.2.2.2.1
  have cov (c : Bool) (x : D.space.obj) (hc : x ∈ side c) :
      ∃ i : I, i.2.2.1 = c ∧ x ∈ Set.range i.2.1.hom.base := by
    obtain ⟨B, u, hu, hx, hr⟩ := Local.near D.space.property (side_open c) hc
    exact ⟨⟨B, ObjectProperty.homMk u, c, hu, hr⟩, rfl, hx⟩
  have cov' (x : D.space.obj) : ∃ i : I, x ∈ Set.range i.2.1.hom.base := by
    by_cases h : x ∈ U
    · obtain ⟨i, _, hi⟩ := cov true x h
      exact ⟨i, hi⟩
    · obtain ⟨i, _, hi⟩ := cov false x h
      exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := Local.glue D.space.property (fun i : I ↦ i.2.1.hom) (fun i ↦ (v i).hom) cov' (by
    intro i j T hT a b hab
    apply hom_ext_of_forall_exists_isOpenImmersion hT.isSheafy
    intro x
    obtain ⟨B, u, hu, hx, _⟩ := Local.near hT isOpen_univ (Set.mem_univ x)
    refine ⟨_, u, hu, hx, ?_⟩
    let a' : B.space ⟶ i.1.space := ObjectProperty.homMk (u ≫ a)
    let b' : B.space ⟶ j.1.space := ObjectProperty.homMk (u ≫ b)
    have h' : a' ≫ i.2.1 = b' ≫ j.2.1 := ObjectProperty.hom_ext _ (by
      change (u ≫ a) ≫ i.2.1.hom = (u ≫ b) ≫ j.2.1.hom
      rw [Category.assoc, hab, Category.assoc])
    have hc : i.2.2.1 = j.2.2.1 := by
      obtain ⟨y, _⟩ := hx
      have h₁ : (a' ≫ i.2.1).hom.base y ∈ side i.2.2.1 := i.2.2.2.2 ⟨a'.hom.base y, rfl⟩
      have h₂ : (a' ≫ i.2.1).hom.base y ∈ side j.2.2.1 := by
        rw [h']; exact j.2.2.2.2 ⟨b'.hom.base y, rfl⟩
      revert h₁ h₂
      cases i.2.2.1 <;> cases j.2.2.1 <;> intro h₁ h₂
      · rfl
      · exact (h₁ h₂).elim
      · exact (h₂ h₁).elim
      · rfl
    have e : a' ≫ v i = b' ≫ v j := by
      refine (W.lift (a' ≫ i.2.1) (val i.2.2.1 B.R) (root _ _)).unique
        ⟨by rw [Category.assoc, hv], ?_⟩ ⟨by rw [Category.assoc, hv, h'], ?_⟩
      · rw [pull_comp_apply, hv', val_map]
      · rw [pull_comp_apply, hv', val_map, hc]
    have := congrArg (fun k ↦ k.hom) e
    exact (Category.assoc _ _ _).symm.trans (this.trans (Category.assoc _ _ _)))
  let g : D.space ⟶ W.W.space := ObjectProperty.homMk f
  let e := ρ(g) W.z
  have he : e * (1 - e) = 0 := by
    have h := congrArg ρ(g) W.root
    rw [idem_eval, map_zero, map_sub, map_pow] at h
    change e ^ 2 - e = 0 at h
    linear_combination -h
  have hval (i : I) : ρ(i.2.1) e = val i.2.2.1 i.1.R := by
    rw [← pull_comp_apply, show i.2.1 ≫ g = v i from ObjectProperty.hom_ext _ (hf i), hv']
  refine ⟨(PrimeSpectrum.basicOpen e : Set (PrimeSpectrum D.R)),
    PrimeSpectrum.isClopen_iff_mul_add.mpr ⟨e, 1 - e, he, add_sub_cancel _ _, rfl⟩, ?_⟩
  have mem (i : I) (y : i.1.space.obj) :
      e ∈ (D.valuations (i.2.1.hom.base y)).val.supp ↔
        val i.2.2.1 i.1.R ∈ (i.1.valuations y).val.supp := by
    rw [← hval i, Test.valuations_apply, Pair.Hom.spaComap_val, supp_comap]
    rfl
  ext x
  change e ∉ (D.valuations x).val.supp ↔ x ∈ U
  by_cases h : x ∈ U
  · obtain ⟨⟨B, u, c, k⟩, rfl, y, rfl⟩ := cov true x h
    refine iff_of_true (fun h' ↦ ?_) h
    have h₁ : (1 : B.R) ∈ (B.valuations y).val.supp := (mem ⟨B, u, true, k⟩ y).mp h'
    exact (inferInstance : (B.valuations y).val.supp.IsPrime).ne_top
      ((Ideal.eq_top_iff_one _).mpr h₁)
  · obtain ⟨⟨B, u, c, k⟩, rfl, y, rfl⟩ := cov false x h
    refine iff_of_false (fun h' ↦ h' ?_) h
    exact (mem ⟨B, u, false, k⟩ y).mpr (zero_mem (B.valuations y).val.supp)

end Clopen

end Masullo.Complete.BettiLattices.FormalGluing
