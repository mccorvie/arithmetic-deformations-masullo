module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Site
public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent
public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Cohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.InverseImageSectionsLimit
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The comparison map for an affinoid and its degree zero part

Paper: Sch1 Theorem 9.3, used in Complete Theorem I.3.5.3.2, p. 103. For a strongly noetherian
affinoid `D` with pseudouniformizer `p` we construct the comparison map from the étale cohomology
of the spectrum of its ring to the cohomology of the site `AnalyticEtale` of its adic spectrum,
with constant coefficients. It is natural in the coefficients and in degree zero it is bijective
if the ring has no idempotents except zero and one.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace TauCeti.Huber
  TauCeti.ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace TopologicalSpace Polynomial
open Stacks.EtaleCohomology
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "ρ(" f ")" => Pair.Hom.toRingHom (Test.pull f)
local notation "Ab₁" => (AddCommGrpCat : Type 2)

section Connected
variable (D : Test)

private theorem empty_of_zero (h : (0 : D.R) = 1) : IsEmpty D.space.obj := by
  refine ⟨fun x ↦ ?_⟩
  have : (1 : D.R) ∈ (D.valuations x).val.supp := h ▸ zero_mem _
  exact (inferInstance : (D.valuations x).val.supp.IsPrime).ne_top
    ((Ideal.eq_top_iff_one _).mpr this)

private theorem nonempty_of_nontrivial [Nontrivial D.R] : Nonempty D.space.obj := by
  by_contra h
  have h0 : IsUnit (0 : D.R) := (isUnit_iff_forall_mem_spa_notMem_supp D.pair.plus
    D.pair.isRingOfIntegralElements _).mpr fun v hv ↦ by
      obtain ⟨x, _⟩ := D.valuations.surjective ⟨v, hv⟩
      exact (h ⟨x⟩).elim
  exact not_isUnit_zero h0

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

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The adic spectrum of a strongly noetherian Tate
ring is connected if the ring has exactly two idempotents. -/
theorem test_connected [IsTateRing D.R] [IsStronglyNoetherian D.R] [Nontrivial D.R]
    (hD : ∀ e : D.R, IsIdempotentElem e → e = 0 ∨ e = 1) : ConnectedSpace D.space.obj := by
  refine connectedSpace_iff_clopen.mpr ⟨nonempty_of_nontrivial D, fun U hU ↦ ?_⟩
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
  have cov (x : D.space.obj) : ∃ i : I, x ∈ Set.range i.2.1.hom.base := by
    obtain ⟨c, hc⟩ : ∃ c, x ∈ side c := by
      by_cases h : x ∈ U
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨B, u, hu, hx, hr⟩ := Local.near D.space.property (side_open c) hc
    exact ⟨⟨B, ObjectProperty.homMk u, c, hu, hr⟩, hx⟩
  obtain ⟨f, hf⟩ := Local.glue D.space.property (fun i : I ↦ i.2.1.hom) (fun i ↦ (v i).hom) cov (by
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
  have he : IsIdempotentElem e := by
    have h := congrArg ρ(g) W.root
    rw [idem_eval, map_zero, map_sub, map_pow] at h
    change e * e = e
    rw [← pow_two]
    exact sub_eq_zero.mp h
  have hval (i : I) : ρ(i.2.1) e = val i.2.2.1 i.1.R := by
    rw [← pull_comp_apply, show i.2.1 ≫ g = v i from ObjectProperty.hom_ext _ (hf i), hv']
  have key (c : Bool) (h : e = val c D.R) : side (!c) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨B, u, hu, ⟨y, _⟩, hr⟩ := Local.near D.space.property (side_open _) hx
    have h₁ := hval ⟨B, ObjectProperty.homMk u, !c, hu, hr⟩
    rw [h, val_map] at h₁
    refine (empty_of_zero B ?_).false y
    cases c
    · exact h₁
    · exact h₁.symm
  rcases hD e he with h | h
  · exact .inl (key false h)
  · exact .inr (Set.compl_empty_iff.mp (key true h))

end Connected

section Points

/-- The points of schemes étale over a base. -/
private def schemePoints (X : Scheme.{0}) : X.Etale ⥤ Type where
  obj U := U.left
  map f := ↾f.left
  map_id _ := by ext; rfl
  map_comp f g := by
    ext x
    exact Scheme.Hom.comp_apply f.left g.left x

private instance schemeTopology (X : Scheme.{0}) :
    TopologicalSpace ((schemePoints X).obj (etaleSiteTerminal X)) :=
  inferInstanceAs (TopologicalSpace X)

private theorem scheme_pointSpace (X : Scheme.{0}) :
    PointSpace X.smallEtaleTopology (schemePoints X) (etaleSiteTerminal X) where
  covers R hR x := exists_mem_range_of_mem_smallEtaleTopology R hR x
  covering R h := by
    choose V f hf hx using h
    refine X.smallEtaleTopology.superset_covering ?_
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr (Set.eq_univ_of_forall fun x ↦
        Set.mem_iUnion.mpr ⟨x, hx x⟩))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨x⟩
    exact hf x
  isOpen {U} f := by
    have : Etale f.left := by
      have h : f.left = U.hom := by
        have := MorphismProperty.Over.w f
        exact (Category.comp_id _).symm.trans this
      rw [h]
      exact U.prop
    exact f.left.isOpenMap.isOpen_range
  common {U V} f g x y h := by
    obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback x y h
    have hU : f.left = U.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
    have hV : g.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w g)
    have hp := (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget X ⋙ Over.forget X)
    exact ⟨pullback f g, pullback.fst f g, pullback.snd f g, pullback.condition,
      ⟨hp.isoPullback.inv z⟩⟩

variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R]

private instance adicTopology :
    TopologicalSpace ((AnalyticEtale.points D.space).obj
      (AnalyticEtale.base (test_noetherian D))) :=
  inferInstanceAs (TopologicalSpace D.space.obj)

private theorem adic_pointSpace : PointSpace (AnalyticEtale.topology D.space)
    (AnalyticEtale.points D.space) (AnalyticEtale.base (test_noetherian D)) where
  covers R hR x := (AnalyticEtale.mem_topology (test_noetherian D)).mp hR x
  covering R h := (AnalyticEtale.mem_topology (test_noetherian D)).mpr h
  isOpen f := (AnalyticEtale.isOpenMap (test_noetherian D) f).isOpen_range
  common {U V} f g x y h := by
    have := AnalyticEtale.hasPullbacks (test_noetherian D)
    have := AnalyticEtale.toAdic_preservesPullbacks (test_noetherian D)
    obtain ⟨z, _, _⟩ := exists_pullback_point
      ((IsPullback.of_hasPullback f g).map (AnalyticEtale.toAdic _))
      (U.etale.isLocallyNoetherianAnalytic_source (test_noetherian D))
      (AnalyticEtale.etale_map (test_noetherian D) g) x y h
    exact ⟨_, pullback.fst f g, pullback.snd f g, pullback.condition, ⟨z⟩⟩

end Points

section Map
variable (D : Test) [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}

local notation "Et" => Scheme.smallEtaleTopology (Spec (CommRingCat.of D.R))
local notation "An" => AnalyticEtale.topology D.space

private def baseTerminal : IsTerminal ((Scheme.Etale.forget (Spec (CommRingCat.of D.R))).obj
    (etaleSiteTerminal (Spec (CommRingCat.of D.R)))) :=
  Over.mkIdTerminal

/-- Paper: Sch1 Theorem 9.3; Complete Theorem I.3.5.3.2, p. 103. The comparison map from the étale
cohomology of the spectrum of a strongly noetherian Tate ring to the cohomology of the analytic
étale site of its adic spectrum, with constant coefficients. -/
def affinoidMap (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁) :
    Sheaf.H.{2} ((constantSheaf Et AddCommGrpCat.{1}).obj A) n →+
      Sheaf.H.{2} ((constantSheaf An AddCommGrpCat.{1}).obj A) n :=
  bridgeMap (functions_lift D hp) (etaleSiteTerminalIsTerminal _) (baseTerminal D) n A

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The site containing both the étale schemes over the
spectrum of the ring and the étale spaces over the adic spectrum. -/
@[expose] def affinoidSite (hp : IsPseudoUniformizer (p : D.R)) :
    GrothendieckTopology (Bridge (functionSpace D) (Scheme.Etale.forget _)) :=
  Bridge.topology (functions_lift D hp)

instance affinoid_second_continuous (hp : IsPseudoUniformizer (p : D.R)) :
    (Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)).IsContinuous Et
      (affinoidSite D hp) :=
  Bridge.inSecond_continuous _

instance affinoid_second_cocontinuous (hp : IsPseudoUniformizer (p : D.R)) :
    (Bridge.inSecond (functionSpace D) (Scheme.Etale.forget _)).IsCocontinuous Et
      (affinoidSite D hp) :=
  Bridge.inSecond_cocontinuous _

instance affinoid_first_continuous (hp : IsPseudoUniformizer (p : D.R)) :
    (Bridge.inFirst (functionSpace D) (Scheme.Etale.forget _)).IsContinuous An
      (affinoidSite D hp) :=
  Bridge.inFirst_continuous _

instance affinoid_first_cocontinuous (hp : IsPseudoUniformizer (p : D.R)) :
    (Bridge.inFirst (functionSpace D) (Scheme.Etale.forget _)).IsCocontinuous An
      (affinoidSite D hp) :=
  Bridge.inFirst_cocontinuous _

/-- Restriction from the joined site to the étale site of the spectrum is bijective. -/
theorem affinoid_second_bijective (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁) :
    Function.Bijective (restrictH.{2} Et (affinoidSite D hp) (Bridge.inSecond _ _) n A) :=
  second_bijective (functions_lift D hp) (etaleSiteTerminalIsTerminal _) (baseTerminal D) n A

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map is determined by restriction from
the joined site to its two parts. -/
theorem affinoidMap_restrict (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf (affinoidSite D hp) AddCommGrpCat.{1}).obj A) n) :
    affinoidMap D hp n A (restrictH.{2} Et (affinoidSite D hp) (Bridge.inSecond _ _) n A x) =
      restrictH.{2} An (affinoidSite D hp) (Bridge.inFirst _ _) n A x :=
  bridgeMap_restrict (functions_lift D hp) (etaleSiteTerminalIsTerminal _) (baseTerminal D) n A x

/-- The comparison map does not depend on the chosen pseudouniformizer. -/
theorem affinoidMap_unique {q : ℕ} (hp : IsPseudoUniformizer (p : D.R))
    (hq : IsPseudoUniformizer (q : D.R)) (n : ℕ) (A : Ab₁) :
    affinoidMap D hp n A = affinoidMap D hq n A := by
  unfold affinoidMap
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison as a natural transformation between
the functor `etaleFunctor` and cohomology on `AnalyticEtale`, in the coefficients. -/
def affinoidComparison (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) :
    IntegralEtale.etaleFunctor (Spec (CommRingCat.of D.R)) n ⟶ siteH An n where
  app A := AddCommGrpCat.ofHom (affinoidMap D hp n A)
  naturality _ _ f := by
    apply AddCommGrpCat.ext
    intro x
    exact bridgeMap_naturality (functions_lift D hp) (etaleSiteTerminalIsTerminal _)
      (baseTerminal D) n f x

theorem affinoidComparison_apply (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (x : Sheaf.H.{2} ((constantSheaf Et AddCommGrpCat.{1}).obj A) n) :
    (affinoidComparison D hp n).app A x = affinoidMap D hp n A x := by
  rfl

/-- The comparison is an isomorphism of functors when it is bijective for all coefficients. -/
theorem affinoidComparison_isIso_iff (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) :
    IsIso (affinoidComparison D hp n) ↔
      ∀ A : Ab₁, Function.Bijective (affinoidMap D hp n A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun A ↦ ConcreteCategory.isIso_iff_bijective _

/-- Paper: Sch1 Theorem 9.3 in degree zero; Complete Theorem I.3.5.3.2, p. 103. If the ring has
exactly two idempotents, the comparison map is bijective in degree zero for every group of
coefficients. -/
theorem affinoidMap_zero_bijective [Nontrivial D.R]
    (hD : ∀ e : D.R, IsIdempotentElem e → e = 0 ∨ e = 1) (hp : IsPseudoUniformizer (p : D.R))
    (A : Ab₁) : Function.Bijective (affinoidMap D hp 0 A) := by
  have hc : ConnectedSpace (PrimeSpectrum D.R) :=
    connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr hD
  have h₁ : Function.Bijective (constantClass.{2} Et A) :=
    constantClass_bijective.{2} (etaleSiteTerminalIsTerminal _)
      (scheme_pointSpace (Spec (CommRingCat.of D.R))) hc A
  have h₂ : Function.Bijective (constantClass.{2} An A) :=
    constantClass_bijective.{2} (AnalyticEtale.baseIsTerminal (test_noetherian D))
      (adic_pointSpace D) (test_connected D hD) A
  have h : affinoidMap D hp 0 A ∘ constantClass.{2} Et A = constantClass.{2} An A :=
    funext fun x ↦ bridgeMap_constantClass (functions_lift D hp) (etaleSiteTerminalIsTerminal _)
      (baseTerminal D) A x
  exact (Function.Bijective.of_comp_iff _ h₁).mp (h ▸ h₂)

theorem affinoidComparison_zero_isIso [Nontrivial D.R]
    (hD : ∀ e : D.R, IsIdempotentElem e → e = 0 ∨ e = 1) (hp : IsPseudoUniformizer (p : D.R)) :
    IsIso (affinoidComparison D hp 0) :=
  (affinoidComparison_isIso_iff D hp 0).mpr (affinoidMap_zero_bijective D hD hp)

end Map

end Masullo.Complete.BettiLattices.FormalGluing
