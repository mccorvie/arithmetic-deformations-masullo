module

public import Masullo.PartIV.Chapter2.StrataGrassmannian_Windows
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Masullo.PartIV.Chapter2.StrataGrassmannian_Shift_Imports

/-! Complete IV.2.4.1, pp. 418–419. Scheme-theoretic equations for the window ranks. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas.SmithAux

open TauCeti
open scoped TensorProduct

universe u

open CategoryTheory AlgebraicGeometry
open Scheme.IdealSheafData

section Ideals
variable {X : Scheme.{u}}

-- Adapted from comap_ι_eq_ofIdealTop and comap_fromSpec_eq_ofIdealTop in
-- TauCeti.AlgebraicGeometry.IdealSheaf.Affine, combined for the chart map.
-- Copyright (c) 2026 The Tau Ceti contributors. Released under Apache 2.0.
private theorem on_affine (I : X.IdealSheafData) (U : X.affineOpens) :
    I.comap U.property.fromSpec =
      ofIdealTop ((I.ideal U).map (Scheme.ΓSpecIso Γ(X, U.val)).inv.hom) := by
  have h : I.comap U.val.ι = ofIdealTop ((I.ideal U).map U.val.topIso.inv.hom) := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso]
    change (I.ideal ⟨U.val.ι ''ᵁ ⊤, _⟩).comap (RingHom.id _) = _
    rw [Ideal.comap_id]
    simp only [ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
      CommRingCat.hom_id, Ideal.map_id]
    exact (I.map_ideal (U := ⟨U.val.ι ''ᵁ ⊤, _⟩) (V := U) U.val.ι_image_top.le).symm
  rw [← U.property.isoSpec_inv_ι, comap_comp, h, comap_ofIdealTop,
    Ideal.map_map, ← CommRingCat.hom_comp, IsAffineOpen.isoSpec_inv_appTop U.property,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

-- Naturality of ideals on all affine tests gives the pullback formula even when
-- the test affine does not land in a single chart.
private theorem ideal_family (A : ∀ (R : CommRingCat.{u}), (Spec R ⟶ X) → Ideal R)
    (hn : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X),
      (A R a).map f.hom = A S (Spec.map f ≫ a)) :
    ∃ I : X.IdealSheafData, ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
      I.comap a = ofIdealTop ((A R a).map (Scheme.ΓSpecIso R).inv.hom) := by
  let I : X.IdealSheafData := {
    ideal := fun U => A _ U.property.fromSpec
    map_ideal_basicOpen := by
      intro U f
      rw [hn]
      exact congrArg (A _) (U.property.map_fromSpec (U.property.basicOpen f)
        (homOfLE (X.basicOpen_le f)).op) }
  refine ⟨I, fun R a => ext_of_comap_fromSpec_over a ?_⟩
  intro U V hVU
  obtain ⟨g,hg⟩ := Spec.map_surjective V.property.fromSpec
  rw [← comap_comp, ← IsAffineOpen.SpecMap_appLE_fromSpec a U.property V.property hVU,
    comap_comp, on_affine, comap_ofIdealTop_map_ΓSpecIso_inv,
    ← hg, comap_ofIdealTop_map_ΓSpecIso_inv]
  change ofIdealTop (((A _ U.property.fromSpec).map _).map _) = _
  rw [hn, hn R _ g, hg, IsAffineOpen.SpecMap_appLE_fromSpec a U.property V.property]

private theorem ideal_test (R : CommRingCat.{u}) (I : Ideal R) :
    let J := ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)
    (J = ⊥ ↔ I = ⊥) ∧ (J = ⊤ ↔ I = ⊤) := by
  let f := fun L : Ideal R => ofIdealTop (L.map (Scheme.ΓSpecIso R).inv.hom)
  have hi : Function.Injective f := by
    intro L M h
    have hh := congrArg (fun J : (Spec R).IdealSheafData =>
      (J.ideal ⟨⊤,isAffineOpen_top (Spec R)⟩).map (Scheme.ΓSpecIso R).hom.hom) h
    simp only [f, ofIdealTop_ideal, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
      CommRingCat.hom_id, Ideal.map_id] at hh
    simpa only [Ideal.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id,
      CommRingCat.hom_id, Ideal.map_id] using hh
  have hb : f ⊥ = ⊥ := by
    ext U : 2
    simp only [f, ofIdealTop_ideal, Ideal.map_bot, ideal_bot, Pi.bot_apply]
  have ht : f ⊤ = ⊤ := by
    ext U : 2
    simp only [f, ofIdealTop_ideal, Ideal.map_top, ideal_top, Pi.top_apply]
  exact ⟨by rw [← hb]; exact hi.eq_iff, by rw [← ht]; exact hi.eq_iff⟩

private theorem two_ideal_locus (I J : X.IdealSheafData) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsImmersion i ∧
    ∀ (T : Scheme.{u}) (a : T ⟶ X), (∃ b : T ⟶ Z, b ≫ i = a) ↔
      I.comap a = ⊥ ∧ J.comap a = ⊤ := by
  let U := I.subschemeι ⁻¹ᵁ J.support.compl
  refine ⟨U.toScheme, U.ι ≫ I.subschemeι, inferInstance, fun T a => ?_⟩
  rw [← le_ker_iff_comap_eq_bot, comap_eq_top_iff]
  constructor
  · rintro ⟨b,rfl⟩
    rw [← Category.assoc]
    exact ⟨I.ker_subschemeι.ge.trans (Scheme.Hom.le_ker_comp _ _),
      top_unique fun x _ => (b x).property⟩
  · rintro ⟨hi,hj⟩
    have hk := I.ker_subschemeι.le.trans hi
    let c := IsClosedImmersion.lift I.subschemeι a hk
    have hc : c ≫ I.subschemeι = a := IsClosedImmersion.lift_fac _ _ _
    have hu : Set.range c ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t,rfl⟩
      change t ∈ (c ≫ I.subschemeι) ⁻¹ᵁ J.support.compl
      rw [hc,hj]
      trivial
    exact ⟨IsOpenImmersion.lift U.ι c hu, by rw [← Category.assoc, IsOpenImmersion.lift_fac, hc]⟩

private theorem natural_ideal_locus (A B : ∀ (R : CommRingCat.{u}), (Spec R ⟶ X) → Ideal R)
    (ha : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X),
      (A R a).map f.hom = A S (Spec.map f ≫ a))
    (hb : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X),
      (B R a).map f.hom = B S (Spec.map f ≫ a)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsImmersion i ∧
      ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
        (∃ b : Spec R ⟶ Z, b ≫ i = a) ↔ A R a = ⊥ ∧ B R a = ⊤ := by
  obtain ⟨I,hI⟩ := ideal_family A ha
  obtain ⟨J,hJ⟩ := ideal_family B hb
  obtain ⟨Z,i,hi,he⟩ := two_ideal_locus I J
  refine ⟨Z,i,hi,fun R a => ?_⟩
  rw [he, hI, hJ, (ideal_test R (A R a)).1, (ideal_test R (B R a)).2]

/-- A natural family of point ideals gives both the vanishing and unit
ideal tests for one ideal sheaf, over arbitrary affine test rings. -/
theorem point_ideal_tests (A : ∀ (R : CommRingCat.{u}), (Spec R ⟶ X) → Ideal R)
    (hn : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X),
      (A R a).map f.hom = A S (Spec.map f ≫ a)) :
    ∃ I : X.IdealSheafData, ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
      (I ≤ a.ker ↔ A R a = ⊥) ∧ (a ⁻¹ᵁ I.support.compl = ⊤ ↔ A R a = ⊤) := by
  obtain ⟨I,hI⟩ := ideal_family A hn
  refine ⟨I,fun R a => ?_⟩
  rw [le_ker_iff_comap_eq_bot, ← comap_eq_top_iff, hI]
  exact ideal_test R _

end Ideals

section ExactFittingRank

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.FinitePresentation R M]

-- The Fitting ideals of a finitely presented module detect constant projective rank.
private theorem fitting_exact_rank (d : ℕ) :
    (fittingIdeal R M d = ⊤ ∧ ∀ k < d, fittingIdeal R M k = ⊥) ↔
      Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = d := by
  constructor
  · rintro ⟨htop, hbot⟩
    have hfit (k : ℕ) : fittingIdeal R M k = ⊥ ∨ fittingIdeal R M k = ⊤ := by
      rcases lt_or_ge k d with h | h
      · exact Or.inl (hbot k h)
      · exact Or.inr (top_unique (htop ▸ fittingIdeal_monotone R M h))
    have hpj : Module.Projective R M :=
      projective_iff_forall_isIdempotentElem_fittingIdeal.mpr fun k => by
        rcases hfit k with h | h <;> rw [h] <;> simp [IsIdempotentElem]
    refine ⟨hpj, fun p => ?_⟩
    rw [← Ideal.finrank_fiber_eq_rankAtStalk p.asIdeal]
    change Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = d
    have hd : d ≥ Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) := by
      by_contra! h
      have ht := (fittingIdeal_map_eq_bot_iff_lt_finrank (R := R) (M := M)
        p.asIdeal.ResidueField d).mpr h
      rw [htop, Ideal.map_top] at ht
      exact top_ne_bot ht
    refine le_antisymm hd (le_of_not_gt fun h => ?_)
    have hl := hbot _ h
    have hs := (fittingIdeal_map_eq_bot_iff_lt_finrank (R := R) (M := M) p.asIdeal.ResidueField
      (Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M))).mp
      (by rw [hl, Ideal.map_bot])
    exact lt_irrefl _ hs
  · rintro ⟨hpj, hr⟩
    have hlocal (P : Ideal R) [P.IsPrime] (k : ℕ) :
        fittingIdeal (Localization.AtPrime P) (LocalizedModule P.primeCompl M) k =
          (fittingIdeal R M k).map (algebraMap R (Localization.AtPrime P)) :=
      (IsLocalizedModule.isBaseChange P.primeCompl (Localization.AtPrime P)
        (LocalizedModule.mkLinearMap P.primeCompl M)).fittingIdeal_eq_map k
    have hrank (P : Ideal R) [P.IsPrime] :
        Module.finrank (Localization.AtPrime P) (LocalizedModule P.primeCompl M) = d := by
      rw [(LocalizedModule.equivTensorProduct P.primeCompl M).finrank_eq,
        ← Module.rankAtStalk_eq_finrank_tensorProduct (M := M) ⟨P, inferInstance⟩]
      exact hr ⟨P, inferInstance⟩
    constructor
    · apply Ideal.eq_of_localization_maximal
      intro P hP
      have : P.IsMaximal := hP
      have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
        Module.free_of_flat_of_isLocalRing
      rw [Ideal.map_top, ← hlocal]
      exact fittingIdeal_eq_top_iff_finrank_le.mpr (hrank P).le
    · intro k hk
      apply Ideal.eq_of_localization_maximal
      intro P hP
      have : P.IsMaximal := hP
      have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
        Module.free_of_flat_of_isLocalRing
      rw [Ideal.map_bot, ← hlocal]
      exact fittingIdeal_eq_bot_of_lt_finrank (hrank P ▸ hk)

end ExactFittingRank

section RankTests

variable {R S : Type u} [CommRing R] [CommRing S] {ι : Type} [Fintype ι]

private theorem split_of_projective (W : Submodule R (ι → R))
    [Module.Projective R ((ι → R) ⧸ W)] : ∃ J, IsCompl W J := by
  obtain ⟨s,hs⟩ := W.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  let p := LinearMap.id - s.comp W.mkQ
  have hp (x : ι → R) : p x ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change W.mkQ (x - s (W.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  refine ⟨_,LinearMap.isCompl_of_proj (f := p.codRestrict W hp) ?_⟩
  intro x
  apply Subtype.ext
  change x.val - s (W.mkQ x.val) = x.val
  rw [show W.mkQ x.val = 0 from (Submodule.Quotient.mk_eq_zero W).mpr x.property,
    map_zero, sub_zero]

private theorem quotient_projective (W : Submodule R (ι → R)) (h : ∃ J, IsCompl W J) :
    Module.Projective R ((ι → R) ⧸ W) := by
  obtain ⟨J,hJ⟩ := h
  have : Module.Projective R J := Module.Projective.of_split J.subtype
    (J.projectionOnto W hJ.symm) (Submodule.projectionOnto_comp_subtype hJ.symm)
  exact Module.Projective.of_equiv' (W.quotientEquivOfIsCompl J hJ).symm

private theorem quotient_rank (W : Submodule R (ι → R)) (h : ∃ J, IsCompl W J)
    (p : PrimeSpectrum R) :
    Fintype.card ι = Module.rankAtStalk (R := R) W p +
      Module.rankAtStalk (R := R) ((ι → R) ⧸ W) p := by
  have : Module.Projective R ((ι → R) ⧸ W) := quotient_projective W h
  rcases subsingleton_or_nontrivial R with _ | _
  · exact isEmptyElim p
  have he := congrFun ((LinearMap.exact_subtype_mkQ W).rankAtStalk_eq_add
    W.subtype_injective W.mkQ_surjective) p
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_pi] at he
  exact he

-- The quotient map between complementary quotients of equal rank is invertible.
private theorem split_eq_of_le {V W : Submodule R (ι → R)} (h : V ≤ W)
    (hv : ∃ J, IsCompl V J) (hw : ∃ J, IsCompl W J)
    (he : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) V p =
      Module.rankAtStalk (R := R) W p) : W = V := by
  have : Module.Projective R ((ι → R) ⧸ V) := quotient_projective V hv
  have : Module.Projective R ((ι → R) ⧸ W) := quotient_projective W hw
  have hinj := (Module.bijective_of_surjective_of_rankAtStalk_eq
      (Submodule.factor_surjective h) (fun P _ => by
        have h₁ := quotient_rank V hv ⟨P,inferInstance⟩
        have h₂ := quotient_rank W hw ⟨P,inferInstance⟩
        rw [he] at h₁
        exact Nat.add_left_cancel (h₁.symm.trans h₂))).1
  refine le_antisymm (fun x hx => ?_) h
  apply (Submodule.Quotient.mk_eq_zero V).mp
  apply hinj
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero W).mpr hx

private def closedRank (W : Submodule R (ι → R)) (d : ℕ) : Ideal R :=
  ⨆ i : Fin (Fintype.card ι - d), W.minorsIdeal (Fintype.card ι - i.val)

private def openRank (W : Submodule R (ι → R)) (d : ℕ) : Ideal R :=
  if d ≤ Fintype.card ι then W.minorsIdeal d else ⊥

-- Use the presentation of the quotient to convert the Fitting tests to minors.
private theorem rank_test (W : Submodule R (ι → R)) (hw : W.FG) (d : ℕ) :
    closedRank W d = ⊥ ∧ openRank W d = ⊤ ↔
    (∃ J, IsCompl W J) ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) W p = d := by
  rcases subsingleton_or_nontrivial R with h|h
  · refine iff_of_true ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
      ⟨split_of_projective W, fun p => isEmptyElim p⟩
  by_cases hd : d ≤ Fintype.card ι
  · have : Module.FinitePresentation R ((ι → R) ⧸ W) :=
      Module.finitePresentation_of_surjective W.mkQ W.mkQ_surjective (by rw [W.ker_mkQ]; exact hw)
    have he (n : ℕ) : fittingIdeal R ((ι → R) ⧸ W) n = W.minorsIdeal (Fintype.card ι - n) := by
      rw [fittingIdeal_eq_minorsIdeal_ker W.mkQ_surjective, W.ker_mkQ, Module.finrank_pi]
    have hc : closedRank W d = ⊥ ↔ ∀ i < Fintype.card ι - d,
        fittingIdeal R ((ι → R) ⧸ W) i = ⊥ := by
      simp only [closedRank, iSup_eq_bot, Fin.forall_iff, he]
    have ho : openRank W d = fittingIdeal R ((ι → R) ⧸ W) (Fintype.card ι - d) := by
      rw [openRank, ite_eq_left hd, he, Nat.sub_sub_self hd]
    rw [hc, ho, and_comm, fitting_exact_rank]
    constructor
    · rintro ⟨hp,hr⟩
      have hsplit := split_of_projective W
      refine ⟨hsplit,fun p => ?_⟩
      have ha := quotient_rank W hsplit p
      rw [hr] at ha
      omega
    · rintro ⟨hsplit,hr⟩
      refine ⟨quotient_projective W hsplit,fun p => ?_⟩
      have ha := quotient_rank W hsplit p
      rw [hr] at ha
      omega
  · rw [openRank, ite_eq_right hd]
    refine iff_of_false (fun hh => bot_ne_top hh.2) ?_
    rintro ⟨hsplit,hr⟩
    obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
    have ha := quotient_rank W hsplit p
    rw [hr] at ha
    omega

private theorem minor_map (f : R →+* S) (W : Submodule R (ι → R)) (n : ℕ) :
    (W.minorsIdeal n).map f =
      (Submodule.span S ((fun x i => f (x i)) '' (W : Set (ι → R)))).minorsIdeal n := by
  let : Algebra R S := f.toAlgebra
  have hb := IsBaseChange.pi (S := S) (M := fun _ : ι => R) (M' := fun _ => S)
    (fun _ => Algebra.linearMap R S) (fun _ => IsBaseChange.linearMap R S)
  exact (hb.minorsIdeal_span_image W n).symm

private theorem rank_maps (f : R →+* S) {W : Submodule R (ι → R)}
    {V : Submodule S (ι → S)} (h : V = Submodule.span S ((fun x i => f (x i)) ''
      (W : Set (ι → R)))) (d : ℕ) :
    (closedRank W d).map f = closedRank V d ∧ (openRank W d).map f = openRank V d := by
  subst V
  constructor
  · simp only [closedRank, Ideal.map_iSup, minor_map]
  · simp only [openRank]
    split <;> simp only [Ideal.map_bot, minor_map]

private theorem product_top {J : Type} [Fintype J] (A : J → Ideal R) :
    ∏ j, A j = ⊤ ↔ ∀ j, A j = ⊤ := by
  classical
  constructor
  · intro h j
    rw [← Finset.mul_prod_erase _ A (Finset.mem_univ j)] at h
    exact top_unique (h.ge.trans Ideal.mul_le_left)
  · intro h
    simp only [h, ← Ideal.one_eq_top, Finset.prod_const_one]


/-- A submodule generated by finitely many columns fills the ambient free module
after base change exactly when its maximal minors generate the unit ideal there. -/
theorem full_range_ideal (W : Submodule R (ι → R)) :
    ∃ I : Ideal R, ∀ (S : Type u) [CommRing S] (f : R →+* S),
      (Submodule.span S ((fun x i => f (x i)) '' (W : Set (ι → R)))).FG →
      (I.map f = ⊤ ↔ Submodule.span S ((fun x i => f (x i)) '' (W : Set (ι → R))) = ⊤) := by
  refine ⟨W.minorsIdeal (Fintype.card ι),fun S _ f hv => ?_⟩
  let V := Submodule.span S ((fun x i => f (x i)) '' (W : Set (ι → R)))
  have ht (p : PrimeSpectrum S) :
      Module.rankAtStalk (R := S) (⊤ : Submodule S (ι → S)) p = Fintype.card ι := by
    rcases subsingleton_or_nontrivial S with _ | _
    · exact isEmptyElim p
    rw [Module.rankAtStalk_eq_of_equiv Submodule.topEquiv,
      Module.rankAtStalk_eq_finrank_of_free, Module.finrank_pi]
    rfl
  have hc : closedRank V (Fintype.card ι) = ⊥ := by
    apply iSup_eq_bot.mpr
    intro i
    have hi := i.isLt
    omega
  have ho : openRank V (Fintype.card ι) = (W.minorsIdeal (Fintype.card ι)).map f := by
    rw [openRank,ite_eq_left le_rfl,minor_map]
  have he := rank_test V hv (Fintype.card ι)
  rw [hc,ho,and_iff_right rfl] at he
  rw [he]
  change _ ↔ V = ⊤
  constructor
  · rintro ⟨hs,hr⟩
    exact (split_eq_of_le le_top hs ⟨⊥,isCompl_top_bot⟩ fun p => (hr p).trans (ht p).symm).symm
  · intro h
    rw [h]
    exact ⟨⟨⊥,isCompl_top_bot⟩,ht⟩

end RankTests

section RankLocus

variable {ι J : Type} [Fintype ι] [Fintype J] {X : Scheme.{u}}

/-- A finite list of natural families of finitely generated submodules.
The two ideals cut out all rank conditions simultaneously. -/
private theorem rank_locus
    (W : ∀ (R : CommRingCat.{u}), (Spec R ⟶ X) → J → Submodule R (ι → R))
    (fg : ∀ R a j, (W R a j).FG)
    (hn : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X) j,
      W S (Spec.map f ≫ a) j = Submodule.span S ((fun x i => f.hom (x i)) ''
        (W R a j : Set (ι → R)))) (d : J → ℕ) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsImmersion i ∧
      ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
        (∃ b : Spec R ⟶ Z, b ≫ i = a) ↔
        ∀ j, (∃ V, IsCompl (W R a j) V) ∧
          ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (W R a j) p = d j := by
  let A (R : CommRingCat.{u}) (a : Spec R ⟶ X) := ⨆ j, closedRank (W R a j) (d j)
  let B (R : CommRingCat.{u}) (a : Spec R ⟶ X) := ∏ j, openRank (W R a j) (d j)
  have ha (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X) :
      (A R a).map f.hom = A S (Spec.map f ≫ a) := by
    dsimp only [A]
    rw [Ideal.map_iSup]
    exact iSup_congr fun j => (rank_maps _ (hn R S f a j) (d j)).1
  have hb (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X) :
      (B R a).map f.hom = B S (Spec.map f ≫ a) := by
    change Ideal.mapHom f.hom (∏ j, openRank (W R a j) (d j)) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => (rank_maps _ (hn R S f a j) (d j)).2
  obtain ⟨Z,i,hi,he⟩ := natural_ideal_locus A B ha hb
  refine ⟨Z,i,hi,fun R a => ?_⟩
  rw [he]
  dsimp only [A, B]
  rw [iSup_eq_bot, product_top, ← forall_and]
  exact forall_congr' fun j => rank_test _ (fg R a j) _

variable {r N : ℕ} {R S : Type u} [CommRing R] [CommRing S]

local notation "Win" => Fin (2*N) × Fin r

private def shiftImage (W : Submodule R (Win → R)) : Option (Fin (2*N+1)) → Submodule R (Win → R)
  | none => W ⊔ W.map (windowShift N 1)
  | some b => W.map (windowShift N b.val)

private theorem shiftImage_fg (W : Submodule R (Win → R)) (h : ∃ V, IsCompl W V)
    (j : Option (Fin (2*N+1))) : (shiftImage W j).FG := by
  obtain ⟨V,hV⟩ := h
  have hw : W.FG := Module.Finite.iff_fg.mp
    (Module.Finite.of_surjective (W.projectionOnto V hV) (W.projectionOnto_surjective hV))
  cases j with
  | none => exact hw.sup (hw.map _)
  | some b => exact hw.map _

private theorem shiftImage_map (f : R →+* S) (W : Submodule R (Win → R))
    (j : Option (Fin (2*N+1))) :
    shiftImage (Submodule.span S ((fun x i => f (x i)) '' (W : Set (Win → R)))) j =
      Submodule.span S ((fun x i => f (x i)) '' (shiftImage W j : Set (Win → R))) := by
  let u : (Win → R) →ₛₗ[f] (Win → S) := {
    toFun := fun x i => f (x i)
    map_add' := fun x y => funext fun i => map_add f _ _
    map_smul' := fun c x => funext fun i => map_mul f _ _ }
  have he (b : ℕ) :
      (Submodule.span S (u '' W)).map (windowShift N b) =
      Submodule.span S (u '' (W.map (windowShift N b) : Set (Win → R))) := by
    rw [Submodule.map_span, Set.image_image, Submodule.map_coe, Set.image_image]
    congr 1
    apply congrArg (fun g => g '' (W : Set (Win → R)))
    funext x p
    obtain ⟨k,i⟩ := p
    by_cases h : b ≤ k.val <;>
      simp only [windowShift, coeffShift, LinearMap.pi_apply, h, u, LinearMap.coe_mk,
        AddHom.coe_mk, ite_true, ite_false, LinearMap.proj_apply, LinearMap.zero_apply, map_zero]
  cases j with
  | some b => exact he b.val
  | none =>
    change Submodule.span S (u '' W) ⊔ (Submodule.span S (u '' W)).map (windowShift N 1) =
      Submodule.span S (u '' ((W ⊔ W.map (windowShift N 1) : Submodule R (Win → R)) : Set _))
    rw [he, ← Submodule.span_union, ← Set.image_union]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono (Set.union_subset
        (fun _ h => Submodule.mem_sup_left h)
        (fun _ h => Submodule.mem_sup_right h)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨y, Or.inl hy,rfl⟩)
        (Submodule.subset_span ⟨z, Or.inr hz,rfl⟩)

private theorem shiftImage_test (W : Submodule R (Win → R)) (d : ℕ → ℕ) :
    (∀ j, (∃ V, IsCompl (shiftImage W j) V) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (shiftImage W j) p =
        d (j.elim 0 Fin.val)) ↔
    W ≤ W.comap (windowShift N 1) ∧
      ∀ b ≤ 2*N, let V := W.map (windowShift N b)
        (∃ J, IsCompl V J) ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) V p = d b := by
  rw [← Submodule.map_le_iff_le_comap, ← sup_eq_left]
  constructor
  · intro h
    have hz := h (some ⟨0,Nat.succ_pos _⟩)
    rw [shiftImage, Fin.val_mk, windowShift_zero, Submodule.map_id] at hz
    exact ⟨split_eq_of_le (W := shiftImage W none) le_sup_left hz.1 (h none).1
      (fun p => (hz.2 p).trans ((h none).2 p).symm),
      fun b hb => h (some ⟨b,Nat.lt_succ_of_le hb⟩)⟩
  · rintro ⟨hs,h⟩ (_|b)
    · have hz := h 0 (Nat.zero_le _)
      rw [windowShift_zero, Submodule.map_id] at hz
      rw [shiftImage, hs]
      exact hz
    · exact h b.val (Nat.le_of_lt_succ b.isLt)

/-- Paper: Complete IV.2.4.1, p. 418. The exact shift ranks define a locally
closed subscheme on any family of summands compatible with coefficient extension.
For stability we impose one more rank test on the sum with the first shift. -/
theorem shift_locus (N r : ℕ) (d : ℕ → ℕ)
    (W : ∀ (R : CommRingCat.{u}), (Spec R ⟶ X) → Submodule R (Fin (2*N) × Fin r → R))
    (hc : ∀ R a, ∃ V, IsCompl (W R a) V)
    (hn : ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (a : Spec R ⟶ X),
      W S (Spec.map f ≫ a) = Submodule.span S ((fun x i => f.hom (x i)) ''
        (W R a : Set (Fin (2*N) × Fin r → R)))) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsImmersion i ∧
      ∀ (R : CommRingCat.{u}) (a : Spec R ⟶ X),
        (∃ b : Spec R ⟶ Z, b ≫ i = a) ↔
        W R a ≤ (W R a).comap (windowShift N 1) ∧
        ∀ b ≤ 2*N, let V := (W R a).map (windowShift N b)
          (∃ J, IsCompl V J) ∧
          ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) V p = d b := by
  obtain ⟨Z,i,hi,he⟩ := rank_locus (fun R a => shiftImage (W R a))
    (fun R a => shiftImage_fg _ (hc R a)) (fun R S f a j => by
      rw [hn]; exact shiftImage_map f.hom _ j)
    (fun j => d (j.elim 0 Fin.val))
  exact ⟨Z,i,hi,fun R a => (he R a).trans (shiftImage_test (W R a) d)⟩

end RankLocus

end Masullo.PartIV.Shtukas.SmithAux
