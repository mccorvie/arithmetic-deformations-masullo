module

public import Masullo.Foundations.PrismaticSite.QCrystallineTwist
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartI.Chapter3.Periods.Analytic.VerySmallCover_Imports

/-!
# Very small charts for the period comparison

Complete I.3.5.3.1, pp. 102–103, invokes BS Theorem 17.2. In its proof
(pp. 117–118, including footnote 22) one works with finite sets of units
large enough to generate the reduction and contain an étale frame.
We construct these data on a finite distinguished cover over ℤ.

We present the Laurent polynomial ring by inverting the product of all
variables. Formal étaleness for the p-adic topology is expressed by
étaleness of the induced maps on all thickenings modulo powers of p.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory MvPolynomial
open scoped TensorProduct

/-- Paper: BS Theorem 17.2, pp. 117–118. Integral data for a very small chart.
The polynomial map has unit coordinates, so it extends to the torus.
The generating set can contain additional units. -/
structure VerySmallFrame (A : Type) [CommRing A] where
  d : ℕ
  x : MvPolynomial (Fin d) ℤ →+* A
  etale : x.Etale
  units : Finset Aˣ
  coord_mem : ∀ i, ∃ u ∈ units, (u : A) = x (X i)
  generate : Algebra.adjoin ℤ (Units.val '' (units : Set Aˣ)) = ⊤

namespace VerySmallFrame

variable {A B : Type} [CommRing A] [CommRing B]

section Laurent

/-- The element inverted to pass from affine space to the split torus. -/
@[expose] def variableProduct (R : Type) [CommRing R] (d : ℕ) : MvPolynomial (Fin d) R :=
  ∏ i, X i

private theorem etale_lift {R : Type} [CommRing R] (r : R)
    (f : R →+* A) (hf : f.Etale) (hu : IsUnit (f r)) :
    (IsLocalization.Away.lift (S := Localization.Away r) r hu).Etale := by
  let := f.toAlgebra
  let := (IsLocalization.Away.lift (S := Localization.Away r) r hu).toAlgebra
  have : Algebra.Etale R A := hf
  have : IsScalarTower R (Localization.Away r) A :=
    IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq r hu a).symm
  exact Algebra.Etale.of_restrictScalars R (Localization.Away r) A

variable (F : VerySmallFrame A)

theorem variables_unit : IsUnit (F.x (variableProduct ℤ F.d)) := by
  rw [variableProduct, map_prod, IsUnit.prod_univ_iff]
  intro i
  obtain ⟨u, _, hu⟩ := F.coord_mem i
  exact hu ▸ u.isUnit

/-- The actual map from the Laurent polynomial ring over ℤ. -/
@[expose] def torus : Localization.Away (variableProduct ℤ F.d) →+* A :=
  IsLocalization.Away.lift _ F.variables_unit

theorem torus_apply (a : MvPolynomial (Fin F.d) ℤ) :
    F.torus (algebraMap _ _ a) = F.x a :=
  IsLocalization.Away.lift_eq _ _ _

theorem torus_etale : F.torus.Etale :=
  etale_lift _ F.x F.etale F.variables_unit

end Laurent

section Generation

private theorem image_le {s : Set A} (h : Algebra.adjoin ℤ s = ⊤)
    (f : A →+* B) (T : Subalgebra ℤ B) (hs : ∀ a ∈ s, f a ∈ T) (a : A) :
    f a ∈ T := by
  have hle : Algebra.adjoin ℤ s ≤ T.comap f.toIntAlgHom := Algebra.adjoin_le (fun _ ha => hs _ ha)
  rw [h] at hle
  exact hle (show a ∈ (⊤ : Subalgebra ℤ A) from trivial)

private theorem away_generate [Algebra A B] (z : A) [IsLocalization.Away z B]
    {s : Set A} (h : Algebra.adjoin ℤ s = ⊤) (U : Finset Bˣ)
    (hs : ∀ a ∈ s, algebraMap A B a ∈ Algebra.adjoin ℤ (Units.val '' (U : Set Bˣ)))
    (hi : (IsLocalization.Away.algebraMap_isUnit (S := B) z).unit⁻¹ ∈ U) :
    Algebra.adjoin ℤ (Units.val '' (U : Set Bˣ)) = ⊤ := by
  let T := Algebra.adjoin ℤ (Units.val '' (U : Set Bˣ))
  let u := (IsLocalization.Away.algebraMap_isUnit (S := B) z).unit
  have hinv : (↑u⁻¹ : B) ∈ T := Algebra.subset_adjoin ⟨_, hi, rfl⟩
  apply top_unique
  intro b _
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj z b
  have e : b = algebraMap A B a * (↑u⁻¹ : B) ^ n := by
    rw [← ha, mul_assoc, ← mul_pow, show algebraMap A B z * (↑u⁻¹ : B) = 1 from u.val_inv,
      one_pow, mul_one]
  rw [e]
  exact T.mul_mem (image_le h _ T hs a) (T.pow_mem hinv n)

end Generation

open scoped Classical

section Restrictions

/-- Push a finite set of units forward, allowing repetitions to disappear. -/
@[expose] def unitImage (f : A →+* B) (U : Finset Aˣ) : Finset Bˣ :=
  U.image (Units.map f.toMonoidHom)

theorem unitImage_mem {U : Finset Aˣ} {u : Aˣ} (f : A →+* B) (h : u ∈ U) :
    Units.map f.toMonoidHom u ∈ unitImage f U :=
  Finset.mem_image_of_mem _ h

variable (F : VerySmallFrame A)

/-- Enlarge the generating set while retaining the very same frame. -/
@[expose] def insertUnit (u : Aˣ) : VerySmallFrame A where
  d := F.d
  x := F.x
  etale := F.etale
  units := insert u F.units
  coord_mem i := by
    obtain ⟨v, hv, e⟩ := F.coord_mem i
    exact ⟨v, Finset.mem_insert_of_mem hv, e⟩
  generate := top_unique (F.generate.ge.trans (Algebra.adjoin_mono
    (Set.image_mono (show (F.units : Set Aˣ) ⊆ (↑(insert u F.units) : Set Aˣ) from
      Finset.subset_insert _ _))))

private theorem map_coords (f : A →+* B) {U : Finset Bˣ} (h : unitImage f F.units ⊆ U)
    (i : Fin F.d) : ∃ u ∈ U, (u : B) = (f.comp F.x) (X i) := by
  obtain ⟨u, hu, e⟩ := F.coord_mem i
  exact ⟨_, h (unitImage_mem f hu), congrArg f e⟩

/-- Transport along an isomorphism, in particular between two presentations
of the same principal open. -/
@[expose] def transport (e : A ≃+* B) : VerySmallFrame B where
  d := F.d
  x := e.toRingHom.comp F.x
  etale := RingHom.Etale.stableUnderComposition _ _ F.etale (.of_bijective e.bijective)
  units := unitImage e.toRingHom F.units
  coord_mem := by exact map_coords F _ (Finset.Subset.refl _)
  generate := by
    apply top_unique
    intro b _
    obtain ⟨a, rfl⟩ := e.surjective b
    refine image_le F.generate e.toRingHom _ ?_ a
    rintro _ ⟨u, hu, rfl⟩
    exact Algebra.subset_adjoin ⟨_, unitImage_mem e.toRingHom hu, rfl⟩

/-- Restrict a frame to a principal open, adjoining the inverse of the
denominator to the images of all the old units. -/
@[expose] def restrict (z : A) (B : Type) [CommRing B] [Algebra A B]
    [IsLocalization.Away z B] : VerySmallFrame B where
  d := F.d
  x := (algebraMap A B).comp F.x
  etale := RingHom.Etale.stableUnderComposition _ _ F.etale
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway z))
  units := insert (IsLocalization.Away.algebraMap_isUnit (S := B) z).unit⁻¹
    (unitImage (algebraMap A B) F.units)
  coord_mem := by exact map_coords F _ (Finset.subset_insert _ _)
  generate := by
    refine away_generate z F.generate _ ?_ (Finset.mem_insert_self ..)
    rintro _ ⟨u, hu, rfl⟩
    exact Algebra.subset_adjoin
      ⟨_, Finset.mem_insert_of_mem (unitImage_mem (algebraMap A B) hu), rfl⟩

theorem restrict_x (z : A) [Algebra A B] [IsLocalization.Away z B] :
    (F.restrict z B).x = (algebraMap A B).comp F.x := rfl

theorem restrict_torus (z : A) [Algebra A B] [IsLocalization.Away z B] :
    (F.restrict z B).torus = (algebraMap A B).comp F.torus := by
  apply IsLocalization.ringHom_ext (S := Localization.Away (variableProduct ℤ F.d))
    (Submonoid.powers (variableProduct ℤ F.d))
  exact RingHom.ext fun x => ((F.restrict z B).torus_apply x).trans
    (congrArg (algebraMap A B) (F.torus_apply x).symm)

theorem restrict_units (z : A) [Algebra A B] [IsLocalization.Away z B] :
    unitImage (algebraMap A B) F.units ⊆ (F.restrict z B).units :=
  Finset.subset_insert _ _

/-- The inherited frame on D(fg), using D(fg) = D(f) ∩ D(g). -/
@[expose] def intersection {f : A} (G : VerySmallFrame (Localization.Away f)) (g : A) :
    VerySmallFrame (Localization.Away (f * g)) :=
  let z := algebraMap A (Localization.Away f) g
  (G.restrict z (Localization.Away z)).transport
    (IsLocalization.algEquiv (Submonoid.powers (f * g)) _ _).toRingEquiv

end Restrictions

section BooleanRefinement

private def chooseCoord (b : Bool) (z : A) : A := if b then 1 - z else z

private theorem chooseCoord_map (f : A →+* B) (b : Bool) (z : A) :
    f (chooseCoord b z) = chooseCoord b (f z) := by
  cases b <;> simp only [chooseCoord, Bool.false_eq_true, ↓reduceIte, map_sub, map_one]

private theorem chooseCoord_twice (b : Bool) (z : A) :
    chooseCoord b (chooseCoord b z) = z := by
  cases b <;> simp only [chooseCoord, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]

private def changeVars {d : ℕ} (b : Fin d → Bool) :
    MvPolynomial (Fin d) ℤ →ₐ[ℤ] MvPolynomial (Fin d) ℤ :=
  aeval fun i => chooseCoord (b i) (X i)

private theorem changeVars_X {d : ℕ} (b : Fin d → Bool) (i : Fin d) :
    changeVars b (X i) = chooseCoord (b i) (X i) :=
  aeval_X _ _

private theorem changeVars_etale {d : ℕ} (b : Fin d → Bool) :
    (changeVars b).toRingHom.Etale := by
  have h : (changeVars b).comp (changeVars b) = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, changeVars_X, AlgHom.id_apply]
    exact (chooseCoord_map (changeVars b).toRingHom _ _).trans
      (by rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, changeVars_X, chooseCoord_twice])
  have hi : Function.Involutive (changeVars b) := fun a => DFunLike.congr_fun h a
  exact RingHom.Etale.of_bijective hi.bijective

/-- Choose one of the two principal opens for each entry, simultaneously. -/
private theorem simultaneous {ι : Type} [Fintype ι] (w : ι → A)
    (P : Ideal A) [hp : P.IsPrime] :
    ∃ b : ι → Bool, (∏ i, chooseCoord (b i) (w i)) ∉ P := by
  refine ⟨fun i => decide (w i ∈ P), ?_⟩
  rw [Ideal.IsPrime.prod_mem_iff]
  rintro ⟨i, _, hi⟩
  by_cases h : w i ∈ P
  · have h' : 1 - w i ∈ P := by simpa only [chooseCoord, decide_eq_true h, ↓reduceIte] using hi
    exact hp.one_notMem (by simpa only [sub_add_cancel] using P.add_mem h' h)
  · exact h (by simpa only [chooseCoord, decide_eq_false h, Bool.false_eq_true, ↓reduceIte] using hi)

private theorem chooseCoord_mem (T : Subalgebra ℤ A) (b : Bool) (z : A)
    (h : chooseCoord b z ∈ T) : z ∈ T := by
  cases b
  · exact h
  · have h' : 1 - z ∈ T := h
    simpa only [sub_sub_cancel] using T.sub_mem T.one_mem h'

private theorem localized_frame {d : ℕ} (x : MvPolynomial (Fin d) ℤ →+* A) (hx : x.Etale)
    (s : Finset A) (hs : Algebra.adjoin ℤ (s : Set A) = ⊤) (b : Fin d ⊕ s → Bool)
    (z : A) [Algebra A B] [IsLocalization.Away z B]
    (hu : ∀ i, IsUnit (algebraMap A B (chooseCoord (b i)
      (Sum.elim (fun j => x (X j)) Subtype.val i)))) :
    Nonempty (VerySmallFrame B) := by
  let v := fun i => (hu i).unit
  let U := insert (IsLocalization.Away.algebraMap_isUnit (S := B) z).unit⁻¹
    (Finset.univ.image v ∪ Finset.univ.image (fun i => (v i)⁻¹))
  have hv (i) : v i ∈ U := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  let c := fun i => b (.inl i)
  refine ⟨⟨d, (algebraMap A B).comp (x.comp (changeVars c).toRingHom),
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.stableUnderComposition _ _ (changeVars_etale c) hx)
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway z)),
    U, ?_, away_generate z hs U ?_ (Finset.mem_insert_self ..)⟩⟩
  · intro i
    refine ⟨_, hv (.inl i), ?_⟩
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      changeVars_X, chooseCoord_map]
    exact (chooseCoord_map (algebraMap A B) _ _)
  · intro a ha
    let i : Fin d ⊕ s := .inr ⟨a, ha⟩
    apply chooseCoord_mem _ (b i)
    rw [← chooseCoord_map]
    exact Algebra.subset_adjoin ⟨_, hv i, rfl⟩

private theorem standard_chart (hstd : Algebra.IsStandardSmooth ℤ A) (P : Ideal A) [P.IsPrime] :
    ∃ z ∉ P, Nonempty (VerySmallFrame (Localization.Away z)) := by
  have h : (algebraMap ℤ A).IsStandardSmooth := RingHom.isStandardSmooth_algebraMap.mpr
    inferInstance
  obtain ⟨d, x, _, hx⟩ := h.exists_etale_mvPolynomial
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := A)
  let w : Fin d ⊕ s → A := Sum.elim (fun j => x (X j)) Subtype.val
  obtain ⟨b, hb⟩ := simultaneous w P
  let z := ∏ i, chooseCoord (b i) (w i)
  refine ⟨z, hb, localized_frame x hx s hs b z ?_⟩
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away z) z
  rw [show z = ∏ i, chooseCoord (b i) (w i) from rfl, map_prod, IsUnit.prod_univ_iff] at hu
  exact hu

end BooleanRefinement

section PrincipalProducts

private theorem localization_map {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    [Algebra A S] [Algebra A T] [Algebra A U] [Algebra S T] [IsScalarTower A S T]
    (f g : A) [IsLocalization.Away f S] [IsLocalization.Away (f * g) U] (e : T ≃ₐ[A] U) :
    e.toRingEquiv.toRingHom.comp (algebraMap S T) =
      IsLocalization.Away.awayToAwayRight f g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  apply RingHom.ext
  intro a
  change e (algebraMap S T (algebraMap A S a)) = _
  rw [← IsScalarTower.algebraMap_apply, e.commutes]
  exact (IsLocalization.Away.awayToAwayRight_eq f g a).symm

private theorem image_comp_subset (f : A →+* B) {C : Type} [CommRing C] (g : B →+* C)
    {U : Finset Aˣ} {V : Finset Bˣ} (h : unitImage f U ⊆ V) :
    unitImage (g.comp f) U ⊆ unitImage g V := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  exact unitImage_mem g (h (unitImage_mem f hv))

theorem intersection_x {f : A} (F : VerySmallFrame (Localization.Away f)) (g : A) :
    (F.intersection g).x = (IsLocalization.Away.awayToAwayRight f g).comp F.x := by
  let z := algebraMap A (Localization.Away f) g
  let e := IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization.Away z)
    (Localization.Away (f * g))
  rw [← localization_map (S := Localization.Away f) f g e]
  rfl

theorem intersection_torus {f : A} (F : VerySmallFrame (Localization.Away f)) (g : A) :
    (F.intersection g).torus = (IsLocalization.Away.awayToAwayRight f g).comp F.torus := by
  apply IsLocalization.ringHom_ext (S := Localization.Away (variableProduct ℤ F.d))
    (Submonoid.powers (variableProduct ℤ F.d))
  apply RingHom.ext
  intro x
  exact ((F.intersection g).torus_apply x).trans ((RingHom.congr_fun (F.intersection_x g) x).trans
    (congrArg (IsLocalization.Away.awayToAwayRight f g) (F.torus_apply x).symm))

theorem intersection_units {f : A} (F : VerySmallFrame (Localization.Away f)) (g : A) :
    unitImage (IsLocalization.Away.awayToAwayRight f g) F.units ⊆ (F.intersection g).units := by
  let z := algebraMap A (Localization.Away f) g
  let e := IsLocalization.algEquiv (Submonoid.powers (f * g)) (Localization.Away z)
    (Localization.Away (f * g))
  rw [← localization_map (S := Localization.Away f) f g e]
  exact image_comp_subset _ e.toRingEquiv.toRingHom
    (F.restrict_units z (B := Localization.Away z))

end PrincipalProducts

section Cover

private theorem standard_int (a : Algebra ℤ A) (ha : @Algebra.IsStandardSmooth ℤ A _ _ a) :
    @Algebra.IsStandardSmooth ℤ A _ _ (Ring.toIntAlgebra A) := by
  rwa [Subsingleton.elim a (Ring.toIntAlgebra A)] at ha

private theorem chart_at [Algebra.Smooth ℤ A] (P : Ideal A) [hp : P.IsPrime] :
    ∃ f ∉ P, Nonempty (VerySmallFrame (Localization.Away f)) := by
  obtain ⟨s, hs, hstd⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth ℤ A
  obtain ⟨g, hg, hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs P hp.ne_top
  let Q := P.map (algebraMap A (Localization.Away g))
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers g) _ P hp hd.symm
  have hstd' := standard_int _ (hstd g hg)
  obtain ⟨z, hz, ⟨F⟩⟩ := standard_chart hstd' Q
  let a := (IsLocalization.Away.sec g z).1
  have ha : Associated (algebraMap A (Localization.Away g) a) z :=
    IsLocalization.Away.associated_sec_fst g z
  have ha' : a ∉ P := fun h => hz ((Ideal.mem_iff_of_associated ha).mp
    (Ideal.mem_map_of_mem _ h))
  have : IsLocalization.Away (g * a) (Localization.Away z) :=
    IsLocalization.Away.mul_of_associated g a z ha
  let u := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).unit
  let v := Units.map (algebraMap (Localization.Away g) (Localization.Away z)).toMonoidHom u⁻¹
  exact ⟨g * a, hp.mul_notMem ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).mp hd.symm) ha',
    ⟨(F.insertUnit v).transport
      (IsLocalization.algEquiv (Submonoid.powers (g * a)) _ _).toRingEquiv⟩⟩

private theorem nontrivial_away (P : Ideal A) [hp : P.IsPrime] {f : A} (hf : f ∉ P) :
    Nontrivial (Localization.Away f) := by
  have h := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f)
    (Localization.Away f) P hp ((Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf)
  exact ⟨0, 1, fun e => h.one_notMem (e ▸ Ideal.zero_mem _)⟩

/-- Very small distinguished opens form a basis. One may retain a frame
when cutting the open down by any further principal condition. -/
theorem basis [Algebra.Smooth ℤ A] (P : Ideal A) [hp : P.IsPrime] (g : A) (hg : g ∉ P) :
    ∃ f ∉ P, g ∣ f ∧ Nonempty (VerySmallFrame (Localization.Away f)) := by
  obtain ⟨a, ha, ⟨F⟩⟩ := chart_at P
  exact ⟨a * g, hp.mul_notMem ha hg, dvd_mul_left _ _, ⟨F.intersection g⟩⟩

/-- Paper: BS Theorem 17.2, p. 117, applied in Complete I.3.5.3.1, p. 102.
Finite distinguished cover by nonempty very small smooth affines.
The zero ring is allowed and then admits the empty cover. -/
theorem finite_cover (A : Type) [CommRing A] [Algebra.Smooth ℤ A] :
    ∃ s : Finset A, Ideal.span (s : Set A) = ⊤ ∧ ∀ f ∈ s,
      Nontrivial (Localization.Away f) ∧ Nonempty (VerySmallFrame (Localization.Away f)) := by
  let S := {f : A | Nontrivial (Localization.Away f) ∧
    Nonempty (VerySmallFrame (Localization.Away f))}
  have hs : Ideal.span S = ⊤ := by
    by_contra h
    obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hF⟩ := chart_at P
    exact hf (hle (Ideal.subset_span (show f ∈ S from ⟨nontrivial_away P hf, hF⟩)))
  obtain ⟨s, hsub, htop⟩ := (Ideal.span_eq_top_iff_finite S).mp hs
  exact ⟨s, htop, fun _ hf => hsub hf⟩

end Cover

end VerySmallFrame

section Principal

private theorem principal_smooth {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Smooth ℤ A] (f : A) [IsLocalization.Away f B] : Algebra.Smooth ℤ B := by
  have := Algebra.Etale.of_isLocalizationAway (A := B) f
  exact Algebra.Smooth.comp ℤ A B

end Principal

/-- A principal chart as an object of the domain of `qTarget`. -/
@[expose] def smoothPrincipal (R : smoothZ.FullSubcategory) (f : R.obj) :
    smoothZ.FullSubcategory where
  obj := CommRingCat.of (Localization.Away f)
  property := by
    have : Algebra.Smooth ℤ R.obj := R.property
    exact principal_smooth (B := Localization.Away f) f

/-- A finite cover with a frame chosen on each member. -/
structure VerySmallCover (R : smoothZ.FullSubcategory) where
  opens : Finset R.obj
  span : Ideal.span (opens : Set R.obj) = ⊤
  nonempty : ∀ f : opens, Nontrivial (smoothPrincipal R f).obj
  frame : ∀ f : opens, VerySmallFrame (smoothPrincipal R f).obj
  inverse_mem : ∀ f : opens,
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f.val) f.val).unit⁻¹ ∈
      (frame f).units

/-- Every smooth integral affine in the period comparison has such a cover. -/
theorem exists_verySmallCover (R : smoothZ.FullSubcategory) : Nonempty (VerySmallCover R) := by
  have : Algebra.Smooth ℤ R.obj := R.property
  obtain ⟨s, hs, h⟩ := VerySmallFrame.finite_cover R.obj
  classical
  let F (f : s) := Classical.choice (h f f.2).2
  let u (f : s) := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f.val) f.val).unit
  refine ⟨⟨s, hs, fun f => (h f f.2).1, fun f => (F f).insertUnit (u f)⁻¹, ?_⟩⟩
  exact fun f => Finset.mem_insert_self _ _

namespace VerySmallFrame

variable {A B : Type} [CommRing A] [CommRing B]

section ScalarExtension

variable (F : VerySmallFrame A) (V : Type) [CommRing V]

/-- The scalar extension of the polynomial coordinates. -/
@[expose] def scalarX : MvPolynomial (Fin F.d) V →ₐ[V] V ⊗[ℤ] A :=
  aeval fun i => (1 : V) ⊗ₜ[ℤ] F.x (X i)

theorem scalarX_X (i : Fin F.d) : F.scalarX V (X i) = (1 : V) ⊗ₜ[ℤ] F.x (X i) :=
  aeval_X _ _

section Pushout

attribute [local instance] MvPolynomial.algebraMvPolynomial Algebra.TensorProduct.rightAlgebra

private theorem scalarX_commutes :
    Algebra.TensorProduct.includeRight.toRingHom.comp F.x =
    (F.scalarX V).toRingHom.comp
      (algebraMap (MvPolynomial (Fin F.d) ℤ) (MvPolynomial (Fin F.d) V)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (Subsingleton.elim
      ((Algebra.TensorProduct.includeRight.toRingHom.comp F.x).comp C)
      (((F.scalarX V).toRingHom.comp (algebraMap _ _)).comp C)) r
  · intro i
    rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.algebraMap_def, map_X]
    exact (F.scalarX_X V i).symm

theorem scalarX_etale : (F.scalarX V).toRingHom.Etale := by
  let P := MvPolynomial (Fin F.d) ℤ
  let Q := MvPolynomial (Fin F.d) V
  let _ : Algebra P A := F.x.toAlgebra
  let _ : Algebra Q (V ⊗[ℤ] A) := (F.scalarX V).toRingHom.toAlgebra
  let _ : Algebra P (V ⊗[ℤ] A) := Algebra.restrictScalars P A _
  have : IsScalarTower P A (V ⊗[ℤ] A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower P Q (V ⊗[ℤ] A) := IsScalarTower.of_algebraMap_eq' (F.scalarX_commutes V)
  have : IsScalarTower V Q (V ⊗[ℤ] A) :=
    IsScalarTower.of_algebraMap_eq fun v => ((F.scalarX V).commutes v).symm
  have towerZ := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := Q) (A := V ⊗[ℤ] A)
    (Subsingleton.elim _ _)
  have : Algebra.IsPushout P A Q (V ⊗[ℤ] A) :=
    (Algebra.IsPushout.comp_iff (T := A) (T' := V ⊗[ℤ] A) ℤ P V Q).mp
      (TensorProduct.isPushout' (R := ℤ) (S := V) (T := A))
  exact RingHom.Etale.isStableUnderBaseChange P A Q (V ⊗[ℤ] A) F.etale

end Pushout

theorem scalarX_unit : IsUnit (F.scalarX V (variableProduct V F.d)) := by
  rw [variableProduct, map_prod, IsUnit.prod_univ_iff]
  intro i
  obtain ⟨u, _, hu⟩ := F.coord_mem i
  rw [scalarX_X, ← hu]
  exact u.isUnit.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := V))

/-- The algebraic torus frame after arbitrary extension of coefficients. -/
@[expose] def scalarTorus : Localization.Away (variableProduct V F.d) →ₐ[V] V ⊗[ℤ] A :=
  IsLocalization.Away.liftAlgHom _ (F.scalarX_unit V)

theorem scalarTorus_X (i : Fin F.d) :
    F.scalarTorus V (algebraMap (MvPolynomial (Fin F.d) V) _ (X i)) =
      (1 : V) ⊗ₜ[ℤ] F.x (X i) :=
  (IsLocalization.Away.lift_eq _ (g := (F.scalarX V).toRingHom) (F.scalarX_unit V) _).trans
    (F.scalarX_X V i)

theorem scalarTorus_etale : (F.scalarTorus V).toRingHom.Etale :=
  etale_lift _ _ (F.scalarX_etale V) (F.scalarX_unit V)

theorem scalar_generate :
    Algebra.adjoin V ((fun x => (1 : V) ⊗ₜ[ℤ] x) '' (Units.val '' (F.units : Set Aˣ))) = ⊤ :=
  Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ F.generate

end ScalarExtension

section Completion

local notation "𝔞(" p "," R ")" => Ideal.span {((p : ℕ) : R)}
local notation "Hat(" p "," R ")" => AdicCompletion 𝔞(p,R) R

/-- The map induced on the nth thickening, for a ring map of integral models. -/
@[expose] def modPower (p n : ℕ) (f : A →+* B) :
    A ⧸ 𝔞(p,A) ^ n →+* B ⧸ 𝔞(p,B) ^ n :=
  Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]))

theorem modPower_mk (p n : ℕ) (f : A →+* B) (x : A) :
    modPower p n f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) :=
  Ideal.quotientMap_mk

private theorem quotient_etale (f : A →+* B) (hf : f.Etale)
    {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap f) (e : J = I.map f) :
    (Ideal.quotientMap J f h).Etale := by
  subst J
  let _ := f.toAlgebra
  have : Algebra.Etale A B := hf
  have : Algebra.Etale (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm
  exact RingHom.etale_algebraMap.mpr this

private theorem reduction_bijective (p n : ℕ) (A : Type) [CommRing A] :
    Function.Bijective (modPower p n (algebraMap A Hat(p,A))) := by
  have aux (J : Ideal Hat(p,A)) (h : 𝔞(p,A) ^ n ≤ (J ^ n).comap (algebraMap A Hat(p,A)))
      (e : J = 𝔞(p,A).map (algebraMap A Hat(p,A))) :
      Function.Bijective (Ideal.quotientMap _ (algebraMap A Hat(p,A)) h) := by
    subst J
    exact AdicCompletion.quotientMap_algebraMap_bijective (Submodule.fg_span_singleton _) _
  exact aux _ _ (by rw [Ideal.map_span, Set.image_singleton, map_natCast])

private theorem etale_square {C D : Type} [CommRing C] [CommRing D]
    (i : A →+* C) (j : B →+* D) (f : A →+* B) (g : C →+* D)
    (hi : Function.Bijective i) (hj : Function.Bijective j) (hf : f.Etale)
    (h : g.comp i = j.comp f) : g.Etale := by
  let e := RingEquiv.ofBijective i hi
  have he : g = (j.comp f).comp e.symm.toRingHom := by
    rw [← h]
    exact RingHom.ext fun c => congrArg g (e.apply_symm_apply c).symm
  rw [he]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective e.symm.bijective)
    (RingHom.Etale.stableUnderComposition _ _ hf (.of_bijective hj))

private theorem completion_etale {V : Type} [CommRing V] [Algebra V A] [Algebra V B]
    (p n : ℕ) (f : A →ₐ[V] B) (hf : f.toRingHom.Etale) :
    (modPower p n (AdicCompletion.mapₐ f (preserves_p p f)).toRingHom).Etale := by
  refine etale_square _ _ (modPower p n f.toRingHom) _
    (reduction_bijective p n A) (reduction_bijective p n B) ?_ ?_
  · exact quotient_etale _ hf _ (by
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast])
  · apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, modPower_mk]
    exact congrArg (Ideal.Quotient.mk _) (AdicCompletion.mapₐ_of f (preserves_p p f) a)

private theorem complete_self (p : ℕ) (A : Type) [CommRing A] :
    IsAdicComplete 𝔞(p,Hat(p,A)) Hat(p,A) := by
  have h := AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton (p : A))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) {R : smoothZ.FullSubcategory}
  (F : VerySmallFrame R.obj)

local notation "L" => Localization.Away (variableProduct b.V F.d)
local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget b) R)

/-- The completed torus over the residue base, mapping to the actual
completed scalar extension used in the q-crystalline site. -/
@[expose] def completedTorus : Hat(p.val,L) →ₐ[b.V] Model :=
  AdicCompletion.mapₐ (F.scalarTorus b.V) (preserves_p p.val _)

theorem completedTorus_X (i : Fin F.d) :
    F.completedTorus b (algebraMap L Hat(p.val,L)
      (algebraMap (MvPolynomial (Fin F.d) b.V) L (X i))) =
    integralInput b R (F.x (X i)) := by
  refine (AdicCompletion.mapₐ_of (F.scalarTorus b.V) (preserves_p p.val _) _).trans ?_
  exact congrArg (AdicCompletion.of 𝔞(p.val,b.V ⊗[ℤ] R.obj) (b.V ⊗[ℤ] R.obj))
    (F.scalarTorus_X b.V i)

/-- Paper: BS Theorem 17.2, p. 118, footnote 22. Formal étaleness of
the completed torus frame in the p-adic sense, on every thickening. -/
theorem completedTorus_etale (n : ℕ) :
    (modPower p.val n (F.completedTorus b).toRingHom).Etale :=
  completion_etale p.val n _ (F.scalarTorus_etale b.V)

theorem completedTorus_complete :
    IsAdicComplete 𝔞(p.val,Hat(p.val,L)) Hat(p.val,L) ∧
    IsAdicComplete 𝔞(p.val,Model) Model :=
  ⟨complete_self p.val L, complete_self p.val (b.V ⊗[ℤ] R.obj)⟩

/-- The images of the chosen generators in the completed model. -/
@[expose] def completedUnits : Finset Modelˣ :=
  unitImage (integralInput b R) F.units

theorem completedUnits_coord (i : Fin F.d) :
    ∃ u ∈ F.completedUnits b, (u : Model) =
      F.completedTorus b (algebraMap L Hat(p.val,L)
        (algebraMap (MvPolynomial (Fin F.d) b.V) L (X i))) := by
  rw [completedTorus_X]
  exact map_coords F (integralInput b R) (Finset.Subset.refl _) i

end Completion

section Reduction

local notation "𝔞(" p "," R ")" => Ideal.span {((p : ℕ) : R)}
local notation "Hat(" p "," R ")" => AdicCompletion 𝔞(p,R) R

private theorem generate_reduction (p : ℕ) (V : Type) [CommRing V] [Algebra V A]
    (s : Set A) (hs : Algebra.adjoin V s = ⊤) :
    Algebra.adjoin V ((fun a => Ideal.Quotient.mk 𝔞(p,Hat(p,A))
      (algebraMap A Hat(p,A) a)) '' s) = ⊤ := by
  let f := (Ideal.Quotient.mkₐ V 𝔞(p,Hat(p,A))).comp (IsScalarTower.toAlgHom V A Hat(p,A))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton (p : A)) 1 x
    rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast] at ha
    exact ⟨a, (Ideal.Quotient.eq.mpr ha).symm⟩
  change Algebra.adjoin V (f '' s) = ⊤
  rw [Algebra.adjoin_image, hs, Algebra.map_top, AlgHom.range_eq_top]
  exact hf

/-- Scalar action after reducing both the base and the algebra modulo p. -/
@[expose, instance_reducible] def modAlgebra (p : ℕ) (V A : Type) [CommRing V] [CommRing A] [Algebra V A] :
    Algebra (V ⧸ 𝔞(p,V)) (A ⧸ 𝔞(p,A)) :=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast]))

attribute [local instance] modAlgebra

private theorem generate_quotient_base {V : Type} [CommRing V] [Algebra V A]
    (p : ℕ) (s : Set (A ⧸ 𝔞(p,A))) (hs : Algebra.adjoin V s = ⊤) :
    Algebra.adjoin (V ⧸ 𝔞(p,V)) s = ⊤ := by
  have : IsScalarTower V (V ⧸ 𝔞(p,V)) (A ⧸ 𝔞(p,A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [← Algebra.adjoin_adjoin_of_tower V, hs, Algebra.coe_top, Algebra.adjoin_univ]

/-- Reduction of a finite set of units, with the quotient algebra over
the corresponding reduction of the coefficient ring. -/
@[expose] def GeneratesMod (p : ℕ) (V : Type) [CommRing V] [Algebra V A]
    (U : Finset Aˣ) : Prop :=
  Algebra.adjoin (V ⧸ 𝔞(p,V))
    (Ideal.Quotient.mk 𝔞(p,A) '' (Units.val '' (U : Set Aˣ))) = ⊤

theorem GeneratesMod.mono {p : ℕ} {V : Type} [CommRing V] [Algebra V A] {U W : Finset Aˣ}
    (h : GeneratesMod p V U) (hsub : U ⊆ W) : GeneratesMod p V W := by
  unfold GeneratesMod at *
  exact top_unique (h.ge.trans (Algebra.adjoin_mono
    (Set.image_mono (Set.image_mono (show (U : Set Aˣ) ⊆ W from hsub)))))

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) {R : smoothZ.FullSubcategory}
  (F : VerySmallFrame R.obj)

local notation "Model" => CommAlgCat.carrier (Functor.obj (qTarget b) R)

/-- Paper: BS Theorem 17.2, p. 117. The images of the integral units
generate the completed model modulo p over the residue base modulo p. -/
theorem completedUnits_generate : GeneratesMod p.val b.V (F.completedUnits b) := by
  apply generate_quotient_base (V := b.V)
  have h := generate_reduction p.val b.V _ (F.scalar_generate b.V)
  apply top_unique
  refine h.ge.trans (Algebra.adjoin_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, unitImage_mem (integralInput b R) hu, rfl⟩, rfl⟩

end Reduction

section FiniteUnits

open scoped Classical

variable {C : Type} [CommRing C]

theorem unitImage_id (U : Finset Aˣ) : unitImage (RingHom.id A) U = U := by
  exact (Finset.image_congr (f := Units.map (RingHom.id A).toMonoidHom) (g := id)
    (s := U) (fun _ _ => Units.ext rfl)).trans Finset.image_id

theorem unitImage_comp (f : A →+* B) (g : B →+* C) (U : Finset Aˣ) :
    unitImage (g.comp f) U = unitImage g (unitImage f U) := by
  rw [unitImage, unitImage, unitImage, Finset.image_image]
  exact Finset.image_congr fun _ _ => Units.ext rfl

theorem unitImage_mono (f : A →+* B) : Monotone (unitImage f) :=
  fun _ _ h => Finset.image_subset_image h

/-- Paper: BS Theorem 17.2, pp. 117–118. Finite sets containing a fixed
list of generating units form a filtered poset under inclusion. -/
theorem units_filtered (U : Finset Aˣ) : IsFiltered (Set.Ici U) := by infer_instance

/-- Direct image followed by enlargement by the receiving generators.
The order homomorphism yields a functor between the filtered posets. -/
@[expose] def enlarge (f : A →+* B) (U : Finset Aˣ) (V : Finset Bˣ) :
    Set.Ici U →o Set.Ici V where
  toFun s := ⟨V ∪ unitImage f s.val, Finset.subset_union_left⟩
  monotone' _ _ h := Finset.union_subset_union (Finset.Subset.refl _) (unitImage_mono f h)

theorem enlarge_le_iff {U : Finset Aˣ} {V : Finset Bˣ} (f : A →+* B)
    (s : Set.Ici U) (t : Set.Ici V) :
    enlarge f U V s ≤ t ↔ unitImage f s.val ⊆ t.val :=
  ⟨fun h => Finset.Subset.trans Finset.subset_union_right h,
    fun h => Finset.union_subset t.property h⟩

theorem enlarge_id (U : Finset Aˣ) (s : Set.Ici U) : enlarge (RingHom.id A) U U s = s := by
  apply Subtype.ext
  change U ∪ unitImage (RingHom.id A) s.val = s.val
  rw [unitImage_id, Finset.union_eq_right.mpr s.property]

/-- Enlarging through an intermediate frame also covers the direct image.
The intermediate frame can contribute extra units. -/
theorem enlarge_comp_le (f : A →+* B) (g : B →+* C) (U : Finset Aˣ) (V : Finset Bˣ)
    (W : Finset Cˣ) (s : Set.Ici U) :
    enlarge (g.comp f) U W s ≤ enlarge g V W (enlarge f U V s) := by
  rw [enlarge_le_iff, unitImage_comp]
  exact Finset.Subset.trans (unitImage_mono g (show unitImage f s.val ≤ (enlarge f U V s).val
    from Finset.subset_union_right)) Finset.subset_union_right

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
    {R S : smoothZ.FullSubcategory}

/-- On the chosen integral units, transport to the completed model
commutes with every morphism between smooth integral algebras. -/
theorem completedUnits_map (f : R ⟶ S) (F : VerySmallFrame R.obj) :
    unitImage ((qTarget b).map f).hom.toRingHom (F.completedUnits b) =
      unitImage (integralInput b S) (unitImage f.hom.hom F.units) := by
  rw [completedUnits, ← unitImage_comp, ← unitImage_comp]
  exact congrArg (fun g => unitImage g F.units) (RingHom.ext (integralInput_map b f))

/-- Paper: BS Theorem 17.2, p. 117. The enlarged target list still generates
modulo p, and receives all the chosen source units, including extra ones
in the completed ring. -/
theorem completedUnits_enlarge (f : R ⟶ S) (F : VerySmallFrame R.obj) (G : VerySmallFrame S.obj)
    (s : Set.Ici (F.completedUnits b)) :
    ∃ t : Set.Ici (G.completedUnits b), GeneratesMod p.val b.V t.val ∧
      unitImage ((qTarget b).map f).hom.toRingHom s.val ⊆ t.val := by
  let t := enlarge ((qTarget b).map f).hom.toRingHom _ (G.completedUnits b) s
  exact ⟨t, (G.completedUnits_generate b).mono t.property, Finset.subset_union_right⟩

end FiniteUnits

section Period

open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)

/-- Paper: Complete I.3.5.3.1, p. 102, and BS Theorem 17.2, pp. 117–118.
On each framed chart of the period family, the completed torus is
formally étale over the p-adic levels and every sufficiently large finite
unit set generates the special fibre over the reduction of 𝒪. -/
theorem period_verySmall :
    (∀ n, (modPower p.val n (F.completedTorus (.period c)).toRingHom).Etale) ∧
    IsFiltered (Set.Ici (F.completedUnits (.period c))) ∧
    (letI : Algebra 𝒪[c.C] ((qTarget (.period c)).obj R) :=
       inferInstanceAs (Algebra (QBase.period c).V ((qTarget (.period c)).obj R))
     ∀ s : Set.Ici (F.completedUnits (.period c)), GeneratesMod p.val 𝒪[c.C] s.val) :=
  ⟨F.completedTorus_etale _, units_filtered _, fun s =>
    (F.completedUnits_generate (.period c)).mono s.property⟩

end Period

end VerySmallFrame

section PrincipalMaps

variable (R : smoothZ.FullSubcategory)

/-- The restriction on rings from the original affine to a principal chart. -/
@[expose] def smoothPrincipalMap (f : R.obj) : R ⟶ smoothPrincipal R f :=
  ObjectProperty.homMk (CommRingCat.ofHom (algebraMap R.obj (Localization.Away f)))

/-- The restriction from D(f) to D(fg), in ring variance. -/
@[expose] def smoothIntersectionMap (f g : R.obj) :
    smoothPrincipal R f ⟶ smoothPrincipal R (f * g) :=
  ObjectProperty.homMk (CommRingCat.ofHom
    (IsLocalization.Away.awayToAwayRight f g :
      Localization.Away f →+* Localization.Away (f * g)))

theorem smoothPrincipalMap_intersection (f g : R.obj) :
    smoothPrincipalMap R f ≫ smoothIntersectionMap R f g = smoothPrincipalMap R (f * g) := by
  apply ObjectProperty.hom_ext
  apply CommRingCat.hom_ext
  exact RingHom.ext (IsLocalization.Away.awayToAwayRight_eq
    (S := Localization.Away f) (P := Localization.Away (f * g)) f g)

end PrincipalMaps

namespace VerySmallCover

variable {R : smoothZ.FullSubcategory} (K : VerySmallCover R)

/-- The same finite family covers after scalar extension, completion,
or passage to any quotient. -/
theorem span_image {B : Type} [CommRing B] (f : R.obj →+* B) :
    Ideal.span (f '' (K.opens : Set R.obj)) = ⊤ := by
  rw [← Ideal.map_span, K.span, Ideal.map_top]

/-- Cut down one member of the cover. In particular, taking g to be the
product of the other denominators gives a frame on a finite intersection. -/
@[expose] def refine (i : K.opens) (g : R.obj) :
    VerySmallFrame (smoothPrincipal R (i.val * g)).obj :=
  VerySmallFrame.intersection (f := i.val) (K.frame i) g

theorem refine_torus (i : K.opens) (g : R.obj) :
    (K.refine i g).torus = (smoothIntersectionMap R i.val g).hom.hom.comp (K.frame i).torus :=
  VerySmallFrame.intersection_torus (f := i.val) (K.frame i) g

theorem refine_units (i : K.opens) (g : R.obj) :
    VerySmallFrame.unitImage (smoothIntersectionMap R i.val g).hom.hom (K.frame i).units ⊆
      (K.refine i g).units :=
  VerySmallFrame.intersection_units (f := i.val) (K.frame i) g

end VerySmallCover

end Masullo.Foundations.PrismaticSite
