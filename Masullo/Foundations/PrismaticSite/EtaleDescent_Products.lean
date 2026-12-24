module

public import Masullo.Foundations.PrismaticSite.Basic
import Masullo.Foundations.PrismaticSite.EtaleDescent_Products_Imports

/-!
# Finite decompositions of bounded prisms and complete flatness

For BS Construction 4.4 we need to refine a finite family of maps of bounded
prisms by a single faithfully flat map and a decomposition into factors. We
include the empty family over the zero prism. The Tor criterion is checked
by additivity, and faithfulness is detected on the joint special fibre.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.DeltaRing

universe u

section Factors

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  (D : Prism p A) {e : A}

/-- The product of the coefficient of δ(e) with 1 − 2e is 1 modulo p. -/
private theorem delta_idempotent (he : IsIdempotentElem e) (hp : (p : A) ∈ Ring.jacobson A) :
    delta p e = 0 := by
  have h := delta_mul (p := p) e e
  rw [he.eq, he.pow_eq (Fact.out : Nat.Prime p).ne_zero] at h
  have hu : IsUnit ((1 - 2 * e) * (1 - 2 * e - p * delta p e)) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson
    have eq : (1 - 2 * e) * (1 - 2 * e - p * delta p e) - 1 =
        -((1 - 2 * e) * delta p e) * p := by
      linear_combination 4 * he.eq
    rw [eq]
    exact Ideal.mul_mem_left _ _ hp
  apply (isUnit_of_mul_isUnit_right hu).mul_right_eq_zero.mp
  linear_combination h

private theorem quotient_complete (e : A) :
    IsDerivedComplete (Ideal.span {(p : A ⧸ Ideal.span {e})} ⊔
      D.ideal.map (Ideal.Quotient.mk (Ideal.span {e}))) (A ⧸ Ideal.span {e}) := by
  have hc := D.isDerivedComplete.quotient_range D.isDerivedComplete (LinearMap.mul A A e)
  rw [Ideal.range_mul'] at hc
  let q := Ideal.Quotient.mk (Ideal.span {e})
  have eq : (Ideal.span {(p : A)} ⊔ D.ideal).map q =
      Ideal.span {(p : A ⧸ Ideal.span {e})} ⊔ D.ideal.map q := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← eq, isDerivedComplete_iff]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hb
  have ht : (telescope (A ⧸ Ideal.span {e}) (q a) : (ℕ → _) → (ℕ → _)) =
      (telescope (A ⧸ Ideal.span {e}) a : (ℕ → _) → (ℕ → _)) := by
    funext x n
    rw [telescope_apply, telescope_apply, ← algebraMap_smul (A ⧸ Ideal.span {e}) a]
    rfl
  rw [ht]
  exact hc.bijective ha

private theorem factor_zero (he : IsIdempotentElem e) (x : A)
    (hx : Ideal.Quotient.mk (Ideal.span {e}) x = 0) : (1 - e) * x = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  rw [← mul_assoc, he.one_sub_mul_self, zero_mul]

private theorem no_torsion (D : Prism p A) (x : A) (h : ∀ a ∈ D.ideal, a * x = 0) : x = 0 := by
  have hδ : IsDeltaMap p (algebraMap A A) := ⟨fun _ => rfl⟩
  exact D.eq_zero_of_forall_mul_eq_zero D hδ (Ideal.map_le_iff_le_comap.mpr (fun _ ha => ha)) h

private theorem factor_regular (he : IsIdempotentElem e) (b : A ⧸ Ideal.span {e})
    (hb : ∀ a ∈ D.ideal, Ideal.Quotient.mk _ a * b = 0) : b = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hz : (1 - e) * x = 0 := by
    apply no_torsion D
    intro a ha
    rw [mul_left_comm]
    exact factor_zero he _ ((map_mul _ _ _).trans (hb a ha))
  have he0 : Ideal.Quotient.mk (Ideal.span {e}) e = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h := congrArg (Ideal.Quotient.mk (Ideal.span {e})) hz
  rwa [map_mul, map_sub, map_one, he0, sub_zero, one_mul, map_zero] at h

private theorem factor_bounded (he : IsIdempotentElem e) (hb : D.IsBounded)
    [DeltaRing p (A ⧸ Ideal.span {e})] (Q : Prism p (A ⧸ Ideal.span {e}))
    (eq : Q.ideal = D.ideal.map (Ideal.Quotient.mk _)) : Q.IsBounded := by
  let q := Ideal.Quotient.mk (Ideal.span {e})
  obtain ⟨n, hn⟩ := D.isBounded_iff.mp hb
  apply Q.isBounded_iff.mpr
  refine ⟨n, fun b hb => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨m, hm⟩ := hb
  have mem (k : ℕ) : (p : (A ⧸ Ideal.span {e}) ⧸ Q.ideal) ^ k *
      Ideal.Quotient.mk Q.ideal (q x) = 0 ↔ q ((p : A) ^ k * x) ∈ Q.ideal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast, map_mul, map_pow,
      map_natCast]
  have hx := (mem m).mp hm
  rw [eq] at hx
  obtain ⟨y, hy, ey⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hx
  have hxy : (1 - e) * ((p : A) ^ m * x) = (1 - e) * y := by
    apply sub_eq_zero.mp
    rw [← mul_sub]
    apply factor_zero he
    rw [map_sub, ey, sub_self]
  have ht : (p : A) ^ n * ((1 - e) * x) ∈ D.ideal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_pow, map_natCast]
    apply hn
    refine ⟨m, ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk D.ideal), ← map_pow, ← map_mul, mul_left_comm, hxy]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ hy)
  apply (mem n).mpr
  rw [eq]
  have he0 : q e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h := Ideal.mem_map_of_mem q ht
  rwa [mul_left_comm, map_mul, map_sub, map_one, he0, sub_zero, one_mul] at h

private theorem exists_factor (he : IsIdempotentElem e) (hb : D.IsBounded) :
    ∃ (_ : DeltaRing p (A ⧸ Ideal.span {e})) (Q : Prism p (A ⧸ Ideal.span {e})),
      Q.IsBounded ∧ IsDeltaMap p (Ideal.Quotient.mk (Ideal.span {e})) ∧
        D.ideal.map (Ideal.Quotient.mk _) ≤ Q.ideal := by
  have hd : ∀ x ∈ Ideal.span {e}, delta p x ∈ Ideal.span {e} := by
    apply forall_delta_mem_span_iff.mpr
    rintro _ rfl
    rw [delta_idempotent he D.natCast_mem_jacobson]
    exact Ideal.zero_mem _
  let d := DeltaRing.quotient _ hd
  have hδ := isDeltaMap_quotient_mk hd
  let Q := D.baseChange (B := A ⧸ Ideal.span {e}) hδ (quotient_complete D e) (factor_regular D he)
  have eq : Q.ideal = D.ideal.map (Ideal.Quotient.mk (Ideal.span {e})) :=
    D.baseChange_ideal _ _ _
  exact ⟨d, Q, factor_bounded D he hb Q eq, hδ, eq.ge⟩

private theorem descend {A B C : BP.{u} p} (f : A ⟶ B) (g : A ⟶ C)
    (hf : Function.Surjective f.hom.toRingHom)
    (h : RingHom.ker f.hom.toRingHom ≤ RingHom.ker g.hom.toRingHom) :
    ∃ k : B ⟶ C, g = f ≫ k := by
  let l := f.hom.toRingHom.liftOfSurjective hf ⟨g.hom.toRingHom, h⟩
  have hl : l.comp f.hom.toRingHom = g.hom.toRingHom :=
    RingHom.liftOfSurjective_comp _ _ _
  have hδ : IsDeltaMap p l := by
    constructor
    intro b
    obtain ⟨a, rfl⟩ := hf b
    have e (x) : l (f.hom.toRingHom x) = g.hom.toRingHom x := DFunLike.congr_fun hl x
    rw [← f.hom.isDeltaMap.map_delta, e, e, g.hom.isDeltaMap.map_delta]
  have hI : B.obj.prism.ideal.map l ≤ C.obj.prism.ideal := by
    rw [← f.hom.map_ideal_eq, Ideal.map_map, hl, g.hom.map_ideal_eq]
  let k : B ⟶ C := ObjectProperty.homMk (show Prism.Hom B.obj.prism C.obj.prism from
    ⟨l, hδ, hI⟩)
  exact ⟨k, ObjectProperty.hom_ext _ (Prism.Hom.ext
    (hl.symm.trans (Prism.Hom.comp_toRingHom k.hom f.hom).symm))⟩

end Factors

section Partition

variable {p : ℕ} [Fact p.Prime] {B : BP.{u} p} {n : ℕ} {C : Fin n → BP.{u} p}

/-- A finite decomposition, expressed on the underlying rings. For zero factors this
requires the source ring to be the zero ring. -/
@[expose] def RingPartition (π : ∀ i, B ⟶ C i) : Prop :=
  Function.Bijective (fun b : B.obj.carrier => fun i => (π i).hom.toRingHom b)

end Partition

section FlatProduct

variable {A : Type u} [CommRing A] {n : ℕ}

/-- Additivity in the first variable, computed on a resolution of the second
variable as in StacksFrontier, `Homology.Tor.ChangeOfRingsSystem`. -/
private theorem tor_additive (N : ModuleCat.{u} A) (k : ℕ) :
    ((Tor (ModuleCat A) k).flip.obj N).Additive where
  map_add {X Y} f g := by
    let L := MonoidalCategory.tensoringLeft (ModuleCat.{u} A)
    change (NatTrans.leftDerived (L.map (f + g)) k).app N =
      (NatTrans.leftDerived (L.map f) k).app N + (NatTrans.leftDerived (L.map g) k).app N
    let P := projectiveResolution N
    rw [Functor.map_add, P.leftDerived_app_eq, P.leftDerived_app_eq, P.leftDerived_app_eq]
    have h : (NatTrans.mapHomologicalComplex (L.map f + L.map g) (ComplexShape.down ℕ)).app
        P.complex = (NatTrans.mapHomologicalComplex (L.map f) _).app P.complex +
        (NatTrans.mapHomologicalComplex (L.map g) _).app P.complex := rfl
    rw [h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

private theorem isZero_pi (F : ModuleCat.{u} A ⥤ ModuleCat.{u} A) [F.Additive]
    (M : Fin n → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (h : ∀ i, IsZero (F.obj (ModuleCat.of A (M i)))) :
    IsZero (F.obj (ModuleCat.of A (∀ i, M i))) := by
  let X := ModuleCat.of A (∀ i, M i)
  let π (i) : X ⟶ ModuleCat.of A (M i) := ModuleCat.ofHom (LinearMap.proj i)
  let ι (i) : ModuleCat.of A (M i) ⟶ X := ModuleCat.ofHom (LinearMap.single A M i)
  have eq : 𝟙 X = ∑ i, π i ≫ ι i := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_sum]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change (x : ∀ i, M i) = ∑ i, Pi.single i (x i)
    funext i
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  rw [IsZero.iff_id_eq_zero, ← F.map_id, eq, F.map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [F.map_comp, (h i).eq_of_tgt (F.map (π i)) 0, zero_comp]

private theorem completelyFlat_pi (I : Ideal A) (M : Fin n → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    (h : ∀ i, IsCompletelyFlatModule A I (ModuleCat.of A (M i))) :
    IsCompletelyFlatModule A I (ModuleCat.of A (∀ i, M i)) := by
  constructor
  · intro k hk
    let := tor_additive (ModuleCat.of A (A ⧸ I)) k
    exact isZero_pi ((Tor (ModuleCat A) k).flip.obj (ModuleCat.of A (A ⧸ I))) M fun i => (h i).1 k hk
  · let N (i) := TensorProduct A (A ⧸ I) (M i)
    have : Module.Flat (A ⧸ I) (DirectSum (Fin n) N) :=
      Module.Flat.directSum_iff.mpr fun i => (h i).2
    exact Module.Flat.of_linearEquiv ((TensorProduct.piRight A (A ⧸ I) (A ⧸ I) M).trans
      (DirectSum.linearEquivFunOnFintype (A ⧸ I) (Fin n) N).symm)

end FlatProduct

section Reductions

open RingTheory.TorIndependence

variable {A T U : Type u} [CommRing A] [CommRing T] [CommRing U]

/-- The reduction criterion used in `FlatDescent.Composition`, here for
complete flatness without a faithfulness assumption. -/
private theorem flat_iff (f : A →+* T) {I : Ideal A} {J : Ideal T} (h : I.map f = J) :
    IsCompletelyFlatModule A I ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)) ↔
      (letI := f.toAlgebra; TorIndependent A T (A ⧸ I)) ∧
      (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le)).Flat := by
  subst J
  let := f.toAlgebra
  change IsCompletelyFlatModule A I (ModuleCat.of A T) ↔
    TorIndependent A T (A ⧸ I) ∧ (algebraMap (A ⧸ I) (T ⧸ I.map (algebraMap A T))).Flat
  rw [torIndependent_iff_isZero_tor, RingHom.flat_algebraMap_iff]
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).toLinearEquiv
  exact and_congr_right fun _ => ⟨fun _ => Module.Flat.of_linearEquiv e,
    fun _ => Module.Flat.of_linearEquiv e.symm⟩

private theorem faithful_iff (f : A →+* T) {I : Ideal A} {J : Ideal T} (h : I.map f = J) :
    IsCompletelyFaithfullyFlatModule A I ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)) ↔
      IsCompletelyFlatModule A I ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)) ∧
      Function.Surjective (PrimeSpectrum.comap
        (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp h.le))) := by
  subst J
  let := f.toAlgebra
  change IsCompletelyFaithfullyFlatModule A I (ModuleCat.of A T) ↔ _
  let q := algebraMap (A ⧸ I) (T ⧸ I.map (algebraMap A T))
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).toLinearEquiv
  constructor
  · rintro ⟨hf, hff⟩
    have hq : q.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr
      (Module.FaithfullyFlat.of_linearEquiv _ _ e)
    exact ⟨hf, (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hq).2⟩
  · rintro ⟨hf, hs⟩
    have hq : q.FaithfullyFlat := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
      ⟨((flat_iff f rfl).mp hf).2, hs⟩
    have := RingHom.faithfullyFlat_algebraMap_iff.mp hq
    exact ⟨hf, Module.FaithfullyFlat.of_linearEquiv _ _ e.symm⟩

/-- Complete flatness composes along a tower with the extended ideal. -/
theorem completelyFlat_comp (f : A →+* T) (g : T →+* U) {I : Ideal A} {J : Ideal T}
    (h : I.map f = J)
    (hf : IsCompletelyFlatModule A I ((ModuleCat.restrictScalars f).obj (ModuleCat.of T T)))
    (hg : IsCompletelyFlatModule T J ((ModuleCat.restrictScalars g).obj (ModuleCat.of U U))) :
    IsCompletelyFlatModule A I
      ((ModuleCat.restrictScalars (g.comp f)).obj (ModuleCat.of U U)) := by
  subst J
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower A T U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨htf, hff⟩ := (flat_iff f rfl).mp hf
  obtain ⟨htg, hfg⟩ := (flat_iff g (Ideal.map_map (I := I) f g)).mp hg
  apply (flat_iff (g.comp f) rfl).mpr
  constructor
  · refine torIndependent_of_torIndependent_tensorProduct htf ?_
    rw [torIndependent_iff_isZero_tor] at htg ⊢
    intro k hk
    let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T I).toLinearEquiv.toModuleIso
    exact (htg k hk).of_iso (((Tor (ModuleCat T) k).obj (ModuleCat.of T U)).mapIso e.symm)
  · convert RingHom.Flat.stableUnderComposition _ _ hff hfg using 1
    ext x
    rfl

end Reductions

section PartitionFlat

variable {n : ℕ} {A : Type u} [CommRing A] {R : Fin n → Type u} [∀ i, CommRing (R i)]
    (π : ∀ i, A →+* R i)

private theorem projection_flat (i : Fin n) (h : Function.Bijective (RingHom.pi π)) (I : Ideal A) :
    IsCompletelyFlatModule A I
      ((ModuleCat.restrictScalars (π i)).obj (ModuleCat.of (R i) (R i))) := by
  let alg : ∀ j, Algebra A (R j) := fun j => (π j).toAlgebra
  let e := LinearEquiv.ofBijective (Algebra.linearMap A (∀ j, R j)) h
  have : Module.Flat A (∀ j, R j) := Module.Flat.of_linearEquiv e.symm
  have : Module.Flat A (R i) :=
    Module.Flat.of_retract (LinearMap.single A R i) (LinearMap.proj i) (by
      ext x
      exact Pi.single_eq_same i x)
  exact isCompletelyFlatModule_of_flat (ModuleCat.of A (R i))

private theorem projection_cover (h : Function.Bijective (RingHom.pi π))
    (I : Ideal A) (J : ∀ i, Ideal (R i)) (hI : ∀ i, I.map (π i) = J i)
    (x : PrimeSpectrum (A ⧸ I)) : ∃ i, x ∈ Set.range (PrimeSpectrum.comap
      (Ideal.quotientMap (J i) (π i) (Ideal.map_le_iff_le_comap.mp (hI i).le))) := by
  let y := PrimeSpectrum.comap (Ideal.Quotient.mk I) x
  let e := RingEquiv.ofBijective (RingHom.pi π) h
  obtain ⟨i, z, hz⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    (PrimeSpectrum.comap e.symm.toRingHom y)
  have hy : PrimeSpectrum.comap (π i) z = y := by
    change PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap (Pi.evalRingHom R i) z) = _
    rw [hz]
    change PrimeSpectrum.comap (e.symm.toRingHom.comp e.toRingHom) y = y
    rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from
      RingHom.ext (fun x => e.symm_apply_apply x), PrimeSpectrum.comap_id]
  have mem : z ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (J i))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    change J i ≤ z.asIdeal
    rw [← hI, Ideal.map_le_iff_le_comap]
    change I ≤ (PrimeSpectrum.comap (π i) z).asIdeal
    rw [hy]
    intro a ha
    exact show Ideal.Quotient.mk I a ∈ x.asIdeal by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Ideal.zero_mem _
  obtain ⟨w, rfl⟩ := mem
  refine ⟨i, w, ?_⟩
  apply PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  exact hy

end PartitionFlat

section TestFlat

variable {p : ℕ} [Fact p.Prime] {B D : BP.{u} p}

/-- Complete flatness, without the surjectivity requirement, for one member of a family. -/
@[expose] def TestFlat (f : B ⟶ D) : Prop :=
  IsCompletelyFlatModule B.obj.carrier (testIdeal B 0)
    ((ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of D.obj.carrier D.obj.carrier))

private theorem map_ideal (f : B ⟶ D) : (testIdeal B 0).map f.hom.toRingHom = testIdeal D 0 := by
  unfold testIdeal
  rw [Ideal.map_sup, f.hom.map_ideal_eq, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, map_natCast]

private theorem flat_surj (f : B ⟶ D) :
    IsFaithfullyFlat f.hom ↔ TestFlat f ∧ Function.Surjective (testMap f 0) := by
  have e : testIdeal B 0 = Ideal.span {(p : B.obj.carrier)} ⊔ B.obj.prism.ideal := by
    unfold testIdeal
    rw [pow_one, sup_comm]
  unfold IsFaithfullyFlat
  rw [← e]
  exact faithful_iff _ (map_ideal f)

end TestFlat

section PrismProduct

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- Coordinatewise δ on the finite product, as in BS Remark 2.7. -/
@[instance_reducible] private def familyDelta (R : Fin n → Type u)
    [∀ i, CommRing (R i)] [∀ i, DeltaRing p (R i)] :
    DeltaRing p (∀ i, R i) where
  delta a i := delta p (a i)
  delta_zero := funext fun _ => delta_zero
  delta_one := funext fun _ => delta_one
  delta_mul a b := funext fun i => delta_mul (a i) (b i)
  delta_add a b := funext fun i => by
    simp [delta_add, addCorrection_def, Finset.sum_apply]

private theorem complete_map {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
    {I : Ideal A} (hc : IsDerivedComplete I T) : IsDerivedComplete (I.map (algebraMap A T)) T := by
  apply isDerivedComplete_span_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  have eq : (telescope T (algebraMap A T x) : (ℕ → T) → (ℕ → T)) = telescope T x := by
    funext a n
    rw [telescope_apply, telescope_apply, algebraMap_smul]
  rw [eq]
  exact hc.bijective hx

private theorem product_bounded {R : Fin n → Type u} [∀ i, CommRing (R i)]
    [∀ i, DeltaRing p (R i)] (Q : ∀ i, Prism p (R i)) (hb : ∀ i, (Q i).IsBounded)
    [DeltaRing p (∀ i, R i)] (D : Prism p (∀ i, R i))
    (hI : ∀ i, D.ideal.map (Pi.evalRingHom R i) = (Q i).ideal) : D.IsBounded := by
  choose N hN using fun i => (Q i).isBounded_iff.mp (hb i)
  have he : D.ideal = Ideal.pi (fun i => (Q i).ideal) := by
    apply Ideal.piOrderIso.injective
    funext i
    exact (hI i).trans (Ideal.map_evalRingHom_pi (I := fun j => (Q j).ideal) i).symm
  apply D.isBounded_iff.mpr
  refine ⟨Finset.univ.sup N, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨k, hk⟩ := hx
  have eq (m : ℕ) : (p : (∀ i, R i) ⧸ D.ideal) ^ m * Ideal.Quotient.mk D.ideal y = 0 ↔
      ∀ i, (p : R i ⧸ (Q i).ideal) ^ m * Ideal.Quotient.mk (Q i).ideal (y i) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk D.ideal), ← map_pow, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, he, Ideal.mem_pi]
    apply forall_congr'
    intro i
    rw [← map_natCast (Ideal.Quotient.mk (Q i).ideal), ← map_pow, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    rfl
  exact (eq _).mpr fun i => pow_mul_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i))
    (hN i _ ⟨k, (eq k).mp hk i⟩)

/-- A finite jointly surjective family of completely flat maps is represented by a
single faithfully flat map followed by projections of a finite product. -/
theorem flat_family_product {B : BP.{u} p} {E : Fin n → BP.{u} p} (a : ∀ i, B ⟶ E i)
    (ha : ∀ i, TestFlat (a i)) (hs : ∀ x : testLevel B 0, ∃ i, x ∈ Set.range (testMap (a i) 0)) :
    ∃ (D : BP.{u} p) (f : B ⟶ D) (q : ∀ i, D ⟶ E i),
      IsFaithfullyFlat f.hom ∧ RingPartition q ∧ ∀ i, f ≫ q i = a i := by
  let R (i) := (E i).obj.carrier
  let A := B.obj.carrier
  let I := Ideal.span {(p : A)} ⊔ B.obj.prism.ideal
  let alg : ∀ i, Algebra A (R i) := fun i => (a i).hom.toRingHom.toAlgebra
  let δ : DeltaRing p (∀ i, R i) := familyDelta R
  have hδ : IsDeltaMap p (algebraMap A (∀ i, R i)) :=
    ⟨fun x => funext fun i => (a i).hom.isDeltaMap.map_delta x⟩
  have hc : IsDerivedComplete I (∀ i, R i) := by
    apply IsDerivedComplete.pi
    intro i
    apply IsDerivedComplete.of_map (S := R i)
    change IsDerivedComplete (I.map (a i).hom.toRingHom) (R i)
    unfold I
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast, (a i).hom.map_ideal_eq]
    exact (E i).obj.prism.isDerivedComplete
  have hcomp := complete_map hc
  unfold I at hcomp
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at hcomp
  have ht (b : ∀ i, R i) (h : ∀ x ∈ B.obj.prism.ideal, algebraMap A (∀ i, R i) x * b = 0) :
      b = 0 := by
    funext i
    exact B.obj.prism.eq_zero_of_forall_mul_eq_zero (E i).obj.prism (a i).hom.isDeltaMap
      (a i).hom.map_ideal_eq.le (fun x hx => congrFun (h x hx) i)
  let Q := B.obj.prism.baseChange hδ hcomp ht
  have hI (i : Fin n) : Q.ideal.map (Pi.evalRingHom R i) = (E i).obj.prism.ideal := by
    rw [Prism.baseChange_ideal, Ideal.map_map]
    exact (a i).hom.map_ideal_eq
  let D : BP.{u} p := ⟨PrismCat.of Q,
    product_bounded (fun i => (E i).obj.prism) (fun i => (E i).property) Q hI⟩
  let f : B ⟶ D := ObjectProperty.homMk (show Prism.Hom B.obj.prism Q from
    ⟨algebraMap A _, hδ, (Prism.baseChange_ideal _ _ _ _).ge⟩)
  let q (i) : D ⟶ E i := ObjectProperty.homMk (show Prism.Hom Q (E i).obj.prism from
    ⟨Pi.evalRingHom R i, ⟨fun _ => rfl⟩, (hI i).le⟩)
  have eq (i) : f ≫ q i = a i := ObjectProperty.hom_ext _
    (Prism.Hom.ext (Prism.Hom.comp_toRingHom (q i).hom f.hom))
  refine ⟨D, f, q, (flat_surj f).mpr ⟨?_, ?_⟩, Function.bijective_id, eq⟩
  · exact completelyFlat_pi (testIdeal B 0) R fun i => ha i
  · intro x
    obtain ⟨i, y, ey⟩ := hs x
    rw [← eq i, testMap_comp] at ey
    exact ⟨testMap (q i) 0 y, ey⟩

end PrismProduct

section Products

variable {p : ℕ} [Fact p.Prime] {B : BP.{u} p} {n : ℕ} {C : Fin n → BP.{u} p}

/-- Reconstruction: BS Construction 4.4, p. 37. Base change of the projections of a
finite product of bounded prisms. Split the images of the orthogonal idempotents in D.
The factors inherit δ since δ vanishes on idempotents in a prism. -/
theorem partition_baseChange (π : ∀ i, B ⟶ C i) (hπ : RingPartition π)
    {D : BP.{u} p} (f : B ⟶ D) :
    ∃ (E : Fin n → BP.{u} p) (q : ∀ i, D ⟶ E i) (g : ∀ i, C i ⟶ E i),
      RingPartition q ∧ ∀ i, f ≫ q i = π i ≫ g i := by
  let r := RingHom.pi (fun i => (π i).hom.toRingHom)
  let t := RingEquiv.ofBijective r hπ
  let e (i : Fin n) := t.symm (Pi.single i 1)
  have he : CompleteOrthogonalIdempotents e :=
    (CompleteOrthogonalIdempotents.single (fun i => (C i).obj.carrier)).map t.symm.toRingHom
  let d (i : Fin n) := 1 - f.hom.toRingHom (e i)
  have hd (i) : IsIdempotentElem (d i) :=
    ((he.map f.hom.toRingHom).toOrthogonalIdempotents.idem i).one_sub
  choose δ Q hb hδ hI using fun i => exists_factor D.obj.prism (hd i) D.property
  let E : Fin n → BP.{u} p := fun i => ⟨TauCeti.PrismCat.of (Q i), hb i⟩
  let q (i) : D ⟶ E i := ObjectProperty.homMk (show TauCeti.Prism.Hom D.obj.prism (Q i) from
    ⟨Ideal.Quotient.mk _, hδ i, hI i⟩)
  have hq : RingPartition q := (he.map f.hom.toRingHom).bijective_pi
  have hr (i) : Function.Surjective (π i).hom.toRingHom := by
    intro x
    obtain ⟨y, hy⟩ := hπ.2 (Pi.single i x)
    exact ⟨y, by simpa only [Pi.single_eq_same] using congrFun hy i⟩
  have hk (i) : RingHom.ker (π i).hom.toRingHom ≤ RingHom.ker (f ≫ q i).hom.toRingHom := by
    intro x hx
    have heq : e i * x = 0 := by
      apply t.injective
      rw [map_mul, map_zero]
      have ht : t (e i) = Pi.single i 1 := t.apply_symm_apply _
      rw [ht]
      funext j
      rw [Pi.mul_apply, Pi.zero_apply]
      rcases eq_or_ne j i with rfl | h
      · change _ * (π j).hom.toRingHom x = _
        rw [show (π j).hom.toRingHom x = 0 from hx, mul_zero]
      · rw [Pi.single_eq_of_ne h, zero_mul]
    rw [RingHom.mem_ker]
    erw [TauCeti.PrismCat.comp_toRingHom f.hom (q i).hom, RingHom.comp_apply]
    change Ideal.Quotient.mk (Ideal.span {d i}) (f.hom.toRingHom x) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨f.hom.toRingHom x, by
      change _ = (1 - f.hom.toRingHom (e i)) * _
      rw [sub_mul, one_mul, ← map_mul, heq, map_zero, sub_zero]⟩
  choose g hg using fun i => descend (π i) (f ≫ q i) (hr i) (hk i)
  exact ⟨E, q, g, hq, hg⟩

/-- Reconstruction: BS Corollary 3.12, p. 33, and Construction 4.4, p. 37.
Given completely faithfully flat maps on the factors, their finite product gives
one completely faithfully flat map over B. The Tor and reduction criteria can be
tested on the idempotent summands. -/
theorem partition_flat_product (π : ∀ i, B ⟶ C i) (hπ : RingPartition π)
    {E : Fin n → BP.{u} p} (g : ∀ i, C i ⟶ E i) (hg : ∀ i, IsFaithfullyFlat (g i).hom) :
    ∃ (D : BP.{u} p) (f : B ⟶ D) (q : ∀ i, D ⟶ E i),
      IsFaithfullyFlat f.hom ∧ RingPartition q ∧ ∀ i, f ≫ q i = π i ≫ g i := by
  have hflat (i) := (flat_surj (g i)).mp (hg i)
  apply flat_family_product (fun i => π i ≫ g i)
  · intro i
    unfold TestFlat
    erw [PrismCat.comp_toRingHom (π i).hom (g i).hom]
    exact completelyFlat_comp _ _ (map_ideal (π i))
      (projection_flat (fun j => (π j).hom.toRingHom) i hπ _) (hflat i).1
  · intro x
    obtain ⟨i, y, ey⟩ := projection_cover (fun j => (π j).hom.toRingHom) hπ
      (testIdeal B 0) (fun i => testIdeal (C i) 0) (fun i => map_ideal (π i)) x
    obtain ⟨z, hz⟩ := (hflat i).2 y
    refine ⟨i, z, ?_⟩
    rw [testMap_comp, Scheme.Hom.comp_apply, hz]
    exact ey

end Products

end Masullo.Foundations.PrismaticSite.EtaleDescent

end
end
