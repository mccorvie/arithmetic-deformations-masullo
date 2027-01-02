module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Lifting
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Formal open neighbourhoods detected on the special fibre
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter


universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)

open AlgebraicGeometry NearbyCoverage

variable {A B C : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

theorem centre [IsLocalRing A] (hn : ¬IsUnit (p : A)) :
    ∃ x : (Sp A).level 0, modelFst A 0 x = IsLocalRing.closedPoint A := by
  have hm : IsLocalRing.closedPoint A ∈
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (levelIdeal A 0))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus, levelIdeal_eq, zero_add, pow_one]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn)
  obtain ⟨z, hz⟩ := hm
  exact ⟨(levelPoint A 0).hom z, by
    exact (Scheme.Hom.comp_apply (levelPoint A 0).hom (modelFst A 0) z).symm.trans
      ((congrArg (fun f => f z) (levelPoint_fst A 0)).trans hz)⟩

theorem basic_neighbourhood (O : Set ((Sp A).level 0)) (ho : IsOpen O)
    {x : (Sp A).level 0} (hx : x ∈ O) :
    ∃ g : A, g ∉ (show PrimeSpectrum A from modelFst A 0 x).asIdeal ∧
      ∀ {B : CommAlgCat.{u} k} (f : A ⟶ B), IsUnit (f.hom g) →
        Set.range ((sp f).app 0) ⊆ O := by
  let e := levelPoint A 0
  have hi (y : (Sp A).level 0) : e.hom (e.inv y) = y := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  let V : Set (PrimeSpectrum (A ⧸ levelIdeal A 0)) := e.hom ⁻¹' O
  have hm : e.inv x ∈ V := show e.hom (e.inv x) ∈ O by rwa [hi]
  have hv : IsOpen V := ho.preimage e.hom.continuous
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hle⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hm hv
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h (y : (Sp A).level 0) : (e.inv y ∈ PrimeSpectrum.basicOpen
        (Ideal.Quotient.mk (levelIdeal A 0) g)) ↔
      g ∉ (show PrimeSpectrum A from modelFst A 0 y).asIdeal := by
    have hy : (e.inv ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (levelIdeal A 0)))) =
        modelFst A 0 := by rw [← levelPoint_fst]; exact e.inv_hom_id_assoc _
    erw [PrimeSpectrum.mem_basicOpen, ← hy, Scheme.Hom.comp_apply]
    rfl
  refine ⟨g, (h x).mp hb, fun {B} f hf => ?_⟩
  rintro _ ⟨z, rfl⟩
  suffices w : e.inv ((sp f).app 0 z) ∈ V by
    change e.hom (e.inv _) ∈ O at w
    rwa [hi] at w
  apply hle
  apply (h _).mpr
  rw [← Scheme.Hom.comp_apply, models_map_fst, Scheme.Hom.comp_apply]
  let q : PrimeSpectrum B := modelFst B 0 z
  have : q.asIdeal.IsPrime := q.isPrime
  exact Ideal.notMem_of_isUnit q.asIdeal hf

theorem basic_at_point [IsLocalRing B] (hn : ¬IsUnit (p : B))
    (a : A ⟶ B) (O : Set ((Sp A).level 0)) (ho : IsOpen O)
    (hx : Set.range ((sp a).app 0) ⊆ O) :
    ∃ g : A, IsUnit (a.hom g) ∧ ∀ {C : CommAlgCat.{u} k} (f : A ⟶ C),
      IsUnit (f.hom g) → Set.range ((sp f).app 0) ⊆ O := by
  obtain ⟨x, he⟩ := centre hn
  obtain ⟨g, hg, h⟩ := basic_neighbourhood O ho (hx ⟨x, rfl⟩)
  rw [← Scheme.Hom.comp_apply, models_map_fst, Scheme.Hom.comp_apply, he] at hg
  exact ⟨g, not_not.mp hg, h⟩

theorem lift_open {X Y Z : PadicFormalTarget P} (j : Y ⟶ X)
    (hj : ∀ n, IsOpenImmersion (j.app n)) (x : Z ⟶ X)
    (h : Set.range (x.app 0) ⊆ Set.range (j.app 0)) : ∃ t : Z ⟶ Y, t ≫ j = x := by
  let V : FormalEt X := ⟨Y, j, fun n => by have := hj n; infer_instance⟩
  have := hj 0
  obtain ⟨t, ht, _⟩ := existsUnique_chart_lift V x _ (IsOpenImmersion.lift_fac _ _ h)
  exact ⟨t, ht.1⟩

theorem open_ext {X Y Z : PadicFormalTarget P} {j : Y ⟶ X}
    (hj : ∀ n, IsOpenImmersion (j.app n)) {x y : Z ⟶ Y} (h : x ≫ j = y ≫ j) : x = y := by
  apply PadicFormalTarget.Hom.ext
  funext n
  have := hj n
  exact (cancel_mono (j.app n)).mp (congrArg (fun f => f.app n) h)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
