module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValueModel
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRelative
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Continuity of integral étale cochains in degree zero

Paper: Complete Theorem I.3.5.3.2, p. 103. Locally constant functions on affine schemes
commute with directed colimits of rings, because idempotents do. The same follows for closed
integral étale cochains of degree zero.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic
universe u

section Functions
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  {F : I ⥤ CommRingCat.{u}} {c : Cocone F} (hc : IsColimit c)
  (L : Type (u+1)) [AddCommGroup L]

private def value {R : CommRingCat.{u}} (x : (Sharp.functions L).obj R) :
    LocallyConstant (PrimeSpectrum R) L := x

private theorem function_apply {R S : CommRingCat.{u}} (f : R ⟶ S) (x : (Sharp.functions L).obj R)
    (q : PrimeSpectrum S) :
    value L ((Sharp.functions L).map f x) q = value L x (PrimeSpectrum.comap f.hom q) := rfl

variable [Nonempty I]

include hc in
private theorem function_zero (i : I) (x : (Sharp.functions L).obj (F.obj i))
    (hx : (Sharp.functions L).map (c.ι.app i) x = 0) :
    ∃ (j : I) (h : i ⟶ j), (Sharp.functions L).map (F.map h) x = 0 := by
  let y : LocallyConstant (PrimeSpectrum (F.obj i)) L := value L x
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (y.isLocallyConstant.isClopen_fiber 0).compl
  have key (S : CommRingCat.{u}) (f : F.obj i ⟶ S) :
      f.hom e = 0 ↔ (Sharp.functions L).map f x = 0 := by
    have h₁ : (Sharp.functions L).map f x = 0 ↔
        ∀ q : PrimeSpectrum S, y (PrimeSpectrum.comap f.hom q) = 0 := by
      constructor
      · intro h q
        rw [← function_apply L f x q, h]
        rfl
      · intro h
        exact LocallyConstant.ext (X := PrimeSpectrum S) (Y := L) fun q ↦ h q
    have h₂ (q : PrimeSpectrum S) : y (PrimeSpectrum.comap f.hom q) = 0 ↔ f.hom e ∈ q.asIdeal := by
      have := Set.ext_iff.mp hU (PrimeSpectrum.comap f.hom q)
      constructor
      · intro h
        by_contra h'
        exact this.mpr h' h
      · intro h
        by_contra h'
        exact this.mp h' h
    rw [h₁]
    refine ⟨fun h q ↦ (h₂ q).mpr (by rw [h]; exact q.asIdeal.zero_mem), fun h ↦ ?_⟩
    have hn : f.hom e ∈ nilradical S := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro P hP
      exact (h₂ ⟨P, hP⟩).mp (h _)
    obtain ⟨k, hk⟩ := hn
    have hi : IsIdempotentElem (f.hom e) := he.map f.hom
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · rw [pow_zero] at hk
      rw [← mul_one (f.hom e), hk, mul_zero]
    · rwa [hi.pow_eq hk'.ne'] at hk
  obtain ⟨j, h, h', hj⟩ := Concrete.isColimit_exists_of_rep_eq.{u} F hc (i := i) (j := i) e 0
    (((key _ (c.ι.app i)).mpr hx).trans (map_zero (c.ι.app i).hom).symm)
  exact ⟨j, h, (key _ (F.map h)).mp (hj.trans (map_zero (F.map h').hom))⟩

private def fromStage : AddSubgroup ((Sharp.functions L).obj c.pt) where
  carrier := {x | ∃ (i : I) (y : (Sharp.functions L).obj (F.obj i)),
    (Sharp.functions L).map (c.ι.app i) y = x}
  zero_mem' := ⟨Classical.arbitrary I, 0, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨i, y, rfl⟩
    exact ⟨i, -y, map_neg _ _⟩
  add_mem' := by
    rintro _ _ ⟨i, y, rfl⟩ ⟨j, z, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    refine ⟨k, (Sharp.functions L).map (F.map (homOfLE hik)) y +
      (Sharp.functions L).map (F.map (homOfLE hjk)) z, ?_⟩
    rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, c.w, c.w]

private def bump {X : Type u} [TopologicalSpace X] {U : Set X} (hU : IsClopen U) (v : L) :
    LocallyConstant X L := LocallyConstant.indicator (LocallyConstant.const X v) hU

private theorem bump_apply {X : Type u} [TopologicalSpace X] {U : Set X} (hU : IsClopen U) (v : L)
    (x : X) [Decidable (x ∈ U)] : bump L hU v x = if x ∈ U then v else 0 := by
  classical
  change Set.indicator U _ x = _
  rw [Set.indicator_apply]
  congr

include hc in
private theorem bump_mem {U : Set (PrimeSpectrum c.pt)} (hU : IsClopen U) (v : L) :
    (bump L hU v : (Sharp.functions L).obj c.pt) ∈ fromStage (F := F) (c := c) L := by
  classical
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hU
  obtain ⟨i, a, ha⟩ := Concrete.isColimit_exists_rep F hc e
  obtain ⟨j, h, h', hj⟩ := Concrete.isColimit_exists_of_rep_eq.{u} F hc (i := i) (j := i) (a * a) a
    (((map_mul (c.ι.app i).hom a a).trans (by erw [ha]; exact he)).trans ha.symm)
  obtain rfl : h = h' := Subsingleton.elim _ _
  let b : F.obj j := (F.map h).hom a
  have hb : IsIdempotentElem b := (map_mul (F.map h).hom a a).symm.trans hj
  have hbe : (c.ι.app j).hom b = e := by
    refine Eq.trans ?_ ha
    rw [← c.w h]
    rfl
  refine ⟨j, bump L (PrimeSpectrum.isClopen_iff.mpr ⟨b, hb, rfl⟩) v, ?_⟩
  refine LocallyConstant.ext (X := PrimeSpectrum c.pt) (Y := L) fun q ↦ ?_
  refine (function_apply L _ _ q).trans ((bump_apply L _ v _).trans
    (Eq.trans ?_ (bump_apply L hU v q).symm))
  refine if_congr ?_ rfl rfl
  change (c.ι.app j).hom b ∉ q.asIdeal ↔ e ∉ q.asIdeal
  rw [hbe]

include hc in
private theorem function_onto (x : (Sharp.functions L).obj c.pt) :
    ∃ (i : I) (y : (Sharp.functions L).obj (F.obj i)),
      (Sharp.functions L).map (c.ι.app i) y = x := by
  classical
  let y : LocallyConstant (PrimeSpectrum c.pt) L := x
  have hr : (Set.range y).Finite := y.range_finite
  let z : LocallyConstant (PrimeSpectrum c.pt) L :=
    ∑ v ∈ hr.toFinset, bump L (y.isLocallyConstant.isClopen_fiber v) v
  have hz : z = y := by
    ext q
    have h₁ : z q = ∑ v ∈ hr.toFinset, bump L (y.isLocallyConstant.isClopen_fiber v) v q := by
      change LocallyConstant.evalAddMonoidHom (Y := L) q z = _
      rw [map_sum]
      rfl
    rw [h₁]
    simp_rw [bump_apply]
    refine (Finset.sum_eq_single (y q) (fun v _ hv ↦ ite_eq_right fun h ↦ hv h.symm) fun h ↦ ?_).trans
      (ite_eq_left rfl)
    exact absurd (hr.mem_toFinset.mpr ⟨q, rfl⟩) h
  have hm : (z : (Sharp.functions L).obj c.pt) ∈ fromStage (F := F) (c := c) L :=
    AddSubgroup.sum_mem (fromStage (F := F) (c := c) L) fun v _ ↦
      bump_mem hc L (y.isLocallyConstant.isClopen_fiber v) v
  rw [hz] at hm
  exact hm

end Functions

section Cochains

private theorem class_zero (K : CochainComplex AddCommGrpCat.{u} ℕ) (z : K.cycles 0)
    (h : K.homologyπ 0 z = 0) : K.iCycles 0 z = 0 := by
  obtain ⟨v, hv⟩ := (ArcRelative.boundary K 0 z).mp h
  rw [← hv, K.shape (0-1) 0 (by simp)]
  rfl

private theorem class_map {K M : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ M) (z : K.cycles 0) :
    M.iCycles 0 (cyclesMap f 0 z) = f.f 0 (K.iCycles 0 z) := by
  rw [← AddCommGrpCat.comp_apply, cyclesMap_i, AddCommGrpCat.comp_apply]

private theorem class_pi {K M : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ M) (z : K.cycles 0) :
    homologyMap f 0 (K.homologyπ 0 z) = M.homologyπ 0 (cyclesMap f 0 z) := by
  rw [← AddCommGrpCat.comp_apply, homologyπ_naturality, AddCommGrpCat.comp_apply]

private abbrev Coeff : Type (u+1) := ULift.{u+1} (ZMod 0)

private def zeroIso : (RigidValue.integral.{u} ⋙ homologyFunctor _ (.up ℕ) 0) ≅
    Sharp.functions Coeff.{u} := Sharp.zero _ integers

private theorem zeroIso_nat {R S : CommRingCat.{u}} (f : R ⟶ S)
    (x : (RigidValue.integral.obj R).homology 0) :
    zeroIso.hom.app S (homologyMap (RigidValue.integral.map f) 0 x) =
      (Sharp.functions Coeff.{u}).map f (zeroIso.hom.app R x) :=
  ConcreteCategory.congr_hom (zeroIso.hom.naturality f) x

private theorem zeroIso_inj {R : CommRingCat.{u}} (x : (RigidValue.integral.obj R).homology 0)
    (h : zeroIso.hom.app R x = 0) : x = 0 :=
  (AddCommGrpCat.mono_iff_injective (zeroIso.hom.app R)).mp inferInstance
    (h.trans (map_zero _).symm)

private theorem class_eq {R : CommRingCat.{u}} (z w : (RigidValue.integral.obj R).cycles 0)
    (h : zeroIso.hom.app R ((RigidValue.integral.obj R).homologyπ 0 z) =
      zeroIso.hom.app R ((RigidValue.integral.obj R).homologyπ 0 w)) :
    (RigidValue.integral.obj R).iCycles 0 z = (RigidValue.integral.obj R).iCycles 0 w := by
  rw [← sub_eq_zero, ← map_sub]
  apply class_zero
  apply zeroIso_inj
  rw [map_sub, map_sub, h, sub_self]

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
  {F : I ⥤ CommRingCat.{u}} {c : Cocone F} (hc : IsColimit c)

include hc in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A closed integral cochain of degree zero which
vanishes on a directed colimit of rings vanishes at a finite stage. -/
public theorem integral_zero_stage (i : I) (x : (RigidValue.integral.obj (F.obj i)).X 0)
    (hx : (RigidValue.integral.obj (F.obj i)).d 0 1 x = 0)
    (h : (RigidValue.integral.map (c.ι.app i)).f 0 x = 0) :
    ∃ (j : I) (g : i ⟶ j), (RigidValue.integral.map (F.map g)).f 0 x = 0 := by
  obtain ⟨z, rfl⟩ := ArcRelative.cycle _ 0 x hx
  have h₁ : cyclesMap (RigidValue.integral.map (c.ι.app i)) 0 z = 0 := by
    apply (AddCommGrpCat.mono_iff_injective ((RigidValue.integral.obj c.pt).iCycles 0)).mp
      inferInstance
    rw [class_map, h, map_zero]
  obtain ⟨j, g, hj⟩ := function_zero hc Coeff.{u} i
    (zeroIso.hom.app _ ((RigidValue.integral.obj (F.obj i)).homologyπ 0 z))
    (by rw [← zeroIso_nat, class_pi, h₁, map_zero, map_zero])
  refine ⟨j, g, ?_⟩
  rw [← zeroIso_nat, class_pi] at hj
  rw [← class_map]
  exact class_zero _ _ (zeroIso_inj _ hj)

include hc in
/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A closed integral cochain of degree zero on a
directed colimit of rings comes from a closed cochain at a finite stage. -/
public theorem integral_zero_lift (t : (RigidValue.integral.obj c.pt).X 0)
    (ht : (RigidValue.integral.obj c.pt).d 0 1 t = 0) :
    ∃ (i : I) (x : (RigidValue.integral.obj (F.obj i)).X 0),
      (RigidValue.integral.obj (F.obj i)).d 0 1 x = 0 ∧
        (RigidValue.integral.map (c.ι.app i)).f 0 x = t := by
  obtain ⟨z, rfl⟩ := ArcRelative.cycle _ 0 t ht
  obtain ⟨i, y, hy⟩ := function_onto hc Coeff.{u}
    (zeroIso.hom.app _ ((RigidValue.integral.obj c.pt).homologyπ 0 z))
  obtain ⟨a, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (zeroIso.hom.app (F.obj i))).mp
    inferInstance y
  obtain ⟨w, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
    ((RigidValue.integral.obj (F.obj i)).homologyπ 0)).mp inferInstance a
  refine ⟨i, _, ArcRelative.closed _ 0 w, ?_⟩
  rw [← zeroIso_nat, class_pi] at hy
  rw [← class_map]
  exact class_eq _ z hy

end Cochains
end Masullo.Complete.BettiLattices.FormalGluing.Support
