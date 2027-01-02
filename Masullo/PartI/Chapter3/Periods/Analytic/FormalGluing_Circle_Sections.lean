module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionPart
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Sections of the torsion in a complex

Paper: Complete Theorem I.3.5.3.2, p. 103. A left exact functor `F` commutes with cycles and with
the kernel of multiplication by `m`. The cohomology of the `m`-torsion in `F(K)` is therefore the
quotient of the sections of the cycles by the image of the differential on sections. This
description is natural in `F`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent.TorsionTotal
universe v v' u u' w

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  (F G : A ⥤ B) [F.Additive] [G.Additive] (m : ℕ) (K T : CochainComplex A ℕ)

/-- The complex of sections. -/
local notation F "⟪" K "⟫" => Functor.obj (Functor.mapHomologicalComplex F (ComplexShape.up ℕ)) K

/-- Sections of the torsion map to the torsion in the sections. -/
private def torsionMap : F⟪(part m A).obj K⟫ ⟶ (part m B).obj (F⟪K⟫) where
  f i := kernel.lift (m • 𝟙 (F.obj (K.X i))) (F.map (kernel.ι (m • 𝟙 (K.X i)))) (by
    have h := congrArg F.map (kernel.condition (m • 𝟙 (K.X i)))
    rwa [F.map_comp, F.map_nsmul, F.map_id, F.map_zero] at h)
  comm' i j _ := by
    apply (cancel_mono (kernel.ι (m • 𝟙 (F.obj (K.X j))))).mp
    have h₁ := part_natural m (F.map (K.d i j))
    have h₂ := part_natural m (K.d i j)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (kernel.lift_ι _ _ _)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (kernel.lift_ι _ _ _)).symm
    exact (F.map_comp _ _).symm.trans ((congrArg F.map h₂.symm).trans (F.map_comp _ _))

private theorem torsionMap_ι (i : ℕ) : (torsionMap F m K).f i ≫ kernel.ι (m • 𝟙 (F.obj (K.X i))) =
    F.map (kernel.ι (m • 𝟙 (K.X i))) := kernel.lift_ι _ _ _

private theorem torsionMap_iso [PreservesFiniteLimits F] : IsIso (torsionMap F m K) := by
  have h (i : ℕ) : IsIso ((torsionMap F m K).f i) := by
    have e := torsionMap_ι F m K i
    have hm : Mono ((torsionMap F m K).f i ≫ kernel.ι (m • 𝟙 (F.obj (K.X i)))) := by
      rw [e]; exact inferInstanceAs (Mono (F.map (kernel.ι (m • 𝟙 (K.X i)))))
    have hm' := mono_of_mono ((torsionMap F m K).f i) (kernel.ι (m • 𝟙 (F.obj (K.X i))))
    have hl := KernelFork.mapIsLimit _ (kernelIsKernel (m • 𝟙 (K.X i))) F
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hl (kernel.ι (m • 𝟙 (F.obj (K.X i)))) (by
      rw [F.map_nsmul, F.map_id]; exact kernel.condition _)
    have : IsSplitEpi ((torsionMap F m K).f i) := ⟨⟨l, by
      apply (cancel_mono (kernel.ι (m • 𝟙 (F.obj (K.X i))))).mp
      exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) e).trans
        (hl.trans (Category.id_comp _).symm))⟩⟩
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components _

variable {F G} in
private theorem torsionMap_natural (t : F ⟶ G) :
    (NatTrans.mapHomologicalComplex t (ComplexShape.up ℕ)).app ((part m A).obj K) ≫
        torsionMap G m K =
      torsionMap F m K ≫ (part m B).map ((NatTrans.mapHomologicalComplex t _).app K) := by
  ext i
  apply (cancel_mono (kernel.ι (m • 𝟙 (G.obj (K.X i))))).mp
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (torsionMap_ι G m K i)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (part_natural m (t.app (K.X i)))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (t.naturality _).symm.trans (congrArg (· ≫ _) (torsionMap_ι F m K i)).symm

private def cyclesTo (i : ℕ) : F.obj (T.cycles i) ⟶ (F⟪T⟫).cycles i :=
  (F⟪T⟫).liftCycles (F.map (T.iCycles i)) (i + 1) (CochainComplex.next ℕ i)
    ((F.map_comp _ _).symm.trans ((congrArg F.map (T.iCycles_d i (i + 1))).trans (F.map_zero _ _)))

private theorem cyclesTo_i (i : ℕ) : cyclesTo F T i ≫ (F⟪T⟫).iCycles i = F.map (T.iCycles i) :=
  liftCycles_i _ _ _ _ _

private theorem cyclesTo_iso [PreservesFiniteLimits F] (i : ℕ) : IsIso (cyclesTo F T i) := by
  have hm : Mono (cyclesTo F T i ≫ (F⟪T⟫).iCycles i) := by rw [cyclesTo_i]; infer_instance
  have hm' := mono_of_mono (cyclesTo F T i) ((F⟪T⟫).iCycles i)
  have hl := KernelFork.mapIsLimit _ (T.cyclesIsKernel i (i + 1) (CochainComplex.next ℕ i)) F
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hl ((F⟪T⟫).iCycles i) ((F⟪T⟫).iCycles_d i (i + 1))
  have : IsSplitEpi (cyclesTo F T i) := ⟨⟨l, by
    apply (cancel_mono ((F⟪T⟫).iCycles i)).mp
    rw [Category.assoc, cyclesTo_i, Category.id_comp]
    exact hl⟩⟩
  exact isIso_of_mono_of_epi _

variable {F G} in
private theorem cyclesTo_natural (t : F ⟶ G) (i : ℕ) : t.app (T.cycles i) ≫ cyclesTo G T i =
    cyclesTo F T i ≫ cyclesMap ((NatTrans.mapHomologicalComplex t _).app T) i := by
  rw [← cancel_mono ((G⟪T⟫).iCycles i), Category.assoc, cyclesTo_i, Category.assoc, cyclesMap_i,
    ← Category.assoc, cyclesTo_i]
  exact (t.naturality _).symm

private theorem toCycles_cyclesTo (i j : ℕ) :
    F.map (T.toCycles i j) ≫ cyclesTo F T j = (F⟪T⟫).toCycles i j := by
  rw [← cancel_mono ((F⟪T⟫).iCycles j), Category.assoc, cyclesTo_i, ← F.map_comp, toCycles_i,
    toCycles_i]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The cohomology class of a section of the cycles in
the torsion complex. -/
public def cyclesClass (i : ℕ) : F.obj (((part m A).obj K).cycles i) ⟶
    ((part m B).obj (F⟪K⟫)).homology i :=
  cyclesTo F _ i ≫ (F⟪(part m A).obj K⟫).homologyπ i ≫ homologyMap (torsionMap F m K) i

variable {F G} in
/-- Naturality in the functor of sections. -/
public theorem cyclesClass_natural (t : F ⟶ G) (i : ℕ) :
    t.app _ ≫ cyclesClass G m K i = cyclesClass F m K i ≫
      homologyMap ((part m B).map ((NatTrans.mapHomologicalComplex t _).app K)) i := by
  simp only [cyclesClass, Category.assoc]
  rw [← homologyMap_comp, ← torsionMap_natural, homologyMap_comp, homologyπ_naturality_assoc,
    ← Category.assoc, cyclesTo_natural, Category.assoc]

/-- Characterization by the inclusions of cycles and kernels. -/
public theorem cyclesClass_factor (i : ℕ) :
    ∃ (c : F.obj (((part m A).obj K).cycles i) ⟶ (F⟪(part m A).obj K⟫).cycles i)
      (f : F⟪(part m A).obj K⟫ ⟶ (part m B).obj (F⟪K⟫)),
      c ≫ (F⟪(part m A).obj K⟫).iCycles i = F.map (((part m A).obj K).iCycles i) ∧
      (∀ j, f.f j ≫ kernel.ι (m • 𝟙 (F.obj (K.X j))) = F.map (kernel.ι (m • 𝟙 (K.X j)))) ∧
      cyclesClass F m K i = (c ≫ (F⟪(part m A).obj K⟫).homologyπ i) ≫ homologyMap f i :=
  ⟨_, _, cyclesTo_i F _ i, torsionMap_ι F m K, (Category.assoc _ _ _).symm⟩

section Groups
variable (E : A ⥤ AddCommGrpCat.{w}) [E.Additive] [PreservesFiniteLimits E]

/-- Every cohomology class is given by a section of the cycles. -/
public theorem cyclesClass_surjective (i : ℕ) : Function.Surjective (cyclesClass E m K i) := by
  have := cyclesTo_iso E ((part m A).obj K) i
  have := torsionMap_iso E m K
  rw [← AddCommGrpCat.epi_iff_surjective]
  unfold cyclesClass
  infer_instance

/-- A section of the cycles has class zero exactly when it is the differential of a section. -/
public theorem cyclesClass_eq_zero (i : ℕ) (z : E.obj (((part m A).obj K).cycles (i + 1))) :
    cyclesClass E m K (i + 1) z = 0 ↔ ∃ t : E.obj (((part m A).obj K).X i),
      E.map (((part m A).obj K).toCycles i (i + 1)) t = z := by
  have h₁ := cyclesTo_iso E ((part m A).obj K) (i + 1)
  have h₂ := torsionMap_iso E m K
  let S := E⟪(part m A).obj K⟫
  have hx : (ShortComplex.mk _ _ (S.toCycles_comp_homologyπ i (i + 1))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (S.homologyIsCokernel i (i + 1) (CochainComplex.prev_nat_succ i))
  rw [ShortComplex.ab_exact_iff] at hx
  have i₁ := (AddCommGrpCat.mono_iff_injective (homologyMap (torsionMap E m K) (i + 1))).mp
    inferInstance
  have i₂ := (AddCommGrpCat.mono_iff_injective (cyclesTo E ((part m A).obj K) (i + 1))).mp
    inferInstance
  have e (t : E.obj (((part m A).obj K).X i)) : cyclesTo E ((part m A).obj K) (i + 1)
      (E.map (((part m A).obj K).toCycles i (i + 1)) t) = S.toCycles i (i + 1) t :=
    ConcreteCategory.congr_hom (toCycles_cyclesTo E ((part m A).obj K) i (i + 1)) t
  constructor
  · intro h
    have h' : S.homologyπ (i + 1) (cyclesTo E ((part m A).obj K) (i + 1) z) = 0 :=
      i₁ (Eq.trans h (map_zero _).symm)
    obtain ⟨t, ht⟩ := hx _ h'
    exact ⟨t, i₂ ((e t).trans ht)⟩
  · rintro ⟨t, rfl⟩
    change homologyMap (torsionMap E m K) (i + 1) (S.homologyπ (i + 1)
      (cyclesTo E ((part m A).obj K) (i + 1) _)) = 0
    rw [e]
    exact (congrArg _ (ConcreteCategory.congr_hom
      (S.toCycles_comp_homologyπ i (i + 1)) t)).trans (map_zero _)

/-- Two surjections with the same kernel have isomorphic targets. -/
private def sameKernel {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    (p : G →+ H) (q : G →+ K) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : p.ker = q.ker) : H ≃+ K :=
  (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq))

private theorem sameKernel_apply {G H K : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup K] (p : G →+ H) (q : G →+ K) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : p.ker = q.ker) (z : G) :
    sameKernel p q hp hq h (p z) = q z := by
  have e : (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm (p z) =
      QuotientAddGroup.mk z := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  exact (congrArg (fun y ↦ (QuotientAddGroup.quotientKerEquivOfSurjective q hq)
    (QuotientAddGroup.quotientAddEquivOfEq h y)) e).trans rfl

variable {m K} {T : CochainComplex A ℕ} {n : ℕ} {H : Type*} [AddCommGroup H]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A surjection from the sections of the cycles that
kills exactly the coboundaries identifies the cohomology of the torsion complex. -/
public def sectionsEquiv (e : (part m A).obj K = T)
    (q : E.obj (T.cycles (n + 1)) →+ H) (hq : Function.Surjective q)
    (hk : ∀ z, q z = 0 ↔ ∃ t : E.obj (T.X n), E.map (T.toCycles n (n + 1)) t = z) :
    ((part m _).obj (E⟪K⟫)).homology (n + 1) ≃+ H := by
  subst e
  exact sameKernel (cyclesClass E m K (n + 1)).hom q (cyclesClass_surjective _ _ _ _) hq (by
    ext z
    exact (cyclesClass_eq_zero m K E n z).trans (hk z).symm)

private theorem sectionsEquiv_apply (q : E.obj (((part m A).obj K).cycles (n + 1)) →+ H)
    (hq : Function.Surjective q) (hk : ∀ z, q z = 0 ↔ ∃ t : E.obj (((part m A).obj K).X n),
      E.map (((part m A).obj K).toCycles n (n + 1)) t = z)
    (z : E.obj (((part m A).obj K).cycles (n + 1))) :
    sectionsEquiv E rfl q hq hk (cyclesClass E m K (n + 1) z) = q z :=
  sameKernel_apply _ _ _ _ _ z

/-- Value of the quotient equivalence on a cycle. -/
public theorem sectionsEquiv_cycles (q : E.obj (((part m A).obj K).cycles (n + 1)) →+ H)
    (hq : Function.Surjective q) (hk : ∀ z, q z = 0 ↔ ∃ t : E.obj (((part m A).obj K).X n),
      E.map (((part m A).obj K).toCycles n (n + 1)) t = z)
    (z : E.obj (((part m A).obj K).cycles (n + 1))) :
    sectionsEquiv E rfl q hq hk (cyclesClass E m K (n + 1) z) = q z :=
  sectionsEquiv_apply E q hq hk z

/-- Naturality of the identification in the functor of sections and in the target. -/
public theorem sectionsEquiv_natural (e : (part m A).obj K = T)
    (q : E.obj (T.cycles (n + 1)) →+ H) (hq : Function.Surjective q)
    (hk : ∀ z, q z = 0 ↔ ∃ t : E.obj (T.X n), E.map (T.toCycles n (n + 1)) t = z)
    (E' : A ⥤ AddCommGrpCat.{w}) [E'.Additive]
    [PreservesFiniteLimits E'] {H' : Type*} [AddCommGroup H'] (q' : E'.obj (T.cycles (n + 1)) →+ H')
    (hq' : Function.Surjective q')
    (hk' : ∀ z, q' z = 0 ↔ ∃ t : E'.obj (T.X n), E'.map (T.toCycles n (n + 1)) t = z)
    (t : E ⟶ E') (f : H →+ H') (h : ∀ z, f (q z) = q' (t.app _ z))
    (x : ((part m _).obj (E⟪K⟫)).homology (n + 1)) :
    f (sectionsEquiv E e q hq hk x) = sectionsEquiv E' e q' hq' hk'
      (homologyMap ((part m _).map ((NatTrans.mapHomologicalComplex t _).app K)) (n + 1) x) := by
  subst e
  obtain ⟨z, rfl⟩ := cyclesClass_surjective m K E (n + 1) x
  have k := ConcreteCategory.congr_hom (cyclesClass_natural m K t (n + 1)) z
  refine (congrArg f (sectionsEquiv_apply E q hq hk z)).trans ((h z).trans ?_)
  exact (sectionsEquiv_apply E' q' hq' hk' _).symm.trans
    (congrArg (sectionsEquiv E' rfl q' hq' hk') k)

/-- The torsion complex has no sections in cohomological degree zero when it is exact there. -/
public theorem torsion_sections_zero (h : ((part m A).obj K).ExactAt 0) :
    IsZero (((part m _).obj (E⟪K⟫)).homology 0) := by
  have h₀ : IsZero (((part m A).obj K).cycles 0) := by
    have : IsIso (((part m A).obj K).homologyπ 0) :=
      ((part m A).obj K).isIso_homologyπ _ 0 rfl (((part m A).obj K).shape _ _ (by simp))
    exact h.isZero_homology.of_iso (asIso (((part m A).obj K).homologyπ 0))
  have : Epi (cyclesClass E m K 0) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (cyclesClass_surjective m K E 0)
  exact IsZero.of_epi (cyclesClass E m K 0) (E.map_isZero h₀)

end Groups
end Masullo.Complete.BettiLattices.FormalGluing
