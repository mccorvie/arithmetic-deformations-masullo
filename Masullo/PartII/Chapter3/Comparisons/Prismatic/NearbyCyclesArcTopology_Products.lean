module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Families
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericCochains
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.RingTheory.Localization.Pi
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal

/-!
# Finite products of rings

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

A finite punctured arc cover can be replaced by the single map to the product of its members only
for presheaves which take finite products of rings to products. We verify this for

* sheaves for finite punctured arc covers (`family_bijective`), including the empty product, where
  the value on the zero ring vanishes, and
* étale cochains of the punctured completion, on products of `p`-complete rings
  (`cochains_bijective`).

Both properties pass to additive functors of complexes, in particular to cohomology
(`additive_bijective`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

universe u

section Groups

variable {ι : Type} {A : AddCommGrpCat.{u}} {B : ι → AddCommGrpCat.{u}}

private def fanLimit (f : ∀ i, A ⟶ B i)
    (h : Function.Bijective (fun (a : A) i ↦ f i a)) : IsLimit (Fan.mk A f) :=
  let e := Equiv.ofBijective _ h
  have he (b : ∀ i, B i) (i : ι) : f i (e.symm b) = b i := congrFun (e.apply_symm_apply b) i
  Fan.IsLimit.mk _ (fun s ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x ↦ e.symm fun i ↦ s.proj i x)
    (fun x y ↦ h.1 (funext fun i ↦ by
      change f i (e.symm _) = f i (e.symm _ + e.symm _)
      rw [map_add, he, he, he, map_add]))))
    (fun s i ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ he _ i))
    (fun s m hm ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ h.1 (funext fun i ↦
      (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hm i)) x).trans (he (fun i ↦ s.proj i x) i).symm)))

private theorem bijective_of_fan (f : ∀ i, A ⟶ B i) (h : IsLimit (Fan.mk A f)) :
    Function.Bijective (fun (a : A) i ↦ f i a) := by
  let P := AddCommGrpCat.of (∀ i, B i)
  let g : ∀ i, P ⟶ B i := fun i ↦ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun i ↦ B i) i)
  have hg : IsLimit (Fan.mk P g) := fanLimit g Function.bijective_id
  let e : A ≅ P := h.conePointUniqueUpToIso hg
  have he (a : A) : e.hom a = fun i ↦ f i a := funext fun i ↦
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (h.conePointUniqueUpToIso_hom_comp hg ⟨i⟩)) a
  have : (fun (a : A) i ↦ f i a) = e.hom := (funext he).symm
  rw [this]
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance

end Groups

/-- The projection from a product ring to a factor. -/
@[expose] def project {ι : Type} (T : ι → CommRingCat.{u}) (i : ι) :
    CommRingCat.of (∀ i, T i) ⟶ T i := CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ T i) i)

/-- A functor on rings takes the product of a family to the product of its values. -/
@[expose] def Additive {ι : Type} (T : ι → CommRingCat.{u})
    (F : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}) : Prop :=
  Function.Bijective (fun (x : F.obj (CommRingCat.of (∀ i, T i))) i ↦ F.map (project T i) x)

section Complexes

variable {ι : Type} [Finite ι] (T : ι → CommRingCat.{u})

/-- A functor to complexes which is additive on a finite family in each degree remains so after
applying an additive functor, for example cohomology. -/
theorem additive_bijective (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (h : ∀ n, Additive T (F ⋙ HomologicalComplex.eval _ _ n))
    (G : CochainComplex AddCommGrpCat.{u+1} ℕ ⥤ AddCommGrpCat.{u+1}) [G.Additive] :
    Additive T (F ⋙ G) := by
  let c := Fan.mk (F.obj (CommRingCat.of (∀ i, T i))) (fun i ↦ F.map (project T i))
  have hc : IsLimit c := HomologicalComplex.isLimitOfEval _ _ fun n ↦
    (isLimitMapConeFanMkEquiv (HomologicalComplex.eval _ _ n) _ _).symm (fanLimit _ (h n))
  have : PreservesFiniteProducts G := inferInstance
  have : PreservesLimitsOfShape (Discrete ι) G := inferInstance
  exact bijective_of_fan _ (isLimitMapConeFanMkEquiv G _ _ (isLimitOfPreserves G hc))

end Complexes

section Sheaves

variable {p : ℕ} {ι : Type} [Finite ι] (T : ι → CommRingCat.{u})

/-- Projections from a finite product form a cover. -/
theorem project_mem :
    Sieve.ofArrows _ (fun i ↦ (project T i).op) ∈
      familyTopology p (op (CommRingCat.of (∀ i, T i))) := by
  refine ⟨ι, inferInstance, T, project T, fun i ↦ Sieve.ofArrows_mk _ _ i, ?_⟩
  exact jointArc_iff_pi.mpr (IsArcAt.equiv p (RingEquiv.refl _))

private theorem project_single [DecidableEq ι] (i j : ι) (h : i ≠ j) (Z : CommRingCat.{u})
    (f : T i ⟶ Z) (g : T j ⟶ Z) (e : project T i ≫ f = project T j ≫ g) : Subsingleton Z := by
  have h₁ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) (Pi.single i 1)
  change f.hom ((Pi.single i 1 : ∀ i, T i) i) = g.hom ((Pi.single i 1 : ∀ i, T i) j) at h₁
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h.symm, map_one, map_zero] at h₁
  exact subsingleton_of_zero_eq_one h₁.symm

/-- A sheaf for finite punctured arc covers vanishes on the zero ring. -/
theorem family_subsingleton (F : Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1})
    (Z : CommRingCat.{u}) [Subsingleton Z] : Subsingleton (F.obj.obj (op (op Z))) := by
  have h : (⊥ : Sieve (op Z)) ∈ familyTopology p (op Z) :=
    (bot_mem_familyTopology_iff p (op Z)).mpr fun V _ _ _ _ _ _ ↦ ⟨fun f ↦
      zero_ne_one (α := V) (by rw [← map_zero f, ← map_one f, Subsingleton.elim (0 : Z) 1])⟩
  have hF := ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u+1})).mp F.property)
  rw [isSheaf_iff_isSheaf_of_type] at hF
  refine ⟨fun x y ↦ (hF.isSeparated _ h).ext fun _ _ h ↦ h.elim⟩

/-- Sheaves for finite punctured arc covers take finite products of rings to products. -/
theorem family_bijective (F : Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) :
    Additive T (opOp _ ⋙ F.obj) := by
  classical
  have hF := ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u+1})).mp F.property)
  rw [isSheaf_iff_isSheaf_of_type] at hF
  have h := (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hF _ (project_mem (p := p) T)))
  refine Function.bijective_iff_existsUnique _ |>.mpr fun y ↦ ?_
  obtain ⟨t, ht, hu⟩ := h y fun i j Z g k e ↦ by
    by_cases hij : i = j
    · subst hij
      have : g = k := Quiver.Hom.unop_inj (CommRingCat.hom_ext (RingHom.ext fun x ↦ by
        have := DFunLike.congr_fun (congrArg (fun q ↦ q.unop.hom) e) (Pi.single i x)
        change g.unop.hom ((Pi.single i x : ∀ i, T i) i) =
          k.unop.hom ((Pi.single i x : ∀ i, T i) i) at this
        rwa [Pi.single_eq_same] at this))
      rw [this]
    · have := project_single T i j hij Z.unop g.unop k.unop (congrArg Quiver.Hom.unop e)
      have := family_subsingleton F Z.unop
      exact Subsingleton.elim (α := F.obj.obj (op (op Z.unop))) _ _
  exact ⟨t, funext ht, fun s hs ↦ hu s (congrFun hs)⟩

end Sheaves

section Cochains

variable (p : ℕ) {ι : Type} [Finite ι] (T : ι → CommRingCat.{u})

/-- On complete rings the punctured completion is localization away from `p`. -/
private theorem punctured_away (R : CommRingCat.{u}) [IsAdicComplete (Ideal.span {(p : R)}) R] :
    @IsLocalization.Away R _ (p : R) ((Big.punctured p).obj R) _
      ((Big.toPunctured p).app R).hom.toAlgebra := by
  let : Algebra R ((Big.punctured p).obj R) := ((Big.toPunctured p).app R).hom.toAlgebra
  obtain ⟨i, hi⟩ := Big.punctured_complete p R
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (p : R))
    (AlgEquiv.ofCommutes i hi)

private theorem punctured_bijective [∀ i, IsAdicComplete (Ideal.span {(p : T i)}) (T i)] :
    Function.Bijective (fun (x : (Big.punctured p).obj (CommRingCat.of (∀ i, T i))) i ↦
      ((Big.punctured p).map (project T i)).hom x) := by
  have hc : IsAdicComplete (Ideal.span {(p : ∀ i, T i)}) (∀ i, T i) :=
    IsAdicComplete.pi_span_singleton (fun i ↦ (p : T i))
  let R := CommRingCat.of (∀ i, T i)
  have : IsAdicComplete (Ideal.span {(p : R)}) R := hc
  let (i : ι) : Algebra (T i) ((Big.punctured p).obj (T i)) :=
    ((Big.toPunctured p).app (T i)).hom.toAlgebra
  let : Algebra (∀ i, T i) ((Big.punctured p).obj R) :=
    ((Big.toPunctured p).app R).hom.toAlgebra
  let M : Submonoid (∀ i, T i) := Submonoid.powers (p : ∀ i, T i)
  have : IsLocalization M ((Big.punctured p).obj R) := punctured_away p R
  have (i : ι) : IsLocalization (M.map (Pi.evalRingHom (fun i ↦ T i) i))
      ((Big.punctured p).obj (T i)) := by
    have h : M.map (Pi.evalRingHom (fun i ↦ T i) i) = Submonoid.powers (p : T i) :=
      (Submonoid.map_powers (Pi.evalRingHom (fun i ↦ T i) i).toMonoidHom _)
    rw [h]
    exact punctured_away p (T i)
  have hb := IsLocalization.bijective_lift_piRingHom_algebraMap_comp_piEvalRingHom
    (fun i ↦ T i) (fun i ↦ (Big.punctured p).obj (T i)) ((Big.punctured p).obj R) M
  have e : RingHom.pi (fun i ↦ ((Big.punctured p).map (project T i)).hom) =
      IsLocalization.lift (M := M) (S := (Big.punctured p).obj R)
        (IsLocalization.isUnit_piRingHom_algebraMap_comp_piEvalRingHom
          (fun i ↦ T i) (fun i ↦ (Big.punctured p).obj (T i)) M) := by
    refine IsLocalization.ringHom_ext M (RingHom.ext fun x ↦ funext fun i ↦ ?_)
    rw [IsLocalization.lift_comp]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      ((Big.toPunctured p).naturality (project T i))).symm x
  have he := congrArg DFunLike.coe e
  exact (congrArg Function.Bijective he).mpr hb

/-- Étale cochains of the punctured completion are additive on finite families of complete
rings. -/
theorem cochains_bijective [∀ i, IsAdicComplete (Ideal.span {(p : T i)}) (T i)] (n : ℕ) :
    Additive T (Generic.cochains p ⋙ HomologicalComplex.eval _ _ n) := by
  let A := Generic.integers.{u}.cocomplex.X n
  let c := Fan.mk ((Big.punctured p).obj (CommRingCat.of (∀ i, T i)))
    (fun i ↦ (Big.punctured p).map (project T i))
  have hc : IsLimit c := Fan.IsLimit.mk _
    (fun s ↦ CommRingCat.ofHom ((RingEquiv.ofBijective (RingHom.pi fun i ↦
      ((Big.punctured p).map (project T i)).hom) (punctured_bijective p T)).symm.toRingHom.comp
        (RingHom.pi fun i ↦ (s.proj i).hom)))
    (fun s i ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ congrFun
      ((RingEquiv.ofBijective (RingHom.pi fun i ↦ ((Big.punctured p).map (project T i)).hom)
        (punctured_bijective p T)).apply_symm_apply (fun i ↦ (s.proj i).hom x)) i))
    (fun s m hm ↦ CommRingCat.hom_ext (RingHom.ext fun x ↦ (punctured_bijective p T).1
      (funext fun i ↦ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hm i)) x).trans
        (congrFun ((RingEquiv.ofBijective (RingHom.pi fun i ↦
          ((Big.punctured p).map (project T i)).hom)
            (punctured_bijective p T)).apply_symm_apply (fun i ↦ (s.proj i).hom x)) i).symm)))
  have h := A.property.of_le Scheme.zariskiTopology_le_etaleTopology
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at h
  have : PreservesLimitsOfShape (Discrete ι) (A.obj ⋙ forget AddCommGrpCat) :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology (F := A.obj ⋙ forget _) h
  have : PreservesLimitsOfShape (Discrete ι) A.obj :=
    preservesLimitsOfShape_of_reflects_of_preserves A.obj (forget AddCommGrpCat)
  have : PreservesColimitsOfShape (Discrete ι)ᵒᵖ Scheme.Spec.{u} :=
    preservesColimitsOfShape_of_equiv (Discrete.opposite ι).symm _
  have : PreservesLimitsOfShape (Discrete ι) Scheme.Spec.{u}.op :=
    preservesLimitsOfShape_op _ _
  let F : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1} := opOp _ ⋙ Scheme.Spec.op ⋙ A.obj
  have : PreservesLimitsOfShape (Discrete ι) F := inferInstance
  have e : Generic.cochains p ⋙ HomologicalComplex.eval _ _ n = Big.punctured p ⋙ F :=
    congrArg (fun G ↦ Big.punctured p ⋙ opOp _ ⋙ Scheme.Spec.op ⋙ G)
      (Big.evaluate_eval Generic.integers.{u}.cocomplex n)
  rw [e]
  exact bijective_of_fan _ (isLimitMapConeFanMkEquiv F _ _ (isLimitOfPreserves F hc))

end Cochains

end Masullo.Foundations.PrismaticSite.ArcTopology
