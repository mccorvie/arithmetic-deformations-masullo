module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValueModel
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcRelative
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityLocal_Imports

/-!
# Étale-local behaviour of integral étale cochains

Paper: Complete Theorem I.3.5.3.2, p. 103. Auxiliary facts on the fixed integral étale
cochains on affine schemes. Closed cochains of positive degree become boundaries after one
faithfully flat étale ring map.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic ArcHigher
open scoped Simplicial
universe u

section Refinement
variable {R : CommRingCat.{u}}

private theorem refine_cover (S : Sieve (Spec R)) (hS : S ∈ Scheme.etaleTopology.{u} (Spec R)) :
    ∃ (ι : Type u) (_ : Finite ι) (X : ι → CommRingCat.{u}) (f : ∀ j, R ⟶ X j),
      (∀ j, S (Spec.map (f j))) ∧ (∀ j, (f j).hom.Etale) ∧
        ∀ x : Spec R, ∃ j, x ∈ Set.range (Spec.map (f j)) := by
  obtain ⟨U, hU⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hS
  obtain ⟨V, r, hV, -⟩ := exists_finite_affine_etale_refinement U
  refine ⟨V.I₀, hV, V.X, fun j ↦ Spec.preimage (V.f j), fun j ↦ ?_, fun j ↦ ?_, fun x ↦ ?_⟩
  · rw [Spec.map_preimage]
    have h := S.downward_closed (hU _ _ ⟨r.s₀ j⟩) (r.h₀ j)
    rwa [r.w₀ j] at h
  · have h : Etale (Spec.map (Spec.preimage (V.f j))) := by
      rw [Spec.map_preimage]
      exact V.map_prop j
    exact HasRingHomProperty.Spec_iff.mp h
  · refine ⟨V.idx x, ?_⟩
    rw [Spec.map_preimage]
    exact V.covers x

private theorem pi_cover {ι : Type u} [Finite ι] (X : ι → CommRingCat.{u}) (f : ∀ j, R ⟶ X j)
    (he : ∀ j, (f j).hom.Etale) (hs : ∀ x : Spec R, ∃ j, x ∈ Set.range (Spec.map (f j))) :
    (RingHom.pi fun j ↦ (f j).hom).Etale ∧ (RingHom.pi fun j ↦ (f j).hom).FaithfullyFlat := by
  let (j : ι) : Algebra R (X j) := (f j).hom.toAlgebra
  have (j : ι) : Algebra.Etale R (X j) := he j
  have h : (RingHom.pi fun j ↦ (f j).hom).Etale :=
    inferInstanceAs (Algebra.Etale R (∀ j, X j))
  refine ⟨h, ?_⟩
  let g : R ⟶ CommRingCat.of (∀ j, X j) := CommRingCat.ofHom (RingHom.pi fun j ↦ (f j).hom)
  refine (flat_and_surjective_SpecMap_iff g).mp ⟨Flat.SpecMap_iff.mpr ?_, ⟨fun x ↦ ?_⟩⟩
  · exact inferInstanceAs (Module.Flat R (∀ j, X j))
  · obtain ⟨j, y, rfl⟩ := hs x
    refine ⟨Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j ↦ (X j : Type u)) j)) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Spec.map_comp]
    rfl

variable {ι : Type u} [Finite ι] (X : ι → CommRingCat.{u})

private def fanLimit : IsLimit (Fan.mk (op (Spec (CommRingCat.of (∀ j, X j))))
    (fun j ↦ (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j ↦ (X j : Type u)) j))).op)) := by
  let Y (j : ι) : Scheme.{u} := Spec (X j)
  let c : Cofan Y := Cofan.mk (Spec (CommRingCat.of (∀ j, X j)))
    (fun j ↦ Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j ↦ (X j : Type u)) j)))
  have : IsIso ((coproductIsCoproduct Y).desc c) := inferInstanceAs (IsIso (sigmaSpec X))
  exact Cofan.IsColimit.op (IsColimit.ofPointIso (t := c) (coproductIsCoproduct Y))

variable (A : Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1})

private theorem glue : Function.Bijective (fun x (j : ι) ↦ A.obj.map
      (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun j ↦ (X j : Type u)) j))).op x) := by
  have h := A.property.of_le Scheme.zariskiTopology_le_etaleTopology
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at h
  have : PreservesLimitsOfShape (Discrete ι) (A.obj ⋙ forget AddCommGrpCat) :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology (F := A.obj ⋙ forget AddCommGrpCat) h
  have hl := isLimitFanMkObjOfIsLimit (A.obj ⋙ forget AddCommGrpCat) _ _ (fanLimit X)
  exact (Types.productLimitCone.{u, u+1} _).isLimit.conePointUniqueUpToIso hl |>.symm.toEquiv.bijective

end Refinement

section Boundary

private abbrev sheafSectionsOf (I : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ) :
    Scheme.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  (((sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).mapHomologicalComplex
    (.up ℕ)).obj I).asFunctor

private theorem restrict_twice (P : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u+1}) {R S T : CommRingCat.{u}}
    (f : R ⟶ S) (g : S ⟶ T) (z : P.obj (op (Spec R))) :
    P.map (Spec.map (f ≫ g)).op z = P.map (Spec.map g).op (P.map (Spec.map f).op z) := by
  rw [Spec.map_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

private theorem boundary (I : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ)
    (n : ℕ) (hI : I.ExactAt (n+1)) (R : CommRingCat.{u})
    (z : ((sheafSectionsOf I).obj (op (Spec R))).X (n+1))
    (hz : ((sheafSectionsOf I).obj (op (Spec R))).d (n+1) (n+2) z = 0) :
    ∃ (S : CommRingCat.{u}) (f : R ⟶ S), f.hom.Etale ∧ f.hom.FaithfullyFlat ∧
      ∃ w, ((sheafSectionsOf I).obj (op (Spec S))).d n (n+1) w =
        ((sheafSectionsOf I).map (Spec.map f).op).f (n+1) z := by
  have he : (I.sc' n (n+1) (n+2)).Exact :=
    (I.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).mp hI
  obtain ⟨ι, _, X, f, hf, het, hs⟩ := refine_cover _
    (Stacks.AbelianSheaves.imageSieve_mem_of_exact _ he (Spec R) z hz)
  obtain ⟨h₁, h₂⟩ := pi_cover X f het hs
  choose w hw using hf
  obtain ⟨v, hv⟩ := (glue X (I.X n)).2 w
  refine ⟨CommRingCat.of (∀ j, X j), CommRingCat.ofHom (RingHom.pi fun j ↦ (f j).hom), h₁, h₂, v, ?_⟩
  apply (glue X (I.X (n+1))).1
  funext j
  let e : CommRingCat.of (∀ j, X j) ⟶ X j :=
    CommRingCat.ofHom (Pi.evalRingHom (fun j ↦ (X j : Type u)) j)
  have h₃ : ((I.X (n+1)).obj.map (Spec.map e).op) ((I.d n (n+1)).hom.app _ v) =
      (I.d n (n+1)).hom.app _ ((I.X n).obj.map (Spec.map e).op v) :=
    (ConcreteCategory.congr_hom ((I.d n (n+1)).hom.naturality (Spec.map e).op) v).symm
  refine h₃.trans ((congrArg _ (congrFun hv j)).trans ((hw j).trans ?_))
  exact restrict_twice (I.X (n+1)).obj
    (CommRingCat.ofHom (RingHom.pi fun j ↦ (f j).hom)) e z

private theorem boundary_eval (P : Scheme.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (I : CochainComplex (Sheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}) ℕ)
    (hP : P = sheafSectionsOf I)
    (n : ℕ) (hI : I.ExactAt (n+1)) (R : CommRingCat.{u}) (z : (P.obj (op (Spec R))).X (n+1))
    (hz : (P.obj (op (Spec R))).d (n+1) (n+2) z = 0) :
    ∃ (S : CommRingCat.{u}) (f : R ⟶ S), f.hom.Etale ∧ f.hom.FaithfullyFlat ∧
      ∃ w, (P.obj (op (Spec S))).d n (n+1) w = (P.map (Spec.map f).op).f (n+1) z := by
  subst hP
  exact boundary I n hI R z hz

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A closed integral étale cochain of positive
degree becomes a boundary after one faithfully flat étale ring map. -/
public theorem integral_locally_boundary (n : ℕ) (R : CommRingCat.{u})
    (z : (RigidValue.integral.obj R).X (n+1))
    (hz : (RigidValue.integral.obj R).d (n+1) (n+2) z = 0) :
    ∃ (S : CommRingCat.{u}) (f : R ⟶ S), f.hom.Etale ∧ f.hom.FaithfullyFlat ∧
      ∃ w, (RigidValue.integral.obj S).d n (n+1) w = (RigidValue.integral.map f).f (n+1) z :=
  boundary_eval _ _ (Big.evaluate_asFunctor _) n (integers.cocomplex_exactAt_succ n) R z hz

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An integral étale cohomology class of positive
degree on an affine scheme vanishes after one faithfully flat étale ring map. -/
public theorem integral_locally_zero (n : ℕ) (hn : 0 < n) (R : CommRingCat.{u})
    (x : (RigidValue.integral.obj R).homology n) :
    ∃ (S : CommRingCat.{u}) (f : R ⟶ S), f.hom.Etale ∧ f.hom.FaithfullyFlat ∧
      homologyMap (RigidValue.integral.map f) n x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
    ((RigidValue.integral.obj R).homologyπ (n+1))).mp inferInstance x
  obtain ⟨S, f, h₁, h₂, w, hw⟩ := integral_locally_boundary n R _
    (ArcRelative.closed _ (n+1) z)
  exact ⟨S, f, h₁, h₂, (ArcRelative.image_zero _ (n+1) z).mpr ⟨w, hw⟩⟩

end Boundary

end Masullo.Complete.BettiLattices.FormalGluing.Support
