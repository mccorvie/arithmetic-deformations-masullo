module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNatural
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Models
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Formal
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportPuncture
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Tests

/-!
# Generic étale restriction for formal affine maps

Complete, Theorem II.3.8.4.1, p. 211. For a formal arrow from the model of S to that
of R we get an algebra map from R into the completion of S. Its action on cochains
is followed by the inverse of pullback along completion.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open GenericNatural EtaleCoefficients
attribute [local instance] HasDerivedCategory.standard

universe u

section

private theorem complex_iso (q : ℕ) {A B : CommRingCat.{u}} (f : A ⟶ B)
    (hf : CompleteTests q f.hom) : IsIso ((Generic.complex q).map f) := by
  obtain ⟨e, he⟩ := hf.equiv
  have := LiftConstants.complete q B
  have h : Completed.adicHom f.hom (map_natCast f.hom q) = e.toRingHom :=
    (completion_tests q).ext (RingHom.ext fun x =>
      (Completed.adicHom_of f.hom (map_natCast f.hom q) x).trans (he x).symm)
  have hi : IsIso ((LiftConstants.completion q).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (show Function.Bijective (Completed.adicHom f.hom (map_natCast f.hom q)) from
        by rw [h]; exact e.bijective)
  obtain ⟨i⟩ := ArcSupport.natural.{u} q
  have hj : IsIso ((Big.punctured q).map f) := by
    rw [← isIso_comp_right_iff _ (i.hom.app B), i.hom.naturality, Functor.comp_map]
    infer_instance
  unfold Generic.complex Generic.cochains
  simp only [Functor.comp_map]
  infer_instance

end

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S T : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation "base" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "hat(" A ")" => AdicCompletion (Ideal.span {(((Subtype.val p) : ℕ) : A)}) A
local notation:max "η" A:arg => GenericNatural.fibre (Subtype.val p) (CommRingCat.of A)
local notation:max "et" A:arg r:arg => EtaleCoefficients.value (η A) ((Subtype.val p) ^ r)

variable (R) in
/-- The completion with its residue algebra structure. -/
@[expose] def completedAlgebra : CommAlgCat.{u} (base) :=
  CommAlgCat.of (base) hat(R)

variable (R) in
/-- The canonical map from the chosen algebraization to its completion. -/
@[expose] def intoCompletion : R ⟶ completedAlgebra R :=
  CommAlgCat.ofHom { algebraMap R hat(R) with commutes' := fun x => (IsScalarTower.algebraMap_apply (base) R hat(R) x).symm }

private theorem complete (A : CommAlgCat.{u} (base)) :
    IsAdicComplete (Ideal.span {(p.val : completedAlgebra A)}) (completedAlgebra A) :=
  LiftConstants.complete p.val A

/-- The map on rings obtained by testing the formal arrow on the complete target algebra. -/
def onRing (g : target P S ⟶ target P R) : R ⟶ completedAlgebra S :=
  (models_map_surjective (S := R) (complete S) ((models P).map (intoCompletion S).op ≫ g)).choose

theorem onRing_spec (g : target P S ⟶ target P R) :
    (models P).map (onRing g).op = (models P).map (intoCompletion S).op ≫ g :=
  (models_map_surjective (S := R) (complete S) ((models P).map (intoCompletion S).op ≫ g)).choose_spec

theorem onRing_algebra (f : R ⟶ S) :
    onRing ((models P).map f.op) = f ≫ intoCompletion S :=
  models_map_injective (complete S).toIsHausdorff
    ((onRing_spec _).trans ((models P).map_comp (intoCompletion S).op f.op).symm)

private theorem extend (g : target P T ⟶ target P S) :
    ∃ k : completedAlgebra S ⟶ completedAlgebra T, intoCompletion S ≫ k = onRing g := by
  have := complete T
  obtain ⟨k, hk, -⟩ := completion_tests p.val (completedAlgebra T) (onRing g).hom.toRingHom
  let l : completedAlgebra S ⟶ completedAlgebra T := CommAlgCat.ofHom
    { k with
      commutes' := fun x => (congrArg k (IsScalarTower.algebraMap_apply (base) S hat(S) x)).trans
        ((RingHom.congr_fun hk (algebraMap (base) S x)).trans ((onRing g).hom.commutes x)) }
  exact ⟨l, CommAlgCat.hom_ext (AlgHom.ext (RingHom.congr_fun hk))⟩

theorem onRing_comp (g : target P T ⟶ target P S) (f : target P S ⟶ target P R)
    (k : completedAlgebra S ⟶ completedAlgebra T) (hk : intoCompletion S ≫ k = onRing g) :
    onRing (g ≫ f) = onRing f ≫ k := by
  apply models_map_injective (complete T).toIsHausdorff
  have h : (models P).map k.op ≫ (models P).map (intoCompletion S).op =
      (models P).map (intoCompletion T).op ≫ g :=
    ((models P).map_comp _ _).symm.trans
      ((congrArg (fun t => (models P).map (Quiver.Hom.op t)) hk).trans (onRing_spec g))
  exact (onRing_spec _).trans ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ f) h.symm).trans ((assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (onRing_spec f).symm).trans ((models P).map_comp k.op (onRing f).op).symm))))

private theorem etale_iso (A : CommAlgCat.{u} (base)) (r : ℕ) :
    IsIso (etaleMap P.obj.prism (intoCompletion A) r) := by
  have := complex_iso p.val (CommRingCat.ofHom (intoCompletion A).hom.toRingHom)
    (completion_tests p.val)
  let e := asIso ((Generic.complex p.val).map
    (CommRingCat.ofHom (intoCompletion A).hom.toRingHom))
  let i := Generic.finiteIso p.val (p.val ^ r) (CommRingCat.of A)
  let j := Generic.finiteIso p.val (p.val ^ r) (CommRingCat.of (completedAlgebra A))
  exact (i.symm ≪≫ (FiniteFixed.derivedReduction (p.val ^ r)).mapIso
    (DerivedCategory.Q.mapIso e) ≪≫ j).isIso_hom

/-- Small étale pullback along a formal map, computed using big-site cochains. -/
def formalMap (g : target P S ⟶ target P R) (r : ℕ) : et R r ⟶ et S r :=
  have := etale_iso S r
  etaleMap P.obj.prism (onRing g) r ≫ inv (etaleMap P.obj.prism (intoCompletion S) r)

theorem formalMap_spec (g : target P S ⟶ target P R) (r : ℕ) :
    formalMap g r ≫ etaleMap P.obj.prism (intoCompletion S) r =
      etaleMap P.obj.prism (onRing g) r := by
  have := etale_iso S r
  rw [formalMap, assoc, IsIso.inv_hom_id, comp_id]

theorem formalMap_algebra (f : R ⟶ S) (r : ℕ) :
    formalMap ((models P).map f.op) r = etaleMap P.obj.prism f r := by
  have := etale_iso S r
  apply (cancel_mono (etaleMap P.obj.prism (intoCompletion S) r)).mp
  exact (formalMap_spec ((models P).map f.op) r).trans
    ((congrArg (fun a => etaleMap P.obj.prism a r) (onRing_algebra f)).trans
      (etaleMap_comp _ _ _ _))

theorem formalMap_id (r : ℕ) : formalMap (𝟙 (target P R)) r = 𝟙 _ := by
  have e : (models P).map (𝟙 R).op = 𝟙 (target P R) := (models P).map_id _
  exact (congrArg (fun g => formalMap g r) e.symm).trans
    ((formalMap_algebra (𝟙 R) r).trans (etaleMap_id _ r))

theorem formalMap_comp (g : target P T ⟶ target P S) (f : target P S ⟶ target P R) (r : ℕ) :
    formalMap (g ≫ f) r = formalMap f r ≫ formalMap g r := by
  obtain ⟨k, hk⟩ := extend g
  have := etale_iso T r
  apply (cancel_mono (etaleMap P.obj.prism (intoCompletion T) r)).mp
  rw [assoc, formalMap_spec, formalMap_spec, onRing_comp g f k hk, ← hk, etaleMap_comp,
    etaleMap_comp, ← assoc, formalMap_spec]

theorem formalMap_one (g : target P S ⟶ target P R) (r : ℕ) :
    etaleOne P.obj.prism R r ≫ formalMap g r = etaleOne P.obj.prism S r := by
  have := etale_iso S r
  apply (cancel_mono (etaleMap P.obj.prism (intoCompletion S) r)).mp
  rw [assoc, formalMap_spec, etaleMap_one, etaleMap_one]

theorem formalMap_transition (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (g : target P S ⟶ target P R)
    {s r : ℕ} (h : r ≤ s) :
    transitionMap (η R) p.val h ≫ formalMap g r = formalMap g s ≫ transitionMap (η S) p.val h := by
  have := etale_iso S r
  apply (cancel_mono (etaleMap P.obj.prism (intoCompletion S) r)).mp
  rw [assoc, formalMap_spec, etaleMap_transition _ hp.bijective, assoc,
    etaleMap_transition _ hp.bijective, ← assoc, formalMap_spec]

section Ring

variable {A : CommAlgCat.{u} P.obj.carrier}

/-- Extend the marking uniquely, then restrict along exactly the map used for étale pullback. -/
theorem pullMark_onRing (g : target P S ⟶ target P R) (Z : RelativeMark p S A) :
    ∃! k : completedAlgebra S →+* (A ⧸ P.obj.prism.ideal.map (algebraMap P.obj.carrier A)),
      k.comp (intoCompletion S).hom.toRingHom = Z.mark ∧
      k.comp (onRing g).hom.toRingHom = (pullMark g Z).mark := by
  have hc : IsAdicComplete (Ideal.span {(p.val : A ⧸
      P.obj.prism.ideal.map (algebraMap P.obj.carrier A))})
      (A ⧸ P.obj.prism.ideal.map (algebraMap P.obj.carrier A)) :=
    BoundedPoints.residueRing_complete (testOf P Z)
  obtain ⟨k, hk, huniq⟩ := completion_tests p.val _ Z.mark
  refine ⟨k, ⟨hk, ?_⟩, fun l hl => huniq l hl.1⟩
  let Y : RelativeMark p (completedAlgebra S) A :=
    { Z with
      mark := k
      over_base := fun x =>
        (congrArg k ((intoCompletion S).hom.commutes (Ideal.Quotient.mk _ x)).symm).trans
          ((RingHom.congr_fun hk _).trans (Z.over_base x)) }
  let l := (models P).map (intoCompletion S).op
  have he := (pullMark_algebra (intoCompletion S) l (models_map_fst _) Y).trans hk
  have hz : pointOf P (pullMark l Y) = pointOf P Z := by
    apply BoundedPoints.mark_point_ext P
    apply RingHom.ext
    intro x
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (Z.mark x)
    exact (BoundedPoints.markHom_pointOf P _ ((RingHom.congr_fun he x).trans hz.symm)).trans
      (BoundedPoints.markHom_pointOf P Z hz.symm).symm
  have e := pullMark_algebra (onRing g) ((models P).map (onRing g).op) (models_map_fst _) Y
  erw [onRing_spec g, pullMark_comp l g] at e
  exact e.symm.trans (congrArg (fun t => BoundedPoints.markHom P R
    ((pointMap g).app (testOf P Z) t)) hz)

end Ring

end Masullo.Foundations.PrismaticSite.NearbyAssembly
