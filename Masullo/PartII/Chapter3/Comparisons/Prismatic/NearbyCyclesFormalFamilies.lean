module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly_Constants
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportPuncture

/-!
# Generic sections along a formal arrow

Complete, Theorem II.3.8.4.1, p. 211. A formal arrow changes the marking of each
perfect test while preserving its residue ring. Restrict compatible families on
one arc resolution and compare with étale pullback through the completed algebra.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open GenericNatural LiftConstants Reflection DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation "Z" => ComplexShape.up ℤ
local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)
local notation:max "res" A:arg h:arg K:arg => onMarked P.obj.prism A (DeltaRing.IsPerfect.bijective h) K
local notation:max "Γ" A:arg => ResidueFibre.sections p A

section Families

variable (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ)

/-- Restrict the compatible families degree by degree along the map of perfect tests. -/
@[expose] def formalFamilies (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) :
    ((Γ R).mapHomologicalComplex Z).obj (res R hp I).obj ⟶
      ((Γ S).mapHomologicalComplex Z).obj (res S hp I).obj where
  f i := limit.pre ((res R hp I).obj.X i).obj (pullPerfect g).op.op
  comm' i j _ := (limit.map_pre ((res R hp I).obj.d i j).hom (pullPerfect g).op.op).symm

/-- At every perfect test the map reads the component with pulled back marking. -/
theorem formalFamilies_pi (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (i : ℤ) (X : (tests p S).FullSubcategory) :
    (formalFamilies I hp g).f i ≫ limit.π ((res S hp I).obj.X i).obj (op (op X)) =
      limit.π ((res R hp I).obj.X i).obj (op (op ((pullPerfect g).obj X))) :=
  limit.pre_π _ (pullPerfect g).op.op (op (op X))

section

private theorem mark_completion (g : target P S ⟶ target P R)
    (X : (tests p (completedAlgebra S)).FullSubcategory) :
    ((pullPerfect g).obj (remark P.obj.prism (intoCompletion S) X)).obj.point.mark =
      (remark P.obj.prism (onRing g) X).obj.point.mark := by
  let A := X.obj.ring
  have hc : IsAdicComplete (Ideal.span {(p.val : A ⧸
      P.obj.prism.ideal.map (algebraMap P.obj.carrier A))})
      (A ⧸ P.obj.prism.ideal.map (algebraMap P.obj.carrier A)) :=
    BoundedPoints.residueRing_complete (testOf P X.obj.point)
  obtain ⟨k, ⟨hk, hg⟩, _⟩ :=
    pullMark_onRing g (remark P.obj.prism (intoCompletion S) X).obj.point
  have he : k = X.obj.point.mark :=
    (completion_tests (R := S) p.val).ext
      (D := A ⧸ P.obj.prism.ideal.map (algebraMap P.obj.carrier A)) hk
  exact hg.symm.trans (congrArg (fun l => l.comp (onRing g).hom.toRingHom) he)

end

/-- After restriction to tests marked by the completed algebra the two maps of
complexes coincide, before any localization or change of coefficients. -/
theorem formalFamilies_completion (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) :
    formalFamilies I hp g ≫ changeFamilies P.obj.prism hp.bijective I (intoCompletion S) =
      changeFamilies P.obj.prism hp.bijective I (onRing g) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply limit.hom_ext
  intro Y
  let X := Y.unop.unop
  change _ ≫ limit.π _ (op (op X)) = _ ≫ limit.π _ (op (op X))
  let U := remark P.obj.prism (intoCompletion S) X
  let V := remark P.obj.prism (onRing g) X
  refine (assoc _ _ _).trans ?_
  refine (congrArg ((formalFamilies I hp g).f i ≫ ·)
    (changeFamilies_pi P.obj.prism hp.bijective I (intoCompletion S) i X)).trans ?_
  refine (formalFamilies_pi I hp g i U).trans (Eq.trans ?_
    (changeFamilies_pi P.obj.prism hp.bijective I (onRing g) i X).symm)
  let F := (arcTerms I).X i
  have := family_iso P.obj.prism R hp.bijective F
  apply (cancel_epi (family P.obj.prism R hp.bijective F)).mp
  refine (family_pi P.obj.prism R hp.bijective F (op (op ((pullPerfect g).obj U)))).trans
    (Eq.trans ?_ (family_pi P.obj.prism R hp.bijective F (op (op V))).symm)
  exact congrArg (fun l => F.obj.map (CommRingCat.ofHom l).op.op) (mark_completion g X)

end Families

section Completion

open EtaleCoefficients

private theorem completion_complex_iso (q : ℕ) {A B : CommRingCat.{u}} (f : A ⟶ B)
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

private theorem completion_etale_iso (A : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (r : ℕ) :
    IsIso (etaleMap P.obj.prism (intoCompletion A) r) := by
  have := completion_complex_iso p.val (CommRingCat.ofHom (intoCompletion A).hom.toRingHom)
    (completion_tests p.val)
  let e := asIso ((Generic.complex p.val).map
    (CommRingCat.ofHom (intoCompletion A).hom.toRingHom))
  let i := Generic.finiteIso p.val (p.val ^ r) (CommRingCat.of A)
  let j := Generic.finiteIso p.val (p.val ^ r) (CommRingCat.of (completedAlgebra A))
  exact (i.symm ≪≫ (FiniteFixed.derivedReduction (p.val ^ r)).mapIso
    (DerivedCategory.Q.mapIso e) ≪≫ j).isIso_hom

end Completion

section Finite

local notation:max "cmp" A:arg h:arg r:arg =>
  etaleComparison P.obj.prism A (DeltaRing.IsPerfect.bijective h) r

/-- The finite map of generic sections in the coordinates of the étale comparison. -/
@[expose] def formalGeneric (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (r : ℕ) :
    (red r).obj (GenericZero.sections p R) ⟶ (red r).obj (GenericZero.sections p S) :=
  (cmp R hp r).inv ≫ formalMap g r ≫ (cmp S hp r).hom

private theorem generic_completion_iso (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)) (r : ℕ) :
    IsIso (restriction P.obj.prism hp.bijective (intoCompletion S) r) := by
  have := completion_etale_iso S r
  rw [← isIso_comp_left_iff (cmp S hp r).hom, ← etaleComparison_natural]
  infer_instance

/-- Completion determines the map on finite generic sections. -/
theorem formalGeneric_completion (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (r : ℕ) :
    formalGeneric hp g r ≫ restriction P.obj.prism hp.bijective (intoCompletion S) r =
      restriction P.obj.prism hp.bijective (onRing g) r := by
  rw [formalGeneric, assoc, assoc, ← etaleComparison_natural, ← assoc (formalMap g r),
    formalMap_spec, etaleComparison_natural, Iso.inv_hom_id_assoc]

/-- The formal action on constants intertwines the original lifts into generic sections. -/
theorem formalConstants_lift (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (r : ℕ) :
    formalConstants o hp g r ≫ (red r).map (GenericZero.lift o.ideal_eq) =
      (red r).map (GenericZero.lift o.ideal_eq) ≫ formalGeneric hp g r := by
  have h := congrArg (· ≫ (cmp S hp r).hom) (formalConstants_spec o hp g r).symm
  simpa only [constantsIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, assoc,
    Iso.inv_hom_id, comp_id, formalGeneric] using h

variable {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}
    [∀ n, Injective (I.X n)]

/-- Identify compatible families with generic derived sections using the same
arc resolution at both ends of a formal map. -/
@[expose] def familiesIso (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    Q.obj (((Γ R).mapHomologicalComplex Z).obj (res R hp I).obj) ≅ GenericZero.sections p R :=
  have := families_iso P.obj.prism R hp.bijective I
  (Q.mapIso (asIso (families P.obj.prism R hp.bijective I))).symm ≪≫
    arcIso P.obj.prism R hp.bijective t ht

private theorem familiesIso_restriction (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) (f : R ⟶ S) (r : ℕ) :
    (red r).map (familiesIso R hp t ht).hom ≫ restriction P.obj.prism hp.bijective f r =
      (red r).map (Q.map (changeFamilies P.obj.prism hp.bijective I f)) ≫
        (red r).map (familiesIso S hp t ht).hom := by
  rw [← change_reduction P.obj.prism hp.bijective t ht, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (red r).map (change_on_families P.obj.prism hp.bijective t ht f)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The finite étale map for any
formal arrow is the reduction of literal restriction of compatible families. -/
theorem formalGeneric_families (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t)
    (g : target P S ⟶ target P R) (r : ℕ) :
    (red r).map (familiesIso R hp t ht).hom ≫ formalGeneric hp g r =
      (red r).map (Q.map (formalFamilies I hp g)) ≫ (red r).map (familiesIso S hp t ht).hom := by
  have := generic_completion_iso hp S r
  apply (cancel_mono (restriction P.obj.prism hp.bijective (intoCompletion S) r)).mp
  rw [assoc, formalGeneric_completion, familiesIso_restriction, assoc,
    familiesIso_restriction, ← assoc, ← (red r).map_comp (Q.map (formalFamilies I hp g)) _,
    ← Q.map_comp, formalFamilies_completion]

end Finite

section Presheaves

local notation:max "pre" g:arg =>
  Functor.obj (Functor.whiskeringLeft _ _ AddCommGrpCat) (Functor.op (Functor.op (pullPerfect g)))
local notation:max "J" A:arg => LiftConstants.testTopology p A
local notation:max "under" A:arg => sheafToPresheaf (J A) AddCommGrpCat

/-- The entire generic presheaf complex restricts literally, including its differentials. -/
theorem formalPresheaves (g : target P S ⟶ target P R) :
    ((pre g).mapHomologicalComplex Z).obj (GenericZero.presheaves p R) =
      GenericZero.presheaves p S := rfl

variable {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}

/-- The underlying presheaf complex of the same resolution also restricts literally. -/
theorem formalOnMarked (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R)
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) :
    ((pre g).mapHomologicalComplex Z).obj
        (((under R).mapHomologicalComplex Z).obj (res R hp I).obj) =
      ((under S).mapHomologicalComplex Z).obj (res S hp I).obj := rfl

/-- Even before taking compatible families, the resolution maps agree under
the sheafification units. Both evaluate to recovery on the same residue ring. -/
theorem formalReplace_unit (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (t : ArcResolution.sheaves p.val ⟶ I) :
    ((pre g).mapHomologicalComplex Z).map (GenericUnit.unit (replace P.obj.prism R hp.bijective t)) =
      GenericUnit.unit (replace P.obj.prism S hp.bijective t) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply NatTrans.ext
  funext Y
  exact (replace_app P.obj.prism R hp.bijective t i ((pullPerfect g).obj Y.unop.unop)).trans
    (replace_app P.obj.prism S hp.bijective t i Y.unop.unop).symm

section

private def fromArc (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (F : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :
    sheafify (J R) ((MarkedCover.pre P.obj.prism R).obj F) ≅
      (MarkedCover.pre P.obj.prism R).obj (sheafify (topology p.val) F) := by
  let L := topology.{u} p.val
  let K := J R
  let W := MarkedCover.pre P.obj.prism R
  let a := toSheafify L F
  have ha : IsIso ((presheafToSheaf L _).map a) :=
    inferInstanceAs (IsIso ((presheafToSheaf L _).map
      ((sheafificationAdjunction L AddCommGrpCat.{u+1}).unit.app F)))
  let e := MarkedCover.pullIso P.obj.prism R hp.bijective
  have h : IsIso ((presheafToSheaf K _).map (W.map a)) := by
    apply (isIso_comp_right_iff _ (e.hom.app (sheafify L F))).mp
    erw [e.hom.naturality a, Functor.comp_map]
    exact (e.app F ≪≫ (MarkedCover.pull P.obj.prism R hp.bijective).mapIso
      (asIso ((presheafToSheaf L _).map a))).isIso_hom
  have hs : Presheaf.IsSheaf K (W.obj (sheafify L F)) :=
    ((MarkedCover.pull P.obj.prism R hp.bijective).obj ((presheafToSheaf L _).obj F)).property
  exact (sheafToPresheaf K _).mapIso (asIso ((presheafToSheaf K _).map (W.map a))) ≪≫
    (isoSheafify K hs).symm

private theorem fromArc_unit (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (F : CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) :
    toSheafify (J R) ((MarkedCover.pre P.obj.prism R).obj F) ≫ (fromArc R hp F).hom =
      (MarkedCover.pre P.obj.prism R).map (toSheafify (topology p.val) F) := by
  let W := MarkedCover.pre P.obj.prism R
  let a := toSheafify (topology p.val) F
  have hs : Presheaf.IsSheaf (J R) (W.obj (sheafify (topology p.val) F)) :=
    ((MarkedCover.pull P.obj.prism R hp.bijective).obj
      ((presheafToSheaf (topology p.val) _).obj F)).property
  change _ ≫ sheafifyMap (J R) (W.map a) ≫ (isoSheafify (J R) hs).inv = _
  rw [← assoc, ← toSheafify_naturality, assoc]
  exact (congrArg (W.map a ≫ ·) (isoSheafify (J R) hs).hom_inv_id).trans (comp_id _)

private def modelTerm (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (i : ℤ) :
    sheafify (J S) ((GenericZero.presheaves p S).X i) ≅
      (pre g).obj (sheafify (J R) ((GenericZero.presheaves p R).X i)) :=
  let F := (GenericZero.collect (unopUnop _ ⋙ Generic.cochains.{u} p.val)).X i
  fromArc S hp F ≪≫ (pre g).mapIso (fromArc R hp F).symm

private theorem modelTerm_unit (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (i : ℤ) :
    toSheafify (J S) ((GenericZero.presheaves p S).X i) ≫ (modelTerm hp g i).hom =
      (pre g).map (toSheafify (J R) ((GenericZero.presheaves p R).X i)) := by
  let F := (GenericZero.collect (unopUnop _ ⋙ Generic.cochains.{u} p.val)).X i
  change toSheafify (J S) ((MarkedCover.pre P.obj.prism S).obj F) ≫
    (fromArc S hp F).hom ≫ ((pre g).mapIso (fromArc R hp F)).inv =
      (pre g).map (toSheafify (J R) ((MarkedCover.pre P.obj.prism R).obj F))
  erw [← assoc, Iso.comp_inv_eq, Functor.mapIso_hom, ← Functor.map_comp]
  exact (fromArc_unit S hp F).trans (congrArg (pre g).map (fromArc_unit R hp F).symm)

private theorem modelTerm_comm (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (i j : ℤ) :
    (modelTerm hp g i).hom ≫ (pre g).map (sheafifyMap (J R) ((GenericZero.presheaves p R).d i j)) =
      sheafifyMap (J S) ((GenericZero.presheaves p S).d i j) ≫ (modelTerm hp g j).hom := by
  apply sheafify_hom_ext (J S) _ _
    ((Presheaf.isSheaf_of_iso_iff (modelTerm hp g j)).mp
      ((GenericZero.model p S).obj.X j).property)
  erw [← assoc, modelTerm_unit, ← Functor.map_comp, ← toSheafify_naturality,
    Functor.map_comp, ← assoc, ← toSheafify_naturality, assoc, modelTerm_unit]
  rfl

end

/-- The target sheafified generic model identifies with the restriction of the
source model. The map is characterized by the sheafification units below. -/
def formalGenericModelIso (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) :
    ((under S).mapHomologicalComplex Z).obj (GenericZero.model p S).obj ≅
      ((pre g).mapHomologicalComplex Z).obj
        (((under R).mapHomologicalComplex Z).obj (GenericZero.model p R).obj) :=
  HomologicalComplex.Hom.isoOfComponents (modelTerm hp g) (fun i j _ => modelTerm_comm hp g i j)

/-- The comparison of models lies over the literal identification of presheaves. -/
theorem formalGenericModelIso_unit (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (i : ℤ) :
    toSheafify (J S) ((GenericZero.presheaves p S).X i) ≫ (formalGenericModelIso hp g).hom.f i =
      (pre g).map (toSheafify (J R) ((GenericZero.presheaves p R).X i)) :=
  modelTerm_unit hp g i

/-- The component in each degree is the unique lift of the restricted unit.
This also identifies any comparison built by restricting sheaves. -/
theorem formalGenericModelIso_apply (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (i : ℤ)
    (f : sheafify (J S) ((GenericZero.presheaves p S).X i) ⟶
      (pre g).obj (sheafify (J R) ((GenericZero.presheaves p R).X i))) :
    f = (formalGenericModelIso hp g).hom.f i ↔
      toSheafify (J S) ((GenericZero.presheaves p S).X i) ≫ f =
        (pre g).map (toSheafify (J R) ((GenericZero.presheaves p R).X i)) := by
  rw [← formalGenericModelIso_unit hp g i]
  exact ⟨fun h => congrArg (_ ≫ ·) h, sheafify_hom_ext (J S) _ _
    ((Presheaf.isSheaf_of_iso_iff (modelTerm hp g i)).mp
      ((GenericZero.model p S).obj.X i).property)⟩

/-- Restricting the replacement on the source model gives the replacement on
the target model, as maps of complexes of presheaves. -/
theorem formalReplace (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (g : target P S ⟶ target P R) (t : ArcResolution.sheaves p.val ⟶ I) :
    (formalGenericModelIso hp g).hom ≫ ((pre g).mapHomologicalComplex Z).map
        (((under R).mapHomologicalComplex Z).map (replace P.obj.prism R hp.bijective t).hom) =
      ((under S).mapHomologicalComplex Z).map (replace P.obj.prism S hp.bijective t).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply sheafify_hom_ext (J S) _ _ ((res S hp I).obj.X i).property
  change toSheafify (J S) _ ≫ (formalGenericModelIso hp g).hom.f i ≫
    (pre g).map (((replace P.obj.prism R hp.bijective t).hom.f i).hom) = _
  erw [← assoc, formalGenericModelIso_unit, ← Functor.map_comp]
  exact congrArg (fun f => f.f i) (formalReplace_unit hp g t)

end Presheaves

end Masullo.Foundations.PrismaticSite.NearbyAssembly
