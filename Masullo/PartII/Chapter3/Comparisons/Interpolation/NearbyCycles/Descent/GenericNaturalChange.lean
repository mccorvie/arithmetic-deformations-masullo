module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNaturalSections

/-! Complete II.3.8.4.1, p. 211. Change a marking by precomposition.
All resolutions give the same restriction after reduction. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural

open CategoryTheory Limits Opposite HomologicalComplex Reflection LiftConstants
open TauCeti (Prism DeltaRing)
open PrimeComparison PrimeComparison.FiniteFixed
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
universe u

local notation "N" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ

open DerivedCategory

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive] (K : CochainComplex.Plus C)

private theorem derive_iso [∀ i, Injective (K.obj.X i)] : IsIso (GenericUnit.derive G K) := by
  obtain ⟨j, hj⟩ := K.property
  let L : CochainComplex (InjectiveObject C) ℤ :=
    HomologicalComplex.liftObjectProperty _ K.obj inferInstance
  have hL : L.IsStrictlyGE j := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    exact hj
  let M : CochainComplex.Plus (InjectiveObject C) := ⟨L, j, hL⟩
  have : IsIso (G.rightDerivedFunctorPlusUnit.app K) :=
    inferInstanceAs (IsIso (G.rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι C).mapCochainComplexPlus.obj M)))
  unfold GenericUnit.derive
  infer_instance

variable {K} {I : CochainComplex.Plus C}
local notation "R" => DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

private theorem derive_natural (t : K ⟶ I) :
    Q.map ((G.mapHomologicalComplex Z).map t.hom) ≫ GenericUnit.derive G I =
      GenericUnit.derive G K ≫ (R).map t := by
  have h := congrArg DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.naturality t)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private theorem derived_iso (t : K ⟶ I) (ht : QuasiIso t.hom) : IsIso ((R).map t) := by
  have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map t)) :=
    (isIso_Q_map_iff_quasiIso C _).mpr ht
  have : IsIso (DerivedCategory.Plus.Q.map t) :=
    isIso_of_fully_faithful DerivedCategory.Plus.ι _
  exact inferInstanceAs (IsIso
    ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map (DerivedCategory.Plus.Q.map t)))

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {B C D : CommAlgCat.{u} (T ⧸ P.ideal)}

variable {I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ}
local notation "X" => CommRingCat.of B
local notation "Y" => CommRingCat.of C
local notation "Γ" => ResidueFibre.sections p B

/-- Precompose the residue point of a perfect test, leaving its prism unchanged. -/
@[expose] def remark (f : B ⟶ C) (U : (tests p C).FullSubcategory) :
    (tests p B).FullSubcategory :=
  let M := U.obj.point
  ⟨⟨U.obj.ring, ⟨M.delta, M.prism, M.bounded, M.ideal_eq, M.delta_base,
    M.mark.comp f.hom.toRingHom, fun t ↦ by
      change M.mark (f.hom _) = _
      rw [f.hom.commutes, M.over_base]⟩⟩, U.property⟩

/-- Restrict compatible families of sections to tests marked by C. -/
def changeFamilies (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) (f : B ⟶ C) :
    ((Γ).mapHomologicalComplex Z).obj (onMarked P B hp I).obj ⟶
      ((ResidueFibre.sections p C).mapHomologicalComplex Z).obj (onMarked P C hp I).obj :=
  have := families_iso P B hp I
  inv (families P B hp I) ≫
    extendMap ((ArcResolution.sections I).map (CommRingCat.ofHom f.hom.toRingHom)) N ≫
    families P C hp I

theorem changeFamilies_pi (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (I : CochainComplex (Sheaf (topology.{u} p.val) AddCommGrpCat.{u+1}) ℕ) (f : B ⟶ C)
    (i : ℤ) (U : (tests p C).FullSubcategory) :
    (changeFamilies P hp I f).f i ≫ limit.π ((onMarked P C hp I).obj.X i).obj (op (op U)) =
      limit.π ((onMarked P B hp I).obj.X i).obj (op (op (remark P f U))) := by
  have := families_iso P B hp I
  let F := (arcTerms I).X i
  have hi : IsIso ((families P B hp I).f i) := family_iso P B hp F
  apply (cancel_epi ((families P B hp I).f i)).mp
  erw [← Category.assoc, ← comp_f, changeFamilies, IsIso.hom_inv_id_assoc,
    comp_f, Category.assoc, family_pi P C hp F, family_pi P B hp F]
  change F.obj.map (CommRingCat.ofHom f.hom.toRingHom).op.op ≫ F.obj.map _ = _
  rw [← Functor.map_comp]
  rfl

variable [∀ n, Injective (I.X n)]

/-- The integral identification of arc sections with the generic object on the marked site. -/
def arcIso (B : CommAlgCat.{u} (T ⧸ P.ideal))
    (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    Q.obj (((ArcResolution.sections I).obj (CommRingCat.of B)).extend N) ≅
      GenericZero.sections p B := by
  have h (i : ℤ) := onMarked_injective P B (I := I) hp i
  have := derive_iso (ResidueFibre.sections p B) (onMarked P B hp I)
  have := families_iso P B hp I
  have k : IsIso ((ResidueFibre.derivedSections p B).map (replace P B hp t)) :=
    derived_iso (ResidueFibre.sections p B) _ (replace_quasi P B hp t ht)
  exact Q.mapIso (asIso (families P B hp I)) ≪≫
    asIso (GenericUnit.derive (ResidueFibre.sections p B) (onMarked P B hp I)) ≪≫
    (asIso ((ResidueFibre.derivedSections p B).map (replace P B hp t))).symm

theorem recovery_arcIso (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) :
    Q.map (extendMap ((ArcResolution.recovery t).app X) N) ≫ (arcIso P B hp t ht).hom =
      GenericUnit.comparison p B := by
  have k : IsIso ((ResidueFibre.derivedSections p B).map (replace P B hp t)) :=
    derived_iso (Γ) _ (replace_quasi P B hp t ht)
  apply (cancel_mono ((ResidueFibre.derivedSections p B).map (replace P B hp t))).mp
  erw [arcIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, asIso_hom,
    Iso.symm_hom, asIso_inv]
  erw [Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  erw [← Category.assoc, ← Functor.map_comp, ← resolved_eq, GenericUnit.resolved,
    Functor.map_comp, Category.assoc, derive_natural]
  exact (Category.assoc _ _ _).symm

/-- Restriction on integral affine cochains. -/
@[expose] def affineMap (f : B ⟶ C) :
    Q.obj (GenericUnit.affine p B) ⟶ Q.obj (GenericUnit.affine p C) :=
  Q.map ((Generic.complex p.val).map (CommRingCat.ofHom f.hom.toRingHom))

/-- Change of markings computed on one resolution, before coefficient reduction. -/
@[expose] def change (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) (f : B ⟶ C) :
    GenericZero.sections p B ⟶ GenericZero.sections p C :=
  (arcIso P B hp t ht).inv ≫
    Q.map (extendMap ((ArcResolution.sections I).map (CommRingCat.ofHom f.hom.toRingHom)) N) ≫
    (arcIso P C hp t ht).hom

/-- In coordinates given by the compatible families the integral map really is
restriction along precomposition of markings, as computed in `changeFamilies_pi`. -/
theorem change_on_families (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) (f : B ⟶ C) :
    let j := fun A : CommAlgCat.{u} (T ⧸ P.ideal) ↦
      have := families_iso P A hp I
      (Q.mapIso (asIso (families P A hp I))).symm ≪≫ arcIso P A hp t ht
    (j B).hom ≫ change P hp t ht f = Q.map (changeFamilies P hp I f) ≫ (j C).hom := by
  intro j
  have := families_iso P B hp I
  have := families_iso P C hp I
  change (Q.map (inv (families P B hp I)) ≫ _) ≫ _ =
    _ ≫ Q.map (inv (families P C hp I)) ≫ _
  erw [change, Category.assoc, Iso.hom_inv_id_assoc, changeFamilies,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc (Q.map (families P C hp I)), ← Functor.map_comp,
    IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The integral comparison is natural for every algebra homomorphism. -/
theorem natural (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t) (f : B ⟶ C) :
    affineMap P f ≫ GenericUnit.comparison p C =
      GenericUnit.comparison p B ≫ change P hp t ht f := by
  let g := CommRingCat.ofHom f.hom.toRingHom
  have h := congrArg (fun k ↦ extendMap k N) ((ArcResolution.recovery t).naturality g)
  simp only [extendMap_comp] at h
  erw [← recovery_arcIso P (B := C) hp t ht, ← recovery_arcIso P (B := B) hp t ht,
    change, Category.assoc (Q.map (extendMap ((ArcResolution.recovery t).app X) N)),
    Iso.hom_inv_id_assoc, ← Category.assoc (affineMap P f), affineMap,
    ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  rfl

theorem affineMap_id : affineMap P (𝟙 B) = 𝟙 _ := by
  change Q.map ((Generic.complex p.val).map (𝟙 X)) = _
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem affineMap_comp (f : B ⟶ C) (g : C ⟶ D) :
    affineMap P (f ≫ g) = affineMap P f ≫ affineMap P g := by
  change Q.map ((Generic.complex p.val).map
    (CommRingCat.ofHom f.hom.toRingHom ≫ CommRingCat.ofHom g.hom.toRingHom)) = _
  erw [Functor.map_comp, Functor.map_comp]
  rfl

section

/-- The arc comparison is given by the family map, derived unit and inverse replacement. -/
theorem arcIso_hom (hp : Function.Bijective (DeltaRing.frobenius p.val T))
    (t : ArcResolution.sheaves p.val ⟶ I) (ht : QuasiIso t)
    (h : IsIso ((ResidueFibre.derivedSections p B).map (replace P B hp t))) :
    (arcIso P B hp t ht).hom =
      Q.map (families P B hp I) ≫ GenericUnit.derive (Γ) (onMarked P B hp I) ≫
        inv (I := h) ((ResidueFibre.derivedSections p B).map (replace P B hp t)) := by rfl

end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.GenericNatural
