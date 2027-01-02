module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Affine
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Coefficients

/-!
# The functorial affine formula

Complete, Theorem II.3.8.4.1, p. 211. On an affine chart we compare the value of the sheaf-level
fixed points with the finite fixed points of the Laurent Čech–Alexander complex by an explicit roof.
The comparison commutes with every map of affine charts over `X` and with the reduction of the
coefficients. This refines `nonempty_affine_value`, which only gives the existence of an isomorphism
on each chart.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CategoryTheory.Limits Simplicial Opposite TauCeti AlgebraicTopology
open HomologicalComplex NearbyCech NearbyRoof
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u v

section Mapped

variable {B : Type*} [Category* B] [Abelian B] (F : B ⥤ AddCommGrpCat.{v}) [F.Additive]

/-- An additive functor applied to the alternating complex of a cosimplicial object. -/
@[expose] def mappedCochains (Y : CosimplicialObject B) :
    (F.mapHomologicalComplex (.up ℤ)).obj
        (((alternatingCofaceMapComplex B).obj Y).extend embeddingUpNat) ≅
      ((alternatingCofaceMapComplex _).obj (((CosimplicialObject.whiskering _ _).obj F).obj Y)).extend
        embeddingUpNat :=
  (mapHomologicalComplexExtendIso F _ embeddingUpNat).symm ≪≫
    (embeddingUpNat.extendFunctor _).mapIso
      ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).app Y)

theorem mappedCochains_naturality {Y Z : CosimplicialObject B} (f : Y ⟶ Z) :
    (F.mapHomologicalComplex (.up ℤ)).map
        (extendMap ((alternatingCofaceMapComplex B).map f) embeddingUpNat) ≫ (mappedCochains F Z).hom =
      (mappedCochains F Y).hom ≫ extendMap ((alternatingCofaceMapComplex _).map
        (((CosimplicialObject.whiskering _ _).obj F).map f)) embeddingUpNat := by
  have h₁ := mapHomologicalComplexExtendIso_inv_naturality F _ ((alternatingCofaceMapComplex B).map f)
    embeddingUpNat
  have h₂ := congrArg (embeddingUpNat.extendFunctor _).map
    ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso F).hom.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h₂
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

end Mapped

section Fibres

variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C] (F : B ⥤ C) [F.Additive]
  {K K' : CochainComplex B ℤ} {φ : K ⟶ K} {φ' : K' ⟶ K'} {L L' : CochainComplex C ℤ}
  {ψ : L ⟶ L} {ψ' : L' ⟶ L'}

theorem mapped_square (c : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ c = c ≫ ψ) :
    (F.mapHomologicalComplex (.up ℤ)).map (𝟙 K - φ) ≫ c = c ≫ (𝟙 L - ψ) := by
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, h]

theorem one_sub_square (a : K ⟶ K') (h : φ ≫ a = a ≫ φ') : (𝟙 K - φ) ≫ a = a ≫ (𝟙 K' - φ') := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, h]

/-- The map of finite fixed points given by an equivariant map from the image of a complex. -/
@[expose] def mappedFibre (c : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ c = c ≫ ψ) (m : ℕ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (finiteFibre m (𝟙 K - φ)) ⟶ finiteFibre m (𝟙 L - ψ) :=
  (fibreValue F m _).hom ≫ fibreSquare m c c (mapped_square F c h)

theorem quasiIso_mappedFibre (c : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ c = c ≫ ψ) (m : ℕ)
    (hc : QuasiIso (reduceMap m c)) : QuasiIso (mappedFibre F c h m) :=
  quasiIso_comp (hφ := inferInstance)
    (hφ' := quasiIso_fibreSquare_of_reduce m c c (mapped_square F c h) hc hc)

theorem mappedFibre_square (c : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ c = c ≫ ψ)
    (c' : (F.mapHomologicalComplex (.up ℤ)).obj K' ⟶ L')
    (h' : (F.mapHomologicalComplex (.up ℤ)).map φ' ≫ c' = c' ≫ ψ') (a : K ⟶ K')
    (ha : (𝟙 K - φ) ≫ a = a ≫ (𝟙 K' - φ')) (b : L ⟶ L') (hb : (𝟙 L - ψ) ≫ b = b ≫ (𝟙 L' - ψ'))
    (e : (F.mapHomologicalComplex (.up ℤ)).map a ≫ c' = c ≫ b) (m : ℕ) :
    (F.mapHomologicalComplex (.up ℤ)).map (fibreSquare m a a ha) ≫ mappedFibre F c' h' m =
      mappedFibre F c h m ≫ fibreSquare m b b hb := by
  have hs : (F.mapHomologicalComplex (.up ℤ)).map (𝟙 K - φ) ≫ (F.mapHomologicalComplex (.up ℤ)).map a =
      (F.mapHomologicalComplex (.up ℤ)).map a ≫ (F.mapHomologicalComplex (.up ℤ)).map (𝟙 K' - φ') := by
    rw [← Functor.map_comp, ha, Functor.map_comp]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibreValue_square F m a a ha hs)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact fibreSquare_comm m hs (mapped_square F c' h') (mapped_square F c h) hb e e

theorem mappedFibre_step (c : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L)
    (h : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ c = c ≫ ψ) (q n m : ℕ) (hm : n = m * q) :
    (F.mapHomologicalComplex (.up ℤ)).map (fibreStep q n m hm _) ≫ mappedFibre F c h m =
      mappedFibre F c h n ≫ fibreStep q n m hm _ := by
  subst hm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibreValue_step F q m _)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact (fibreSquare_step q m c c (mapped_square F c h)).symm

end Fibres

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}

section Chart

variable {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (x : target P R ⟶ X)
  {D : RelativeCech p R} {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen)

/-- The finite fixed points of the affine formula modulo `pʳ`. -/
@[expose] def affineFibre (r : ℕ+) : CochainComplex AddCommGrpCat.{u} ℤ :=
  finiteFibre (p.val ^ r.val) (𝟙 _ - affineLaurentFrobenius E)

/-- The complex `affineFibre` is the complex of finite fixed points of the affine formula. -/
theorem affineFibre_eq (r : ℕ+) : affineFibre E r =
    finiteFixedPoints (affineLaurentComplex E) (affineLaurentFrobenius E) (p.val ^ r.val) :=
  NearbyFibre.finiteFibre_one_sub _ _

/-- The finite fixed points of the affine formula, in the universe of the site. -/
@[expose] def affineValue (r : ℕ+) : CochainComplex AddCommGrpCat.{u+1} ℤ :=
  (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).obj (affineFibre E r)

/-- The comparison of the affine complex with the localized complex of the structure sheaf, given in
each degree by the comparison of fractions. -/
@[expose] def affineCochains : (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).obj
      (affineLaurentComplex E) ⟶ laurentCechComplex P X (affineModel x) (siteNerve x D) :=
  (mappedCochains AddCommGrpCat.uliftFunctor.{u+1, u} _).hom ≫
    extendMap ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)) embeddingUpNat

theorem affineCochains_frob :
    (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).map
        (affineLaurentFrobenius E) ≫ affineCochains x E =
      affineCochains x E ≫ laurentCechFrobenius P X (affineModel x) (siteNerve x D) := by
  let W := alternatingCofaceMapComplex AddCommGrpCat.{u+1} ⋙ embeddingUpNat.extendFunctor _
  have h₁ := mappedCochains_naturality AddCommGrpCat.uliftFunctor.{u+1, u} (Functor.whiskerRight E.frob
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}))
  have h₂ : W.map (laurentGroupsFrob E) ≫ W.map (laurentToSheaf x E) =
      W.map (laurentToSheaf x E) ≫ W.map (sheafDiagramFrob x D) := by
    rw [← W.map_comp, laurentToSheaf_frob, W.map_comp]
  have h₃ : W.map (sheafDiagramFrob x D) =
      laurentCechFrobenius P X (affineModel x) (siteNerve x D) := W.map_comp _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  rw [h₃]
  exact (Category.assoc _ _ _).symm

theorem quasiIso_affineCochains (r : ℕ) : QuasiIso (reduceMap (p.val ^ r) (affineCochains x E)) := by
  have h : QuasiIso (reduceMap (p.val ^ r)
      (extendMap ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)) embeddingUpNat)) :=
    quasiIso_mod_extend (p.val ^ r) ((alternatingCofaceMapComplex _).map (laurentToSheaf x E))
      fun i => laurentToSheaf_exact x E r ⦋i⦌
  have hi := quasiIso_reduceMap (p.val ^ r) (mappedCochains AddCommGrpCat.uliftFunctor.{u+1, u}
    (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).hom
      inferInstance
  have e := reduceMap_comp (p.val ^ r) (mappedCochains AddCommGrpCat.uliftFunctor.{u+1, u}
    (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).hom
      (extendMap ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)) embeddingUpNat)
  exact (congrArg (fun f => QuasiIso f) e).mpr (quasiIso_comp (hφ := hi) (hφ' := h))

/-- The comparison of the affine formula with the fibre of `1 - ψ` on the nerve. -/
@[expose] def affineToCech (r : ℕ+) :
    affineValue E r ⟶ cechFibre P X (affineModel x) (siteNerve x D) r :=
  mappedFibre AddCommGrpCat.uliftFunctor.{u+1, u} (affineCochains x E) (affineCochains_frob x E)
    (p.val ^ r.val)

theorem quasiIso_affineToCech (r : ℕ+) : QuasiIso (affineToCech x E r) :=
  quasiIso_mappedFibre _ _ _ _ (quasiIso_affineCochains x E r.val)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. The value of the sheaf-level fixed points on an
affine chart is given by the affine formula, by an explicit roof. -/
def affineComparison (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    DerivedCategory.Q.obj (presheafValue P X (affineModel x) r) ≅
      DerivedCategory.Q.obj (affineValue E r) :=
  have h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_affineToCech x E r)
  chartComparison P X hp (affineModel x) (siteNerve_isNerve x D) r ≪≫
    (@asIso _ _ _ _ (DerivedCategory.Q.map (affineToCech x E r)) h).symm

/-- The comparison is determined by the legs of its roofs. -/
theorem affineComparison_roof (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+) :
    (affineComparison x E hp r).hom ≫ DerivedCategory.Q.map (affineToCech x E r) =
      (chartComparison P X hp (affineModel x) (siteNerve_isNerve x D) r).hom := by
  have h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_affineToCech x E r)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (@IsIso.inv_hom_id _ _ _ _ (DerivedCategory.Q.map (affineToCech x E r)) h)).trans (Category.comp_id _))

/-- Reduction of the coefficients in the affine formula. -/
@[expose] def affineStep (r : ℕ+) : affineValue E (r + 1) ⟶ affineValue E r :=
  (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).map
    (fibreStep p.val _ _ (pow_succ p.val r.val) _)

theorem affineToCech_step (r : ℕ+) : affineStep E r ≫ affineToCech x E r =
    affineToCech x E (r + 1) ≫ cechFibreStep P X (affineModel x) (siteNerve x D) r :=
  mappedFibre_step _ _ _ _ _ _ _

end Chart

end Masullo.Foundations.PrismaticSite.NearbyLaurent
