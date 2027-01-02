module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Unit

/-!
# The unit in the affine formula

Complete, Theorem II.3.8.4.1, p. 211. On an affine chart the comparison of the sheaf-level fixed points
with the affine formula sends the value of `fixedUnit` to the map from the constants modulo `pʳ` given
by the element `1` of the Laurent ring in degree zero.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyLaurent

open CategoryTheory CategoryTheory.Limits Simplicial Opposite TauCeti AlgebraicTopology
open HomologicalComplex CochainComplex NearbyCech NearbyRoof
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation

universe u v

section Elements

/-- An element of degree zero whose two cofaces agree is a cocycle of the alternating complex. -/
theorem coface_cocycle {B : Type*} [Category* B] [Preadditive B] (Y : CosimplicialObject B) {Z : B}
    (a : Z ⟶ Y.obj ⦋0⦌) (h : a ≫ Y.map (SimplexCategory.δ 0) = a ≫ Y.map (SimplexCategory.δ 1)) :
    a ≫ ((alternatingCofaceMapComplex B).obj Y).d 0 1 = 0 := by
  have hd : ((alternatingCofaceMapComplex B).obj Y).d 0 1 =
      AlternatingCofaceMapComplex.objD Y 0 :=
    Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d Y 0
  have hs : AlternatingCofaceMapComplex.objD Y 0 =
      Y.map (SimplexCategory.δ 0) - Y.map (SimplexCategory.δ 1) := by
    rw [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  refine (congrArg (a ≫ ·) (hd.trans hs)).trans ?_
  exact (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr h)

private theorem cocycle_comp {B : Type*} [Category* B] [Abelian B] {K L : CochainComplex B ℕ} {Z : B}
    (a : Z ⟶ K.X 0) (h : a ≫ K.d 0 1 = 0) (g : K ⟶ L) : (a ≫ g.f 0) ≫ L.d 0 1 = 0 := by
  rw [Category.assoc, g.comm, ← Category.assoc, h, zero_comp]

/-- A map from the integers is determined by the image of `1`. -/
theorem eq_sendOne {G : AddCommGrpCat.{v}} (g : AddCommGrpCat.of (ULift.{v} ℤ) ⟶ G) :
    g = sendOne (g (ULift.up (1 : ℤ))) := by
  refine AddCommGrpCat.ext fun n => ?_
  have h : n = n.down • (ULift.up (1 : ℤ) : ULift.{v} ℤ) := ULift.ext (by simp)
  exact (congrArg g h).trans (map_zsmul g.hom n.down _)

/-- The integers in the universe of the site, as the lift of the integers in the universe of the
coefficients. -/
@[expose] def liftIntegers : AddCommGrpCat.of (ULift.{u+1} ℤ) ≅
    AddCommGrpCat.uliftFunctor.{u+1, u}.obj (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of (ULift.{u+1} ℤ))
    (Y := AddCommGrpCat.of (ULift.{u+1} (ULift.{u} ℤ)))
      ((AddEquiv.ulift : ULift.{u+1} ℤ ≃+ ℤ).trans ((AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).symm.trans
        (AddEquiv.ulift : ULift.{u+1} (ULift.{u} ℤ) ≃+ ULift.{u} ℤ).symm))

end Elements

section Nerve

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)
  (V : AsSmall.{u+1} (Over X)) (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ)

/-- The section `1` of the localized structure sheaf on a test of a model over `X`. -/
@[expose] def testOne (c : (Site P (ULift.down V).left)ᵒᵖ) :
    (additiveLocalization (denominators P)).obj ((deltaO P X).obj.obj ((modelTests P X V).obj c)) :=
  LocalizedModule.mk ((scalarO P X).app ((modelTests P X V).obj c) (1 : ULift.{u+1} P.obj.carrier)) 1

private theorem scalar_family (c : (Site P (ULift.down V).left)ᵒᵖ) :
    (evalAt P X V).map (scalarLaurent P X) ≫ (additiveLocalization (denominators P)).map
        (limit.π (modelTests P X V ⋙ (deltaO P X).obj) c) = sendOne (testOne P X V c) := by
  refine (sendOne_comp _ _).trans (congrArg sendOne ?_)
  refine (additiveLocalization_mk (denominators P) _ _ _).trans ?_
  refine congrArg (fun t => LocalizedModule.mk t (1 : denominators P)) ?_
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (limit.lift_π
    (F := modelTests P X V ⋙ (deltaO P X).obj)
      (⟨_, Functor.whiskerLeft (modelTests P X V) (scalarO P X)⟩) c)) (1 : ULift.{u+1} P.obj.carrier)

/-- The section `1` of the localized alternating complex is given by the section `1` of the localized
structure sheaf on the first test. -/
theorem chartOne_eq (h : sendOne (testOne P X V (N.obj ⦋0⦌)) ≫
      ((alternatingCofaceMapComplex _).obj (((N ⋙ modelTests P X V) ⋙ (deltaO P X).obj) ⋙
        additiveLocalization (denominators P))).d 0 1 = 0) :
    chartOne P X V N = zeroSection ((alternatingCofaceMapComplex _).obj
      (((N ⋙ modelTests P X V) ⋙ (deltaO P X).obj) ⋙ additiveLocalization (denominators P)))
        (sendOne (testOne P X V (N.obj ⦋0⦌))) h := by
  let M := (chartDiagram (flatTopology P X) (modelTests P X V) (ULift.{u+1} P.obj.carrier)).obj (deltaO P X)
  let g := (familyAugmentation N (additiveLocalization (denominators P))).app M
  have hg : g.f 0 ≫ ((nerveCochains N (additiveLocalization (denominators P))).obj M).d 0 1 = 0 := by
    rw [g.comm]
    exact (congrArg (· ≫ _) (HomologicalComplex.single_obj_d (.up ℕ) 0 _ 0 1)).trans zero_comp
  have e : (chartUnit P X V N).app (deltaO P X) = zeroSection _ (g.f 0) hg := zeroSection_eq g hg
  refine (congrArg (_ ≫ ·) e).trans (zeroSection_precomp _ _ _ _ ?_ h)
  exact (congrArg (_ ≫ ·) (familyAugmentation_zero N _ M)).trans (scalar_family P X V (N.obj ⦋0⦌))

end Nerve

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val} {X : PadicFormalTarget P}
  {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} (x : target P R ⟶ X)
  {D : RelativeCech p R} {o : P.obj.prism.Orientation} (E : RelativeLaurent D o.gen)

/-- The element `1` of the Laurent ring is a cocycle of degree zero. -/
theorem one_cocycle : sendOne (G := (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u}).obj ⦋0⦌) (1 : E.rings.obj ⦋0⦌) ≫
    ((alternatingCofaceMapComplex _).obj (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u})).d 0 1 = 0 := by
  refine coface_cocycle _ _ ((sendOne_comp _ _).trans (Eq.trans (congrArg sendOne ?_)
    (sendOne_comp _ _).symm))
  exact (map_one (E.rings.map (SimplexCategory.δ 0)).hom).trans
    (map_one (E.rings.map (SimplexCategory.δ 1)).hom).symm

/-- The element `1` of the Laurent ring in degree zero, as a cocycle of the affine complex. -/
@[expose] def affineOne : (singleFunctor AddCommGrpCat.{u} 0).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
    affineLaurentComplex E :=
  zeroSection _ (sendOne (G := (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
    forget₂ RingCat.{u} AddCommGrpCat.{u}).obj ⦋0⦌) (1 : E.rings.obj ⦋0⦌)) (one_cocycle E)

theorem affineOne_fixed : affineOne E ≫ (𝟙 _ - affineLaurentFrobenius E) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
  refine (zeroSection_comp _ _ _ _ ((sendOne_comp _ _).trans (congrArg sendOne ?_)) _).symm
  exact map_one (E.frob.app ⦋0⦌).hom

private theorem laurentFraction_one (a : SimplexCategory) :
    laurentFraction x E a 1 = LocalizedModule.mk (structureEquiv x D a 1) 1 := by
  refine laurentFraction_eq x E a (1 : orbit o.gen) (z := 1) ?_
  rw [mul_one, Submonoid.coe_one, map_one, map_one]

private theorem scalar_one (a : SimplexCategory) :
    (toSheafify (flatTopology P X) (deltaPre P X)).app ((nerveTests x D).obj a) (structureEquiv x D a 1) =
      (scalarO P X).app ((nerveTests x D).obj a) (1 : ULift.{u+1} P.obj.carrier) := by
  refine congrArg ((toSheafify (flatTopology P X) (deltaPre P X)).app ((nerveTests x D).obj a)) ?_
  exact (one_smul (ULift.{u+1} P.obj.carrier) (structureEquiv x D a 1)).symm

private theorem laurent_one (a : SimplexCategory) :
    liftIntegers.hom ≫ AddCommGrpCat.uliftFunctor.{u+1, u}.map (sendOne (G := (E.rings ⋙
        forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}).obj a)
          (1 : E.rings.obj a)) ≫ (laurentToSheaf x E).app a =
      sendOne (testOne P X (affineModel x) ((siteNerve x D).obj a)) := by
  refine (eq_sendOne _).trans (congrArg sendOne ?_)
  have h : (sendOne (G := (E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u}).obj a) (1 : E.rings.obj a)) (ULift.up (1 : ℤ)) =
        (1 : E.rings.obj a) := one_zsmul _
  refine (congrArg (fun t => (diagramUnit x D).app a (laurentFraction x E a t)) h).trans ?_
  refine (congrArg ((diagramUnit x D).app a) (laurentFraction_one x E a)).trans ?_
  refine (additiveLocalization_mk (denominators P) _ _ _).trans ?_
  exact congrArg (fun t => LocalizedModule.mk t (1 : denominators P)) (scalar_one x a)

private theorem lifted_cocycle : AddCommGrpCat.uliftFunctor.{u+1, u}.map (sendOne (G := (E.rings ⋙
      forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}).obj ⦋0⦌)
        (1 : E.rings.obj ⦋0⦌)) ≫ ((alternatingCofaceMapComplex _).obj (laurentGroups E)).d 0 1 = 0 := by
  refine coface_cocycle (laurentGroups E) _ ((Functor.map_comp _ _ _).symm.trans
    ((congrArg AddCommGrpCat.uliftFunctor.{u+1, u}.map ?_).trans (Functor.map_comp _ _ _)))
  refine (sendOne_comp _ _).trans (Eq.trans (congrArg sendOne ?_) (sendOne_comp _ _).symm)
  exact (map_one (E.rings.map (SimplexCategory.δ 0)).hom).trans
    (map_one (E.rings.map (SimplexCategory.δ 1)).hom).symm

include E in
private theorem one_sheaf_cocycle : sendOne (testOne P X (affineModel x) ((siteNerve x D).obj ⦋0⦌)) ≫
    ((alternatingCofaceMapComplex _).obj (sheafDiagram x D)).d 0 1 = 0 := by
  have h := ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)).comm 0 1
  refine (congrArg (· ≫ _) (laurent_one x E ⦋0⦌).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans comp_zero)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lifted_cocycle E)).trans zero_comp)

/-- The constants in degree zero, lifted from the universe of the coefficients. -/
@[expose] def liftSingle : (singleFunctor AddCommGrpCat.{u+1} 0).obj ((evalAt P X (affineModel x)).obj
      ((modelConstant P X).obj (AddCommGrpCat.of ℤ))) ≅
    (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).obj
      ((singleFunctor AddCommGrpCat.{u} 0).obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  (singleFunctor AddCommGrpCat.{u+1} 0).mapIso liftIntegers ≪≫ (singleValue _ _).symm

/-- The comparison of cochains sends the element `1` of the Laurent ring to the section `1`. -/
theorem affineCochains_one : (liftSingle x).hom ≫ (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex
      (.up ℤ)).map (affineOne E) ≫ affineCochains x E = chartOne P X (affineModel x) (siteNerve x D) := by
  let Y := E.rings ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let a := sendOne (G := Y.obj ⦋0⦌) (1 : E.rings.obj ⦋0⦌)
  have h₁ := lifted_cocycle E
  have h₂ := one_sheaf_cocycle x E
  have s := zeroSection_cochains AddCommGrpCat.uliftFunctor.{u+1, u} Y a (one_cocycle E) h₁
  have t := zeroSection_comp _ h₁ ((alternatingCofaceMapComplex _).map (laurentToSheaf x E)) _ rfl
    (cocycle_comp _ h₁ _)
  refine Eq.trans ?_ (chartOne_eq P X (affineModel x) (siteNerve x D) h₂).symm
  refine Eq.trans ?_ (zeroSection_precomp liftIntegers.hom _ (cocycle_comp _ h₁
    ((alternatingCofaceMapComplex _).map (laurentToSheaf x E))) _ (laurent_one x E ⦋0⦌) h₂)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) s))).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) t))).trans ?_
  exact Iso.inv_hom_id_assoc _ _

/-- The map from the constants modulo `pʳ` to the affine formula, given by the element `1`. -/
@[expose] def affineValueOne (r : ℕ+) : mappingCone ((p.val ^ r.val) •
      𝟙 ((singleFunctor AddCommGrpCat.{u+1} 0).obj ((evalAt P X (affineModel x)).obj
        ((modelConstant P X).obj (AddCommGrpCat.of ℤ))))) ⟶ affineValue E r :=
  reduceMap (p.val ^ r.val) (liftSingle x).hom ≫
    (scalarValue AddCommGrpCat.uliftFunctor.{u+1, u} (p.val ^ r.val) _).inv ≫
      (AddCommGrpCat.uliftFunctor.{u+1, u}.mapHomologicalComplex (.up ℤ)).map
        (finiteSection (p.val ^ r.val) (affineOne E) _ (affineOne_fixed E))

theorem affineToCech_one (r : ℕ+) : affineValueOne x E r ≫ affineToCech x E r =
    cechOne P X (affineModel x) (siteNerve x D) r :=
  mappedFibre_section _ _ _ _ _ _ _ _ (chartOne_fixed P X (affineModel x) (siteNerve x D))
    (affineCochains_one x E)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On an affine chart, the comparison with the affine
formula sends the value of `fixedUnit` to the map from the constants modulo `pʳ` given by the element
`1` of the Laurent ring. -/
theorem affineComparison_unit (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ+)
    [NeZero (p.val ^ r.val)] :
    (evalAt P X (affineModel x)).mapDerivedCategory.map (fixedUnit P X r) ≫
        (evalAt P X (affineModel x)).mapDerivedCategoryFactors.hom.app _ ≫
          (affineComparison x E hp r).hom =
      ((evalAt P X (affineModel x)).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
        (constantConeIso (modelConstant P X ⋙ evalAt P X (affineModel x)) (p.val ^ r.val)).inv ≫
          DerivedCategory.Q.map (affineValueOne x E r) := by
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (quasiIso_affineToCech x E r)
  refine (cancel_mono (DerivedCategory.Q.map (affineToCech x E r))).mp ?_
  have h₁ := affineComparison_roof x E hp r
  have h₂ := chartComparison_unit P X (affineModel x) hp (siteNerve_isNerve x D) r
  have h₃ := (DerivedCategory.Q.map_comp (affineValueOne x E r) (affineToCech x E r)).symm.trans
    (congrArg DerivedCategory.Q.map (affineToCech_one x E r))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₁))).trans (h₂.trans ?_))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₃)))).symm

end Masullo.Foundations.PrismaticSite.NearbyLaurent
