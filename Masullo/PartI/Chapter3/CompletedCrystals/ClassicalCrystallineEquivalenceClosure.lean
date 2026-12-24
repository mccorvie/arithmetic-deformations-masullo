module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalenceClosure_Integration
public import Masullo.PartI.Chapter3.CompletedCrystals.FramedCrystalMonoidal

/-! # The classical equivalence and specialization of framed crystals

Complete Theorem I.3.4.2.1, pp. 92–97. We use the identity presentation of
the small crystalline site and the ordinary PD Taylor equivalence. For the
specialization square we evaluate at the same generators as the symmetric
monoidal framed equivalence. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite MonoidalCategory Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame classicalBundles)
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Site.Frame Masullo.Complete.UncompletedCrystalline
open ClassicalCech ClassicalSite ListDescent Masullo.ADII.Site.Frame.TaylorEquivalence
open scoped TensorProduct

local notation "site(" F ")" => integralSituation (AlgebraicGeometry.Spec
  (ObjectProperty.FullSubcategory.obj (Frame.R F)))
local notation "Cris(" F ")" => ObjectProperty.FullSubcategory (classicalBundles site(F))
local notation "Y(" F ")" => smoothSpec.obj (op (Frame.R F))
local notation "Hat(" F ")" => HatCrys Y(F)
local notation "V(" F ")" => Subtype.val (framedGenerators F)
local notation "hV(" F ")" => Subtype.property (framedGenerators F)
local notation "H(" F ")" => Equivalence.functor (hatCrysFramedEquiv F)
local notation "Q(" F ")" => Frame.Reduction.reduce (reduce F)
local notation "K(" F ")" => Equivalence.functor (wholeQuot Y(F))
local notation "J(" F ")" => Equivalence.functor (siteBundlesFramedEquiv F)

variable (F : Frame)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92, citing [Mas2, Proposition
3.2.8 and Definition 6.1.4]. Finite locally free small-site crystals are
equivalent to quasi-nilpotent integrable connections on the smooth ring.
The inverse integrates on the identity PD nerve and descends to the site. -/
@[expose] def classicalConnectionEquiv : Cris(F) ≌ F.Ordinary :=
  (classicalEquiv F.R).trans (pdTaylorEquiv F)

instance classicalConnection_isEquivalence : (classicalConnection F).IsEquivalence :=
  (classicalConnectionEquiv F).isEquivalence_functor

local notation "C(" F ")" => Equivalence.functor (classicalConnectionEquiv F)

/-- Specialization computed on the generators used by the framed equivalence. -/
@[expose] def specializeFramed : Hat(F) ⥤ Cris(F) :=
  specializeCrystal F V(F) hV(F)

/-- Evaluation of the specialized crystal recovers the reduced framed PD nerve. -/
def specializeFramed_pd :
    specializeFramed F ⋙ (classicalEquiv F.R).functor ≅ framedCrystalPD F :=
  Functor.isoWhiskerLeft (framedCrystalPD F) (classicalEquiv F.R).counitIso ≪≫
    Functor.rightUnitor _

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The specialization square
for the symmetric monoidal framed equivalence and the actual classical site. -/
def hatCrysSpecialization : H(F) ⋙ Q(F) ≅ specializeFramed F ⋙ C(F) :=
  classicalSpecialization F V(F) hV(F)

/-- The same square on compatible bundles over the entire quotient site. -/
def siteBundlesSpecialization : J(F) ⋙ Q(F) ≅ K(F) ⋙ specializeFramed F ⋙ C(F) :=
  Functor.isoWhiskerLeft K(F) (hatCrysSpecialization F)

/-- Integration recovers the reduced PD stratification of the framed crystal. -/
def hatCrysSpecialization_integrate :
    (H(F) ⋙ Q(F)) ⋙ pdIntegrate F ≅ framedCrystalPD F :=
  Functor.isoWhiskerRight (hatCrysSpecialization F) (pdIntegrate F) ≪≫
    Functor.isoWhiskerLeft (specializeFramed F ⋙ (classicalEquiv F.R).functor) (pdUnit F).symm ≪≫
    Functor.rightUnitor _ ≪≫ specializeFramed_pd F

section Tensor

local notation "Z(" F "," X "," Y ")" => bundleTensor site(F)
  (Functor.obj (specializeFramed F) X) (Functor.obj (specializeFramed F) Y)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–97. The tensor comparison
uses the tensor constraint of the symmetric monoidal equivalence and the
pointwise tensor of the two specialized crystals. -/
def hatCrysSpecialization_tensor (X Y : Hat(F)) :
    ordinaryObj (tensorConnection ((H(F)).obj X) ((H(F)).obj Y)) ≅
      (C(F)).obj Z(F,X,Y) :=
  (Q(F)).mapIso (framedCrystalTensor F X Y) ≪≫
    (hatCrysSpecialization F).app (X ⊗ Y) ≪≫
    (C(F)).mapIso (specializeCrystal_tensor F V(F) hV(F) X Y)

private theorem tensor_square {A : Type*} [Category* A] {W X Y Z : A}
    (a : W ≅ X) (b : X ≅ Y) (c : Y ≅ Z) :
    a.hom ≫ b.hom = (a ≪≫ b ≪≫ c).hom ≫ c.inv := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The tensor comparison commutes with specialization of the tensor object. -/
theorem hatCrysSpecialization_tensor_comm (X Y : Hat(F)) :
    (Q(F)).map (framedCrystalTensor F X Y).hom ≫ (hatCrysSpecialization F).hom.app (X ⊗ Y) =
      (hatCrysSpecialization_tensor F X Y).hom ≫
        (C(F)).map (specializeCrystal_tensor F V(F) hV(F) X Y).inv := by
  let a := (Q(F)).mapIso (framedCrystalTensor F X Y)
  let b := (hatCrysSpecialization F).app (X ⊗ Y)
  let c := (C(F)).mapIso (specializeCrystal_tensor F V(F) hV(F) X Y)
  exact tensor_square a b c

/-- The isomorphism on the ordinary tensor product of the reduced modules. -/
def hatCrysSpecialization_tensorLinear (X Y : Hat(F)) :
    ((Q(F)).obj ((H(F)).obj X)).M ⊗ ((Q(F)).obj ((H(F)).obj Y)).M ≅
      ((C(F)).obj Z(F,X,Y)).M :=
  let e := hatCrysSpecialization_tensor F X Y
  ordinaryTensor ((H(F)).obj X) ((H(F)).obj Y) ≪≫
    ⟨e.hom.linear, e.inv.linear, congrArg Ordinary.Hom.linear e.hom_inv_id,
      congrArg Ordinary.Hom.linear e.inv_hom_id⟩

/-- The operator on the actual classical tensor has the ordinary Leibniz
formula in the reduced frame. -/
theorem hatCrysSpecialization_tensor_nabla (X Y : Hat(F)) (i : Fin F.dim)
    (x : ((Q(F)).obj ((H(F)).obj X)).M) (y : ((Q(F)).obj ((H(F)).obj Y)).M) :
    let t := (hatCrysSpecialization_tensorLinear F X Y).hom
    ((C(F)).obj Z(F,X,Y)).nabla i (t (x ⊗ₜ[F.R.obj] y)) =
      t (((Q(F)).obj ((H(F)).obj X)).nabla i x ⊗ₜ[F.R.obj] y +
        x ⊗ₜ[F.R.obj] ((Q(F)).obj ((H(F)).obj Y)).nabla i y) :=
  let e := hatCrysSpecialization_tensor F X Y
  let t := ordinaryTensor ((H(F)).obj X) ((H(F)).obj Y)
  (e.hom.horizontal i (t.hom (x ⊗ₜ[F.R.obj] y))).symm.trans
    (congrArg e.hom.linear (ordinaryTensor_nabla _ _ i x y))

/-- Starting on all quotient charts gives the same tensor comparison. -/
def siteBundlesSpecialization_tensor (X Y : SiteBundlesModPowers Y(F)) :
    ordinaryObj (tensorConnection ((J(F)).obj X) ((J(F)).obj Y)) ≅
      (C(F)).obj Z(F,(K(F)).obj X,(K(F)).obj Y) :=
  (Q(F)).mapIso (Functor.Monoidal.μIso J(F) X Y) ≪≫
    (siteBundlesSpecialization F).app (X ⊗ Y) ≪≫
    (C(F)).mapIso ((specializeFramed F).mapIso (Functor.Monoidal.μIso K(F) X Y).symm ≪≫
      specializeCrystal_tensor F V(F) hV(F) ((K(F)).obj X) ((K(F)).obj Y))

end Tensor

section Pull
variable (G : Frame) (f : F.R ⟶ G.R)

/-- Compare the specified specialization with any coordinate list. -/
def specializeFramed_on (W : generatingSets F.R.obj) (hW : HasCoords F W) :
    specializeFramed F ≅ specializeCrystal F W hW := by
  classical
  let T : generatingSets F.R.obj := ⟨(V(F)).val ∪ W.val,
    top_unique ((V(F)).property.symm.trans_le (Algebra.adjoin_mono Finset.subset_union_left))⟩
  have l : V(F) ≤ T := Finset.subset_union_left
  have r : W ≤ T := Finset.subset_union_right
  have hT : HasCoords F T := fun i => r (hW i)
  exact specializeCrystal_enlarge F l hV(F) hT ≪≫ (specializeCrystal_enlarge F r hW hT).symm

variable (W : generatingSets G.R.obj)

/-- Paper: Complete Theorem I.3.4.2.1 and Proposition I.3.4.3.1, pp. 92, 98.
Use the fixed list at the source and any compatible list at the target.
Such a list always exists by `exists_pullList`. -/
def specializeFramed_pull (hW : HasCoords G W) (hf : CarriesLabels f V(F) W) :
    pullCompleted F G V(F) W f hf ⋙ specializeFramed G ≅
      specializeFramed F ⋙ pullClassical F G V(F) W f hV(F) hW hf :=
  Functor.isoWhiskerLeft _ (specializeFramed_on G W hW) ≪≫
    specializeCrystal_pull F G V(F) W f hV(F) hW hf

/-- The square after affine pullback, with the classical connection
computed by the equivalence of small-site crystals. -/
def hatCrysSpecialization_pull (hW : HasCoords G W) (hf : CarriesLabels f V(F) W) :
    pullCompleted F G V(F) W f hf ⋙ H(G) ⋙ Q(G) ≅
      specializeFramed F ⋙ pullClassical F G V(F) W f hV(F) hW hf ⋙ C(G) :=
  Functor.isoWhiskerLeft _ (hatCrysSpecialization G) ≪≫
    Functor.isoWhiskerRight (specializeFramed_pull F G f W hW hf) C(G)

/-- Pullback of ordinary connections by integration, PD substitution and
differentiation. The substitution permits changes of frame. -/
@[expose] def pullOrdinary (hW : HasCoords G W) (hf : CarriesLabels f V(F) W) :
    F.Ordinary ⥤ G.Ordinary :=
  (classicalConnectionEquiv F).inverse ⋙ pullClassical F G V(F) W f hV(F) hW hf ⋙ C(G)

/-- First specialize on the source, then pull back the ordinary connection. -/
def hatCrysSpecialization_then_pull (hW : HasCoords G W) (hf : CarriesLabels f V(F) W) :
    (H(F) ⋙ Q(F)) ⋙ pullOrdinary F G f W hW hf ≅
      specializeFramed F ⋙ pullClassical F G V(F) W f hV(F) hW hf ⋙ C(G) :=
  Functor.isoWhiskerRight (hatCrysSpecialization F) (pullOrdinary F G f W hW hf) ≪≫
    Functor.isoWhiskerLeft (specializeFramed F)
      (Functor.isoWhiskerRight (classicalConnectionEquiv F).unitIso.symm
        (pullClassical F G V(F) W f hV(F) hW hf ⋙ C(G)))

/-- The resulting comparison between the two orders of reduction and pullback. -/
def pullFramedReduction (hW : HasCoords G W) (hf : CarriesLabels f V(F) W) :
    pullCompleted F G V(F) W f hf ⋙ H(G) ⋙ Q(G) ≅
      (H(F) ⋙ Q(F)) ⋙ pullOrdinary F G f W hW hf :=
  hatCrysSpecialization_pull F G f W hW hf ≪≫
    (hatCrysSpecialization_then_pull F G f W hW hf).symm

/-- The comparison commutes with the two classical specialization maps. -/
theorem pullFramedReduction_comm (hW : HasCoords G W) (hf : CarriesLabels f V(F) W) :
    (pullFramedReduction F G f W hW hf).hom ≫
      (hatCrysSpecialization_then_pull F G f W hW hf).hom =
      (hatCrysSpecialization_pull F G f W hW hf).hom := by
  rw [pullFramedReduction, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Pull back the compatible systems on the full site through the
equivalence with whole charts. -/
def siteBundlesSpecialization_pull (hW : HasCoords G W) (hf : CarriesLabels f V(F) W) :
    (K(F) ⋙ pullCompleted F G V(F) W f hf ⋙ (wholeQuot Y(G)).inverse) ⋙ J(G) ⋙ Q(G) ≅
      K(F) ⋙ specializeFramed F ⋙ pullClassical F G V(F) W f hV(F) hW hf ⋙ C(G) :=
  Functor.isoWhiskerLeft (K(F) ⋙ pullCompleted F G V(F) W f hf)
    (Functor.isoWhiskerRight (wholeQuot Y(G)).counitIso (H(G) ⋙ Q(G))) ≪≫
    Functor.isoWhiskerLeft K(F) (hatCrysSpecialization_pull F G f W hW hf)

end Pull
end Masullo.Complete.Crystals
