module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Fixed
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Fibre
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Sheaf
import Masullo.Foundations.PrismaticSite.FlatDescent.SheafBridge
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Values of the sheaf-level Frobenius fibre on charts with a nerve

Complete, Theorem II.3.8.4.1, p. 211. The presheaf `fixedPresheaf P X r` is defined on all formal
models over `X` by injective resolutions on the flat prismatic site. Here it is evaluated on a
model `V` whose pointed tests have a nerve `N`: its value is the complex of finite fixed points of
Frobenius on the localized alternating complex of the structure sheaf on `N`.

The base prism is bounded with bijective Frobenius and is otherwise arbitrary. In particular the
element `p` may be nonzero in the quotient by the ideal of the prism.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open ComplexShape HomologicalComplex

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyCech

open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyTotal NearbyFibre TauCeti

section Resolutions

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

private theorem quasiIso_resolutions {M : C} (I J : InjectiveResolution M)
    (f : I.cocomplex ⟶ J.cocomplex) (hf : I.ι ≫ f = J.ι) (F : C ⥤ D) [F.Additive] :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map f) := by
  let g := InjectiveResolution.desc (𝟙 M) I J
  have hg : J.ι ≫ g = I.ι := by
    rw [show g = _ from rfl, InjectiveResolution.desc_commutes, CategoryTheory.Functor.map_id,
      Category.id_comp]
  let e : HomotopyEquiv I.cocomplex J.cocomplex :=
    { hom := f
      inv := g
      homotopyHomInvId := InjectiveResolution.descHomotopy (𝟙 M) (I := I) (J := I) _ _
        (by rw [← Category.assoc, hf, hg, CategoryTheory.Functor.map_id, Category.id_comp])
        (by rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp])
      homotopyInvHomId := InjectiveResolution.descHomotopy (𝟙 M) (I := J) (J := J) _ _
        (by rw [← Category.assoc, hg, hf, CategoryTheory.Functor.map_id, Category.id_comp])
        (by rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]) }
  exact (F.mapHomotopyEquiv e).quasiIso_hom

/-- If the twist preserves injectives, every additive functor inverts the comparison of the
twisted resolution with a resolution of the twist. -/
theorem quasiIso_twistComparison (T : C ⥤ C) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (hT : ∀ Y, Injective Y → Injective (T.obj Y))
    {M : C} (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
    (F : C ⥤ D) [F.Additive] :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map (twistComparison T I J)) :=
  let I' : InjectiveResolution (T.obj M) :=
    { cocomplex := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
      injective := fun i => hT _ (I.injective i)
      ι := twistAugmentation T I }
  quasiIso_resolutions I' J _ (twistComparison_comm T I J) F

/-- The passage from integer to natural degrees for the image of a resolution. -/
private theorem quasiIso_nat_of_int {M : C} (I : InjectiveResolution M) (F : C ⥤ D) [F.Additive]
    (h : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map I.toCochainComplexResolution.ι)) :
    QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map I.ι) := by
  have h₁ : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (extendMap I.ι embeddingUpNat)) := by
    let G := F.mapHomologicalComplex (.up ℤ)
    let a := (extendSingleIso embeddingUpNat M 0 0 rfl).inv
    have e : G.map I.toCochainComplexResolution.ι = G.map a ≫ G.map (extendMap I.ι embeddingUpNat) :=
      G.map_comp a (extendMap I.ι embeddingUpNat)
    have h' : QuasiIso (G.map a ≫ G.map (extendMap I.ι embeddingUpNat)) := by
      rw [← e]
      exact h
    exact (quasiIso_iff_comp_left _ _).mp h'
  have h₂ := (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso F _ embeddingUpNat).symm
      (mapHomologicalComplexExtendIso F _ embeddingUpNat).symm
      (mapHomologicalComplexExtendIso_inv_naturality F _ I.ι embeddingUpNat).symm)).mp h₁
  exact (quasiIso_extendMap_iff _ _).mp h₂

end Resolutions

section Twists

variable {B : Type u} [SmallCategory B] (K : GrothendieckTopology B) {R : Type u} [CommRing R]
  (σ : R →+* R)

private theorem injective_twist (hσ : Function.Bijective σ)
    (Y : Sheaf K (ModuleCat.{u} R)) (hY : Injective Y) :
    Injective ((sheafCompose K (ModuleCat.restrictScalars σ)).obj Y) := by
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u} (RingEquiv.ofBijective σ hσ)
  exact (Sheaf.adjunction K e.symm.toAdjunction).map_injective Y hY

end Twists

variable {p : ℕ} [Fact p.Prime] (P : BP.{u} p) (X : PadicFormalTarget P)

local notation "A" => P.obj.carrier

/-- The tests of a model over `X`, as tests of `X`. -/
@[expose] def modelTests (V : AsSmall.{u+1} (Over X)) :
    (Site P (ULift.down V).left)ᵒᵖ ⥤ (Site P X)ᵒᵖ :=
  (siteMap (ULift.down V).hom).op

/-- The lift of Frobenius to the universe of the coefficients. -/
@[expose] def liftedFrobenius : ULift.{u+1} P.obj.carrier →+* ULift.{u+1} P.obj.carrier :=
  (DeltaRing.frobenius p P.obj.carrier).ulift.{u+1,u+1}

/-- The semilinear action on finite localizations. -/
@[expose] def laurentUntwist :=
  untwistLocalization (denominators P) (liftedFrobenius P) (frob_denominators P)

/-- The localized alternating complex of the structure sheaf on a nerve of tests of `V`. -/
@[expose] def laurentCechComplex (V : AsSmall.{u+1} (Over X))
    (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ) :
    CochainComplex AddCommGrpCat.{u+1} ℤ :=
  (chartCochains (flatTopology P X) (modelTests P X V) N
    (additiveLocalization (denominators P))).obj (deltaO P X)

/-- Frobenius on the localized alternating complex. -/
@[expose] def laurentCechFrobenius (V : AsSmall.{u+1} (Over X))
    (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ) :
    laurentCechComplex P X V N ⟶ laurentCechComplex P X V N :=
  (chartCochains (flatTopology P X) (modelTests P X V) N
      (additiveLocalization (denominators P))).map (deltaOFrob P X) ≫
    (chartCochainUntwist (flatTopology P X) (modelTests P X V) N (liftedFrobenius P)
      (laurentUntwist P)).app (deltaO P X)

theorem injective_chartDiagram (V : AsSmall.{u+1} (Over X)) (R : Type (u+1)) [CommRing R]
    (I : Sheaf (flatTopology P X) (ModuleCat.{u+1} R)) (hI : Injective I) :
    Injective ((chartDiagram (flatTopology P X) (modelTests P X V) R).obj I) := by
  have h := injective_restrictPoints (pointMap (ULift.down V).hom) (testTopology P) R I hI
  exact (sheafificationAdjunction (flatTopology P (ULift.down V).left)
    (ModuleCat.{u+1} R)).map_injective _ h

/-- An injective resolution of the structure sheaf is exact on every test. -/
theorem quasiIso_structure_value (V : AsSmall.{u+1} (Over X))
    (I : InjectiveResolution (deltaO P X)) (c : (Site P (ULift.down V).left)ᵒᵖ) :
    QuasiIso (((chartValue (flatTopology P X) (modelTests P X V) c).mapHomologicalComplex
      (.up ℕ)).map I.ι) := by
  refine quasiIso_nat_of_int I _ ?_
  have h := (bs_3_12_sheaf_and_acyclic P X).2 I.toCochainComplexResolution
    ((modelTests P X V).obj c)
  have hs := isIso_toSheafify (flatTopology P X) (bs_3_12_sheaf_and_acyclic P X).1
  have h₁ : IsIso (((sheafificationAdjunction (flatTopology P X) _).unit.app (deltaPre P X)).app
      ((modelTests P X V).obj c)) := by
    have : IsIso ((sheafificationAdjunction (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} A))).unit.app
      (deltaPre P X)) := hs
    infer_instance
  have h₂ := (quasiIso_iff_comp_left _ _).mp h
  let G := sheafToPresheaf (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} A)) ⋙
    (evaluation _ _).obj ((modelTests P X V).obj c)
  have hi : IsIso ((G.mapCochainComplexSingleFunctor 0).inv.app (deltaO P X)) :=
    ((G.mapCochainComplexSingleFunctor 0).app (deltaO P X)).symm.isIso_hom
  have hq : QuasiIso ((G.mapCochainComplexSingleFunctor 0).inv.app (deltaO P X)) :=
    @quasiIso_of_isIso _ _ _ _ _ _ _ _ hi inferInstance inferInstance
  exact (quasiIso_iff_comp_left (hφ := hq) _ _).mp h₂

attribute [local instance] instTwistNearbyAdd instTwistNearbyLim instTwistNearbyColim

private theorem quasiIso_twisted_value (V : AsSmall.{u+1} (Over X))
    (I : InjectiveResolution (deltaO P X)) (c : (Site P (ULift.down V).left)ᵒᵖ) :
    let T := sheafCompose (flatTopology P X) (ModuleCat.restrictScalars.{u+1} (liftedFrobenius P))
    QuasiIso (((chartValue (flatTopology P X) (modelTests P X V) c).mapHomologicalComplex
      (.up ℕ)).map (twistedAugmentation T I.ι)) := by
  intro T
  let E := chartValue (R := ULift.{u+1} A) (flatTopology P X) (modelTests P X V) c
  let U := ModuleCat.restrictScalars.{u+1} (liftedFrobenius P)
  have h₁ := quasiIso_structure_value P X V I c
  have h₂ : QuasiIso ((U.mapHomologicalComplex (.up ℕ)).map
      ((E.mapHomologicalComplex (.up ℕ)).map I.ι)) := quasiIso_map_of_preservesHomology _ _
  have h₃ : QuasiIso ((E.mapHomologicalComplex (.up ℕ)).map
      ((T.mapHomologicalComplex (.up ℕ)).map I.ι)) := h₂
  unfold twistedAugmentation
  rw [Functor.map_comp]
  exact (quasiIso_iff_comp_left _ _).mpr h₃

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On every model `V` over `X` whose tests have a
nerve, the presheaf of derived Frobenius fixed points has as value the finite fixed points of the
localized alternating complex. This holds for every bounded prism with bijective Frobenius. -/
theorem nonempty_fixedPresheaf_value (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (V : AsSmall.{u+1} (Over X)) (N : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ)
    (hN : IsNerve N) (r : ℕ+) :
    Nonempty (((evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj
        (op V)).mapDerivedCategory.obj (DerivedCategory.Q.obj (fixedPresheaf P X r)) ≅
      DerivedCategory.Q.obj (finiteFixedPoints (laurentCechComplex P X V N)
        (laurentCechFrobenius P X V N) (p ^ r.val))) := by
  let τ := liftedFrobenius P
  let S := denominators P
  let L := additiveLocalization S
  let J := flatTopology P X
  let j := modelTests P X V
  let T := sheafCompose J (ModuleCat.restrictScalars.{u+1} τ)
  let I := InjectiveResolution.of (deltaO P X)
  let I' := InjectiveResolution.of (T.obj (deltaO P X))
  let E := (evaluation (AsSmall.{u+1} (Over X))ᵒᵖ AddCommGrpCat.{u+1}).obj (op V)
  have hτ : Function.Bijective τ :=
    ULift.ringEquiv.symm.bijective.comp (hp.bijective.comp ULift.ringEquiv.bijective)
  have ht := injective_twist J τ hτ
  have hi : IsIso ((derivedTerms (chartFamilies J j L)).map (twistComparison T I I')) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((quasiIso_extendMap_iff _ _).mpr
      (quasiIso_twistComparison T ht I I' (chartFamilies J j L)))
  obtain ⟨θ, hθ⟩ := exists_span_iso (chartCochains_neg J j N L) (chartAugmentation J j N L)
    (chartUntwist J j τ (laurentUntwist P)) (chartCochainUntwist J j N τ (laurentUntwist P))
    (chartAugmentation_untwist J j N τ (laurentUntwist P)) I.ι I'.ι (deltaOFrob P X)
    (InjectiveResolution.desc (deltaOFrob P X) I' I) (twistComparison T I I')
    (InjectiveResolution.desc_commutes _ _ _).symm (twistComparison_comm T I I')
    (fun n => quasiIso_chartAugmentation J j L hN _ (injective_chartDiagram P X V _ _ (I.injective n)))
    (quasiIso_chartColumn J j N L _ (quasiIso_structure_value P X V I))
    (quasiIso_chartColumn J j N L _ (quasiIso_twisted_value P X V I))
    (quasiIso_chartColumn J j N L _ fun c =>
      quasiIso_twistComparison T ht I I' (chartValue J j c))
  exact nonempty_value_iso (G := laurentFamilies X _ S)
    (u := untwistFamilies X _ S τ (frob_denominators P)) E (laurentCechFrobenius P X V N) θ
    (hi := hi) hθ (p ^ r.val)

end Masullo.Foundations.PrismaticSite.NearbyCech
