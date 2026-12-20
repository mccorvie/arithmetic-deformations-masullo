module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
import StacksFrontier.Homology.ExtendScalars.Flat
import StacksFrontier.Algebra.Homology.QuasiIsoOfAcyclicKernel
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons
import StacksFrontier.CategoryTheory.Limits.FunctorCategory.ShortExactColimit
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import StacksFrontier.CategoryTheory.Triangulated.DerivedLimitOfAHomotopyColimit
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Proofs for Complete Theorem III.4.2.4.2, pp. 322–323. Natural scalar-cone
specialization, invariance under completion, and descent on an affine étale basis.
The scalar-completion argument is adapted from the principal completion argument
in `LubinTateCrystals.lean`. -/

public section
noncomputable section
namespace Masullo.ADIII.DeformedDeRhamReduction

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry CochainComplex
attribute [local instance] HasDerivedCategory.standard

section PrincipalReduction
open CochainComplex CochainComplex.DerivedExtensionScalars Pretriangulated
open scoped TensorProduct

universe v
variable {A B : Type v} [CommRing A] [CommRing B]

private theorem principal_unit (φ : A →+* B) (r : A)
    (hk : ∀ x : A, φ x = 0 ↔ r ∣ x) (hs : Function.Surjective φ) (N : ModuleCat.{v} A) :
    let η := (ModuleCat.extendRestrictScalarsAdj.{v} φ).unit.app N
    Function.Exact (fun x : N ↦ r • x) η ∧ Function.Surjective η := by
  intro η
  let : Algebra A B := φ.toAlgebra
  let p := Algebra.linearMap A B
  let m := r • (LinearMap.id : A →ₗ[A] A)
  have hm : Function.Exact m p := fun x ↦ (hk x).trans
    ⟨fun ⟨y, h⟩ ↦ ⟨y, h.symm⟩, fun ⟨y, h⟩ ↦ ⟨y, h.symm⟩⟩
  have he := _root_.rTensor_exact N hm (show Function.Surjective p from hs)
  dsimp only [m] at he
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at he
  let e := TensorProduct.lid A N
  have hη (x : N) : p.rTensor N (e.symm x) = (η x : B ⊗[A] N) := by
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul]
    have hp : p 1 = 1 := map_one φ
    rw [hp]
    rfl
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · constructor
    · intro hx
      obtain ⟨z, hz⟩ := (he (e.symm x)).mp ((hη x).trans hx)
      exact ⟨e z, (map_smul e r z).symm.trans ((congrArg e hz).trans (e.apply_symm_apply x))⟩
    · rintro ⟨z, rfl⟩
      exact (hη _).symm.trans ((he _).mpr ⟨e.symm z, (map_smul e.symm r z).symm⟩)
  · obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective N (show Function.Surjective p from hs) y
    exact ⟨e z, (hη _).symm.trans ((congrArg (p.rTensor N) (e.symm_apply_apply z)).trans hz)⟩

private def flatModel (X : CochainComplex (ModuleCat.{v} A) ℤ) : Prop :=
  CochainComplex.KFlat.{v,v} X ∧ ∀ i, Module.Flat A (X.X i)

private theorem flat_cover (X : CochainComplex (ModuleCat.{v} A) ℤ) :
    ∃ (P : CochainComplex (ModuleCat.{v} A) ℤ) (p : P ⟶ X), flatModel P ∧ QuasiIso p ∧ Epi p := by
  obtain ⟨P,p,hP,hf,hp,he⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{v,v} X
  exact ⟨P,p,⟨hP,hf⟩,hp,HomologicalComplex.epi_of_epi_f p fun i ↦
    (ModuleCat.epi_iff_surjective _).mpr (he i)⟩

private theorem flat_refinement {P Q Y : CochainComplex (ModuleCat.{v} A) ℤ} (u : P ⟶ Y) (q : Q ⟶ Y)
    (hq : QuasiIso q) (he : Epi q) :
    ∃ (R : CochainComplex (ModuleCat.{v} A) ℤ) (a : R ⟶ P) (b : R ⟶ Q), flatModel R ∧ QuasiIso a ∧ a ≫ u = b ≫ q := by
  obtain ⟨R,p,hR,hp,_⟩ := flat_cover (pullback u q)
  have hf := Stacks.Homology.pullback_fst_quasiIso_of_epi u q
  refine ⟨R,p ≫ pullback.fst u q,p ≫ pullback.snd u q,hR,quasiIso_comp _ _,?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition]

section Resolve
variable {D : Type*} [Category* D]
variable {U V Z : CochainComplex (ModuleCat.{v} A) ℤ ⥤ D}

private theorem flat_natural (s : U ⟶ Z) (k : V ⟶ Z) {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y)
    [sx : IsIso (s.app X)] [kx : IsIso (k.app X)] [sy : IsIso (s.app Y)] [ky : IsIso (k.app Y)] :
    U.map f ≫ (asIso (s.app Y) ≪≫ (asIso (k.app Y)).symm).hom =
      (asIso (s.app X) ≪≫ (asIso (k.app X)).symm).hom ≫ V.map f := by
  rw [← cancel_mono (k.app Y)]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    k.naturality, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id, s.naturality]

private theorem extend_from_flat (s : U ⟶ Z) (k : V ⟶ Z)
    (hu : ∀ ⦃X Y : CochainComplex (ModuleCat.{v} A) ℤ⦄ (f : X ⟶ Y), QuasiIso f → IsIso (U.map f))
    (hv : ∀ ⦃X Y : CochainComplex (ModuleCat.{v} A) ℤ⦄ (f : X ⟶ Y), QuasiIso f → IsIso (V.map f))
    (hs : ∀ X, flatModel X → IsIso (s.app X))
    (hk : ∀ X, flatModel X → IsIso (k.app X)) :
    Nonempty (U ≅ V) := by
  let e (X : CochainComplex (ModuleCat.{v} A) ℤ) (h : flatModel X) : U.obj X ≅ V.obj X :=
    let _ := hs X h
    let _ := hk X h
    asIso (s.app X) ≪≫ (asIso (k.app X)).symm
  have hn {X Y : CochainComplex (ModuleCat.{v} A) ℤ} (f : X ⟶ Y) (hx : flatModel X) (hy : flatModel Y) :
      U.map f ≫ (e Y hy).hom = (e X hx).hom ≫ V.map f :=
    flat_natural s k f (sx := hs X hx) (kx := hk X hx) (sy := hs Y hy) (ky := hk Y hy)
  choose P p hP hp he using (fun X : CochainComplex (ModuleCat.{v} A) ℤ ↦ flat_cover X)
  have hU (X) := hu (p X) (hp X)
  have hV (X) := hv (p X) (hp X)
  let d (X : CochainComplex (ModuleCat.{v} A) ℤ) : U.obj X ≅ V.obj X :=
    (asIso (U.map (p X))).symm ≪≫ e (P X) (hP X) ≪≫ asIso (V.map (p X))
  have hd (X) : U.map (p X) ≫ (d X).hom = (e (P X) (hP X)).hom ≫ V.map (p X) :=
    IsIso.hom_inv_id_assoc _ _
  refine ⟨NatIso.ofComponents d ?_⟩
  intro X Y f
  obtain ⟨R,a,b,hR,ha,w⟩ := flat_refinement (p X ≫ f) (p Y) (hp Y) (he Y)
  have := hu a ha
  rw [← cancel_epi (U.map (p X)), ← cancel_epi (U.map a)]
  calc
    _ = U.map (a ≫ p X ≫ f) ≫ (d Y).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (e R hR).hom ≫ V.map (b ≫ p Y) := by
      rw [w, U.map_comp, Category.assoc, hd, ← Category.assoc, hn b hR (hP Y),
        Category.assoc, V.map_comp]
    _ = _ := by
      rw [← w, V.map_comp, V.map_comp, ← Category.assoc (U.map (p X)), hd,
        Category.assoc, ← Category.assoc (U.map a), hn a hR (hP X), Category.assoc]

end Resolve

/-- The functor taking the mapping cone of multiplication by a scalar. -/
@[expose] def parameterCone (r : A) : CochainComplex (ModuleCat.{v} A) ℤ ⥤ CochainComplex (ModuleCat.{v} A) ℤ where
  obj K := mappingCone (r • 𝟙 K)
  map g := mappingCone.map _ _ g g
    (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
  map_id _ := mappingCone.map_id _
  map_comp _ _ := mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The scalar cone sends quasi-isomorphisms to isomorphisms after localization. -/
theorem cone_inverts (r : A) {K L : CochainComplex (ModuleCat.{v} A) ℤ} (g : K ⟶ L) (hg : QuasiIso g) :
    IsIso ((parameterCone r ⋙ DerivedCategory.Q).map g) := by
  let T := DerivedCategory.Q.mapTriangle.map
    (mappingCone.triangleMap (r • 𝟙 K) (r • 𝟙 L) g g
      (by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]))
  exact isIso₃_of_isIso₁₂ T (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _) (inferInstanceAs
      (IsIso (DerivedCategory.Q.map g))) (inferInstanceAs (IsIso (DerivedCategory.Q.map g)))

variable (φ : A →+* B) (r : A)

private def projectionUnit (P : CochainComplex (ModuleCat.{v} A) ℤ) :
    P ⟶ ((ModuleCat.restrictScalars.{v} φ).mapHomologicalComplex (.up ℤ)).obj
      (((ModuleCat.extendScalars.{v,v,v} φ).mapHomologicalComplex (.up ℤ)).obj P) where
  f i := (ModuleCat.extendRestrictScalarsAdj φ).unit.app (P.X i)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj φ).unit.naturality (P.d i j)).symm

private theorem projectionZero (hk : ∀ x : A, φ x = 0 ↔ r ∣ x)
    (hs : Function.Surjective φ) (P : CochainComplex (ModuleCat.{v} A) ℤ) : (r • 𝟙 P) ≫ projectionUnit φ P = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ((principal_unit φ r hk hs (P.X i)).1 _).2 ⟨x,rfl⟩

private def coneProjection (hk : ∀ x : A, φ x = 0 ↔ r ∣ x)
    (hs : Function.Surjective φ) :
    parameterCone r ⟶ (ModuleCat.extendScalars.{v,v,v} φ).mapHomologicalComplex (.up ℤ) ⋙
      (ModuleCat.restrictScalars.{v} φ).mapHomologicalComplex (.up ℤ) where
  app P := mappingCone.descShortComplex (ShortComplex.mk _ _ (projectionZero φ r hk hs P))
  naturality P N f := by
    let u : ShortComplex.mk _ _ (projectionZero φ r hk hs P) ⟶
        ShortComplex.mk _ _ (projectionZero φ r hk hs N) :=
      ⟨f, f, ((ModuleCat.restrictScalars.{v} φ).mapHomologicalComplex (.up ℤ)).map
        (((ModuleCat.extendScalars.{v,v,v} φ).mapHomologicalComplex (.up ℤ)).map f), by
        dsimp only [ShortComplex.mk]
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id], by
        apply HomologicalComplex.hom_ext
        intro i
        exact ((ModuleCat.extendRestrictScalarsAdj φ).unit.naturality (f.f i)).symm⟩
    exact mappingCone.descShortComplex_naturality u

private theorem coneProjection_flat (hk : ∀ x : A, φ x = 0 ↔ r ∣ x)
    (hs : Function.Surjective φ) (hr : IsRegular r) (P : CochainComplex (ModuleCat.{v} A) ℤ) (hP : flatModel P) :
    QuasiIso ((coneProjection φ r hk hs).app P) := by
  have hseq : (ShortComplex.mk _ _ (projectionZero φ r hk hs P)).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    have : Module.Flat A (P.X i) := hP.2 i
    have hg := principal_unit φ r hk hs (P.X i)
    exact ModuleCat.shortComplex_shortExact _ hg.1
      (Module.Flat.isSMulRegular_of_isRegular (M := P.X i) hr) hg.2
  exact mappingCone.quasiIso_descShortComplex hseq

private theorem natural_cone (hk : ∀ x : A, φ x = 0 ↔ r ∣ x)
    (hs : Function.Surjective φ) (hr : IsRegular r) :
    let D := derivedExtensionScalarsGeneral.{v,v,v} φ
    Nonempty (parameterCone r ⋙ DerivedCategory.Q ≅
      DerivedCategory.Q ⋙ D.functor ⋙ (ModuleCat.restrictScalars φ).mapDerivedCategory) := by
  intro D
  let U := ModuleCat.restrictScalars.{v} φ
  let Z := ((ModuleCat.extendScalars.{v,v,v} φ).mapHomologicalComplex (.up ℤ) ⋙
    (ModuleCat.restrictScalars.{v} φ).mapHomologicalComplex (.up ℤ)) ⋙ DerivedCategory.Q
  let s : parameterCone r ⋙ DerivedCategory.Q ⟶ Z :=
    Functor.whiskerRight (coneProjection φ r hk hs) _
  let k : DerivedCategory.Q ⋙ D.functor ⋙ U.mapDerivedCategory ⟶ Z :=
    Functor.whiskerRight D.comparison U.mapDerivedCategory ≫
      Functor.whiskerLeft ((ModuleCat.extendScalars.{v,v,v} φ).mapHomologicalComplex (.up ℤ)) U.mapDerivedCategoryFactors.hom
  refine extend_from_flat s k (fun {_ _} f ↦ cone_inverts r f) ?_ ?_ ?_
  · intro X Y f hf
    exact inferInstanceAs (IsIso (U.mapDerivedCategory.map (D.functor.map (DerivedCategory.Q.map f))))
  · intro X hx
    have := coneProjection_flat φ r hk hs hr X hx
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((coneProjection φ r hk hs).app X)))
  · intro X hx
    have := D.comparison_isIso_of_kFlat X hx.1
    let E := (ModuleCat.extendScalars.{v,v,v} φ).mapHomologicalComplex (.up ℤ)
    exact (U.mapDerivedCategory.mapIso (asIso (D.comparison.app X)) ≪≫
      U.mapDerivedCategoryFactors.app (E.obj X)).isIso_hom

end PrincipalReduction
-- Cone transport adapted from Part II, LaurentArtinSchreier/Total.lean.
open CochainComplex
section LiftCone
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} {M N : CochainComplex D ℤ}
    (f : K ⟶ K) (g : L ⟶ L) (s : M ⟶ M) (t : N ⟶ N)

local notation "H" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

private theorem cone_natural (x : K ⟶ L) (h : f ≫ x = x ≫ g)
    (h' : (H).map f ≫ (H).map x = (H).map x ≫ (H).map g) :
    (H).map (mappingCone.map f g x x h) ≫ (mappingCone.mapHomologicalComplexIso g F).hom =
      (mappingCone.mapHomologicalComplexIso f F).hom ≫
        mappingCone.map _ _ ((H).map x) ((H).map x) h' := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  ext n
  apply mappingCone.ext_from _ (n + 1) n rfl
  · simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
      mappingCone.map, ← Functor.map_comp]
  · simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso,
      mappingCone.map, ← Functor.map_comp]

private def transportCone {A B : CochainComplex D ℤ} (a : A ⟶ A) (b : B ⟶ B)
    (i : A ≅ B) (h : a ≫ i.hom = i.hom ≫ b) : mappingCone a ≅ mappingCone b where
  hom := mappingCone.map a b i.hom i.hom h
  inv := mappingCone.map b a i.inv i.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, h, i.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp only [i.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp only [i.inv_hom_id, mappingCone.map_id]

end LiftCone

section Lift

variable {A B : Type} [CommRing A] [CommRing B]

private theorem natural_liftCone (r : A) :
    let U := (moduleCatLift A).mapHomologicalComplex (.up ℤ)
    Nonempty (parameterCone r ⋙ U ≅ U ⋙ parameterCone (ULift.up r : ULift.{1} A)) := by
  intro U
  let t : ULift.{1} A := ULift.up r
  let e (K : CochainComplex (ModuleCat.{0} A) ℤ) :=
    mappingCone.mapHomologicalComplexIso (r • 𝟙 K) (moduleCatLift A) ≪≫
      transportCone (U.map (r • 𝟙 K)) (t • 𝟙 (U.obj K)) (Iso.refl _) (by
        rw [Iso.refl_hom, Category.comp_id, Category.id_comp]
        apply HomologicalComplex.hom_ext
        intro n
        rfl)
  refine ⟨NatIso.ofComponents e ?_⟩
  intro K L f
  have h : (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  have h' : U.map (r • 𝟙 K) ≫ U.map f = U.map f ≫ U.map (r • 𝟙 L) := by
    rw [← U.map_comp, h, U.map_comp]
  dsimp only [e, parameterCone, Functor.comp_map, Iso.trans_hom, transportCone, Iso.refl_hom, U, t]
  rw [← Category.assoc, cone_natural (moduleCatLift A) _ _ f h h', Category.assoc,
    Category.assoc, ← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [Category.comp_id, Category.id_comp]

open Stacks.DerivedCategoryComparisons (mapDerivedCategoryIsoOfNatIso)

private theorem restrict_lift (φ : A →+* B) :
    Nonempty ((ModuleCat.restrictScalars.{0} φ).mapDerivedCategory ⋙
        (moduleCatLift A).mapDerivedCategory ≅
      (moduleCatLift B).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars.{1} (uliftRingHom φ)).mapDerivedCategory) := by
  let e : ModuleCat.restrictScalars.{0} φ ⋙ moduleCatLift A ≅
      moduleCatLift B ⋙ ModuleCat.restrictScalars.{1} (uliftRingHom φ) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  exact ⟨Functor.mapDerivedCategoryCompIso _ _ ≪≫ mapDerivedCategoryIsoOfNatIso _ _ e ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm⟩

private theorem split_derived (φ : A →+* B) (σ : B →+* A) (h : φ.comp σ = RingHom.id B) :
    Nonempty ((ModuleCat.restrictScalars.{0} φ).mapDerivedCategory ⋙
      (moduleCatLift A).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{1} (uliftRingHom σ)).mapDerivedCategory ≅
      (moduleCatLift B).mapDerivedCategory) := by
  let f := uliftRingHom σ
  let g := uliftRingHom φ
  have hg : g.comp f = RingHom.id (ULift.{1} B) :=
    RingHom.ext (fun x ↦ congrArg ULift.up (RingHom.congr_fun h x.down))
  let i : ModuleCat.restrictScalars.{1} g ⋙ ModuleCat.restrictScalars f ≅ 𝟭 _ :=
    (ModuleCat.restrictScalarsComp' f g _ rfl).symm ≪≫ ModuleCat.restrictScalarsId' _ hg
  let j := Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} g)
      (ModuleCat.restrictScalars f) ≪≫ mapDerivedCategoryIsoOfNatIso _ _ i ≪≫
    Functor.mapDerivedCategoryIdIso _
  obtain ⟨d⟩ := restrict_lift φ
  exact ⟨Functor.isoWhiskerRight d (ModuleCat.restrictScalars f).mapDerivedCategory ≪≫
    Functor.isoWhiskerLeft (moduleCatLift B).mapDerivedCategory j⟩

/-- Derived specialization of power series, after the universe lift, is naturally the
scalar cone restricted along the constant-series inclusion. -/
theorem natural_specialization [IsDomain B] :
    let φ := PowerSeries.constantCoeff (R := B)
    let σ := PowerSeries.C (R := B)
    let U := (moduleCatLift (PowerSeries B)).mapHomologicalComplex (.up ℤ)
    let t : ULift.{1} (PowerSeries B) := ULift.up PowerSeries.X
    let R := (ModuleCat.restrictScalars.{1} (uliftRingHom σ)).mapDerivedCategory
    Nonempty (DerivedCategory.Q ⋙ derivedBaseChangeFunctor φ ⋙ (moduleCatLift B).mapDerivedCategory ≅
      U ⋙ parameterCone t ⋙ DerivedCategory.Q ⋙ R) := by
  intro φ σ U t R
  let r := PowerSeries.X (R := B)
  have hr : r ≠ 0 := PowerSeries.X_ne_zero
  have hk (x : PowerSeries B) : φ x = 0 ↔ r ∣ x := PowerSeries.X_dvd_iff.symm
  have hs : Function.Surjective φ := fun b ↦ ⟨PowerSeries.C b, PowerSeries.constantCoeff_C _⟩
  obtain ⟨a⟩ := natural_cone φ r hk hs (IsRegular.of_ne_zero hr)
  obtain ⟨b⟩ := split_derived φ σ (RingHom.ext PowerSeries.constantCoeff_C)
  obtain ⟨c⟩ := natural_liftCone r
  let L := moduleCatLift (PowerSeries B)
  let D := DerivedCategory.Q ⋙ derivedBaseChangeFunctor φ
  let e₁ := Functor.isoWhiskerLeft D b.symm
  let e₂ := Functor.isoWhiskerRight a.symm (L.mapDerivedCategory ⋙ R)
  let e₃ := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (parameterCone r)
    L.mapDerivedCategoryFactors) R
  let e₄ := Functor.isoWhiskerRight c (DerivedCategory.Q ⋙ R)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄⟩

end Lift

section SpecializationLift

variable {B : Type} [CommRing B] [IsDomain B]

/-- Derived constant-term base change commutes with the universe lift on objects. -/
theorem special_lift (Z : DerivedCategory (ModuleCat.{0} (PowerSeries B))) :
    let φ := PowerSeries.constantCoeff (R := B)
    let D := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{1,1,1}
      (uliftRingHom φ)).functor
    Nonempty ((moduleCatLift B).mapDerivedCategory.obj ((derivedBaseChangeFunctor φ).obj Z) ≅
      D.obj ((moduleCatLift (PowerSeries B)).mapDerivedCategory.obj Z)) := by
  intro φ D
  let r := PowerSeries.X (R := B)
  let t : ULift.{1} (PowerSeries B) := ULift.up r
  let q := uliftRingHom φ
  let σ := uliftRingHom (PowerSeries.C (R := B))
  have ht : t ≠ 0 := fun h ↦ PowerSeries.X_ne_zero (congrArg ULift.down h)
  have hkt (x : ULift.{1} (PowerSeries B)) : q x = 0 ↔ t ∣ x := by
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (PowerSeries.X_dvd_iff.mpr (congrArg ULift.down h))
      exact ⟨ULift.up y, congrArg ULift.up hy⟩
    · rintro ⟨y, rfl⟩
      exact congrArg ULift.up (PowerSeries.X_dvd_iff.mp ⟨y.down, rfl⟩)
  have hst : Function.Surjective q := fun b ↦
    ⟨ULift.up (PowerSeries.C b.down), congrArg ULift.up (PowerSeries.constantCoeff_C _)⟩
  have hqσ : q.comp σ = RingHom.id (ULift.{1} B) :=
    RingHom.ext fun x ↦ congrArg ULift.up (PowerSeries.constantCoeff_C x.down)
  let U := moduleCatLift (PowerSeries B)
  let T := (ModuleCat.restrictScalars.{1} q).mapDerivedCategory
  let R := (ModuleCat.restrictScalars.{1,1,1} σ).mapDerivedCategory
  let i : ModuleCat.restrictScalars.{1} q ⋙ ModuleCat.restrictScalars σ ≅ 𝟭 _ :=
    (ModuleCat.restrictScalarsComp' σ q _ rfl).symm ≪≫ ModuleCat.restrictScalarsId' _ hqσ
  let j : T ⋙ R ≅ 𝟭 _ := Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ i ≪≫
    Functor.mapDerivedCategoryIdIso _
  let K := DerivedCategory.Q.objPreimage Z
  let e := DerivedCategory.Q.objObjPreimageIso Z
  let L := (U.mapHomologicalComplex (.up ℤ)).obj K
  let E := derivedBaseChangeFunctor φ ⋙ (moduleCatLift B).mapDerivedCategory
  obtain ⟨a⟩ := natural_specialization (B := B)
  obtain ⟨b⟩ := natural_cone q t hkt hst (IsRegular.of_ne_zero ht)
  exact ⟨(E.mapIso e).symm ≪≫ a.app K ≪≫ R.mapIso (b.app L) ≪≫
    j.app (D.obj (DerivedCategory.Q.obj L)) ≪≫ D.mapIso
      ((U.mapDerivedCategoryFactors.app K).symm ≪≫ U.mapDerivedCategory.mapIso e)⟩

end SpecializationLift

section PrincipalCompletionHelpers

open Pretriangulated CochainComplex CountableMilnorTower
open CochainComplex.DerivedExtensionScalars

universe u

variable {A B : Type u} [CommRing A] [CommRing B]
local notation "Q" => DerivedCategory.Q

-- Derived extension annihilates scalars in the kernel of the ring map.
private theorem reduction_map_scalar_zero (φ : A →+* B) (t : A) (ht : φ t = 0)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (Q ⋙ (derivedExtensionScalarsGeneral.{u, u, u} φ).functor).map (t • 𝟙 K) = 0 := by
  let E := derivedExtensionScalarsGeneral.{u, u, u} φ
  let G := Q ⋙ E.functor
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} K
  have hi := E.comparison_isIso_of_kFlat P hP
  have : IsIso (G.map p) := inferInstanceAs (IsIso (E.functor.map ((Q).map p)))
  have hz : ((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map (t • 𝟙 P) = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    change (ModuleCat.extendScalars φ).map (t • 𝟙 (P.X i)) = 0
    let : Algebra A B := φ.toAlgebra
    apply ModuleCat.hom_ext
    change (t • (LinearMap.id : P.X i →ₗ[A] P.X i)).baseChange B = 0
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_id]
    change φ t • (LinearMap.id : TensorProduct A B (P.X i) →ₗ[B]
        TensorProduct A B (P.X i)) = 0
    rw [ht, zero_smul]
  have hzero : G.map (t • 𝟙 P) = 0 := by
    apply (cancel_mono (E.comparison.app P)).mp
    rw [E.comparison.naturality]
    change E.comparison.app P ≫ (Q).map
      (((ModuleCat.extendScalars φ).mapHomologicalComplex (.up ℤ)).map (t • 𝟙 P)) = _
    rw [hz, Functor.map_zero]
    exact (Limits.comp_zero).trans Limits.zero_comp.symm
  apply (cancel_epi (G.map p)).mp
  rw [← G.map_comp, show p ≫ (t • 𝟙 K) = (t • 𝟙 P) ≫ p by
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id],
    G.map_comp, hzero, zero_comp, comp_zero]

private def completionTower (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (derivedElemStep t K)

private def scalarTower (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Tower (A := A) :=
  Functor.ofOpSequence (X := fun _ => K) (fun _ => t • 𝟙 K)

private theorem completionTower_step (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (completionTower t K).map (homOfLE (Nat.le_succ n)).op = derivedElemStep t K n :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem scalarTower_step (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (scalarTower t K).map (homOfLE (Nat.le_succ n)).op = t • 𝟙 K :=
  Functor.ofOpSequence_map_homOfLE_succ _ _

private theorem step_square (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
  simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1), mul_comm]

private def completionAugment (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (Functor.const ℕᵒᵖ).obj K ⟶ completionTower t K :=
  NatTrans.ofOpSequence (fun n => mappingCone.inr (t ^ (n + 1) • 𝟙 K)) (fun n => by
    rw [completionTower_step, derivedElemStep_def]
    exact ((mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₂.trans
      (Category.id_comp _)).symm)

private def completionProjection (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    completionTower t K ⟶ scalarTower t (K⟦(1 : ℤ)⟧) :=
  NatTrans.ofOpSequence (fun n => (mappingCone.triangle (t ^ (n + 1) • 𝟙 K)).mor₃) (fun n => by
    rw [completionTower_step, scalarTower_step, derivedElemStep_def]
    have he := (mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₃.symm
    change _ ≫ _ = _ ≫ (t • 𝟙 K)⟦(1 : ℤ)⟧' at he
    have hs : (t • 𝟙 K)⟦(1 : ℤ)⟧' = t • 𝟙 (K⟦(1 : ℤ)⟧) := by
      apply HomologicalComplex.hom_ext
      intro i
      rfl
    rw [hs] at he
    exact he)

-- The degreewise split sequence of towers divides each cone into its two terms.
private def completionSequence (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    ShortComplex (Tower (A := A)) :=
  ShortComplex.mk (completionAugment t K) (completionProjection t K) (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K)).zero)

private theorem completionSequence_exact (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (completionSequence t K).ShortExact := by
  apply ShortComplex.shortExact_of_app
  intro n
  exact HomologicalComplex.shortExact_of_degreewise_shortExact
    (mappingCone.triangleRotateShortComplex (t ^ (n.unop + 1) • 𝟙 K))
    (fun i => (mappingCone.triangleRotateShortComplexSplitting _ i).shortExact)

-- The Milnor endomorphism of the scalar-transition tower becomes the identity after reduction.
private theorem scalarMilnor_zero (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ L : CochainComplex (ModuleCat.{u} A) ℤ, (Q ⋙ G).map (t • 𝟙 L) = 0) :
    IsZero (G.obj ((Q).obj (countableMilnorFunctor.obj (scalarTower t K)))) := by
  let X := ∏ᶜ (fun _ : ℕ => K)
  let d : X ⟶ X := oneMinusShift (scalarTower t K)
  let s : X ⟶ X := Pi.lift fun n : ℕ => Pi.π (fun _ : ℕ => K) (n + 1)
  have hd : d = 𝟙 X - (t • 𝟙 X) ≫ s := by
    apply Pi.hom_ext
    intro n
    have hπ : d ≫ Pi.π (fun _ : ℕ => K) n = Pi.π (fun _ : ℕ => K) n -
        Pi.π (fun _ : ℕ => K) (n + 1) ≫ (t • 𝟙 K) :=
      (oneMinusShift_π (scalarTower t K) n).trans
        (congrArg (fun g : K ⟶ K => Pi.π (fun _ : ℕ => K) n -
          Pi.π (fun _ : ℕ => K) (n + 1) ≫ g) (scalarTower_step t K n))
    have hsπ : s ≫ Pi.π (fun _ : ℕ => K) n = Pi.π (fun _ : ℕ => K) (n + 1) :=
      Pi.lift_comp_π _ _
    have hπ' : (𝟙 X - (t • 𝟙 X) ≫ s) ≫ Pi.π (fun _ : ℕ => K) n =
        Pi.π (fun _ : ℕ => K) n - Pi.π (fun _ : ℕ => K) (n + 1) ≫ (t • 𝟙 K) := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hsπ,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
    exact hπ.trans hπ'.symm
  apply (Triangle.isZero₁_iff_isIso₂ _ (G.map_distinguished _
    (DerivedCategory.mappingCocone_triangle_distinguished d))).mpr
  change IsIso ((Q ⋙ G).map d)
  rw [hd, Functor.map_sub, Functor.map_comp, hz, zero_comp, sub_zero, CategoryTheory.Functor.map_id]
  infer_instance

private def constantAugment (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    TowerAugmentation (A := A) ((Functor.const ℕᵒᵖ).obj K) :=
  TowerAugmentation.ofCone (constCone ℕᵒᵖ K)

private theorem constantAugment_quasiIso (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    QuasiIso (constantAugment K).augmentationMap := by
  have : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  apply quasiIso_augmentationMap_ofCone
  refine ⟨fun s => s.π.app ⟨0⟩, fun s n => ?_, fun s m hm => ?_⟩
  · have he := s.w (homOfLE (Nat.zero_le n.unop)).op
    change _ ≫ 𝟙 K = _ at he ⊢
    rw [Category.comp_id] at he ⊢
    exact he.symm
  · exact (Category.comp_id m).symm.trans (hm ⟨0⟩)

private def towerAugment (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    TowerAugmentation (completionTower t K) where
  source := K
  app n := mappingCone.inr (t ^ (n + 1) • 𝟙 K)
  naturality n := by
    rw [completionTower_step, derivedElemStep_def]
    exact (mappingCone.triangleMap _ _ _ _ (step_square t K n)).comm₂.trans
      (Category.id_comp _)

private theorem towerAugment_isIso (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ L : CochainComplex (ModuleCat.{u} A) ℤ, (Q ⋙ G).map (t • 𝟙 L) = 0) :
    IsIso ((Q ⋙ G).map (towerAugment t K).augmentationMap) := by
  have hd := DerivedCategory.triangleOfSES_distinguished
    (countableMilnorFunctor_map_shortExact _ (completionSequence_exact t K))
  have hi : IsIso ((Q ⋙ G).map (countableMilnorFunctor.map (completionAugment t K))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hd)).mp
      (scalarMilnor_zero t (K⟦(1 : ℤ)⟧) G hz)
  have hn := TowerAugmentation.augmentationMap_naturality (constantAugment K)
    (towerAugment t K) (𝟙 K) (completionAugment t K) (fun n => by
      exact (Category.id_comp _).trans (Category.id_comp _).symm)
  have he : (towerAugment t K).augmentationMap = _ := (Category.id_comp _).symm.trans hn
  have := constantAugment_quasiIso K
  have h₁ : IsIso ((Q ⋙ G).map (constantAugment K).augmentationMap) :=
    inferInstanceAs (IsIso (G.map ((Q).map (constantAugment K).augmentationMap)))
  have hcomp := (Q ⋙ G).map_comp (constantAugment K).augmentationMap
    (countableMilnorFunctor.map (completionAugment t K))
  have h₂ : IsIso ((Q ⋙ G).map (constantAugment K).augmentationMap ≫
      (Q ⋙ G).map (countableMilnorFunctor.map (completionAugment t K))) := IsIso.comp_isIso' h₁ hi
  exact ((congrArg (Q ⋙ G).map he).trans hcomp).symm ▸ h₂

private theorem completionMap_isIso (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (G : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    [G.CommShift ℤ] [G.IsTriangulated]
    (hz : ∀ L : CochainComplex (ModuleCat.{u} A) ℤ, (Q ⋙ G).map (t • 𝟙 L) = 0) :
    IsIso ((Q ⋙ G).map (derivedElemCompletionMap t K)) := by
  -- Identify the strict tower model with the specified completion, including its unit.
  have hd : derivedElemOneMinusShift t K = oneMinusShift (completionTower t K) := by
    apply Pi.hom_ext
    intro n
    exact (derivedElemOneMinusShift_π t K n).trans
      (((oneMinusShift_π (completionTower t K) n).trans
        (congrArg (fun g : derivedElemStage t K (n + 1) ⟶ derivedElemStage t K n =>
          Pi.π (derivedElemStage t K) n - Pi.π (derivedElemStage t K) (n + 1) ≫ g)
            (completionTower_step t K n))).symm)
  obtain ⟨h, hm⟩ := derivedElemCompletionMap_lift t K
  rw [hm]
  have aux (d : (∏ᶜ derivedElemStage t K) ⟶ (∏ᶜ derivedElemStage t K))
      (hd : d = oneMinusShift (completionTower t K))
      (hc : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom
        (Pi.lift (fun n : ℕ => mappingCone.inr (t ^ (n + 1) • 𝟙 K)) ≫ d) = 0) :
      IsIso ((Q ⋙ G).map (mappingCocone.lift d
        (Pi.lift (fun n : ℕ => mappingCone.inr (t ^ (n + 1) • 𝟙 K))) 0 hc)) := by
    subst d
    exact towerAugment_isIso t K G hz
  exact aux _ hd h

/-- Derived base change annihilating the completion parameter inverts the completion unit. -/
theorem specialization_completion_general (φ : A →+* B) (t : A) (ht : φ t = 0)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIso ((derivedExtensionScalarsGeneral.{u, u, u} φ).functor.map
      (DerivedCategory.Q.map (derivedElemCompletionMap t K))) :=
  completionMap_isIso t K _ (reduction_map_scalar_zero φ t ht)

end PrincipalCompletionHelpers

section RestrictedCoefficients

/-- K-injectivity is closed under cones of endomorphisms. -/
theorem cone_injective {C : Type*} [Category* C] [Abelian C]
    {I : CochainComplex C ℤ} (hi : I.IsKInjective) (f : I ⟶ I) :
    (mappingCone f).IsKInjective :=
  (isKInjective_two_out_of_three_of_distTriang (K := I) (L := I) (M := mappingCone f)
    _ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished f)).2.2 hi hi

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
variable {A B : Type 1} [CommRing A] [CommRing B] (σ : B →+* A)

/-- Restrict the coefficient ring of a module sheaf along a ring homomorphism. -/
@[expose] def restrictSheafCoefficients :
    Sheaf J (ModuleCat.{1} A) ⥤ Sheaf J (ModuleCat.{1} B) := by
  let F := ModuleCat.restrictScalars.{1,1,1} σ
  have : F.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} σ).isRightAdjoint
  exact sheafCompose J F

instance instRestrictSheafCoefficientsAdditive : (restrictSheafCoefficients J σ).Additive where
  map_add := rfl

/-- Restriction along a flat ring map preserves K-injectivity of complexes of module sheaves. -/
theorem flat_restrict_injective (hσ : σ.Flat)
    (I : CochainComplex (Sheaf J (ModuleCat.{1} A)) ℤ) (hi : I.IsKInjective) :
    IsKInjective (((restrictSheafCoefficients J σ).mapHomologicalComplex
      (.up ℤ)).obj I) := by
  let U := restrictSheafCoefficients J σ
  let E := Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{1,1,1} σ)
  have : (ModuleCat.restrictScalars.{1,1,1} σ).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} σ).isRightAdjoint
  let adj : E ⊣ U := Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{1,1,1} σ)
  have := extendScalars_preservesFiniteLimits_of_flat'.{1,1} σ hσ
  have hE : PreservesFiniteLimits E := by
    dsimp only [E, Sheaf.composeAndSheafify]
    constructor
    intro K _ _
    infer_instance
  have := adj.isLeftAdjoint
  have : E.Additive := Functor.additive_of_preserves_binary_products _
  have : U.Additive := instRestrictSheafCoefficientsAdditive J σ
  exact isKInjective_mapHomologicalComplex_of_exact U E adj I

end RestrictedCoefficients

section AffineTransfer

variable {D : Type 1} [Category.{0} D] {R : Type 1} [CommRing R]

private def assembled (F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ) :
    CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ where
  X i := F ⋙ HomologicalComplex.eval _ _ i
  d i j := Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
  shape i j h := NatTrans.ext (funext fun U ↦ (F.obj U).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U ↦ (F.obj U).d_comp_d i j k)

private def assembleMap {F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ}
    {K : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ} (a : F ⟶ K.asFunctor) :
    assembled F ⟶ K where
  f i := { app := fun U ↦ (a.app U).f i
           naturality := fun _ _ g ↦ congrArg (fun f ↦ f.f i) (a.naturality g) }
  comm' i j _ := NatTrans.ext (funext fun U ↦ (a.app U).comm i j)

variable {C : Type 2} [Category.{1} C] [Abelian C]

private instance invAdditive (J : GrothendieckTopology D)
    (E : C ⥤ Sheaf J (ModuleCat.{1} R)) [E.IsEquivalence] [E.Additive] :
    E.inv.Additive := by
  let e := E.asEquivalence
  have : e.functor.Additive := inferInstanceAs E.Additive
  exact Equivalence.inverse_additive e

private theorem recover_sheaf (J : GrothendieckTopology D)
    (E : C ⥤ Sheaf J (ModuleCat.{1} R)) [E.IsEquivalence] [E.Additive]
    {F : Dᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ} (I : CochainComplex C ℤ)
    (a : F ⟶ (((E ⋙ sheafToPresheaf J _).mapHomologicalComplex (.up ℤ)).obj I).asFunctor)
    (ha : ∀ U, QuasiIso (a.app U)) :
    Nonempty (DerivedCategory.Q.obj
      (((presheafToSheaf J (ModuleCat.{1} R) ⋙ E.inv).mapHomologicalComplex (.up ℤ)).obj
        (assembled F)) ≅ DerivedCategory.Q.obj I) := by
  let L := presheafToSheaf J (ModuleCat.{1} R) ⋙ E.inv
  let T := E ⋙ sheafToPresheaf J _
  let adj : L ⊣ T := (sheafificationAdjunction J _).comp E.asEquivalence.symm.toAdjunction
  let d : T ⋙ L ≅ 𝟭 C := asIso adj.counit
  let e := Functor.mapHomologicalComplexCompIso d (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso C (.up ℤ)
  have : QuasiIso (assembleMap a) :=
    (HomologicalComplex.quasiIso_iff_evaluation _).2 fun U ↦ ha U
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have h := HomologicalComplex.quasiIso_map_of_preservesHomology (assembleMap a) L
  exact ⟨asIso (DerivedCategory.Q.map ((L.mapHomologicalComplex (.up ℤ)).map (assembleMap a))) ≪≫
    DerivedCategory.Q.mapIso (e.app I)⟩

/-- Evaluation of a complex of small étale sheaves on the affine étale basis. -/
@[expose] def affineSections (Y : Scheme.{0}) (I : CochainComplex
    (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R)) ℤ) :
    Y.AffineEtaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ :=
  (Scheme.AffineEtale.Spec Y).op ⋙
    (((sheafToPresheaf Y.smallEtaleTopology _).mapHomologicalComplex (.up ℤ)).obj I).asFunctor

/-- A natural span of objectwise quasi-isomorphisms on the affine étale basis identifies
the two complexes of sheaves in the derived category. -/
theorem compare_affine (Y : Scheme.{0}) (I L : CochainComplex
    (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R)) ℤ)
    (F : Y.AffineEtaleᵒᵖ ⥤ CochainComplex (ModuleCat.{1} R) ℤ)
    (a : F ⟶ affineSections Y I) (b : F ⟶ affineSections Y L)
    (ha : ∀ U, QuasiIso (a.app U)) (hb : ∀ U, QuasiIso (b.app U)) :
    Nonempty (DerivedCategory.Q.obj I ≅ DerivedCategory.Q.obj L) := by
  let A := ModuleCat.{1} R
  let T := Scheme.AffineEtale.Spec Y
  let J := Scheme.AffineEtale.topology Y
  let E := T.sheafPushforwardContinuous A J Y.smallEtaleTopology
  have : T.IsOneHypercoverDense.{0} J Y.smallEtaleTopology := inferInstanceAs
    ((Scheme.AffineEtale.Spec Y).IsOneHypercoverDense.{0}
      (Scheme.AffineEtale.topology Y) Y.smallEtaleTopology)
  have : HasLimitsOfSize.{0, 0} A := hasLimitsOfSizeShrink.{0, 0, 1, 1} _
  have : E.IsEquivalence := Functor.isEquivalence_of_isOneHypercoverDense.{0} T J _ A
  have : E.Additive := ⟨by intros; rfl⟩
  obtain ⟨u⟩ := recover_sheaf (R := R) J E (F := F) I a ha
  obtain ⟨v⟩ := recover_sheaf (R := R) J E (F := F) L b hb
  exact ⟨u.symm ≪≫ v⟩

end AffineTransfer


section ConeNaturality

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [Preadditive 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]
  [Preadditive 𝒟]
  [HasBinaryBiproducts 𝒞] [HasBinaryBiproducts 𝒟]

/-- The comparison `H(cone φ) ≅ cone(Hφ)` is natural in the additive functor `H`. -/
theorem mapHomologicalComplexIso_naturality {H H' : 𝒞 ⥤ 𝒟} [H.Additive] [H'.Additive]
    (τ : H ⟶ H') {K L : CochainComplex 𝒞 ℤ} (φ : K ⟶ L) :
    (CochainComplex.mappingCone.mapHomologicalComplexIso φ H).hom ≫
        CochainComplex.mappingCone.map ((H.mapHomologicalComplex _).map φ)
          ((H'.mapHomologicalComplex _).map φ)
          ((NatTrans.mapHomologicalComplex τ _).app K)
          ((NatTrans.mapHomologicalComplex τ _).app L)
          ((NatTrans.mapHomologicalComplex τ _).naturality φ) =
      (NatTrans.mapHomologicalComplex τ _).app (CochainComplex.mappingCone φ) ≫
        (CochainComplex.mappingCone.mapHomologicalComplexIso φ H').hom := by
  ext n
  dsimp [CochainComplex.mappingCone.mapHomologicalComplexIso]
  simp only [CochainComplex.mappingCone.mapHomologicalComplexXIso_eq φ H n (n + 1) rfl,
    CochainComplex.mappingCone.mapHomologicalComplexXIso_eq φ H' n (n + 1) rfl,
    CochainComplex.mappingCone.mapHomologicalComplexXIso'_hom,
    CochainComplex.mappingCone.map, Preadditive.add_comp, Category.assoc,
    CochainComplex.mappingCone.inl_v_desc_f, CochainComplex.mappingCone.inr_f_desc_f,
    Preadditive.comp_add]
  simp only [← Category.assoc]
  simp

end ConeNaturality

end Masullo.ADIII.DeformedDeRhamReduction
