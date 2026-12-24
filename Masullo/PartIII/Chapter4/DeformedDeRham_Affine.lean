module

public import Masullo.PartIII.Chapter4.DeformedDeRham_Reduction
public import Masullo.PartIII.Chapter4.DeformedDeRham_GlobalAlgebra
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.Algebra.Category.Ring.FilteredColimits
import TauCeti.RingTheory.AdicCompletion.Extended
public import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Specialization on the affine basis in Complete III.4.2.4.2, p. 323.
The projection from the scalar cone must be natural at the level of complexes,
so it can be composed with the maps from a common algebra on presentations. -/

public section
noncomputable section
namespace Masullo.ADIII.DeformedDeRhamAffine

open CategoryTheory Limits CochainComplex DeformedDeRhamReduction
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

section Filtered
variable {B : Type 1} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J]

/-- A map from a filtered colimit to a fixed complex is a quasi-isomorphism
if its composite with every structure map is one. -/
theorem quasiIso_desc (F : J ⥤ CochainComplex (ModuleCat.{1} B) ℤ)
    {P : CochainComplex (ModuleCat.{1} B) ℤ} (f : colimit F ⟶ P)
    (h : ∀ j, QuasiIso (colimit.ι F j ≫ f)) : QuasiIso f := by
  obtain ⟨j⟩ := IsFiltered.nonempty (C := J)
  have hi : QuasiIso (colimit.ι F j) := by
    refine (quasiIso_iff _).mpr fun n ↦ ?_
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let T := HomologicalComplex.homologyFunctor (ModuleCat.{1} B) (.up ℤ) n
    have := AB5OfSize_shrink.{0,0,1,1} (ModuleCat.{1} B)
    have hT : PreservesColimitsOfShape J T := inferInstanceAs (PreservesColimitsOfShape J
      (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
    have he : (F ⋙ T).IsEventuallyConstantFrom j := by
      intro k u
      have := h k
      have hq : QuasiIso (F.map u) := by
        rw [← quasiIso_iff_comp_right _ (colimit.ι F k ≫ f), ← Category.assoc, colimit.w]
        exact h j
      exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp ((quasiIso_iff _).mp hq n)
    exact he.isIso_ι_of_isColimit (isColimitOfPreserves T (colimit.isColimit F))
  exact (quasiIso_iff_comp_left (colimit.ι F j) f).mp (h j)

end Filtered

section Ordinary
variable {A B : Type} [CommRing A] [CommRing B]
local notation "c" => ComplexShape.up ℤ

-- The tensor calculation for the unit is the principal-quotient calculation
-- from DeformedDeRham_Reduction, used here before passage to the derived category.
private theorem principal_unit (φ : A →+* B) (r : A)
    (hk : ∀ x : A, φ x = 0 ↔ r ∣ x) (hs : Function.Surjective φ) (N : ModuleCat.{0} A) :
    let η := (ModuleCat.extendRestrictScalarsAdj.{0} φ).unit.app N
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

variable (φ : A →+* B) (r : A)

private def projectionUnit (P : CochainComplex (ModuleCat.{0} A) ℤ) :
    P ⟶ ((ModuleCat.restrictScalars.{0} φ).mapHomologicalComplex (.up ℤ)).obj
      (((ModuleCat.extendScalars.{0,0,0} φ).mapHomologicalComplex (.up ℤ)).obj P) where
  f i := (ModuleCat.extendRestrictScalarsAdj φ).unit.app (P.X i)
  comm' i j _ := ((ModuleCat.extendRestrictScalarsAdj φ).unit.naturality (P.d i j)).symm

local notation "U" => Functor.mapHomologicalComplex (moduleCatLift A) c
local notation "V" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) c
local notation "W" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars φ) c

private theorem projection_zero (hk : ∀ x : A, φ x = 0 ↔ r ∣ x) (hs : Function.Surjective φ)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) :
    ((ULift.up r : ULift.{1} A) • 𝟙 ((U).obj P)) ≫ (U).map (projectionUnit φ P) = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact congrArg ULift.up (((principal_unit φ r hk hs (P.X i)).1 (r • x.down)).2 ⟨x.down, rfl⟩)

private def projection (hk : ∀ x : A, φ x = 0 ↔ r ∣ x) (hs : Function.Surjective φ) :
    (U) ⋙ parameterCone (ULift.up r : ULift.{1} A) ⟶ (V) ⋙ (W) ⋙ (U) where
  app P := mappingCone.descShortComplex (ShortComplex.mk _ _ (projection_zero φ r hk hs P))
  naturality P N f := by
    let u : ShortComplex.mk _ _ (projection_zero φ r hk hs P) ⟶
        ShortComplex.mk _ _ (projection_zero φ r hk hs N) :=
      ⟨(U).map f, (U).map f, (U).map ((W).map ((V).map f)), by
        dsimp only [ShortComplex.mk]
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id], by
        dsimp only [ShortComplex.mk]
        rw [← Functor.map_comp, ← Functor.map_comp]
        apply congrArg (U).map
        apply HomologicalComplex.hom_ext
        intro i
        exact ((ModuleCat.extendRestrictScalarsAdj φ).unit.naturality (f.f i)).symm⟩
    exact mappingCone.descShortComplex_naturality u

private theorem projection_qi (hk : ∀ x : A, φ x = 0 ↔ r ∣ x) (hs : Function.Surjective φ)
    (P : CochainComplex (ModuleCat.{0} A) ℤ)
    (hr : ∀ i, IsSMulRegular (P.X i) r) : QuasiIso ((projection φ r hk hs).app P) := by
  apply mappingCone.quasiIso_descShortComplex
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let η := (ModuleCat.extendRestrictScalarsAdj φ).unit.app (P.X i)
  have hg : Function.Exact (fun x : P.X i ↦ r • x) η ∧ Function.Surjective η :=
    principal_unit φ r hk hs (P.X i)
  have hz : (r • 𝟙 (P.X i)) ≫ η = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ (hg.1 _).2 ⟨x, rfl⟩)
  have he : (ShortComplex.mk _ _ hz).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hg.1 (hr i) hg.2
  exact he.map_of_exact (moduleCatLift A)

private theorem split_constants (σ : B →+* A) (h : φ.comp σ = RingHom.id B) :
    let L := (ModuleCat.restrictScalars (uliftRingHom σ)).mapHomologicalComplex c
    Nonempty ((W) ⋙ (U) ⋙ L ≅ (moduleCatLift B).mapHomologicalComplex c) := by
  intro L
  let f := uliftRingHom σ
  let g := uliftRingHom φ
  have hg : g.comp f = RingHom.id (ULift.{1} B) :=
    RingHom.ext (fun x ↦ congrArg ULift.up (RingHom.congr_fun h x.down))
  let i : ModuleCat.restrictScalars.{1} g ⋙ ModuleCat.restrictScalars f ≅ 𝟭 _ :=
    (ModuleCat.restrictScalarsComp' f g _ rfl).symm ≪≫ ModuleCat.restrictScalarsId' _ hg
  let d : ModuleCat.restrictScalars.{0} φ ⋙ moduleCatLift A ≅
      moduleCatLift B ⋙ ModuleCat.restrictScalars.{1} g :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let e := Functor.isoWhiskerRight d (ModuleCat.restrictScalars f) ≪≫
    Functor.isoWhiskerLeft (moduleCatLift B) i
  exact ⟨Functor.mapHomologicalComplexCompIso e c⟩

end Ordinary

section Comparison

variable (B : Type) [CommRing B]
local notation "S" => PowerSeries B
local notation "c" => ComplexShape.up ℤ

/-- The scalar-cone model on the lifted complex, regarded over the coefficient ring. -/
@[expose] def reduce :=
  (moduleCatLift S).mapHomologicalComplex c ⋙ parameterCone (ULift.up PowerSeries.X : ULift.{1} S) ⋙
    (ModuleCat.restrictScalars.{1} (uliftRingHom (PowerSeries.C (R := B)))).mapHomologicalComplex c

/-- Reduction by the scalar cone preserves quasi-isomorphisms. -/
theorem reduce_qi {X Y : CochainComplex (ModuleCat.{0} S) ℤ} (f : X ⟶ Y)
    (hf : QuasiIso f) : QuasiIso ((reduce B).map f) := by
  let t : ULift.{1} S := ULift.up PowerSeries.X
  let u := ((moduleCatLift S).mapHomologicalComplex c).map f
  have hu : QuasiIso u := HomologicalComplex.quasiIso_map_of_preservesHomology f (moduleCatLift S)
  have : QuasiIso ((parameterCone t).map u) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (cone_inverts t u hu)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology ((parameterCone t).map u)
    (ModuleCat.restrictScalars.{1} (uliftRingHom (PowerSeries.C (R := B))))

private theorem regular_extend (K : CochainComplex (ModuleCat.{0} S) ℕ)
    (hr : ∀ n, IsSMulRegular (K.X n) (PowerSeries.X : S)) (i : ℤ) :
    IsSMulRegular ((K.extend ComplexShape.embeddingUpNat).X i) (PowerSeries.X : S) := by
  let e := ComplexShape.embeddingUpNat
  by_cases hi : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := hi
    let iso := K.extendXIso e hn
    exact IsSMulRegular.of_injective iso.hom.hom (ConcreteCategory.bijective_of_isIso iso.hom).1
      (hr n)
  · have := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X e i fun n hn ↦ hi ⟨n, hn⟩)
    exact Function.injective_of_subsingleton _

/-- On termwise h-regular nonnegative complexes the scalar cone maps naturally by
a quasi-isomorphism to ordinary reduction. This includes extension by zero and the
coefficient universe change used on the affine étale site. -/
theorem to_ordinary :
    let E := (ModuleCat.extendScalars (PowerSeries.constantCoeff (R := B))).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let L := ComplexShape.embeddingUpNat.extendFunctor _ ⋙ (moduleCatLift B).mapHomologicalComplex c
    ∃ a : ComplexShape.embeddingUpNat.extendFunctor _ ⋙ reduce B ⟶ E ⋙ L,
      ∀ K, (∀ n, IsSMulRegular (K.X n) (PowerSeries.X : S)) → QuasiIso (a.app K) := by
  intro E L
  let φ := PowerSeries.constantCoeff (R := B)
  let σ := PowerSeries.C (R := B)
  let r : S := PowerSeries.X
  have hk (x : S) : φ x = 0 ↔ r ∣ x := PowerSeries.X_dvd_iff.symm
  have hs : Function.Surjective φ := fun b ↦ ⟨σ b, PowerSeries.constantCoeff_C _⟩
  let Z := ComplexShape.embeddingUpNat
  let G := ModuleCat.extendScalars φ
  let R := ModuleCat.restrictScalars.{1} (uliftRingHom σ)
  let p := Functor.whiskerRight (projection φ r hk hs) (R.mapHomologicalComplex c)
  obtain ⟨b⟩ := split_constants φ σ (RingHom.ext PowerSeries.constantCoeff_C)
  let u : Z.extendFunctor _ ⋙ G.mapHomologicalComplex c ≅ E ⋙ Z.extendFunctor _ :=
    NatIso.ofComponents (fun K ↦ (HomologicalComplex.mapHomologicalComplexExtendIso G K Z).symm)
      (fun a ↦ HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality G _ a Z)
  let v := Functor.isoWhiskerLeft (Z.extendFunctor _ ⋙ G.mapHomologicalComplex c) b ≪≫
    Functor.isoWhiskerRight u ((moduleCatLift B).mapHomologicalComplex c)
  refine ⟨Functor.whiskerLeft (Z.extendFunctor _) p ≫ v.hom, fun K hr ↦ ?_⟩
  have := projection_qi φ r hk hs (K.extend Z) (regular_extend B K hr)
  have hp : QuasiIso (p.app (K.extend Z)) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology
      ((projection φ r hk hs).app (K.extend Z)) R
  exact quasiIso_comp (p.app (K.extend Z)) (v.hom.app K) (hφ := hp)

end Comparison
section ModHelpers
open DeformedDeRhamGlobal

variable {B : Type} [CommRing B] {t : B}
open scoped Pointwise

-- Reduction of a completed module by the parameter is unchanged.
private theorem complete_quotient {X Y Z : ModuleCat.{0} B} {f : X ⟶ Y}
    (hf : Completes t f) (p : Y ⟶ Z) (hp : Function.Exact (fun y : Y ↦ t • y) p)
    (hs : Function.Surjective p) :
    Function.Exact (fun x : X ↦ t • x) (f ≫ p) ∧ Function.Surjective (f ≫ p) := by
  obtain ⟨e, he⟩ := hf
  let I := Ideal.span {t}
  have hv (y : AdicCompletion I X) : AdicCompletion.eval I X 1 y = 0 ↔
      ∃ z : AdicCompletion I X, t • z = y := by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval
      (Submodule.fg_span_singleton _), pow_one, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, Submodule.mem_top, hz⟩⟩
  constructor
  · intro x
    refine (hp (f x)).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hz : AdicCompletion.eval I X 1 (AdicCompletion.of I X x) = 0 :=
        (hv _).mpr ⟨e.symm y, e.injective (by rw [map_smul, LinearEquiv.apply_symm_apply, he]; exact hy)⟩
      have hx : x ∈ I ^ 1 • (⊤ : Submodule B X) := (Submodule.Quotient.mk_eq_zero _).mp hz
      rw [pow_one, Submodule.ideal_span_singleton_smul] at hx
      obtain ⟨z, _, hz⟩ := hx
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨f z, (map_smul f.hom _ _).symm⟩
  · intro z
    obtain ⟨y, rfl⟩ := hs z
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I X 1 (e.symm y))
    have hm : AdicCompletion.eval I X 1 (AdicCompletion.of I X x - e.symm y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hx
    obtain ⟨w, hw⟩ := (hv _).mp hm
    refine ⟨x, sub_eq_zero.mp ?_⟩
    have hw' : t • e w = f x - y := by
      rw [← map_smul, hw, map_sub, he, LinearEquiv.apply_symm_apply]
    exact (map_sub p.hom _ _).symm.trans ((hp _).mpr ⟨e w, hw'⟩)

variable {A : Type} [CommRing A]
local notation "X₀" => (PowerSeries.X : PowerSeries A)
local notation "q₀" => PowerSeries.constantCoeff (R := A)
local notation "E₀" => ModuleCat.extendScalars q₀
local notation "U₀" => ModuleCat.restrictScalars q₀

private theorem unit_X (N : ModuleCat.{0} (PowerSeries A)) :
    let η := (ModuleCat.extendRestrictScalarsAdj q₀).unit.app N
    Function.Exact (fun x : N ↦ X₀ • x) η ∧ Function.Surjective η :=
  principal_unit q₀ X₀ (fun _ ↦ PowerSeries.X_dvd_iff.symm)
    (fun b ↦ ⟨PowerSeries.C b, PowerSeries.constantCoeff_C _⟩) N

/-- The completion unit is an isomorphism after ordinary specialization. -/
theorem completion_iso {X Y : ModuleCat.{0} (PowerSeries A)} (f : X ⟶ Y)
    (hf : Completes X₀ f) : IsIso ((E₀).map f) := by
  let η := (ModuleCat.extendRestrictScalarsAdj q₀).unit
  let g := (U₀).map ((E₀).map f)
  have he : (η.app X) ≫ g = f ≫ η.app Y := (η.naturality f).symm
  obtain ⟨h, hs⟩ := complete_quotient hf (η.app Y) (unit_X Y).1 (unit_X Y).2
  rw [← he] at h hs
  have hg : IsIso g := by
    apply (ConcreteCategory.isIso_iff_bijective g).mpr
    refine ⟨?_, fun b ↦ ?_⟩
    · intro a b hab
      obtain ⟨x, hx⟩ := (unit_X X).2 (a - b)
      have hz : g ((η.app X) x) = 0 := by
        rw [hx, map_sub, hab, sub_self]
      exact sub_eq_zero.mp (hx.symm.trans (((unit_X X).1 x).2 ((h x).1 hz)))
    · obtain ⟨x, hx⟩ := hs b
      exact ⟨(η.app X) x, hx⟩
  exact isIso_of_reflects_iso _ (U₀)

private def reductionSequence (K : CochainComplex (ModuleCat.{0} (PowerSeries A)) ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{0} (PowerSeries A)) ℕ) :=
  ShortComplex.mk (X₀ • 𝟙 K)
    ((NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj q₀).unit (.up ℕ)).app K)
    (by
      apply HomologicalComplex.hom_ext
      intro i
      exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ ((unit_X (K.X i)).1 _).mpr ⟨x, rfl⟩))

private theorem reduction_exact (K : CochainComplex (ModuleCat.{0} (PowerSeries A)) ℕ)
    (hr : ∀ i, IsSMulRegular (K.X i) X₀) : (reductionSequence K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact ModuleCat.shortComplex_shortExact _ (unit_X (K.X i)).1 (hr i) (unit_X (K.X i)).2

/-- On termwise regular complexes ordinary reduction preserves quasi-isomorphisms. -/
theorem regular_mod_qi {K L : CochainComplex (ModuleCat.{0} (PowerSeries A)) ℕ}
    (f : K ⟶ L) (hk : ∀ n, IsSMulRegular (K.X n) X₀)
    (hl : ∀ n, IsSMulRegular (L.X n) X₀) (hf : QuasiIso f) :
    QuasiIso (((E₀).mapHomologicalComplex (.up ℕ)).map f) := by
  let g := ((U₀).mapHomologicalComplex (.up ℕ)).map (((E₀).mapHomologicalComplex (.up ℕ)).map f)
  let a : reductionSequence K ⟶ reductionSequence L :=
    ⟨f, f, g, by
      change f ≫ (X₀ • 𝟙 L) = (X₀ • 𝟙 K) ≫ f
      rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id], by
      apply HomologicalComplex.hom_ext
      intro i
      exact (ModuleCat.extendRestrictScalarsAdj q₀).unit.naturality (f.f i)⟩
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (U₀)).mp
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ a
    (reduction_exact K hk) (reduction_exact L hl) hf hf

/-- In the colimit of all finite subsets it suffices to test regularity on
subsets containing a generating set. -/
theorem regular_cofinal {A J : Type} [CommRing A] [SmallCategory J]
    [IsFiltered J] (D : J ⥤ CommAlgCat.{0} A) (t : A)
    (h : ∀ j, ∃ (k : J) (_ : j ⟶ k), IsSMulRegular (D.obj k) t) : IsSMulRegular (↑(colimit D : CommAlgCat.{0} A)) t := by
  let G := (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat
  let T := G.mapCocone (colimit.cocone D)
  have hT : IsColimit T := isColimitOfPreserves G (colimit.isColimit D)
  intro x y he
  obtain ⟨i, x', rfl⟩ := Types.jointly_surjective_of_isColimit hT x
  obtain ⟨j, y', rfl⟩ := Types.jointly_surjective_of_isColimit hT y
  let xᵢ : D.obj i := x'
  let yⱼ : D.obj j := y'
  have hxy : T.ι.app i (t • xᵢ) = T.ι.app j (t • yⱼ) :=
    ((colimit.ι D i).hom.toLinearMap.map_smul t x').trans
      (he.trans ((colimit.ι D j).hom.toLinearMap.map_smul t y').symm)
  obtain ⟨k, f, g, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hT).mp hxy
  have hk' : t • (D.map f).hom x' = t • (D.map g).hom y' :=
    ((D.map f).hom.toLinearMap.map_smul t x').symm.trans
      (hk.trans ((D.map g).hom.toLinearMap.map_smul t y'))
  obtain ⟨l, u, hu⟩ := h k
  have hl : t • (D.map (f ≫ u)).hom x' = t • (D.map (g ≫ u)).hom y' := by
    rw [D.map_comp, D.map_comp]
    exact ((D.map u).hom.toLinearMap.map_smul t _).symm.trans
      ((congrArg (D.map u).hom hk').trans ((D.map u).hom.toLinearMap.map_smul t _))
  exact (Types.FilteredColimit.isColimit_eq_iff _ hT).mpr ⟨l, f ≫ u, g ≫ u, hu hl⟩

end ModHelpers

end Masullo.ADIII.DeformedDeRhamAffine
