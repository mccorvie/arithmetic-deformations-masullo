module

public import Masullo.PartIV.Chapter2.HigherDirectImages_Cup
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Masullo.PartIV.Chapter2.HigherDirectImages_Descent_Imports

/-! Complete III.4.4.3.1, pp. 339–340. Descent and transport of Frobenius. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Descent

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Limits
open CochainComplex.DerivedExtensionScalars
open StacksDraft.DerivedExtensionScalarsComp
open DerivedCategory (Q)
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
local notation "bc" => derivedBaseChangeFunctor
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher

private theorem cohomologyUnit_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {J : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc f).obj K ⟶ J) (a : ℤ) (z : coh K a) :
    let adj := (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
    cohomologyUnit f m a z =
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).map (adj.homEquiv K J m) ≫
        ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso a).hom.app J).hom z := by
  rw [cohomologyUnit_eq]
  rfl

private theorem square {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K K' : DerivedCategory (ModuleCat.{0} A)} {J J' : DerivedCategory (ModuleCat.{0} B)}
    (l : K ⟶ K') (m : (bc f).obj K ⟶ J) (m' : (bc f).obj K' ⟶ J')
    (e : J ⟶ J') (hs : m ≫ e = (bc f).map l ≫ m') (a : ℤ) (z : coh K a) :
    (DerivedCategory.homologyFunctor _ a).map e (cohomologyUnit f m a z) =
      cohomologyUnit f m' a ((DerivedCategory.homologyFunctor _ a).map l z) := by
  let adj : bc f ⊣ (ModuleCat.restrictScalars f).mapDerivedCategory :=
    (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) a
  let U := ModuleCat.restrictScalars.{0} f
  let d := (U.mapDerivedCategoryHomologyIso a).hom
  have eq : H.map (adj.homEquiv K J m) ≫ d.app J ≫
      U.map ((DerivedCategory.homologyFunctor _ a).map e) =
      H.map l ≫ H.map (adj.homEquiv K' J' m') ≫ d.app J' := by
    rw [← Functor.comp_map, ← d.naturality, Functor.comp_map, ← Category.assoc,
      ← Functor.map_comp, ← adj.homEquiv_naturality_right, hs, adj.homEquiv_naturality_left,
      Functor.map_comp, Category.assoc]
  erw [cohomologyUnit_apply, cohomologyUnit_apply]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) z

section Completion

open Pretriangulated
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
universe u
variable {A : Type u} [CommRing A]

-- The scalar of a cone acts nilpotently, so each member of the Milnor tower
-- is complete. This works in both universes of the section comparison.
private theorem stage_complete (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℕ) :
    IsDerivedCompleteAt (Q.obj (derivedElemStage t K n)) t := by
  let a := t ^ (n + 1)
  let T := Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (a • 𝟙 K))
  have hT := DerivedCategory.mappingCone_triangle_distinguished (a • 𝟙 K)
  have h₁ : Q.map (a • 𝟙 K) = a • 𝟙 _ := by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  have h₂ : a • T.mor₂ = 0 := by
    have h := comp_distTriang_mor_zero₁₂ T hT
    change Q.map (a • 𝟙 K) ≫ T.mor₂ = 0 at h
    rwa [h₁, Linear.smul_comp, Category.id_comp] at h
  have h₃ : a • T.mor₃ = 0 := by
    have h := comp_distTriang_mor_zero₃₁ T hT
    change T.mor₃ ≫ (Q.map (a • 𝟙 K))⟦(1 : ℤ)⟧' = 0 at h
    erw [h₁, Functor.Linear.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
      Category.comp_id] at h
    exact h
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ T hT (a • 𝟙 T.obj₃) (by
    rw [Linear.smul_comp, Category.id_comp, h₃])
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨(n + 1) + (n + 1), End.ext ?_⟩
  rw [smul_id_pow, End.zero_asHom, pow_add]
  change (a * a) • 𝟙 T.obj₃ = 0
  rw [mul_smul, hs, ← Linear.comp_smul, h₂, comp_zero]

private theorem complete_cocone (t : A) (P : ℕ → CochainComplex (ModuleCat.{u} A) ℤ)
    (u : (∏ᶜ P) ⟶ ∏ᶜ P) (hp : ∀ n, IsDerivedCompleteAt (Q.obj (P n)) t) :
    IsDerivedCompleteAt (Q.obj (CochainComplex.mappingCocone u)) t := by
  have : PreservesLimitsOfShape (Discrete ℕ) (Q (C := ModuleCat.{u} A)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have hP : IsDerivedCompleteAt (Q.obj (∏ᶜ P)) t :=
    (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (PreservesProduct.iso Q P) t).mpr (isDerivedCompleteAt_pi hp)
  exact isDerivedCompleteAt_of_distTriang
    (DerivedCategory.mappingCocone_triangle_distinguished u) hP hP

private theorem milnor_complete (t : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsDerivedCompleteAt (Q.obj (derivedElemCompletion t K)) t :=
  complete_cocone t _ (derivedElemOneMinusShift t K) (stage_complete t K)

-- The principal quotient calculation of Reduction.reduction_shortExact,
-- also needed over the lifted ring on the étale site.
private theorem quotient_exact [IsDomain A] (t : A) (ht : t ≠ 0)
    {B : Type u} [CommRing B] (q : A →+* B) (hq : Function.Surjective q)
    (hk : RingHom.ker q = Ideal.span {t})
    (P : CochainComplex (ModuleCat.{u} A) ℤ) (hP : ∀ j, Module.Flat A (P.X j)) :
    let u := ((ModuleCat.extendRestrictScalarsAdj q).mapHomologicalComplex (.up ℤ)).unit.app P
    ∃ h : (t • 𝟙 P) ≫ u = 0, (ShortComplex.mk (t • 𝟙 P) u h).ShortExact := by
  intro u
  let : Algebra A B := q.toAlgebra
  have hex (j : ℤ) : Function.Exact (fun z : P.X j => t • z) (u.f j).hom := by
    intro z
    change TensorProduct.mk A B (P.X j) 1 z = 0 ↔ ∃ y : P.X j, t • y = z
    erw [← LinearMap.mem_ker,
      MilnorPatching.ker_tensorProductMk_of_surjective q hq,
      hk, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and]
  have hz : (t • 𝟙 P) ≫ u = 0 := HomologicalComplex.hom_ext _ _ fun j =>
    ModuleCat.hom_ext (LinearMap.ext fun z => (hex j).apply_apply_eq_zero z)
  refine ⟨hz, (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j => ?_⟩
  have := hP j
  exact ModuleCat.shortComplex_shortExact _ (hex j) (smul_right_injective (P.X j) ht)
    (TensorProduct.mk_surjective A (P.X j) B hq)

private theorem reduction_triangle [IsDomain A] (t : A) (ht : t ≠ 0)
    {B : Type u} [CommRing B] (q : A →+* B) (hq : Function.Surjective q)
    (hkq : RingHom.ker q = Ideal.span {t}) (Z : DerivedCategory (ModuleCat.{u} A)) :
    let F := (derivedExtensionScalarsGeneral.{u,u,u} q).functor
    let U := (ModuleCat.restrictScalars.{u} q).mapDerivedCategory
    ∃ (P W : DerivedCategory (ModuleCat.{u} A)) (_ : P ≅ Z) (_ : W ≅ U.obj (F.obj Z))
      (v : P ⟶ W) (δ : W ⟶ P⟦(1 : ℤ)⟧), Triangle.mk (t • 𝟙 P) v δ ∈ distTriang _ := by
  intro _ _
  obtain ⟨P, l, hk, hp, hl, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u,u} (Q.objPreimage Z)
  let e := asIso (Q.map l) ≪≫ Q.objObjPreimageIso Z
  let F := derivedExtensionScalarsGeneral.{u,u,u} q
  let U := ModuleCat.restrictScalars.{u} q
  let L := ((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ)).obj P
  have := F.comparison_isIso_of_kFlat P hk
  let d : Q.obj L ≅ F.functor.obj Z := (asIso (F.comparison.app P)).symm ≪≫ F.functor.mapIso e
  obtain ⟨_, hs⟩ := quotient_exact t ht q hq hkq P hp
  let T := DerivedCategory.triangleOfSES hs
  refine ⟨Q.obj P, T.obj₃, e, (U.mapDerivedCategoryFactors.app L).symm ≪≫
    U.mapDerivedCategory.mapIso d, T.mor₂, T.mor₃, ?_⟩
  have he : Q.map (t • 𝟙 P) = t • 𝟙 (Q.obj P) := by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  rw [← he]
  exact DerivedCategory.triangleOfSES_distinguished hs

private theorem invertible_of_reduction_zero [IsDomain A] (t : A) (ht : t ≠ 0)
    {B : Type u} [CommRing B] (q : A →+* B) (hq : Function.Surjective q)
    (hkq : RingHom.ker q = Ideal.span {t}) (Z : DerivedCategory (ModuleCat.{u} A))
    (hz : IsZero ((derivedExtensionScalarsGeneral.{u,u,u} q).functor.obj Z)) :
    IsIso (t • 𝟙 Z) := by
  obtain ⟨P, W, e, d, v, δ, hd⟩ := reduction_triangle t ht q hq hkq Z
  have hP : IsIso (t • 𝟙 P) :=
    (Triangle.isZero₃_iff_isIso₁ _ hd).mp
      (((ModuleCat.restrictScalars q).mapDerivedCategory.map_isZero hz).of_iso d)
  have he : t • 𝟙 Z = e.inv ≫ (t • 𝟙 P) ≫ e.hom := by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, e.inv_hom_id]
  rw [he]
  infer_instance

private theorem completion_of_reduction [IsDomain A] (t : A) (ht : t ≠ 0)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) {X Y : DerivedCategory (ModuleCat.{u} A)}
    (e : Q.obj K ≅ X) (u : X ⟶ Y)
    (hu : IsIso ((derivedExtensionScalarsGeneral.{u,u,u} (Ideal.Quotient.mk (Ideal.span {t}))).functor.map u))
    (hy : IsDerivedCompleteAt Y t) :
    Nonempty (Y ≅ Q.obj (derivedElemCompletion t K)) := by
  obtain ⟨Z, f, δ, hd⟩ := distinguished_cocone_triangle u
  let F := (derivedExtensionScalarsGeneral.{u,u,u} (Ideal.Quotient.mk (Ideal.span {t}))).functor
  have hz : IsZero (F.obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hd)).mpr hu
  exact DeformedDeRhamCompletion.compare_completion t K e u f δ hd
    (invertible_of_reduction_zero t ht _ Ideal.Quotient.mk_surjective Ideal.mk_ker Z hz) hy (milnor_complete t K)

private theorem compare_uncompleted [IsDomain A] (t : A) (ht : t ≠ 0)
    (K L : CochainComplex (ModuleCat.{u} A) ℤ) {X : DerivedCategory (ModuleCat.{u} A)}
    (e : Q.obj K ≅ X) (v : X ⟶ Q.obj L)
    (hv : IsIso ((derivedExtensionScalarsGeneral.{u,u,u} (Ideal.Quotient.mk (Ideal.span {t}))).functor.map v)) :
    Nonempty (Q.obj (derivedElemCompletion t K) ≅ Q.obj (derivedElemCompletion t L)) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  have hq : q t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have := DeformedDeRhamReduction.specialization_completion_general q t hq L
  exact (completion_of_reduction t ht K e (v ≫ Q.map (derivedElemCompletionMap t L))
    (by rw [Functor.map_comp]; infer_instance) (milnor_complete t L)).map Iso.symm

end Completion

section Detection

open Pretriangulated
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {A : Type} [CommRing A]

private theorem pair_complete_right (s t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    IsDerivedCompleteAt (Q.obj (derivedPairCompletion s t K)) t :=
  complete_cocone t (derivedPairStage s t K) (derivedPairOneMinusShift s t K)
    (fun n => stage_complete t (derivedElemStage s K n) n)

private theorem cone_complete {X Y Z : DerivedCategory (ModuleCat.{0} A)}
    {u : X ⟶ Y} {v : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk u v δ ∈ distTriang _) {t : A}
    (hx : IsDerivedCompleteAt X t) (hy : IsDerivedCompleteAt Y t) : IsDerivedCompleteAt Z t :=
  isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang _ hd))
    (isDerivedCompleteAt_map (shiftFunctor _ (1 : ℤ)) X t hx)
    (isDerivedCompleteAt_map (shiftFunctor _ (1 : ℤ)) Y t hy)

private theorem pair_complete_left (s t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    IsDerivedCompleteAt (Q.obj (derivedPairCompletion s t K)) s := by
  apply complete_cocone s (derivedPairStage s t K) (derivedPairOneMinusShift s t K)
  intro n
  have h := stage_complete s K n
  exact cone_complete
    (DerivedCategory.mappingCone_triangle_distinguished ((t ^ (n + 1)) • 𝟙 (derivedElemStage s K n))) h h

private theorem orthogonal {C : Type*} [Category* C] [Preadditive C] [Linear A C]
    [HasProductsOfShape ℕ C] {P E : C} {t : A} [IsIso (t • 𝟙 P)]
    (he : IsDerivedCompleteAt E t) (f : P ⟶ E) : f = 0 := by
  refine DeformedDeRhamDescent.eq_zero_of_surjective t he ?_ f
  intro g
  refine ⟨inv (t • 𝟙 P) ≫ g, ?_⟩
  have h : g ≫ (t • 𝟙 E) = (t • 𝟙 P) ≫ g := by
    rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp]
  change (inv (t • 𝟙 P) ≫ g) ≫ (t • 𝟙 E) = g
  rw [Category.assoc, h, IsIso.inv_hom_id_assoc]

private theorem detect_iso [IsDomain A] {B : Type} [CommRing B] (q : A →+* B)
    (hq : Function.Surjective q) (t : A) (ht : t ≠ 0) (hk : RingHom.ker q = Ideal.span {t})
    {X Y : DerivedCategory (ModuleCat.{0} A)} (u : X ⟶ Y)
    (hx : IsDerivedCompleteAt X t) (hy : IsDerivedCompleteAt Y t)
    (hu : IsIso ((bc q).map u)) : IsIso u := by
  obtain ⟨Z, v, δ, hd⟩ := distinguished_cocone_triangle u
  let F := (derivedExtensionScalarsGeneral.{0,0,0} q).functor
  have hz : IsZero (F.obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hd)).mpr hu
  have hi := invertible_of_reduction_zero t ht q hq hk Z hz
  apply (Triangle.isZero₃_iff_isIso₁ _ hd).mp
  exact (IsZero.iff_id_eq_zero Z).mpr (orthogonal (cone_complete hd hx hy) (𝟙 Z))

open DerivedCompleteRecurrence

/-- Specializing one parameter preserves completeness at the other. -/
private theorem complete_quotient [IsDomain A] {B : Type} [CommRing B] (q : A →+* B)
    (hq : Function.Surjective q) (t : A) (ht : t ≠ 0) (hk : RingHom.ker q = Ideal.span {t})
    {K : DerivedCategory (ModuleCat.{0} A)} {s : A} (hc : IsDerivedCompleteAt K s) :
    IsDerivedCompleteAt ((bc q).obj K) (q s) := by
  obtain ⟨P, W, e, d, v, δ, hd⟩ := reduction_triangle t ht q hq hk K
  let U := ModuleCat.restrictScalars.{0} q
  have hp := (isDerivedCompleteAt_iff_of_iso e s).mpr hc
  have hw := (isDerivedCompleteAt_iff_of_iso d s).mp (cone_complete hd hp hp)
  have h : IsDerivedComplete (Ideal.span {s}) (U.mapDerivedCategory.obj ((bc q).obj K)) := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [mul_comm]
    exact isDerivedCompleteAt_smul b hw
  suffices IsDerivedComplete (Ideal.span {q s}) ((bc q).obj K) from this _ (Ideal.subset_span rfl)
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at h ⊢
  intro i
  have hi := (h i).of_iso ((U.mapDerivedCategoryHomologyIso i).app ((bc q).obj K))
  rw [bijective_recurrence_iff_isDerivedCompleteModule] at hi ⊢
  intro y hy
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨w, rfl⟩ := hq z
  rw [← map_mul]
  exact hi (s * w) (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

end Detection

section MapCompletion

open CochainComplex

-- Use the same cone comparison for the universe lift and for evaluation
-- of K-injectives, generalizing the calculation in EtaleRealization.
private theorem map_cone_square {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive]
    {K : CochainComplex C ℤ} (s t x y : K ⟶ K)
    (w : s ≫ y = x ≫ t)
    (v : (G.mapHomologicalComplex (.up ℤ)).map s ≫ (G.mapHomologicalComplex (.up ℤ)).map y =
      (G.mapHomologicalComplex (.up ℤ)).map x ≫ (G.mapHomologicalComplex (.up ℤ)).map t) :
    mappingCone.map _ _ _ _ v ≫ (mappingCone.mapHomologicalComplexIso t G).inv =
      (mappingCone.mapHomologicalComplexIso s G).inv ≫
        (G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map s t x y w) := by
  ext i
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq t G i (i + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq s G i (i + 1) rfl,
    mappingCone.ext_from_iff _ (i + 1) i rfl]
  constructor <;> simp [mappingCone.map] <;> rw [← G.map_comp, ← G.map_comp] <;> congr 1 <;> simp

private theorem cone_transport {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} {s t x y s' t' x' y' : K ⟶ K}
    (w : s ≫ y = x ≫ t) (w' : s' ≫ y' = x' ≫ t')
    (hs : s = s') (ht : t = t') (hx : x = x') (hy : y = y') :
    mappingCone.map s t x y w ≫ eqToHom (congrArg (fun f : K ⟶ K => mappingCone f) ht) =
      eqToHom (congrArg (fun f : K ⟶ K => mappingCone f) hs) ≫ mappingCone.map s' t' x' y' w' := by
  subst s' t' x' y'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

private def coneIso {C : Type*} [Category* C] [Abelian C]
    {K M : CochainComplex C ℤ} {f : K ⟶ K} {g : M ⟶ M}
    (e : K ≅ M) (w : f ≫ e.hom = e.hom ≫ g) : mappingCone f ≅ mappingCone g where
  hom := mappingCone.map f g e.hom e.hom w
  inv := mappingCone.map g f e.inv e.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, w, e.inv_hom_id_assoc])
  hom_inv_id := by rw [← mappingCone.map_comp]; simp only [e.hom_inv_id, mappingCone.map_id]
  inv_hom_id := by rw [← mappingCone.map_comp]; simp only [e.inv_hom_id, mappingCone.map_id]


variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
  [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ E]
  {A B : Type*} [CommRing A] [CommRing B] [Linear A C] [Linear B E]
  (Φ : C ⥤ E) [Φ.Additive] [PreservesLimitsOfShape (Discrete ℕ) Φ]
local notation "ΦC" => Functor.mapHomologicalComplex Φ (ComplexShape.up ℤ)
variable (t : A) (r : B) (K : CochainComplex C ℤ)

private def stageIso
    (hs : ∀ n : ℕ, (ΦC).map (t ^ n • 𝟙 K) = r ^ n • 𝟙 ((ΦC).obj K)) (n : ℕ) :
    derivedElemStage r ((ΦC).obj K) n ≅ (ΦC).obj (derivedElemStage t K n) :=
  eqToIso (congrArg (fun f : (ΦC).obj K ⟶ (ΦC).obj K => mappingCone f)
    (hs (n + 1)).symm) ≪≫
    (mappingCone.mapHomologicalComplexIso (t ^ (n + 1) • 𝟙 K) Φ).symm

private theorem stageIso_natural
    (hs : ∀ n : ℕ, (ΦC).map (t ^ n • 𝟙 K) = r ^ n • 𝟙 ((ΦC).obj K)) (n : ℕ) :
    derivedElemStep r ((ΦC).obj K) n ≫ (stageIso Φ t r K hs n).hom =
      (stageIso Φ t r K hs (n + 1)).hom ≫ (ΦC).map (derivedElemStep t K n) := by
  rw [derivedElemStep_def, derivedElemStep_def]
  have w : (t ^ (n + 2) • 𝟙 K) ≫ 𝟙 K = (t • 𝟙 K) ≫ (t ^ (n + 1) • 𝟙 K) := by
    simp only [Category.comp_id, Linear.comp_smul, smul_smul, pow_succ t (n + 1)]
  have h₁ : (ΦC).map (t • 𝟙 K) = r • 𝟙 ((ΦC).obj K) := by
    simpa only [pow_one] using hs 1
  have v := congrArg (ΦC).map w
  rw [Functor.map_comp, Functor.map_comp] at v
  simp only [stageIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, derivedElemStage]
  rw [← Category.assoc, cone_transport _ v (hs (n + 2)).symm
      (hs (n + 1)).symm (h₁).symm ((ΦC).map_id K).symm,
      Category.assoc, map_cone_square Φ _ _ _ _ w v, Category.assoc]

private def stageProductIso
    (hs : ∀ n : ℕ, (ΦC).map (t ^ n • 𝟙 K) = r ^ n • 𝟙 ((ΦC).obj K)) :
    (∏ᶜ derivedElemStage r ((ΦC).obj K)) ≅ (ΦC).obj (∏ᶜ derivedElemStage t K) := by
  exact (Pi.mapIso (stageIso Φ t r K hs)) ≪≫
    (PreservesProduct.iso ΦC (derivedElemStage t K)).symm

private theorem stageProductIso_comp
    (hs : ∀ n : ℕ, (ΦC).map (t ^ n • 𝟙 K) = r ^ n • 𝟙 ((ΦC).obj K)) (n : ℕ) :
    (stageProductIso Φ t r K hs).hom ≫ (ΦC).map (Pi.π (derivedElemStage t K) n) =
      Pi.π (derivedElemStage r ((ΦC).obj K)) n ≫ (stageIso Φ t r K hs n).hom := by
  simp only [stageProductIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← piComparison_comp_π ΦC (derivedElemStage t K) n, ← PreservesProduct.iso_hom,
    Iso.inv_hom_id_assoc]
  exact Pi.mapIso_hom_π _ _

private theorem milnor_square
    (hs : ∀ n : ℕ, (ΦC).map (t ^ n • 𝟙 K) = r ^ n • 𝟙 ((ΦC).obj K)) :
    derivedElemOneMinusShift r ((ΦC).obj K) ≫ (stageProductIso Φ t r K hs).hom =
      (stageProductIso Φ t r K hs).hom ≫ (ΦC).map (derivedElemOneMinusShift t K) := by
  apply (cancel_mono (PreservesProduct.iso ΦC (derivedElemStage t K)).hom).mp
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, PreservesProduct.iso_hom, piComparison_comp_π, stageProductIso_comp]
  rw [← (ΦC).map_comp, derivedElemOneMinusShift_π, (ΦC).map_sub, (ΦC).map_comp,
    Preadditive.comp_sub, stageProductIso_comp, ← Category.assoc,
    ← Category.assoc ((stageProductIso Φ t r K hs).hom), stageProductIso_comp,
    derivedElemOneMinusShift_π, Preadditive.sub_comp, Category.assoc, stageIso_natural]
  simp only [Category.assoc]

/-- The countable Milnor completion commutes with an additive functor
preserving countable products and the given scalar powers. -/
private def map_completion
    (hs : ∀ n : ℕ, (ΦC).map (t ^ n • 𝟙 K) = r ^ n • 𝟙 ((ΦC).obj K)) :
    (ΦC).obj (derivedElemCompletion t K) ≅ derivedElemCompletion r ((ΦC).obj K) := by
  simp only [derivedElemCompletion, CochainComplex.mappingCocone]
  exact ((ΦC).commShiftIso (-1 : ℤ)).app (mappingCone (derivedElemOneMinusShift t K)) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso
      (mappingCone.mapHomologicalComplexIso (derivedElemOneMinusShift t K) Φ ≪≫
        (coneIso (stageProductIso Φ t r K hs) (milnor_square Φ t r K hs)).symm)

end MapCompletion

section Sections

open CochainComplex

private theorem complete_lift {A : Type} [CommRing A] [IsDomain A] (t : A) (ht : t ≠ 0)
    {X T : DerivedCategory (ModuleCat.{0} A)} (u : X ⟶ T)
    (hc : IsDerivedElemComplete t (Q.objPreimage T))
    (hu : IsIso ((bc (Ideal.Quotient.mk (Ideal.span {t}))).map u)) :
    let F := moduleCatLift A
    Nonempty (F.mapDerivedCategory.obj T ≅
      Q.obj (derivedElemCompletion (ULift.up t)
        ((F.mapHomologicalComplex (.up ℤ)).obj (Q.objPreimage X)))) := by
  intro F
  let K := Q.objPreimage X
  let e := (Q.objObjPreimageIso T).symm ≪≫ @asIso _ _ _ _
    (Q.map (derivedElemCompletionMap t (Q.objPreimage T))) hc
  have : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{0} A)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  obtain ⟨i⟩ := completion_of_reduction t ht K (Q.objObjPreimageIso X) u hu
    ((DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e t).mpr (milnor_complete t _))
  have : PreservesLimitsOfShape (Discrete ℕ) F :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
      (ModuleCat.uliftFunctor.{1,0} A ⋙ ModuleCat.restrictScalars
        (ULift.ringEquiv (R := A)).toRingHom))
  exact ⟨F.mapDerivedCategory.mapIso i ≪≫ F.mapDerivedCategoryFactors.app _ ≪≫
    Q.mapIso (map_completion F t (ULift.up t) K (by intro n; ext j z; rfl))⟩

-- Products in the Milnor model remain products of K-injectives. Thus
-- evaluation computes derived sections even after forming the cocone.
private theorem complete_sections {C : Type*} [Category C] [Abelian C]
    [HasProductsOfShape ℕ C]
    {R : Type 1} [CommRing R] [Linear R C] (Φ : C ⥤ ModuleCat.{1} R)
    [Φ.Additive] [PreservesLimitsOfShape (Discrete ℕ) Φ] [Φ.Linear R]
    (t : R) (J : KResolutions C) (K L : CochainComplex C ℤ)
    (e : Q.obj (derivedElemCompletion t (J.J.obj K)) ≅ Q.obj L) :
    let E := Φ.mapHomologicalComplex (.up ℤ)
    Nonempty (Q.obj (derivedElemCompletion t (E.obj (J.J.obj K))) ≅
      Q.obj (E.obj (J.J.obj L))) := by
  intro E
  let I := J.J.obj K
  have hi : I.IsKInjective := J.inj K
  have hp : (∏ᶜ derivedElemStage t I).IsKInjective :=
    Stacks.Injectives.KInjectiveProduct.product_mathlib_isKInjective _ fun n =>
      DeformedDeRhamReduction.cone_injective hi _
  have : (derivedElemCompletion t I).IsKInjective :=
    (isKInjective_shift_iff _ (-1)).mpr (DeformedDeRhamReduction.cone_injective hp _)
  have := J.inj L
  have := J.qi L
  let j := map_completion Φ t t I (fun n => by
    apply HomologicalComplex.hom_ext
    intro a
    exact (Φ.map_smul (t ^ n) (𝟙 (I.X a))).trans (congrArg ((t ^ n) • ·) (Φ.map_id _)))
  obtain ⟨f, hf, -⟩ := exists_quasiIso_of_isKInjective_of_iso
    (derivedElemCompletion t I) (J.J.obj L) (e ≪≫ asIso (Q.map (J.ι.app L)))
  have : QuasiIso (E.map f) := homotopyEquivalences_le_quasiIso _ _ _
    (Φ.homotopyEquivalences_mapHomologicalComplex_map _ ((IsKInjective.quasiIso_iff f).mp hf))
  exact ⟨Q.mapIso j.symm ≪≫ asIso (Q.map (E.map f))⟩

end Sections

section LiftExtension

open RingTheory.TorIndependence

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private def lift_extension (M : ModuleCat.{0} A) :
    (ModuleCat.extendScalars.{1,1,1} (uliftRingHom f)).obj ((moduleCatLift A).obj M) ≅
      (moduleCatLift B).obj ((ModuleCat.extendScalars.{0,0,0} f).obj M) := by
  let : Algebra A B := f.toAlgebra
  exact LinearEquiv.toModuleIso
    (TensorProduct.AlgebraTensorModule.uliftEquiv A (ULift.{1} B) B M).symm

private def lift_extension_iso :
    moduleCatLift A ⋙ ModuleCat.extendScalars.{1,1,1} (uliftRingHom f) ≅
      ModuleCat.extendScalars.{0,0,0} f ⋙ moduleCatLift B :=
  NatIso.ofComponents (lift_extension f) (by
    intro M N u
    let : Algebra A B := f.toAlgebra
    apply ModuleCat.hom_ext
    let : Algebra (ULift.{1} A) (ULift.{1} B) := (uliftRingHom f).toAlgebra
    apply LinearMap.ext
    intro z
    change ULift.{1} B ⊗[ULift.{1} A] ((moduleCatLift A).obj M) at z
    induction z using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => erw [map_add, map_add, hx, hy])

/-- For flat base change the change of universes can be checked termwise. -/
private theorem lift_flat_extension (hf : f.Flat) (K : DerivedCategory (ModuleCat.{0} A)) :
    Nonempty ((moduleCatLift B).mapDerivedCategory.obj ((bc f).obj K) ≅
      (derivedExtensionScalarsGeneral.{1,1,1} (uliftRingHom f)).functor.obj
        ((moduleCatLift A).mapDerivedCategory.obj K)) := by
  have hu : (uliftRingHom f).Flat := RingHom.Flat.ulift_iff.{1,1}.mpr hf
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hu
  let L := moduleCatLift A
  let T := moduleCatLift B
  let E := ModuleCat.extendScalars.{0,0,0} f
  let D := ModuleCat.extendScalars.{1,1,1} (uliftRingHom f)
  have : D.IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (uliftRingHom f)).isLeftAdjoint
  have : PreservesFiniteColimits D := inferInstance
  let P := Q.objPreimage K
  let e := Q.objObjPreimageIso K
  let j := NatIso.mapHomologicalComplex (lift_extension_iso f) (ComplexShape.up ℤ)
  exact ⟨T.mapDerivedCategory.mapIso ((flatDerivedExtensionScalarsIso f hf).app K ≪≫
      E.mapDerivedCategory.mapIso e.symm ≪≫ E.mapDerivedCategoryFactors.app P) ≪≫
    T.mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (j.app P).symm ≪≫
    (D.mapDerivedCategoryFactors.app ((L.mapHomologicalComplex (.up ℤ)).obj P)).symm ≪≫
    D.mapDerivedCategory.mapIso ((L.mapDerivedCategoryFactors.app P).symm ≪≫
      L.mapDerivedCategory.mapIso e) ≪≫
    (flatDerivedExtensionScalarsIso (uliftRingHom f) hu).symm.app _⟩

end LiftExtension

section Normalize

open Reduction (readTerm readTerm_inj readTerm_map)
open HomologicalComplex

variable {R : Type} [CommRing R] {X Y : SimplexCategory ⥤ CommAlgCat.{0} R}

private def chain {Z : SimplexCategory ⥤ CommAlgCat.{0} R} (w : X ⟶ Z) :
    prismCochains X ⟶ prismCochains Z :=
  extendMap ((RelativeAlgebra.cochains R).map w) ComplexShape.embeddingUpNat

private theorem readTerm_chain {Z : SimplexCategory ⥤ CommAlgCat.{0} R} (w : X ⟶ Z) (n : ℕ)
    (z : (prismCochains X).X (n : ℤ)) :
    readTerm Z n ((chain w).f n z) = w.app ⦋n⦌ (readTerm X n z) := by
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  let d := ((RelativeAlgebra.cochains R).obj Z).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  have he : (chain w).f (n : ℤ) = e.hom ≫ ((RelativeAlgebra.cochains R).map w).f n ≫ d.inv :=
    extendMap_f _ _ (ComplexShape.embeddingUpNat_f n)
  rw [he]
  let j := (RelativeTotal.inclusion R).app ((RelativeAlgebra.modules R).obj Z)
  change j.f n (d.hom (d.inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact ConcreteCategory.congr_hom
    (congrArg (fun a => a.f n)
      ((RelativeTotal.inclusion R).naturality ((RelativeAlgebra.modules R).map w)))
    (e.hom z)

/-- A strict Frobenius square on the cosimplicial rings induces a square
on derived linearizations, independently of the two normalizations. -/
private theorem normalize_square {φ : R →+* R}
    {p : ∀ a, X.obj a →+* X.obj a} {q : ∀ a, Y.obj a →+* Y.obj a}
    (U : NormalizedMap φ X X p) (V : NormalizedMap φ Y Y q)
    (w : X ⟶ Y) (hw : ∀ a z, w.app a (p a z) = q a (w.app a z)) :
    U.derived ≫ Q.map (chain w) = (bc φ).map (Q.map (chain w)) ≫ V.derived := by
  let T := ModuleCat.restrictScalars.{0} φ
  have eq : U.chain ≫ (T.mapHomologicalComplex (.up ℤ)).map (chain w) =
      chain w ≫ V.chain := by
    apply HomologicalComplex.hom_ext
    intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    by_cases ha : 0 ≤ a
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ha
      apply readTerm_inj (X := Y) n
      refine (readTerm_chain w n (U.chain.f n z)).trans ?_
      rw [readTerm_map, hw, ← readTerm_chain, ← readTerm_map]
      rfl
    · have hz : IsZero ((prismCochains Y).X a) :=
        HomologicalComplex.isZero_extend_X _ _ _ (fun n => by
          rw [ComplexShape.embeddingUpNat_f]; omega)
      exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
  let adj : bc φ ⊣ T.mapDerivedCategory :=
    (derivedExtensionScalarsGeneral.{0,0,0} φ).adjunction
  apply (adj.homEquiv _ _).injective
  apply (cancel_mono (T.mapDerivedCategoryFactors.hom.app (prismCochains Y))).mp
  have hn : T.mapDerivedCategory.map (Q.map (chain w)) ≫
      T.mapDerivedCategoryFactors.hom.app (prismCochains Y) =
      T.mapDerivedCategoryFactors.hom.app (prismCochains X) ≫
        Q.map ((T.mapHomologicalComplex (.up ℤ)).map (chain w)) :=
    T.mapDerivedCategoryFactors.hom.naturality _
  erw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left, Category.assoc, hn,
    ← Category.assoc, U.adjoint, Category.assoc, V.adjoint, ← Q.map_comp, ← Q.map_comp, eq]

end Normalize

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "S" => PowerSeries (𝓞 H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))

local notation "complexOf" C:arg => (DeformedDeRhamAlgebraModel.G C ⋙
  ChainAlgebra.evaluation (CommRingCat.of S) ⋙ Q)
local notation "K[" C "," X "]" => Functor.obj (complexOf C) (op X)

section Formal
local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

private def sections (Y : Scheme.{0}) (V : Type) [CommRing V] :
    Sheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⥤ ModuleCat.{1} (ULift.{1} V) :=
  let pt : Y.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y) inferInstance
  sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{1} (ULift.{1} V)) ⋙ (evaluation _ _).obj (op pt)

local instance sections_additive (Y : Scheme.{0}) (V : Type) [CommRing V] :
    (sections Y V).Additive where
  map_add := by intros; rfl

local instance sections_linear (Y : Scheme.{0}) (V : Type) [CommRing V] :
    (sections Y V).Linear (ULift.{1} V) where
  map_smul := by intros; rfl

private def onFibre (X : Sm) (x : PlaceIndex F H) :
    CochainComplex (Sheaf (formalSiteFibre x.w X).smallEtaleTopology
      (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H)))) ℤ :=
  let V := x.w.adicCompletionIntegers H
  let E := sheafExtendScalars (X := X.obj.left) (algebraMap (𝓞 H) V) ⋙ onFormalSite x.w X V
  (E.mapHomologicalComplex (.up ℤ)).obj
    (ramifiedCrisPushforwardComplex G (ramifiedCrisStructureSheaf G X.obj))

-- Identify the completed sheaf via the two special-fibre comparisons
-- in Part III. Its defining equation is private to FormalSite.
private theorem fibre_completion (X : Sm) (x : PlaceIndex F H) :
    let V := x.w.adicCompletionIntegers H
    let J := (exists_formalSiteKResolutions x.w X V).some
    Nonempty (Q.obj (derivedElemCompletion (ULift.up π[x]) (J.J.obj (onFibre G X x))) ≅
      Q.obj (completedRamifiedCrisComplex G x.liesOver π[x] X)) := by
  intro V J
  let D := PowerSeries V
  let Z := formalSiteFibre x.w X
  let E := sheafExtendScalars (X := X.obj.left) (localDiscMap x.w) ⋙ onFormalSite x.w X D
  let L := deformationPushforwardComplexFunctor G X ⋙ E.mapHomologicalComplex (.up ℤ)
  have h₀ : (ULift.up (PowerSeries.X ^ 0 : S)) • 𝟙 (deformationStructureSheaf G X) =
      𝟙 (deformationStructureSheaf G X) := by
    rw [pow_zero]
    exact one_smul (ULift.{1} S) _
  let e₀ : hPowerSubsheaf G X 0 ≅ deformationStructureSheaf G X :=
    image.eqToIso h₀ ≪≫ imageMonoIsoSource _
  obtain ⟨d⟩ := formalSite_specialFibre_beforeCompletion G x.w X
  obtain ⟨e⟩ := formalSiteReduction_congr Z (Q.mapIso (L.mapIso e₀.symm))
  have : Module.IsTorsionFree V D := Module.IsTorsionFree.of_smul_eq_zero (fun r p h => by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun h' => PowerSeries.C_injective (h'.trans (map_zero _).symm)) id)
  have hf : (PowerSeries.C (R := V)).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨a⟩ := formalSiteCompletion_of_specialFibre Z π[x] hf
    (exists_formalSiteKResolutions x.w X D).some J (L.obj (hPowerSubsheaf G X 0)) (onFibre G X x)
    (d ≪≫ e)
  obtain ⟨b⟩ := completedRamifiedCris_iso_specialFibre G x.liesOver π[x]
    (localUniformizer_irreducible (canonicalLocalGround g x.liesOver) _
      (canonicalLocalUniformizer_irreducible x.v)) X
  dsimp only [lubinTateComplex, filteredLubinTateComplex] at b
  rw [formalDeformationResolution_def] at b
  exact ⟨a ≪≫ b.symm⟩

private def fibreSections (X : Sm) (x : PlaceIndex F H) :
    CochainComplex (ModuleCat.{1} (ULift.{1} (x.w.adicCompletionIntegers H))) ℤ :=
  let V := x.w.adicCompletionIntegers H
  let J := (exists_formalSiteKResolutions x.w X V).some
  ((sections (formalSiteFibre x.w X) V).mapHomologicalComplex (.up ℤ)).obj
    (J.J.obj (onFibre G X x))

private theorem completed_sections (X : Sm) (x : PlaceIndex F H) :
    Nonempty (Q.obj (derivedElemCompletion (ULift.up π[x]) (fibreSections G X x)) ≅
      completedCrisSections G x X) := by
  let V := x.w.adicCompletionIntegers H
  let Y := formalSiteFibre x.w X
  have : PreservesLimitsOfShape (Discrete ℕ) (sections Y V) := by
    dsimp only [sections]
    infer_instance
  exact complete_sections (sections Y V) (ULift.up π[x])
    (exists_formalSiteKResolutions x.w X V).some (onFibre G X x)
    (completedRamifiedCrisComplex G x.liesOver π[x] X) (fibre_completion G X x).some

/-- Paper: Complete III.4.2.4.2–3, pp. 323–324 and IV.2.5.3, p. 427.
Restriction of the crystalline direct image to the special fibre, before
completion. Only the first derived quotient of the restriction map needs
to be an equivalence. -/
private theorem crystalline_restriction_mod_uniformizer (X : Sm) (h : IsProper X.obj.hom)
    (x : PlaceIndex F H) :
    let V := x.w.adicCompletionIntegers H
    let D := (derivedExtensionScalarsGeneral.{1,1,1} (uliftRingHom (algebraMap (𝓞 H) V))).functor
    let q := Ideal.Quotient.mk (Ideal.span {(ULift.up π[x] : ULift.{1} V)})
    ∃ v : D.obj (ramifiedCrisCohomology G X.obj) ⟶ Q.obj (fibreSections G X x),
      IsIso ((derivedExtensionScalarsGeneral.{1,1,1} q).functor.map v) := by
  sorry

end Formal

/-- Paper: Complete III.4.2.4.2–3, pp. 323–324. Formal base change for
ramified crystalline sections. A derived complete model inducing the
right reduction modulo the local parameter computes the sections of the
completed sheaf on the special-fibre étale site. -/
private theorem formal_crystalline_sections (X : Sm) (h : IsProper X.obj.hom)
    (x : PlaceIndex F H) (N : DerivedCategory (ModuleCat.{0} (𝓞 H)))
    (e : (moduleCatLift (𝓞 H)).mapDerivedCategory.obj N ≅ ramifiedCrisCohomology G X.obj) :
    let V := x.w.adicCompletionIntegers H
    let t := (canonicalLocalGround g x.liesOver).intMap (canonicalLocalUniformizer x.v)
    ∀ (T : DerivedCategory (ModuleCat.{0} V)) (u : (bc (algebraMap (𝓞 H) V)).obj N ⟶ T),
      IsDerivedElemComplete t (Q.objPreimage T) →
      IsIso ((bc (Ideal.Quotient.mk (Ideal.span {t}))).map u) →
      Nonempty ((moduleCatLift V).mapDerivedCategory.obj T ≅ completedCrisSections G x X) := by
  intro V t T u hT hu
  let M := (bc (algebraMap (𝓞 H) V)).obj N
  let L := moduleCatLift V
  have ht : t ≠ 0 := (localUniformizer_irreducible (canonicalLocalGround g x.liesOver) _
    (canonicalLocalUniformizer_irreducible x.v)).ne_zero
  obtain ⟨i⟩ := complete_lift t ht u hT hu
  let b := algebraMap (𝓞 H) V
  let D := (derivedExtensionScalarsGeneral.{1,1,1} (uliftRingHom b)).functor
  have hb : b.Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  obtain ⟨d⟩ := lift_flat_extension b hb N
  obtain ⟨v, hv⟩ := crystalline_restriction_mod_uniformizer G X h x
  let a := (L.mapDerivedCategoryFactors.app (Q.objPreimage M)).symm ≪≫
    L.mapDerivedCategory.mapIso (Q.objObjPreimageIso M) ≪≫ d ≪≫ D.mapIso e
  obtain ⟨j⟩ := compare_uncompleted (ULift.up t : ULift.{1} V)
    (fun h => ht (congrArg ULift.down h)) _ _ a v hv
  exact ⟨i ≪≫ j ≪≫ (completed_sections G X x).some⟩

private theorem compare_one (C : DeformedDeRhamAlgebraModel G) (X : Sm)
    (h : IsProper X.obj.hom) (x : PlaceIndex F H)
    (R : RelativePrismModel G X x) (V : NormalizedMap φ[x] R.rings R.rings R.frob)
    (e : localCompletion (g := g) x K[C,X] ≅ Q.obj (prismCochains R.rings))
    (w : Nonempty (Cup.Roof (localDiscMap x.w) (C.G.obj (op X)) R.rings
      (toLocalCompletion (g := g) x K[C,X] ≫ e.hom))) :
    ∃ L : PrismaticComparison G X x K[C,X],
      L.linear G = (bc φ[x]).map e.hom ≫ V.derived ≫ e.inv ∧
      Nonempty (Cup.Roof (localDiscMap x.w) (C.G.obj (op X)) L.resolution.rings
        (toLocalCompletion (g := g) x K[C,X] ≫ L.compare.hom ≫ L.total.hom)) := by
  obtain ⟨I, _, ⟨j⟩, _, hj⟩ := deformedDeRham_specialFibre G C
  obtain ⟨u, hu⟩ := origin_mod_uniformizer (g := g) x K[C,X]
  obtain ⟨e₀⟩ := formal_crystalline_sections G X h x _
    (j.app (op X) ≪≫ (hj X).2.1.some) _ u (Complete.origin_complete G x K[C,X] R e) hu
  obtain ⟨L, rfl, he, hl⟩ := Reduction.prism_comparison G X x K[C,X] R V e e₀
  refine ⟨L, hl, ?_⟩
  rw [eq_of_heq he]
  exact w

/-- The image of a global cohomology class in the normalized complex. -/
private def imageOf {C : DeformedDeRhamAlgebraModel G} {X : Sm} {x : PlaceIndex F H}
    {R : RelativePrismModel G X x}
    (e : localCompletion (g := g) x K[C,X] ≅ Q.obj (prismCochains R.rings))
    (a : ℤ) (m : coh (A := S) K[C,X] a) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a).map e.hom
    (localScalarMap (g := g) x K[C,X] a (PullbackModule.tmul _ 1 m))

section Covers

variable {X Y : ObjectProperty.FullSubcategory (smoothBSchemes H)}

/-- On a smaller chart every generator on the larger chart has a specified
label. The label map is the same in every vertex of the Čech nerve. -/
private structure Substitution (f : X ⟶ Y) (W : PrismCover (H := H) X) (V : PrismCover (H := H) Y) where
  index : Fin W.count → Fin V.count
  le (i) : W.U i ≤ f.hom.left ⁻¹ᵁ V.U (index i)
  label : Fin V.arity → Fin W.arity
  coord (i j) : W.coord i (label j) =
    (f.hom.left.appLE _ _ (le i)).hom (V.coord (index i) j)

private theorem finite_refinement (h : IsProper X.obj.hom) (f : X ⟶ Y)
    (U : PrismCover (H := H) X) (V : PrismCover (H := H) Y) :
    ∃ (n : ℕ) (W : Fin n → X.obj.left.Opens) (p : Fin n → Fin U.count)
      (q : Fin n → Fin V.count), iSup W = ⊤ ∧ (∀ i, IsAffineOpen (W i)) ∧
      (∀ i, W i ≤ (𝟙 X : X ⟶ X).hom.left ⁻¹ᵁ U.U (p i)) ∧
      (∀ i, W i ≤ f.hom.left ⁻¹ᵁ V.U (q i)) := by
  classical
  have : IsAffine (specB H) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (𝓞 H))))
  have := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have pt (z : X.obj.left) :
      ∃ (i : Fin U.count) (j : Fin V.count) (W : X.obj.left.Opens),
        IsAffineOpen W ∧ z ∈ W ∧ W ≤ U.U i ⊓ f.hom.left ⁻¹ᵁ V.U j := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show z ∈ iSup U.U by rw [U.cover]; trivial)
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show f.hom.left z ∈ iSup V.U by rw [V.cover]; trivial)
    exact ⟨i, j, exists_isAffineOpen_mem_and_subset ⟨hi, hj⟩⟩
  choose p q W ha hz hw using pt
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z => (W z : Set X.obj.left))
    (fun z => (W z).isOpen) (fun z _ => Set.mem_iUnion.mpr ⟨z, hz z⟩)
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun i => W (e i), fun i => p (e i), fun i => q (e i), ?_,
    fun i => ha (e i), fun i => (hw (e i)).trans inf_le_left,
    fun i => (hw (e i)).trans inf_le_right⟩
  apply top_unique
  intro z _
  obtain ⟨a, ha'⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ z))
  obtain ⟨h, hz'⟩ := Set.mem_iUnion.mp ha'
  obtain ⟨i, hi⟩ := e.surjective (⟨a, h⟩ : s)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, by rw [hi]; exact hz'⟩

private theorem cover_coordinates {A B : Type} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : i.FiniteType) :
    ∃ n, ∀ m : ℕ, n ≤ m → ∃ u : Fin m → B,
      Function.Surjective (MvPolynomial.eval₂Hom i u) := by
  let : Algebra A B := i.toAlgebra
  have h : Algebra.FiniteType A B := hi
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  refine ⟨n, fun m hm => ?_⟩
  let u := Function.extend (Fin.castLE hm) (f ∘ MvPolynomial.X) (fun _ => 0)
  have hu : u ∘ Fin.castLE hm = f ∘ MvPolynomial.X :=
    funext ((Fin.castLE_injective hm).extend_apply (f ∘ MvPolynomial.X) (fun _ => 0))
  refine ⟨u, fun b => ?_⟩
  obtain ⟨p, rfl⟩ := hf b
  refine ⟨MvPolynomial.rename (Fin.castLE hm) p, ?_⟩
  exact (MvPolynomial.aeval_rename (Fin.castLE hm) u p).trans
    (by rw [hu, ← MvPolynomial.aeval_unique])

private theorem append_coords {A B : Type} [CommRing A] [CommRing B]
    (i : A →+* B) {m n : ℕ} {u : Fin m → B} (hu : Function.Surjective (MvPolynomial.eval₂Hom i u))
    (v : Fin n → B) : Function.Surjective (MvPolynomial.eval₂Hom i (Fin.append u v)) := by
  have he : (MvPolynomial.eval₂Hom i (Fin.append u v)).comp
      (MvPolynomial.rename (Fin.castAdd n)).toRingHom = MvPolynomial.eval₂Hom i u := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', Fin.append_left]
  intro z
  obtain ⟨p, rfl⟩ := hu z
  exact ⟨_, RingHom.congr_fun he p⟩

/-- Enlarge an arbitrary finite set of generators on the refinement by
both lists of pulled-back coordinates. Repeated coordinates keep their labels. -/
private theorem common_cover (h : IsProper X.obj.hom) (f : X ⟶ Y)
    (U : PrismCover (H := H) X) (V : PrismCover (H := H) Y) :
    ∃ W : PrismCover (H := H) X, Nonempty (Substitution (𝟙 X) W U) ∧ Nonempty (Substitution f W V) := by
  obtain ⟨n, W, p, q, hW, ha, hp, hq⟩ := finite_refinement h f U V
  have : IsAffine (specB H) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (𝓞 H))))
  have ht (i : Fin n) : (overSpecBAlgMap (T := X.obj) (W i)).FiniteType := by
    let e := Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))
    exact (X.obj.hom.finiteType_appLE (isAffineOpen_top _) (ha i) (fun _ _ => trivial)).comp
      (RingHom.FiniteType.of_surjective e.inv.hom
        (ConcreteCategory.bijective_of_isIso e.inv).surjective)
  choose k hk using fun i => cover_coordinates _ (ht i)
  let m := Finset.univ.sup k
  choose u hu using fun i => hk i m (Finset.le_sup (Finset.mem_univ i))
  let a (i : Fin n) (j) := ((𝟙 X : X ⟶ X).hom.left.appLE _ _ (hp i)).hom (U.coord (p i) j)
  let b (i : Fin n) (j) := (f.hom.left.appLE _ _ (hq i)).hom (V.coord (q i) j)
  let v i := Fin.append (a i) (b i)
  let T : PrismCover (H := H) X := ⟨n, m + (U.arity + V.arity), W, hW, ha,
    fun i => Fin.append (u i) (v i), fun i => append_coords _ (hu i) (v i)⟩
  refine ⟨T, ⟨⟨p, hp, fun j => Fin.natAdd m (Fin.castAdd V.arity j), ?_⟩⟩,
    ⟨⟨q, hq, fun j => Fin.natAdd m (Fin.natAdd U.arity j), ?_⟩⟩⟩
  · exact fun i j => (Fin.append_right (u i) (v i) _).trans (Fin.append_left _ _ _)
  · exact fun i j => (Fin.append_right (u i) (v i) _).trans (Fin.append_right _ _ _)

local notation "Rows" U:arg a:arg => Fin (SimplexCategory.len a + 1) → Fin (PrismCover.count U)
local notation "Vars" U:arg a:arg => Fin (SimplexCategory.len a + 1) × Fin (PrismCover.arity U)

/-- On each intersection polynomial evaluation commutes with pullback,
so the substitution carries the diagonal ideal into the new one. -/
private theorem substitute_kernel {f : X ⟶ Y} {W : PrismCover (H := H) X} {V : PrismCover (H := H) Y}
    (u : Substitution f W V) (a : SimplexCategory) (s : Rows W a) :
    (V.ker a (u.index ∘ s)).map
      (MvPolynomial.rename (fun i : Vars V a => (i.1, u.label i.2))).toRingHom ≤ W.ker a s := by
  let P := ⨅ j, W.U (s j)
  let T := ⨅ j, V.U (u.index (s j))
  have le₀ (j) : P ≤ W.U (s j) := iInf_le _ j
  have le : P ≤ f.hom.left ⁻¹ᵁ T := by
    intro z hz
    change f.hom.left z ∈ (↑(⨅ j, V.U (u.index (s j))) : Set Y.obj.left)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr <|
      fun j => u.le (s j) (le₀ j hz)
  let e := f.hom.left.appLE T P le
  let r := fun i : Vars V a => (i.1, u.label i.2)
  let eval {Z : ObjectProperty.FullSubcategory (smoothBSchemes H)} (U : PrismCover (H := H) Z) (t : Rows U a) :=
    MvPolynomial.eval₂Hom
      ((overSpecBAlgMap (T := Z.obj) (⨅ j, U.U (t j))).comp PowerSeries.constantCoeff)
      (fun i : Vars U a => (Z.obj.left.presheaf.map (homOfLE
        (iInf_le (fun j => U.U (t j)) i.1)).op).hom (U.coord (t i.1) i.2))
  have he : e.hom.comp (eval V (u.index ∘ s)) =
      (eval W s).comp (MvPolynomial.rename r).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [eval, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_C]
      have eq := Scheme.Hom.appLE_comp_appLE f.hom.left Y.obj.hom ⊤ T P le_top le
      rw [Over.w] at eq
      exact congrArg (fun k => k.hom ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 H))).inv.hom
        (PowerSeries.constantCoeff z))) eq
    · intro i
      simp only [eval, r, Function.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.rename_X, u.coord]
      have h₁ := f.hom.left.map_appLE le (homOfLE
        (iInf_le (fun j => V.U (u.index (s j))) i.1)).op
      have h₂ := f.hom.left.appLE_map (u.le (s i.1)) (homOfLE (le₀ i.1)).op
      exact ConcreteCategory.congr_hom (h₁.trans h₂.symm) _
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change ((eval W s).comp (MvPolynomial.rename r).toRingHom) p = 0
  rw [← he, RingHom.comp_apply, show eval V (u.index ∘ s) p = 0 from hp, map_zero]

private theorem flat_factor {D E : Type} [CommRing D] [CommRing E] [Algebra D E]
    (hf : Module.Flat D E) {ι : Type} (P : ι → CommRingCat.{0})
    (e : E ≃+* ∀ i, ↑(P i)) (i : ι) :
    (((Pi.evalRingHom _ i).comp e.toRingHom).comp (algebraMap D E)).Flat := by
  classical
  let : ∀ j, Algebra D (P j) := fun j =>
    (((Pi.evalRingHom _ j).comp e.toRingHom).comp (algebraMap D E)).toAlgebra
  let j : E ≃ₗ[D] (∀ k, ↑(P k)) := { e.toAddEquiv with
    map_smul' := fun r z => by
      rw [Algebra.smul_def, Algebra.smul_def]
      exact e.map_mul _ _ }
  have : Module.Flat D (∀ k, ↑(P k)) := Module.Flat.of_linearEquiv j.symm
  exact (RingHom.flat_algebraMap_iff (R := D) («S» := P i)).mpr
    (Module.Flat.of_retract (LinearMap.single D (fun k => ↑(P k)) i) (LinearMap.proj i)
      (by ext z; simp))

variable {G} {x : PlaceIndex F H}
local notation "𝔪₀" => Ideal.comap
  (PowerSeries.constantCoeff (R := HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x)))
  (IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x)))

private def proj (A : RelativePrismModel G X x) (a : SimplexCategory) (s : Rows A.cover a) :
    A.rings.obj a →+* prismComponent G x A.cover a s :=
  (Pi.evalRingHom _ s).comp (A.charts.chart a).toRingHom

private def base (A : RelativePrismModel G X x) (a : SimplexCategory) (s : Rows A.cover a) :
    D[x] →+* prismComponent G x A.cover a s :=
  (proj A a s).comp (algebraMap D[x] (A.rings.obj a))

private theorem base_flat (A : RelativePrismModel G X x) (a : SimplexCategory)
    (s : Rows A.cover a) : (base A a s).Flat :=
  flat_factor (A.flat a) (prismComponent G x A.cover a) (A.charts.chart a) s

private theorem base_complete (A : RelativePrismModel G X x) (a : SimplexCategory)
    (s : Rows A.cover a) :
    IsAdicComplete ((𝔪₀).map (base A a s)) (prismComponent G x A.cover a s) :=
  Disc.complete_disc x.w (algebraMap S (adamsEnvelope G (A.cover.ker a s)))
    (base A a s) (A.charts.scalar a s)

private theorem factor_row {E T B : Type} [CommRing E] [CommRing T] [CommRing B]
    (v : E →+* T) (hv : Function.Surjective v) (k : E →+* B)
    (hk : ∀ z, v z = 0 → k z = 0) :
    ∃ l : T →+* B, ∀ z, l (v z) = k z := by
  let w : {l : E →+* B // RingHom.ker v ≤ RingHom.ker l} := ⟨k, fun {z} h => hk z h⟩
  exact ⟨RingHom.liftOfSurjective v hv w,
    fun z => RingHom.congr_fun (RingHom.liftOfSurjective_comp _ hv w) z⟩

/-- A map out of a product chart is determined by its action on the
polynomials in the selected factor, also for Frobenius-linear maps. -/
private theorem row_ext (B : RelativePrismModel G Y x) (a : SimplexCategory)
    (r : Rows B.cover a) {Z : Type} [CommRing Z] (d : D[x] →+* Z)
    (hc : IsAdicComplete ((𝔪₀).map d) Z) (hf : d.Flat)
    (σ : D[x] →+* D[x]) (hσ : σ = RingHom.id _ ∨ σ = φ[x])
    (k l : B.rings.obj a →+* Z)
    (hk : ∀ z, k (algebraMap D[x] _ z) = d (σ z))
    (hl : ∀ z, l (algebraMap D[x] _ z) = d (σ z))
    (v : MvPolynomial (Vars B.cover a) S → Z)
    (hp : ∀ z p, proj B a r z = prismPolynomial G x B.cover a r p → k z = v p ∧ l z = v p) :
    k = l := by
  have hs : Function.Surjective (proj B a r) :=
    (Function.surjective_eval r).comp (B.charts.chart a).surjective
  have hz : prismPolynomial G x B.cover a r 0 = 0 := by
    simp only [prismPolynomial, map_zero]
    rfl
  have hv := (hp 0 0 ((map_zero _).trans hz.symm)).1.symm.trans (map_zero k)
  obtain ⟨u, hu⟩ := factor_row _ hs k (fun z h => (hp z 0 (h.trans hz.symm)).1.trans hv)
  obtain ⟨w, hw⟩ := factor_row _ hs l (fun z h => (hp z 0 (h.trans hz.symm)).2.trans hv)
  have hu' (z) : u (base B a r z) = d (σ z) := (hu _).trans (hk z)
  have hw' (z) : w (base B a r z) = d (σ z) := (hw _).trans (hl z)
  have he (p) : u (prismPolynomial G x B.cover a r p) = w (prismPolynomial G x B.cover a r p) := by
    obtain ⟨z, h⟩ := hs (prismPolynomial G x B.cover a r p)
    rw [← h, hu, hw, (hp z p h).1, (hp z p h).2]
  suffices u = w by
    exact RingHom.ext fun z => (hu z).symm.trans ((DFunLike.congr_fun this _).trans (hw z))
  rcases hσ with rfl | rfl
  · exact Lift.ext_h G x (B.cover.ker a r) (base B a r)
      (fun b => (B.charts.scalar a r b).symm) d hc (Lift.reg_d G x d hf) u w hu' hw' he
  · apply Lift.ext_phi G x (B.cover.ker a r) (base B a r)
      (fun b => (B.charts.scalar a r b).symm) d _ hf u w hu' hw' he
    rw [← Ideal.map_map]
    exact Disc.complete_smaller _ _ (Ideal.map_mono (Lift.phi_max G x))
      (Ideal.FG.map (IsNoetherian.noetherian _) _) hc

variable (A : RelativePrismModel G X x) (B : RelativePrismModel G Y x)
    {f : X ⟶ Y} (u : Substitution f A.cover B.cover)

/-- Test the map one row at a time. A polynomial value on the selected
source row determines its value on the target row. -/
private def MapsPoly (w : ∀ a, B.rings.obj a →+* A.rings.obj a) : Prop :=
  ∀ a (s : Rows A.cover a) z p,
    proj B a (u.index ∘ s) z = prismPolynomial G x B.cover a (u.index ∘ s) p →
    proj A a s (w a z) =
      prismPolynomial G x A.cover a s (MvPolynomial.rename (fun i => (i.1, u.label i.2)) p)

private theorem lift_rows :
    ∃ w : ∀ a, B.rings.obj a →+* A.rings.obj a,
      (∀ a d, w a (algebraMap D[x] _ d) = algebraMap D[x] _ d) ∧ MapsPoly A B u w := by
  have row (a) (s : Rows A.cover a) :
      ∃ l : prismComponent G x B.cover a (u.index ∘ s) →+* prismComponent G x A.cover a s,
        (∀ p, l (prismPolynomial G x B.cover a (u.index ∘ s) p) =
          prismPolynomial G x A.cover a s (MvPolynomial.rename (fun i => (i.1, u.label i.2)) p)) ∧
        ∀ d, l (base B a (u.index ∘ s) d) = base A a s d :=
    Lift.rename G x _ _ _ (substitute_kernel u a s) (base B a (u.index ∘ s)) (base A a s)
      (fun b => (B.charts.scalar a _ b).symm) (fun b => (A.charts.scalar a s b).symm)
      (base_complete A a s)
  choose l hp hd using row
  let w (a) := (A.charts.chart a).symm.toRingHom.comp
    (RingHom.pi (fun s => (l a s).comp (proj B a (u.index ∘ s))))
  have hw (a s z) : proj A a s (w a z) = l a s (proj B a (u.index ∘ s) z) :=
    congrFun ((A.charts.chart a).apply_symm_apply _) s
  refine ⟨w, ?_, ?_⟩
  · intro a d
    apply (A.charts.chart a).injective
    funext s
    exact (hw a s _).trans (hd a s d)
  · intro a s z p hz
    rw [hw, hz, hp]

private theorem lift_natural (w : ∀ a, B.rings.obj a →+* A.rings.obj a)
    (hd : ∀ a d, w a (algebraMap D[x] _ d) = algebraMap D[x] _ d) (hw : MapsPoly A B u w)
    {a b : SimplexCategory} (i : a ⟶ b) (z : B.rings.obj a) :
    A.rings.map i (w a z) = w b (B.rings.map i z) := by
  apply (A.charts.chart b).injective
  funext s
  let k := (proj A b s).comp ((A.rings.map i).hom.toRingHom.comp (w a))
  let l := (proj A b s).comp ((w b).comp (B.rings.map i).hom.toRingHom)
  suffices k = l from DFunLike.congr_fun this z
  let r := fun j : Vars B.cover a => (i.toOrderHom j.1, u.label j.2)
  refine row_ext B a (u.index ∘ s ∘ i.toOrderHom) (base A b s) (base_complete A b s)
    (base_flat A b s) (RingHom.id _) (.inl rfl) k l ?_ ?_
    (fun p => prismPolynomial G x A.cover b s (MvPolynomial.rename r p)) ?_
  · intro d
    change proj A b s ((A.rings.map i).hom (w a (algebraMap D[x] _ d))) = _
    rw [hd, AlgHom.commutes]
    rfl
  · intro d
    change proj A b s (w b ((B.rings.map i).hom (algebraMap D[x] _ d))) = _
    rw [AlgHom.commutes, hd]
    rfl
  · intro t p ht
    constructor
    · refine (A.charts.rename i s _ _ (hw a (s ∘ i.toOrderHom) t p ht)).trans ?_
      rw [MvPolynomial.rename_rename]
      rfl
    · refine (hw b s _ _ (B.charts.rename i (u.index ∘ s) t p ht)).trans ?_
      rw [MvPolynomial.rename_rename]
      rfl

private theorem rename_polyFrobenius {ι κ : Type} (φ : ι → κ)
    (v : HeightOneSpectrum (𝓞 F)) (p : MvPolynomial ι S) :
    MvPolynomial.rename φ (polyFrobenius G v ι p) =
      polyFrobenius G v κ (MvPolynomial.rename φ p) := by
  have he : (MvPolynomial.rename φ).toRingHom.comp (polyFrobenius G v ι) =
      (polyFrobenius G v κ).comp (MvPolynomial.rename φ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        polyFrobenius, MvPolynomial.eval₂Hom_X', map_pow, MvPolynomial.rename_X]
  exact DFunLike.congr_fun he p

private theorem lift_frob (w : ∀ a, B.rings.obj a →+* A.rings.obj a)
    (hd : ∀ a d, w a (algebraMap D[x] _ d) = algebraMap D[x] _ d) (hw : MapsPoly A B u w)
    (a : SimplexCategory) (z : B.rings.obj a) :
    w a (B.frob a z) = A.frob a (w a z) := by
  apply (A.charts.chart a).injective
  funext s
  let k := (proj A a s).comp ((w a).comp (B.frob a))
  let l := (proj A a s).comp ((A.frob a).comp (w a))
  suffices k = l from DFunLike.congr_fun this z
  let r := fun j : Vars B.cover a => (j.1, u.label j.2)
  refine row_ext B a (u.index ∘ s) (base A a s) (base_complete A a s)
    (base_flat A a s) φ[x] (.inr rfl) k l ?_ ?_
    (fun p => prismPolynomial G x A.cover a s (polyFrobenius G x.v _ (MvPolynomial.rename r p))) ?_
  · intro d
    change proj A a s (w a (B.frob a (algebraMap D[x] _ d))) = _
    rw [B.overBase, hd]
    rfl
  · intro d
    change proj A a s (A.frob a (w a (algebraMap D[x] _ d))) = _
    rw [hd, A.overBase]
    rfl
  · intro t p ht
    refine ⟨(hw a s _ _ (B.charts.lift a _ t p ht)).trans ?_,
      A.charts.lift a s _ _ (hw a s t p ht)⟩
    rw [rename_polyFrobenius]

/-- A substitution of the chosen generators gives an actual morphism of
cosimplicial algebras commuting with the two specified Frobenius lifts. -/
private theorem lift_substitution :
    ∃ w : B.rings ⟶ A.rings, MapsPoly A B u (fun a => (w.app a).hom.toRingHom) ∧
      ∀ a z, w.app a (B.frob a z) = A.frob a (w.app a z) := by
  obtain ⟨w, hd, hw⟩ := lift_rows A B u
  exact ⟨{ app := fun a => ConcreteCategory.ofHom (C := CommAlgCat D[x])
              { toRingHom := w a, commutes' := hd a }
           naturality := fun _ _ i => CommAlgCat.hom_ext (AlgHom.ext fun z =>
             (lift_natural A B u w hd hw i z).symm) },
    hw, lift_frob A B u w hd hw⟩

end Covers

section Completeness
local notation "Rows" U:arg a:arg => Fin (SimplexCategory.len a + 1) → Fin (PrismCover.count U)

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

variable {X : ObjectProperty.FullSubcategory (smoothBSchemes H)} {G} {x : PlaceIndex F H}

local notation "𝔪₀" => Ideal.comap
  (PowerSeries.constantCoeff (R := HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x)))
  (IsLocalRing.maximalIdeal (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x)))

private theorem chart_complete (A : RelativePrismModel G X x) (a : SimplexCategory) :
    IsAdicComplete (𝔪₀) (A.rings.obj a) := by
  let : ∀ s : Rows A.cover a, Algebra D[x] (prismComponent G x A.cover a s) :=
    fun s => (base A a s).toAlgebra
  let : ∀ s : Rows A.cover a, IsAdicComplete (𝔪₀) (prismComponent G x A.cover a s) :=
    fun s => (IsAdicComplete.map_algebraMap_iff («S» := ↑(prismComponent G x A.cover a s))
      (𝔪₀) _).mp (base_complete A a s)
  apply (IsAdicComplete.map_algebraMap_iff («S» := ↑(A.rings.obj a)) (𝔪₀) _).mp
  apply (IsAdicComplete.congr_ringEquiv _ (A.charts.chart a)).mp
  change IsAdicComplete (((𝔪₀).map (algebraMap D[x] (A.rings.obj a))).map
    (A.charts.chart a).toRingHom) _
  rw [Ideal.map_map]
  exact (IsAdicComplete.map_algebraMap_iff
    («S» := ∀ s : Rows A.cover a, ↑(prismComponent G x A.cover a s)) (𝔪₀) _).mpr
    (IsAdicComplete.pi (𝔪₀) (fun s : Rows A.cover a => ↑(prismComponent G x A.cover a s)))

private theorem retract {A : Type} [CommRing A]
    {M N : ModuleCat.{0} A} (i : M ⟶ N) (p : N ⟶ M) (hi : i ≫ p = 𝟙 M)
    {I : Ideal A} (hN : IsDerivedCompleteModule I N) : IsDerivedCompleteModule I M := by
  rw [bijective_recurrence_iff_isDerivedCompleteModule] at hN ⊢
  intro f hf
  constructor
  · intro x y h
    have he : (fun n => i (x n)) = (fun n => i (y n)) := by
      apply (hN f hf).1
      funext n
      simpa only [map_sub, map_smul] using congrArg i.hom (congrFun h n)
    funext n
    exact (show p (i (x n)) = x n from ConcreteCategory.congr_hom hi _).symm.trans
      ((congrArg p (congrFun he n)).trans (ConcreteCategory.congr_hom hi _))
  · intro b
    obtain ⟨x, hx⟩ := (hN f hf).2 (fun n => i (b n))
    refine ⟨fun n => p (x n), ?_⟩
    funext n
    simpa only [map_sub, map_smul] using (congrArg p.hom (congrFun hx n)).trans
      (show p (i (b n)) = b n from ConcreteCategory.congr_hom hi _)

private theorem prism_complete (A : RelativePrismModel G X x) :
    IsDerivedComplete (𝔪₀) (Q.obj (prismCochains A.rings)) := by
  let P := prismCochains A.rings
  have hP (m : ℤ) : IsDerivedCompleteModule (𝔪₀) (P.X m) := by
    by_cases hm : 0 ≤ m
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      let Y := (RelativeAlgebra.modules D[x]).obj A.rings
      let e : P.X (n : ℤ) ≅ ModuleCat.of D[x] (RelativeTotal.term Y n) :=
        ((RelativeAlgebra.cochains D[x]).obj A.rings).extendXIso
          ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
      obtain ⟨i, p, hi⟩ := Reduction.term_retract Y n
      have hc := (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective
        D[x] (𝔪₀) (A.rings.obj ⦋n⦌)).1 (chart_complete A _)
      exact (retract i p hi hc).of_iso e.symm
    have hX : IsZero (P.X m) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
    have := ModuleCat.isZero_iff_subsingleton.mp hX
    exact IsDerivedCompleteModule.of_subsingleton _
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  exact (IsDerivedCompleteModule.homology P hP i).of_iso
    ((DerivedCategory.homologyFunctorFactors _ i).app P).symm

end Completeness

section Specialization

local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

private def CompleteDisc (x : PlaceIndex F H) (K : DerivedCategory (ModuleCat.{0} D[x])) : Prop :=
  IsDerivedCompleteAt K (PowerSeries.C π[x]) ∧ IsDerivedCompleteAt K (PowerSeries.X : D[x])

private theorem complete_chart {X : Sm} {x : PlaceIndex F H} (A : RelativePrismModel G X x) :
    CompleteDisc (g := g) x (Q.obj (prismCochains A.rings)) := by
  constructor
  · apply prism_complete A
    rw [Ideal.mem_comap, PowerSeries.constantCoeff_C]
    exact (localUniformizer_irreducible (canonicalLocalGround g x.liesOver) _
      (canonicalLocalUniformizer_irreducible x.v)).not_isUnit
  · apply prism_complete A
    rw [Ideal.mem_comap, PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _

private theorem complete_local (x : PlaceIndex F H) (K : DerivedCategory (ModuleCat.{0} S)) :
    CompleteDisc (g := g) x (localCompletion (g := g) x K) :=
  ⟨pair_complete_left _ _ _, pair_complete_right _ _ _⟩

/-- Reduction first at h and then at the uniformizer detects equivalences
both for the original chart comparisons and for changes of presentation. -/
private theorem detect_comparison (x : PlaceIndex F H)
    {K L : DerivedCategory (ModuleCat.{0} D[x])} (u : K ⟶ L)
    (hc : CompleteDisc (g := g) x K) (hd : CompleteDisc (g := g) x L)
    (hu : IsIso ((bc (Ideal.Quotient.mk (Ideal.span {π[x]}))).map
      ((bc PowerSeries.constantCoeff).map u))) : IsIso u := by
  let V := x.w.adicCompletionIntegers H
  let o := PowerSeries.constantCoeff (R := V)
  let q := Ideal.Quotient.mk (Ideal.span {π[x]})
  have ho : RingHom.ker o = Ideal.span {PowerSeries.X} := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have complete (P : DerivedCategory (ModuleCat.{0} D[x])) (hp : CompleteDisc (g := g) x P) :
      IsDerivedCompleteAt ((bc o).obj P) π[x] := by
    have h := complete_quotient o PowerSeries.constantCoeff_surj PowerSeries.X
      PowerSeries.X_ne_zero ho hp.1
    simpa only [o, PowerSeries.constantCoeff_C] using h
  have ht : π[x] ≠ 0 := (localUniformizer_irreducible (canonicalLocalGround g x.liesOver) _
    (canonicalLocalUniformizer_irreducible x.v)).ne_zero
  exact detect_iso o PowerSeries.constantCoeff_surj PowerSeries.X PowerSeries.X_ne_zero ho u hc.2 hd.2
    (detect_iso q Ideal.Quotient.mk_surjective π[x] ht Ideal.mk_ker ((bc o).map u)
      (complete K hc) (complete L hd) hu)

end Specialization

section StrictCharts

local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

/-- Paper: Complete III.4.4.3.1, pp. 339–340. Realize a specified affine
refinement by its completed envelope diagram. For a change of presentation
over the identity, test the strict map on normalized cochains only after
setting h to zero and reducing modulo the base uniformizer. -/
private theorem refinement_on_special_fibre (x : PlaceIndex F H) (X : Sm) (h : IsProper X.obj.hom)
    (A : RelativePrismModel G X x) (W : PrismCover (H := H) X)
    (p : Substitution (𝟙 X) W A.cover) :
    ∃ (T : RelativePrismModel G X x) (e : T.cover = W),
      ∀ (w : A.rings ⟶ T.rings),
        MapsPoly T A (e.symm ▸ p) (fun a => (w.app a).hom.toRingHom) →
        IsIso ((bc (Ideal.Quotient.mk (Ideal.span {π[x]}))).map
          ((bc PowerSeries.constantCoeff).map (Q.map (chain w)))) := by
  sorry

/-- Image of a global class before proving the comparison invertible. -/
private def chartClass {C : DeformedDeRhamAlgebraModel G} {X : Sm} {x : PlaceIndex F H}
    {R : RelativePrismModel G X x}
    (e : localCompletion (g := g) x K[C,X] ⟶ Q.obj (prismCochains R.rings))
    (a : ℤ) (m : coh (A := S) K[C,X] a) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a).map e
    (localScalarMap (g := g) x K[C,X] a (PullbackModule.tmul _ 1 m))

/-- Paper: Complete III.4.4.3.1, pp. 339–340 and IV.2.5.4.5, p. 430.
Descend the affine multiplicative spans to a fixed finite presentation,
testing the comparison only at h = 0 modulo the base uniformizer.
Compatibility of classes is required only for a single strict coordinate
substitution and its given map of cosimplicial algebras. -/
private theorem strict_chart_descent (C : DeformedDeRhamAlgebraModel G) (x : PlaceIndex F H) :
    ∃ e : ∀ (X : Sm), IsProper X.obj.hom → ∀ A : RelativePrismModel G X x,
          localCompletion (g := g) x K[C,X] ⟶ Q.obj (prismCochains A.rings),
      (∀ X h A, IsIso ((bc (Ideal.Quotient.mk (Ideal.span {π[x]}))).map
        ((bc PowerSeries.constantCoeff).map (e X h A)))) ∧
      (∀ X h A, Nonempty (Cup.Roof (localDiscMap x.w) (C.G.obj (op X)) A.rings
        (toLocalCompletion (g := g) x K[C,X] ≫ e X h A))) ∧
      ∀ {X Y : Sm} (h : IsProper X.obj.hom) (k : IsProper Y.obj.hom) (f : X ⟶ Y)
        (A : RelativePrismModel G X x) (B : RelativePrismModel G Y x)
        (u : Substitution f A.cover B.cover) (w : B.rings ⟶ A.rings),
        MapsPoly A B u (fun a => (w.app a).hom.toRingHom) →
        ∀ a m, (DerivedCategory.homologyFunctor _ a).map (Q.map (chain w))
            (chartClass G (C := C) (R := B) (e Y k B) a m) =
          chartClass G (C := C) (R := A) (e X h A) a
            ((DerivedCategory.homologyFunctor _ a).map ((complexOf C).map f.op) m) := by
  sorry

end StrictCharts

/-- Paper: Complete III.4.4.3.1, pp. 339–340 and IV.2.5.4.5, p. 430. Descent
of the affine presentation comparison along the finite charts. The span here
is over S alone. On a common refinement, pullback on normalized cochains
respects the global classes and commutes with the lifted Frobenius. -/
private theorem affine_descent (C : DeformedDeRhamAlgebraModel G) (x : PlaceIndex F H)
    (R : ∀ (X : Sm), IsProper X.obj.hom → RelativePrismModel G X x)
    (V : ∀ X h, let T := R X h
      NormalizedMap φ[x] T.rings T.rings T.frob) :
    ∃ e : ∀ X h, localCompletion (g := g) x K[C,X] ≅ Q.obj (prismCochains (R X h).rings),
      (∀ X h, Nonempty (Cup.Roof (localDiscMap x.w) (C.G.obj (op X)) (R X h).rings
        (toLocalCompletion (g := g) x K[C,X] ≫ (e X h).hom))) ∧
      ∀ {X Y : Sm} (h : IsProper X.obj.hom) (k : IsProper Y.obj.hom) (f : X ⟶ Y),
        ∃ t : Q.obj (prismCochains (R Y k).rings) ⟶ Q.obj (prismCochains (R X h).rings),
          (V Y k).derived ≫ t = (bc φ[x]).map t ≫ (V X h).derived ∧
          ∀ a m, (DerivedCategory.homologyFunctor _ a).map t
              (imageOf G (C := C) (R := R Y k) (e Y k) a m) =
            imageOf G (C := C) (R := R X h) (e X h) a
              ((DerivedCategory.homologyFunctor _ a).map ((complexOf C).map f.op) m) := by
  obtain ⟨j, hj, he, hn⟩ := strict_chart_descent G C x
  let e (X : Sm) (h : IsProper X.obj.hom) (A : RelativePrismModel G X x) :=
    @asIso _ _ _ _ (j X h A) (detect_comparison x _ (complete_local (g := g) x K[C,X])
      (complete_chart G A) (hj X h A))
  refine ⟨fun X h => e X h (R X h), fun X h => he X h (R X h), ?_⟩
  intro X Y h k f
  obtain ⟨W, ⟨p⟩, ⟨q⟩⟩ := common_cover h f (R X h).cover (R Y k).cover
  obtain ⟨T, hT, ht⟩ := refinement_on_special_fibre G x X h (R X h) W p
  subst W
  obtain ⟨w, hw, fw⟩ := lift_substitution T (R X h) p
  obtain ⟨v, hv, fv⟩ := lift_substitution T (R Y k) q
  let U := (Reduction.prism_map_exists _ _ T.frob (f := φ[x]) T.overBase T.natural).some
  let l := Q.map (chain w)
  let r := Q.map (chain v)
  have : IsIso l := detect_comparison x l (complete_chart G (R X h))
    (complete_chart G T) (ht w hw)
  have hl : (V X h).derived ≫ l = (bc φ[x]).map l ≫ U.derived :=
    normalize_square (V X h) U w fw
  have hr : (V Y k).derived ≫ r = (bc φ[x]).map r ≫ U.derived :=
    normalize_square (V Y k) U v fv
  refine ⟨r ≫ inv l, ?_, ?_⟩
  · apply (cancel_mono l).mp
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hr,
      Category.assoc, hl, ← Category.assoc, ← Functor.map_comp, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  · intro a m
    let J := DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a
    let z := (DerivedCategory.homologyFunctor _ a).map ((complexOf C).map f.op) m
    have eq := hn h h (𝟙 X) T (R X h) p w hw a z
    have hid : (DerivedCategory.homologyFunctor _ a).map ((complexOf C).map (𝟙 X).op) z = z :=
      ConcreteCategory.congr_hom ((complexOf C ⋙ DerivedCategory.homologyFunctor _ a).map_id (op X)) z
    rw [hid] at eq
    apply (ConcreteCategory.bijective_of_isIso (J.map l)).injective
    have el : J.map (r ≫ inv l) ≫ J.map l = J.map r := by
      rw [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (ConcreteCategory.congr_hom el _).trans
      ((hn h k f T (R Y k) q v hv a m).trans eq.symm)

/-- Paper: Complete IV.2.5.3.1, p. 425. Choose the prismatic comparisons,
with the underlying scalar-restricted multiplicative spans and the two pullback
identities on cohomology. -/
public theorem comparisons :
    ∃ (C : DeformedDeRhamAlgebraModel G)
      (L : ∀ (X : Sm), IsProper X.obj.hom → ∀ x, PrismaticComparison G X x K[C,X]),
      (∀ X h x, Nonempty (Cup.Roof (localDiscMap x.w) (C.G.obj (op X)) (L X h x).resolution.rings
        (toLocalCompletion (g := g) x K[C,X] ≫ (L X h x).compare.hom ≫ (L X h x).total.hom))) ∧
      ∀ {X Y : Sm} (h : IsProper X.obj.hom) (k : IsProper Y.obj.hom) (f : X ⟶ Y)
        (x : PlaceIndex F H) (a : ℤ),
        let W (Z : Sm) := localCompletion (g := g) x K[C,Z]
        ∃ u : coh (A := D[x]) (W Y) a →ₗ[D[x]] coh (A := D[x]) (W X) a,
          u.comp (localScalarMap (g := g) x K[C,Y] a) =
            (localScalarMap (g := g) x K[C,X] a).comp
              (PullbackModule.map (localDiscMap x.w)
                ((complexOf C ⋙ DerivedCategory.homologyFunctor _ a).map f.op).hom) ∧
          ∀ m, u (cohomologyUnit φ[x] ((L Y k x).linear G) a m) =
            cohomologyUnit φ[x] ((L X h x).linear G) a (u m) := by
  obtain ⟨C, _⟩ := deformedDeRham_functorial G
  let R (X : Sm) (h : IsProper X.obj.hom) (x : PlaceIndex F H) :=
    (Twist.model G (X := X) x h).some
  let V (X : Sm) h x := (Reduction.prism_map_exists _ _ (R X h x).frob
    (f := φ[x]) (R X h x).overBase (R X h x).natural).some
  choose e w ht using fun x => affine_descent G C x
    (fun X h => R X h x) (fun X h => V X h x)
  choose L hL hw using fun X h x => compare_one G C X h x (R X h x) (V X h x) (e x X h) (w x X h)
  refine ⟨C, L, hw, ?_⟩
  intro X Y h k f x a W
  obtain ⟨t, hφ, hc⟩ := ht x h k f
  let v := (e x Y k).hom ≫ t ≫ (e x X h).inv
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} D[x]) a
  have hs : (L Y k x).linear G ≫ v = (bc φ[x]).map v ≫ (L X h x).linear G := by
    rw [hL, hL]
    simp only [v, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_map_assoc, reassoc_of% hφ]
  let u : coh (A := D[x]) (W Y) a →ₗ[D[x]] coh (A := D[x]) (W X) a := (H.map v).hom
  refine ⟨u, ?_, square _ v _ _ v hs a⟩
  apply PullbackModule.semilinear_ext
  intro m
  let l : coh (A := S) K[C,Y] a →ₗ[S] coh (A := S) K[C,X] a :=
    ((complexOf C ⋙ DerivedCategory.homologyFunctor _ a).map f.op).hom
  refine Eq.trans ?_ (congrArg (localScalarMap (g := g) x K[C,X] a)
    (PullbackModule.map_tmul (localDiscMap x.w) l 1 m).symm)
  have hv : H.map v = H.map (e x Y k).hom ≫ H.map t ≫ H.map (e x X h).inv := by
    simp only [v, Functor.map_comp]
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hv)
    (localScalarMap (g := g) x K[C,Y] a (PullbackModule.tmul _ 1 m))).trans
    ((congrArg (H.map (e x X h).inv) (hc a m)).trans
      (ModuleCat.inv_hom_apply (H.mapIso (e x X h)) _))

end Masullo.PartIV.Shtukas.DirectImage.Descent
