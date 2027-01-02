module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Class
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Torsion
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SectionsFunctor
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionInjective

/-!
# Big étale cochains and small étale cohomology

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `I` be an injective resolution of the constant
sheaf `ℤ` on the big étale site. The `m`-torsion in the sections of `I` over a scheme `X` computes
the cohomology of `ℤ/m` on the small étale site of `X`, with the degree raised by one. The
comparison commutes with pullback along every morphism of schemes.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
universe v v' u u' w'

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))
local notation "Z₀" => (AddCommGrpCat.of (ULift (ZMod 0)) : (AddCommGrpCat : Type 2))
local notation "BigSheaf" => Sheaf
  (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) (AddCommGrpCat : Type 2)
local notation "bigConst" => (constantSheaf
  (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) (AddCommGrpCat : Type 2))

section Coefficients
variable (m : ℕ) [NeZero m]

/-- The finite coefficient group. -/
local notation "Zm" => (AddCommGrpCat.of (ULift (ZMod m)) : (AddCommGrpCat : Type 2))

private theorem smul_mono {G : Ab₁} (h : Function.Injective fun x : G ↦ m • x) :
    Mono (m • 𝟙 G) := (AddCommGrpCat.mono_iff_injective _).mpr h

private theorem integers_mono : Mono (m • 𝟙 ℤ₁) := smul_mono m fun x y h ↦ by
  apply ULift.down_injective
  exact nsmul_right_injective (NeZero.ne m) (congrArg ULift.down h)

private theorem integers_mono' : Mono (m • 𝟙 Z₀) := integers_mono m

private theorem map_mono {D : Type u} [Category.{v} D] [Abelian D] (F : Ab₁ ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] {G : Ab₁} (h : Mono (m • 𝟙 G)) : Mono (m • 𝟙 (F.obj G)) := by
  have e : F.map (m • 𝟙 G) = m • 𝟙 (F.obj G) := by rw [F.map_nsmul, F.map_id]
  rw [← e]
  infer_instance

private def proj : Z₀ ⟶ Zm := AddCommGrpCat.ofHom
  (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom (dvd_zero m) (ZMod m)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))

private theorem proj_zero : (m • 𝟙 Z₀) ≫ proj m = 0 := by
  rw [Preadditive.nsmul_comp, Category.id_comp]
  ext x
  change m • (ZMod.castHom (dvd_zero m) (ZMod m) x.down) = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

private theorem proj_exact : (ShortComplex.mk _ _ (proj_zero m)).ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff]
    rintro ⟨x⟩ h
    have h' : ((show ℤ from x) : ZMod m) = 0 := congrArg ULift.down h
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
    refine ⟨ULift.up y, ULift.down_injective ?_⟩
    exact (nsmul_eq_mul m y).trans hy.symm
  mono_f := integers_mono' m
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    rintro ⟨x⟩
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
    exact ⟨ULift.up y, ULift.down_injective hy⟩

private instance bigConst_limits : PreservesFiniteLimits bigConst :=
  comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)

private instance bigConst_colimits : PreservesFiniteColimits bigConst :=
  comp_preservesFiniteColimits (Functor.const _) (presheafToSheaf _ _)

variable (I : InjectiveResolution ((bigConst).obj Z₀))

private theorem big_divisible : TorsionTotal.Divisible m I.cocomplex := by
  intro i
  apply (sheafToPresheaf _ _).epi_of_epi_map
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro X
  exact TorsionTotal.epi_sections.{_,_,1} _ m (NeZero.ne m) (I.cocomplex.X i) X.unop

/-- The torsion in the resolution, as a complex of big sheaves. -/
private def torsionSheaves : CochainComplex BigSheaf ℕ :=
  (TorsionTotal.part m _).obj I.cocomplex

private theorem torsionSheaves_eq :
    (TorsionTotal.part m _).obj I.cocomplex = torsionSheaves m I := rfl

local notation "T" => torsionSheaves m I

private theorem big_onlyFirst : OnlyFirst T :=
  torsion_onlyFirst I (big_divisible m I) (map_mono m bigConst (integers_mono' m))

private theorem big_acyclic (X : Scheme.{0})
    [HasExt.{w'} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})] :
    TermsAcyclic.{w'} (restrictSmall X)
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj ℤ₁) T := by
  intro i j
  have := restrictSmall_injective X
  have : PreservesFiniteLimits (constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
    comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  exact torsion_acyclic.{w'} (restrictSmall X) _ (map_mono m _ (integers_mono m))
    (big_divisible m I i) j

/-- The only cohomology sheaf of the torsion complex is the constant sheaf `ℤ/m`. -/
private def firstIso : HomologicalComplex.homology T 1 ≅ (bigConst).obj Zm := by
  have h := (proj_exact m).map_of_exact bigConst
  have z : (m • 𝟙 ((bigConst).obj Z₀)) ≫ (bigConst).map (proj m) = 0 := by
    have e := ((ShortComplex.mk _ _ (proj_zero m)).map bigConst).zero
    have k : (bigConst).map (m • 𝟙 Z₀) = m • 𝟙 _ := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    exact (congrArg (· ≫ _) k.symm).trans e
  refine torsionFirst I (big_divisible m I) z ?_
  have k : (bigConst).map (m • 𝟙 Z₀) = m • 𝟙 _ := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have h' : (ShortComplex.mk _ _ z).ShortExact :=
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (S₁ := (ShortComplex.mk _ _ (proj_zero m)).map bigConst) (S₂ := ShortComplex.mk _ _ z)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (k.symm.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans (Category.comp_id _).symm)) h
  have := h'.epi_g
  exact h'.exact.gIsCokernel

private def unitSection (X : Scheme.{0}) : Zm ⟶ (HomologicalComplex.homology T 1).obj.obj (op X) :=
  constantSheafSection _ _ Zm X ≫ (firstIso m I).inv.hom.app (op X)

private theorem unitSection_restrict {X Y : Scheme.{0}} (f : X ⟶ Y) :
    unitSection m I Y ≫ (HomologicalComplex.homology T 1).obj.map f.op = unitSection m I X :=
  (constantSheafSection_comp _ _ _ _ f).symm

private instance unitSection_iso (X : Scheme.{0}) :
    IsIso (fromConstant X (HomologicalComplex.homology T 1) Zm (unitSection m I X)) := by
  have := fromConstant_constant (X := X) Zm
  unfold unitSection
  rw [← fromConstant_comp]
  infer_instance

section Sections

/-- Sections of a big sheaf over a scheme. -/
private def over (X : Scheme.{0}) : BigSheaf ⥤ Ab₁ :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op X)

private instance (X : Scheme.{0}) : (over X).Additive := ⟨by intros; rfl⟩

private instance (X : Scheme.{0}) : PreservesFiniteLimits (over X) := by
  unfold over; infer_instance

private def overMap {X Y : Scheme.{0}} (f : X ⟶ Y) : over Y ⟶ over X :=
  Functor.whiskerLeft _ ((evaluation _ _).map f.op)

/-- The torsion in the sections over `X`. -/
private def values (X : Scheme.{0}) : CochainComplex Ab₁ ℕ :=
  (TorsionTotal.part m _).obj (((over X).mapHomologicalComplex _).obj I.cocomplex)

private def valuesMap {X Y : Scheme.{0}} (f : X ⟶ Y) : values m I Y ⟶ values m I X :=
  (TorsionTotal.part m _).map ((NatTrans.mapHomologicalComplex (overMap f) _).app I.cocomplex)

private def valuesEquiv (X : Scheme.{0}) [HasExt.{w'} (Sheaf X.smallEtaleTopology Ab₁)] (n : ℕ) :
    (values m I X).homology (n + 1) ≃+
      Sheaf.H.{w'} ((constantSheaf X.smallEtaleTopology Ab₁).obj Zm) n :=
  sectionsEquiv (over X) (torsionSheaves_eq m I)
    (sectionClass.{w'} (unitSection m I) n X (big_onlyFirst m I))
    (sectionClass_surjective _ _ _ (big_acyclic m I X))
    (sectionClass_eq_zero (unitSection m I) n (big_onlyFirst m I) (big_acyclic.{w'} m I X))

private theorem valuesEquiv_natural {X Y : Scheme.{0}} (f : X ⟶ Y)
    [HasExt.{w'} (Sheaf X.smallEtaleTopology Ab₁)] [HasExt.{w'} (Sheaf Y.smallEtaleTopology Ab₁)]
    (n : ℕ) (x : (values m I Y).homology (n + 1)) :
    constantPullback.{w'} f Zm n (valuesEquiv m I Y n x) =
      valuesEquiv m I X n (homologyMap (valuesMap m I f) (n + 1) x) := by
  exact sectionsEquiv_natural (over Y) (torsionSheaves_eq m I) _ _ _ (over X) _ _ _ (overMap f)
    (constantPullback.{w'} f Zm n) (sectionClass_natural (unitSection m I) n (big_onlyFirst m I) f
      (unitSection_restrict m I f)) x

private theorem values_zero (X : Scheme.{0}) : IsZero ((values m I X).homology 0) :=
  torsion_sections_zero (over X) (big_onlyFirst m I).1

end Sections

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The `m`-torsion in the sections of a big étale
resolution of `ℤ`, for all schemes at once. -/
@[expose] public def bigTorsion : Scheme.{0}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{1} ℕ :=
  Big.evaluate I.cocomplex ⋙ TorsionTotal.part m _

private def valuesIso (X : Scheme.{0}) : (bigTorsion m I).obj (op X) ≅ values m I X :=
  (TorsionTotal.part m _).mapIso ((eqToIso (Big.evaluate_asFunctor I.cocomplex)).app (op X))

private theorem valuesIso_natural {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (bigTorsion m I).map f.op ≫ (valuesIso m I X).hom =
      (valuesIso m I Y).hom ≫ valuesMap m I f := by
  refine ((TorsionTotal.part m _).map_comp _ _).symm.trans (Eq.trans ?_
    ((TorsionTotal.part m _).map_comp _ _))
  exact congrArg _ ((eqToIso (Big.evaluate_asFunctor I.cocomplex)).hom.naturality f.op)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The torsion complex over `X` has no cohomology in
degree zero. -/
public theorem bigTorsion_zero (X : Scheme.{0}) :
    IsZero (((bigTorsion m I).obj (op X)).homology 0) :=
  (values_zero m I X).of_iso (homologyMapIso (valuesIso m I X) 0)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. In degree `n + 1` the torsion complex over `X`
computes the étale cohomology of `X` in degree `n` with coefficients in `ℤ/m`. -/
public def bigSmallEquiv (X : Scheme.{0}) [HasExt.{w'} (Sheaf X.smallEtaleTopology Ab₁)] (n : ℕ) :
    ((bigTorsion m I).obj (op X)).homology (n + 1) ≃+
      Sheaf.H.{w'} ((constantSheaf X.smallEtaleTopology Ab₁).obj Zm) n :=
  (homologyMapIso (valuesIso m I X) (n + 1)).addCommGroupIsoToAddEquiv.trans
    (valuesEquiv.{w'} m I X n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison of big and small étale cohomology
commutes with pullback along every morphism of schemes. -/
public theorem bigSmallEquiv_natural {X Y : Scheme.{0}} (f : X ⟶ Y)
    [HasExt.{w'} (Sheaf X.smallEtaleTopology Ab₁)] [HasExt.{w'} (Sheaf Y.smallEtaleTopology Ab₁)]
    (n : ℕ) (x : ((bigTorsion m I).obj (op Y)).homology (n + 1)) :
    constantPullback.{w'} f Zm n (bigSmallEquiv m I Y n x) =
      bigSmallEquiv m I X n (homologyMap ((bigTorsion m I).map f.op) (n + 1) x) := by
  have h := congrArg (fun g ↦ homologyMap g (n + 1)) (valuesIso_natural m I f)
  simp only [homologyMap_comp] at h
  exact (valuesEquiv_natural m I f n _).trans
    (congrArg (valuesEquiv.{w'} m I X n) (ConcreteCategory.congr_hom h x).symm)

/-- On sections of cycles the equivalence is the projection to the section class. -/
public theorem bigSmallEquiv_cycles (X : Scheme.{0}) (n : ℕ) :
  let K := (TorsionTotal.part m _).obj I.cocomplex
  let E := sheafToPresheaf Scheme.etaleTopology.{0} Ab₁ ⋙ (evaluation _ _).obj (op X)
  let e := (TorsionTotal.part m Ab₁).mapIso
    ((eqToIso (Big.evaluate_asFunctor I.cocomplex)).app (op X))
  let r : Z₀ ⟶ Zm := AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((ZMod.castHom (dvd_zero m) (ZMod m)).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom))
  ∀ (h : OnlyFirst K) (u : ∀ Y : Scheme.{0}, Zm ⟶ (K.homology 1).obj.obj (op Y))
    [IsIso (fromConstant X (K.homology 1) Zm (u X))],
    (∀ (d : TorsionTotal.Divisible m I.cocomplex)
      (z : (m • 𝟙 ((bigConst).obj Z₀)) ≫ (bigConst).map r = 0)
      (l : IsColimit (CokernelCofork.ofπ _ z)) (Y : Scheme.{0}),
      u Y = constantSheafSection _ _ Zm Y ≫ (torsionFirst I d z l).inv.hom.app (op Y)) →
    ∀ x, bigSmallEquiv.{2} m I X n
      (homologyMap e.inv (n+1) (cyclesClass E m I.cocomplex (n+1) x)) =
      sectionClass.{2} u n X h x := by
  intro K E e r h u hu hw x
  have a : u = unitSection m I := by
    funext Y
    unfold unitSection firstIso
    exact hw _ _ _ Y
  subst u
  have he := (homologyMapIso e (n+1)).addCommGroupIsoToAddEquiv.apply_symm_apply
    (cyclesClass E m I.cocomplex (n+1) x)
  unfold bigSmallEquiv
  erw [AddEquiv.trans_apply, he]
  exact sectionsEquiv_cycles E (sectionClass.{2} (unitSection m I) n X h)
    (sectionClass_surjective.{2} (unitSection m I) n h (big_acyclic.{2} m I X))
    (sectionClass_eq_zero.{2} (unitSection m I) n h (big_acyclic.{2} m I X)) x

end Coefficients
end Masullo.Complete.BettiLattices.FormalGluing
