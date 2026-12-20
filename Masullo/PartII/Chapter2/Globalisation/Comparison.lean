module

public import Masullo.PartII.Chapter2.Globalisation.Descent
public import Masullo.PartII.Chapter2.Globalisation.Classical
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-! # Comparison maps from affine étale descent

The scalar criterion for a principal quotient lets us pass through linear
derived functors and raise the generator to an arbitrary positive power.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Basis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] HasDerivedCategory.standard
universe u

section
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
open CategoryTheory.Pretriangulated CochainComplex.DerivedExtensionScalars
open scoped Pointwise
private theorem zero_iff {D : Type*} [Category* D] [HasZeroMorphisms D] (Y : D) :
    IsZero Y ↔ IsIso (0 : Y ⟶ Y) :=
  (IsZero.iff_id_eq_zero Y).trans ⟨(isIsoZeroSelfEquiv Y).symm, isIsoZeroSelfEquiv Y⟩

private theorem scalar_congr {D : Type*} [Category* D] [Preadditive D] [Linear A D]
    {Y Z : D} (e : Y ≅ Z) (s : A) :
    IsIso (s • 𝟙 Y) ↔ IsIso (s • 𝟙 Z) := by
  rw [← isIso_comp_right_iff _ e.hom, Linear.smul_comp, Category.id_comp,
    ← isIso_comp_left_iff e.hom (s • 𝟙 Z), Linear.comp_smul, Category.comp_id]


/-- The scalar test for vanishing after a principal reduction. -/
@[expose] public def Criterion (A : Type u) [CommRing A] : Prop :=
  ∀ (I : Ideal A) (s : A), I = Ideal.span {s} →
  (s = 0 ∨ IsLeftRegular s) → ∀ W : DerivedCategory (ModuleCat.{u} A),
    IsZero ((derivedBaseChange (Ideal.Quotient.mk I)).obj W) ↔ IsIso (s • 𝟙 W)

open CochainComplex

private theorem gl2068_power_scalar (s : A) (W : DerivedCategory (ModuleCat.{u} A))
    (h : IsIso (s • 𝟙 W)) (n : ℕ) : IsIso ((s ^ n) • 𝟙 W) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; infer_instance
  | succ n ih =>
    rw [pow_succ, mul_smul, ← Category.id_comp (s • 𝟙 W), ← Linear.smul_comp]
    exact IsIso.comp_isIso' ih h

include N in
private theorem gl2068_powers (cr : Criterion A) {P T : DerivedCategory.Plus (ModuleCat.{u} A)} (g : P ⟶ T)
    (h : IsIso ((reduceToBase G.I).map g)) :
    (∀ m : ℕ+, IsIso ((reduceToBase (G.I ^ (m : ℕ))).map g)) ∧ (G.I = ⊥ → IsIso g) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle (DerivedCategory.Plus.ι.map g)
  let D (I : Ideal A) := (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)).functor
  have hz : IsZero ((D G.I).obj W) :=
    Triangle.isZero₃_of_isIso₁ _ ((D G.I).map_distinguished _ hd) h
  constructor
  · intro m
    rcases N.principal with hI | ⟨s, hr, hs⟩
    · have hp : G.I ^ (m : ℕ) = G.I := by rw [hI, Ideal.bot_pow m.ne_zero]
      rwa [hp]
    have hu := (cr G.I s hs (Or.inr hr) W).mp hz
    have hp : G.I ^ (m : ℕ) = Ideal.span {s ^ (m : ℕ)} := by
      rw [hs, Ideal.span_singleton_pow]
    apply (Triangle.isZero₃_iff_isIso₁ _ ((D (G.I ^ (m : ℕ))).map_distinguished _ hd)).mp
    exact (cr _ _ hp (Or.inr (hr.pow _)) W).mpr
      (gl2068_power_scalar s W hu _)
  · intro hI
    have hu := (cr G.I 0
      (hI.trans (Ideal.span_singleton_eq_bot.mpr rfl).symm) (Or.inl rfl) W).mp hz
    rw [zero_smul, ← zero_iff] at hu
    have : IsIso (DerivedCategory.Plus.ι.map g) := (Triangle.isZero₃_iff_isIso₁ _ hd).mp hu
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

-- Linearity by uniqueness of the derived natural transformation (StacksFrontier
-- Algebra.Homology.DerivedCategory.RightDerivedLinear).
private theorem gl2068_rf (R : Type*) [Ring R]
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    [Preadditive C] [Preadditive D] [Preadditive H]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D] [CategoryTheory.Linear R H]
    {L : C ⥤ D} (W : MorphismProperty C) [L.IsLocalization W] [Functor.Linear R L]
    {F : C ⥤ H} (RF : D ⥤ H) (α : F ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W]
    [Functor.Linear R F] : Functor.Linear R RF := by
  rw [Functor.linear_iff]
  intro Y r
  let γ₁ : RF ⟶ RF :=
    { app Z := RF.map (r • 𝟙 Z)
      naturality Z Z' g := by
        rw [← RF.map_comp, ← RF.map_comp]
        congr 1
        simp [Linear.smul_comp, Linear.comp_smul] }
  let γ₂ : RF ⟶ RF :=
    { app Z := r • 𝟙 (RF.obj Z)
      naturality Z Z' g := by simp [Linear.smul_comp, Linear.comp_smul] }
  have hcomp : α ≫ Functor.whiskerLeft L γ₁ = α ≫ Functor.whiskerLeft L γ₂ := by
    ext Z
    have h₁ : RF.map (r • 𝟙 (L.obj Z)) = (L ⋙ RF).map (r • 𝟙 Z) := by
      rw [Functor.comp_map, L.map_smul, L.map_id]
    have h₂ : α.app Z ≫ (L ⋙ RF).map (r • 𝟙 Z) = r • α.app Z := by
      rw [← α.naturality (r • 𝟙 Z), F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp]
    change α.app Z ≫ RF.map (r • 𝟙 (L.obj Z)) = α.app Z ≫ (r • 𝟙 (RF.obj (L.obj Z)))
    rw [h₁, h₂]
    simp
  exact NatTrans.congr_app (RF.rightDerived_ext α W RF γ₁ γ₂ hcomp) Y

private theorem gl2068_q_linear {C : Type*} [Category* C] [Abelian C] [Linear A C] :
    (DerivedCategory.Plus.Q (C := C)).Linear A := by
  rw [Functor.linear_iff]
  intro Z a
  apply DerivedCategory.Plus.ι.map_injective
  exact (Functor.linear_iff (R := A) DerivedCategory.Q).mp inferInstance Z.obj a

private theorem gl2068_linear {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear A C] [Linear A D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [F.Linear A] :
    F.rightDerivedFunctorPlus.Linear A := by
  have := gl2068_q_linear (A := A) (C := C)
  have := gl2068_q_linear (A := A) (C := D)
  have : F.mapCochainComplexPlus.Linear A := by
    rw [Functor.linear_iff]
    intro K r
    apply (CochainComplex.Plus.ι D).map_injective
    exact (Functor.linear_iff (R := A) (F.mapHomologicalComplex _)).mp inferInstance K.obj r
  exact gl2068_rf A (CochainComplex.Plus.quasiIso C)
    F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnit

private theorem gl2068_pass (cr : Criterion A) {C : Type*} [Category* C] [Abelian C] [Linear A C]
    [EnoughInjectives C] (F : C ⥤ ModuleCat.{u} A) [F.Additive] [F.Linear A]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) (x : A) (hx : G.I = Ideal.span {x})
    (hr : x = 0 ∨ IsLeftRegular x)
    (hi : QuasiIso (x • 𝟙 (mappingCone f.hom))) :
    IsIso ((reduceToBase G.I).map
      (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map f))) := by
  have := gl2068_linear (A := A) F
  obtain ⟨W, g, d, hd⟩ := distinguished_cocone_triangle (DerivedCategory.Plus.Q.map f)
  let T := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  have hW : IsIso (x • 𝟙 W) := by
    let e : DerivedCategory.Plus.ι.obj W ≅ DerivedCategory.Q.obj (mappingCone f.hom) := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _
      (DerivedCategory.Plus.ι.map_distinguished _ hd)
      (DerivedCategory.mappingCone_triangle_distinguished f.hom)
      (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm))
    refine (isIso_iff_of_reflects_iso _ DerivedCategory.Plus.ι).mp ?_
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
    have h : IsIso (x • 𝟙 (DerivedCategory.Q.obj (mappingCone f.hom))) := by
      rw [← DerivedCategory.Q.map_id, ← Functor.map_smul]
      infer_instance
    refine (isIso_comp_right_iff _ e.hom).mp ?_
    rw [Linear.smul_comp, Category.id_comp, ← Category.comp_id e.hom, ← Linear.comp_smul]
    exact IsIso.comp_isIso' e.isIso_hom h
  have ht : IsIso (x • 𝟙 (T.obj W)) := by
    rw [← T.map_id, ← T.map_smul]
    infer_instance

  let D := (totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk G.I)).functor
  exact (Triangle.isZero₃_iff_isIso₁ _ (D.map_distinguished _ (T.map_distinguished _ hd))).mp
    ((cr G.I x hx hr (T.obj W)).mpr ht)

private theorem gl2068_test (cr : Criterion A) (I : Ideal A) (s : A) (hs : I = Ideal.span {s})
    (hr : s = 0 ∨ IsLeftRegular s) {K L : CochainComplex (ModuleCat.{u} A) ℤ} (g : K ⟶ L)
    (W : CochainComplex (ModuleCat.{u} A) ℤ) (e : W ≅ CochainComplex.mappingCone g) :
    IsIso ((derivedBaseChange (Ideal.Quotient.mk I)).map (DerivedCategory.Q.map g)) ↔
      QuasiIso (s • 𝟙 W) := by
  let D := totalDerivedExtensionScalars.{u,u,0} (Ideal.Quotient.mk I)
  have hd := D.functor.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished g)
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, DerivedCategory.Q.map_id]
  erw [← cr I s hs hr]
  exact (Triangle.isZero₃_iff_isIso₁ _ hd).symm.trans
    (D.functor.mapIso (DerivedCategory.Q.mapIso e)).isZero_iff.symm

private theorem gl2068_left_linear {R : Type u} [CommRing R] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B]
    {F : A ⥤ B} {G : B ⥤ A} [G.Linear R] (adj : F ⊣ G) : F.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (r • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_smul, Linear.comp_smul]


local notation "RZ" => (DerivedCategory.Q (C := ModuleCat A) ⋙ derivedBaseChange (Ideal.Quotient.mk G.I))

private theorem gl2068_extend {C : Type*} [Category* C] [Abelian C]
    (E : C ⥤ ModuleCat.{u} A) [E.Additive]
    {P T : CochainComplex C ℕ} (g : P ⟶ T)
    (h : IsIso ((RZ).map (HomologicalComplex.extendMap
      ((E.mapHomologicalComplex _).map g) ComplexShape.embeddingUpNat))) :
    IsIso ((RZ).map ((E.mapHomologicalComplex _).map
      (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat))) := by
  let e := ComplexShape.embeddingUpNat
  have he := HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality E P g e
  refine (isIso_comp_right_iff _ ((RZ).map
    (HomologicalComplex.mapHomologicalComplexExtendIso E T e).inv)).mp ?_
  rw [← Functor.map_comp, he, Functor.map_comp]
  exact IsIso.comp_isIso' (by infer_instance) h

private theorem gl2068_chart [Smooth f] (hc : ∀ C : Chart f, IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap
        (chartToAffineNat (completedLevels f N k) C) ComplexShape.embeddingUpNat)))) (c : Chart f) :
    IsIso ((RZ).map ((((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex _).map
      (chartsToAffine f (completedLevels f N k)).hom)) := by
  let F := completedLevels f N k
  let P := normalizedCochains F
  let a := (Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)
  let g := (NatTrans.mapHomologicalComplex a.unit (.up ℕ)).app P
  let E := (evaluation _ (ModuleCat.{u} A)).obj c
  let L := E.mapHomologicalComplex (.up ℤ) ⋙ RZ
  have hg : IsIso (L.map (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)) :=
    gl2068_extend (G := G) E g (hc c)
  let t := (HomologicalComplex.mapHomologicalComplexExtendIso (restrictToPresentations f)
    (((Functor.lan (Chart.toAffineEtale f) :
      (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex (.up ℕ)).obj P)
      ComplexShape.embeddingUpNat).hom
  exact (congrArg IsIso (L.map_comp (HomologicalComplex.extendMap g
    ComplexShape.embeddingUpNat) t)).mpr (IsIso.comp_isIso' hg (L.map_isIso t))

private theorem gl2068_diagram (cr : Criterion A) {C : Type*} [Category* C]
    {P T : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)} (g : P ⟶ T)
    (x : A) (hx : G.I = Ideal.span {x}) (hr : x = 0 ∨ IsLeftRegular x)
    (h : ∀ c, IsIso ((RZ).map ((((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex
      _).map g.hom))) :
    QuasiIso (x • 𝟙 (mappingCone g.hom)) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).mpr fun c => ?_
  let E := (evaluation _ (ModuleCat.{u} A)).obj c
  exact (gl2068_test cr G.I x hx hr _ _
    (mappingCone.mapHomologicalComplexIso g.hom E)).mp (h c)

private theorem gl2068_limLinear {C : Type*} [Category* C] [HasLimitsOfShape C (ModuleCat.{u} A)] :
    (lim : (C ⥤ ModuleCat.{u} A) ⥤ _).Linear A := by
  constructor
  intro M K g r
  apply limit.hom_ext
  intro j
  change limMap (r • g) ≫ _ = (r • limMap g) ≫ _
  rw [limMap_π, Linear.smul_comp, limMap_π, NatTrans.app_smul, Linear.comp_smul]

private theorem gl2068_fac (cr : Criterion A) [Smooth f] (hc : ∀ C : Chart f, IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap
        (chartToAffineNat (completedLevels f N k) C) ComplexShape.embeddingUpNat))))
    (x : A) (hx : G.I = Ideal.span {x}) (hr : x = 0 ∨ IsLeftRegular x)
    (h : ∀ c, IsIso ((RZ).map ((((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex
      _).map (affineToDerivedSections f (completedLevels f N k)).hom))) :
    IsIso ((reduceToBase G.I).map (facToEt f N k)) := by
  let L := reduceToBase G.I
  have := etaleToPresentations_isIso f N k
  apply (isIso_comp_right_iff _ (L.map (etaleToPresentations f N k))).mp
  rw [← L.map_comp, facToEt_comp_etaleToPresentations, L.map_comp]
  refine IsIso.comp_isIso' (by infer_instance) ?_
  have := gl2068_limLinear (A := A) (C := Chart f)
  apply gl2068_pass (G := G) cr lim (chartsToDerivedSections f N k) x hx hr
  apply gl2068_diagram (G := G) cr _ x hx hr
  intro c
  let E := ((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex (.up ℤ) ⋙ RZ
  let g := (chartsToAffine f (completedLevels f N k)).hom
  let t := (restrictToPresentations f).mapCochainComplexPlus.map
    (affineToDerivedSections f (completedLevels f N k))
  exact (congrArg IsIso (E.map_comp g t.hom)).mpr
    (IsIso.comp_isIso' (gl2068_chart f N k hc c) (h (op c.U)))

private theorem gl2068_exact {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear A C] [Linear A D] (F : C ⥤ D) [F.Additive] [F.Linear A] [F.PreservesHomology]
    {K L : CochainComplex.Plus C} (g : K ⟶ L) (x : A)
    (h : QuasiIso (x • 𝟙 (mappingCone g.hom))) :
    QuasiIso (x • 𝟙 (mappingCone (F.mapCochainComplexPlus.map g).hom)) := by
  have hh := HomologicalComplex.quasiIso_map_of_preservesHomology (x • 𝟙 (mappingCone g.hom)) F
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at hh
  let e := mappingCone.mapHomologicalComplexIso g.hom F
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, Functor.map_smul, DerivedCategory.Q.map_id] at hh ⊢
  exact (scalar_congr (DerivedCategory.Q.mapIso e) x).mp hh

private theorem gl2068_zar (cr : Criterion A)
    (x : A) (hx : G.I = Ideal.span {x}) (hr : x = 0 ∨ IsLeftRegular x)
    (h : ∀ c, IsIso ((RZ).map ((((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex
      _).map (affineToDerivedSections f (completedLevels f N k)).hom))) :
    IsIso ((reduceToBase G.I).map (zarToEt f N k)) := by
  let L := reduceToBase G.I
  have := etaleToOpens_isIso f N k
  apply (isIso_comp_right_iff _ (L.map (etaleToOpens f N k))).mp
  rw [← L.map_comp, zarToEt_comp_etaleToOpens]
  let J := Scheme.AffineZariskiSite.grothendieckTopology X
  let F := presheafToSheaf J (ModuleCat.{u} A)
  let U := sheafToPresheaf J (ModuleCat.{u} A)
  let H := zariskiGlobalSections (A := A) (X := X)
  let r := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (zariskiToEtale X).op
  let g := r.mapCochainComplexPlus.map (affineToDerivedSections f (completedLevels f N k))
  have hu : U.Linear A := ⟨fun _ _ => rfl⟩
  have hf : F.Linear A := gl2068_left_linear (sheafificationAdjunction J _)
  have hh := gl2068_limLinear (A := A) (C := X.AffineZariskiSiteᵒᵖ)
  have : H.Linear A := (inferInstance : (U ⋙ lim).Linear A)
  let T := DerivedCategory.Plus.Q ⋙ H.rightDerivedFunctorPlus ⋙ L
  let P := (etaleToZariski A X).mapCochainComplexPlus.obj
    (injectiveModel (etaleSheafComplex f N k))
  let ε := (sheafificationAdjunction J (ModuleCat.{u} A)).counit
  let t := ε.mapCochainComplexPlus.app P
  have ht : IsIso t := by
    have (i : ℤ) : IsIso (t.hom.f i) := NatIso.isIso_app_of_isIso ε (P.obj.X i)
    have : IsIso ((CochainComplex.Plus.ι _).map t) :=
      HomologicalComplex.Hom.isIso_of_components t.hom
    exact isIso_of_reflects_iso t (CochainComplex.Plus.ι _)
  refine (congrArg IsIso (T.map_comp (F.mapCochainComplexPlus.map g) t)).mpr
    (IsIso.comp_isIso' ?_ (T.map_isIso t))
  apply gl2068_pass (G := G) cr H _ x hx hr
  apply gl2068_exact F g x
  exact gl2068_diagram (G := G) cr g x hx hr (fun c => h ((zariskiToEtale X).op.obj c))

/-- The two fixed comparison maps are equivalences after principal reduction and
after all its powers, provided the affine sheafification unit has local descent. -/
public theorem comparisons_of_descent (cr : Criterion A) [Smooth f]
    (hc : ∀ C : Chart f, IsIso ((derivedBaseChange (Ideal.Quotient.mk G.I)).map
      (DerivedCategory.Q.map (HomologicalComplex.extendMap
        (chartToAffineNat (completedLevels f N k) C) ComplexShape.embeddingUpNat))))
    (x : A) (hx : G.I = Ideal.span {x}) (hr : x = 0 ∨ IsLeftRegular x)
    (hu : QuasiIso (x • 𝟙 (mappingCone (affineToDerivedSections f (completedLevels f N k)).hom))) :
    let s := facToEt f N k
    let z := zarToEt f N k
    (∀ m : ℕ+, IsIso ((reduceToBase (G.I ^ (m : ℕ))).map s) ∧
      IsIso ((reduceToBase (G.I ^ (m : ℕ))).map z)) ∧
    (G.I = ⊥ → IsIso s ∧ IsIso z) := by
  have h (c : X.AffineEtaleᵒᵖ) : IsIso ((RZ).map ((((evaluation _ (ModuleCat.{u} A)).obj c).mapHomologicalComplex
      _).map (affineToDerivedSections f (completedLevels f N k)).hom)) := by
    let g := affineToDerivedSections f (completedLevels f N k)
    let E := (evaluation _ (ModuleCat.{u} A)).obj c
    exact (gl2068_test cr G.I x hx hr _ _ (mappingCone.mapHomologicalComplexIso g.hom E)).mpr
      ((HomologicalComplex.quasiIso_iff_evaluation _).mp hu c)
  obtain ⟨p, p₀⟩ := gl2068_powers N cr _ (gl2068_fac f N k cr hc x hx hr h)
  obtain ⟨q, q₀⟩ := gl2068_powers N cr _ (gl2068_zar f N k cr x hx hr h)
  exact ⟨fun m => ⟨p m, q m⟩, fun hI => ⟨p₀ hI, q₀ hI⟩⟩

/-- After reduction the étale complex is computed by the original affine diagram
on the Zariski basis. -/
public theorem etale_limit (cr : Criterion A)
    (x : A) (hx : G.I = Ideal.span {x}) (hr : x = 0 ∨ IsLeftRegular x)
    (hu : QuasiIso (x • 𝟙 (mappingCone (affineToDerivedSections f (completedLevels f N k)).hom))) :
    Nonempty ((reduceToBase G.I).obj (etaleCohomology f N k) ≅
      (reduceToBase G.I).obj (lim.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (zariskiComplexOf f (completedLevels f N k))))) := by
  let r := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (zariskiToEtale X).op
  let g := affineToDerivedSections f (completedLevels f N k)
  have := gl2068_limLinear (A := A) (C := X.AffineZariskiSiteᵒᵖ)
  have : r.Linear A := ⟨fun _ _ => rfl⟩
  have h := gl2068_pass (G := G) cr lim (r.mapCochainComplexPlus.map g) x hx hr (gl2068_exact r g x hu)
  obtain ⟨e⟩ := opens_limit f N k
  let a := asIso ((reduceToBase G.I).map (lim.rightDerivedFunctorPlus.map
    (DerivedCategory.Plus.Q.map (r.mapCochainComplexPlus.map g))))
  exact ⟨(reduceToBase G.I).mapIso e ≪≫ a.symm⟩

end

section
variable {B : Type u} [CommRing B] {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of B))

private theorem gl2068_model :
    ∃ L : CochainComplex (ModuleCat.{u} B) ℕ,
      Nonempty (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat) ≅
        zariskiDeRhamCohomology g) := by
  let := relativeFormsSections_preservesZero g
  let F := relativeFormsSections g ⋙ (evaluation _ _).obj (op ⊤)
  let : F.PreservesZeroMorphisms := inferInstanceAs
    ((relativeFormsSections g ⋙ (evaluation _ _).obj (op ⊤)).PreservesZeroMorphisms)
  let L := (exists_deRhamResolution g).choose
  refine ⟨(F.mapHomologicalComplex _).obj L, ⟨?_⟩⟩
  rw [zariskiDeRhamCohomology_def]
  exact DerivedCategory.Q.mapIso
    (HomologicalComplex.mapHomologicalComplexExtendIso F L ComplexShape.embeddingUpNat)

private def gl2068_lift (L : CochainComplex (ModuleCat.{u} B) ℕ) :
    DerivedCategory.Plus.ι.obj ((GlobalCris.toDerivedPlus _).obj
      (((ModuleCat.uliftFunctor.{u+1,u} B).mapHomologicalComplex _).obj L)) ≅
    (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
      (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat)) := by
  let F := ModuleCat.uliftFunctor.{u+1,u} B
  rw [GlobalCris.toDerivedPlus_obj]
  exact DerivedCategory.Q.mapIso
    (HomologicalComplex.mapHomologicalComplexExtendIso F L ComplexShape.embeddingUpNat) ≪≫
    (F.mapDerivedCategoryFactors.app _).symm

/-- Separate the existence of a common nonnegative representative from the two
comparison isomorphisms in the derived categories of the indicated universes. -/
public theorem identifies_iff (K : DerivedCategory (ModuleCat.{u} B)) :
    IdentifiesWithCrystallineDeRham K g ↔
      Nonempty (K ≅ zariskiDeRhamCohomology g) ∧
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
        (zariskiDeRhamCohomology g) ≅ DerivedCategory.Plus.ι.obj (crystallineModules g)) := by
  let F := (ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory
  constructor
  · rintro ⟨L, ⟨e⟩, ⟨c⟩, ⟨d⟩⟩
    exact ⟨⟨e.symm ≪≫ d⟩, ⟨F.mapIso d.symm ≪≫ (gl2068_lift L).symm ≪≫
      DerivedCategory.Plus.ι.mapIso c⟩⟩
  · rintro ⟨⟨e⟩, ⟨c⟩⟩
    obtain ⟨L, ⟨d⟩⟩ := gl2068_model g
    exact ⟨L, ⟨d ≪≫ e.symm⟩,
      ⟨DerivedCategory.Plus.ι.preimageIso (gl2068_lift L ≪≫ F.mapIso d ≪≫ c)⟩, ⟨d⟩⟩
end

end Masullo.PartII.Chapter2.Basis
