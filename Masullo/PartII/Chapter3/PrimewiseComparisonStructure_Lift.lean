module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Lift_Imports

/-!
# The universal property of prime completion after change of universe

A principal completion retains its universal property in the larger universe.
For successive completions along two scalars, it suffices to compare the
original complexes on the closed fibre.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open CategoryTheory CategoryTheory.Limits DerivedComplete
open CompletedSupplements PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u v
section

variable {A : Type u} [CommRing A]

private theorem pcs_reflection (K : Ideal A) (hK : K.FG) :
    (∀ X, _root_.IsDerivedComplete K ((completionFunctor K hK).obj X)) ∧
    ∀ X E, _root_.IsDerivedComplete K E → Function.Bijective
      (fun f : (completionFunctor K hK).obj X ⟶ E => (completionUnit K hK).app X ≫ f) := by
  have h := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators K hK).val
  rw [(completionGenerators K hK).property] at h
  exact h

/-- The cone of `b` on any object is derived complete at `b`. -/
private theorem pcs_cone_complete (b : A) {W W' : DerivedCategory (ModuleCat.{v} A)}
    {v : W ⟶ W'} {w : W' ⟶ W⟦(1 : ℤ)⟧}
    (hT : Pretriangulated.Triangle.mk (b • 𝟙 W) v w ∈ Pretriangulated.distinguishedTriangles) :
    IsDerivedCompleteAt W' b := by
  have hv : (b • 𝟙 W) ≫ v = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT
  have hw : w ≫ (b • 𝟙 W)⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ hT
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at hw
  rw [Linear.smul_comp, Category.id_comp] at hv
  obtain ⟨c, hc⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hT (b • 𝟙 W') (by
    show v ≫ (b • 𝟙 W') = 0
    rw [Linear.comp_smul, Category.comp_id, hv])
  have hc' : b • 𝟙 W' = w ≫ c := hc
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨2, ?_⟩
  refine End.ext ?_
  rw [smul_id_pow, End.zero_asHom, pow_two, mul_smul]
  conv_lhs => rw [hc']
  rw [← Linear.smul_comp, hw, zero_comp]

private theorem pcs_cone_orthogonal {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y W : C}
    {η : X ⟶ Y} {g : Y ⟶ W} {d : W ⟶ X⟦(1 : ℤ)⟧}
    (hT : Pretriangulated.Triangle.mk η g d ∈ Pretriangulated.distinguishedTriangles)
    (P : C → Prop) (hP : ∀ E (n : ℤ), P E → P (E⟦n⟧))
    (hη : ∀ E, P E → Function.Bijective fun q : Y ⟶ E => η ≫ q) (E : C) (hE : P E) (q : W ⟶ E) :
    q = 0 := by
  have h1 : η ≫ g = 0 := Pretriangulated.comp_distTriang_mor_zero₁₂ _ hT
  have h3 : d ≫ η⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ hT
  have h2 : g ≫ q = 0 := (hη E hE).injective (by
    show η ≫ g ≫ q = η ≫ 0
    rw [← Category.assoc, h1, zero_comp, comp_zero])
  obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hT q h2
  have hr' : q = d ≫ r := hr
  let c := (shiftEquiv C (1 : ℤ)).toAdjunction
  obtain ⟨t, ht⟩ := (hη (E⟦(-1 : ℤ)⟧) (hP E _ hE)).surjective (c.homEquiv X E r)
  have ht' : η⟦(1 : ℤ)⟧' ≫ (c.homEquiv Y E).symm t = r := by
    rw [← Adjunction.homEquiv_naturality_left_symm]
    exact (congrArg _ ht).trans ((c.homEquiv X E).symm_apply_apply r)
  rw [hr', ← ht', ← Category.assoc, h3, zero_comp]

open Pretriangulated

private theorem pcs_invertible (p : A) (X : DerivedCategory (ModuleCat.{u} A))
    {W : DerivedCategory (ModuleCat.{u} A)}
    {g : (completionFunctor (Ideal.span {p}) (Submodule.fg_span_singleton _)).obj X ⟶ W}
    {d : W ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((completionUnit (Ideal.span {p})
      (Submodule.fg_span_singleton _)).app X) g d ∈ distTriang _) :
    IsIso (p • 𝟙 W) := by
  let I := Ideal.span {p}
  have hW (E : DerivedCategory (ModuleCat.{u} A)) (hE : IsDerivedCompleteAt E p) :
      IsLeftOrthogonalShifts E W := by
    obtain ⟨Q, -, hmem⟩ := exists_isRadical_ideal_isDerivedCompleteAt A E
    have hl : I ≤ Q := by
      rw [show I = Ideal.span {p} from rfl, Ideal.span_singleton_le_iff_mem]
      exact (hmem _).mpr hE
    have hc : _root_.IsDerivedComplete I E := fun x hx => (hmem x).mp (hl hx)
    intro k q
    let c := (shiftEquiv (DerivedCategory (ModuleCat.{u} A)) k).toAdjunction
    have h0 := pcs_cone_orthogonal hT (_root_.IsDerivedComplete I)
      (fun E n h => isDerivedComplete_shift I h n)
      ((pcs_reflection I (Submodule.fg_span_singleton _)).2 X) _
      (isDerivedComplete_shift I hc (-k)) (c.homEquiv W E q)
    refine (c.homEquiv W E).injective (h0.trans ?_)
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, comp_zero]
  obtain ⟨E, v, w, ht⟩ := distinguished_cocone_triangle (p • 𝟙 W)
  have hz := hW E (pcs_cone_complete p ht)
  apply (Triangle.isZero₃_iff_isIso₁ _ ht).mp
  rw [IsZero.iff_id_eq_zero]
  have hv : v = 0 := by
    rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app W)]
    exact (hz 0 _).trans comp_zero.symm
  obtain ⟨c, hc⟩ := Triangle.yoneda_exact₃ _ ht (𝟙 E) (by
    change v ≫ 𝟙 E = 0
    rw [hv, zero_comp])
  exact hc.trans ((congrArg (w ≫ ·) (hz 1 c)).trans comp_zero)

end

section
variable {A : Type u} [CommRing A]
open Pretriangulated

private theorem pcs_precomp_orthogonal {X Y W : DerivedCategory (ModuleCat.{u+1} A)}
    {η : X ⟶ Y} {g : Y ⟶ W} {d : W ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk η g d ∈ distTriang _)
    (E : DerivedCategory (ModuleCat.{u+1} A)) (hFW : IsLeftOrthogonalShifts E W) :
    Function.Bijective fun q : Y ⟶ E => η ≫ q := by
  refine ⟨fun q q' h => ?_, fun q => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₂ _ hT (q - q') (by
      show η ≫ (q - q') = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr h)
    have h1 := hFW 0 ((shiftFunctorZero _ ℤ).hom.app _ ≫ r)
    have h2 : r = 0 := by
      rw [← cancel_epi ((shiftFunctorZero (DerivedCategory (ModuleCat.{u+1} A)) ℤ).hom.app
        W)]
      exact h1.trans comp_zero.symm
    rw [hr, h2]
    exact comp_zero
  · obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₂ _
      (Pretriangulated.inv_rot_of_distTriang _ hT) q (hFW (-1) _)
    exact ⟨r, hr.symm⟩

/-- A map with uniquely p-divisible cone is universal for maps into
derived p-complete objects. -/
private theorem prime_cone_bijective {X Y W : DerivedCategory (ModuleCat.{u+1} A)}
    {η : X ⟶ Y} {g : Y ⟶ W} {d : W ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk η g d ∈ distTriang _) {p : A} (hi : IsIso (p • 𝟙 W))
    (E : DerivedCategory (ModuleCat.{u+1} A)) (hE : IsDerivedCompleteAt E p) :
    Function.Bijective fun q : Y ⟶ E => η ≫ q := by
  have hFW : IsLeftOrthogonalShifts E W := by
    obtain ⟨W', v, w, ht⟩ := distinguished_cocone_triangle (p • 𝟙 W)
    have hz : IsZero W' := (Triangle.isZero₃_iff_isIso₁ _ ht).mpr hi
    exact isLeftOrthogonalShifts_of_distTriang hE ht fun k q =>
      ((shiftFunctor _ k).map_isZero hz).eq_of_src _ _
  exact pcs_precomp_orthogonal hT E hFW

/-- Testing the cone of a map modulo the two scalars. The order is
the equation of the Cartier divisor, followed by the rational prime. -/
@[expose] def ClosedFibreIso {X Y : DerivedCategory (ModuleCat.{u+1} A)}
    (b p : A) (s : X ⟶ Y) : Prop :=
  ∃ (W : DerivedCategory (ModuleCat.{u+1} A)) (v : Y ⟶ W) (w : W ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk s v w ∈ distTriang _ ∧
    ∃ (W' : DerivedCategory (ModuleCat.{u+1} A)) (g : W ⟶ W') (d : W' ⟶ W⟦(1 : ℤ)⟧),
      Triangle.mk (b • 𝟙 W) g d ∈ distTriang _ ∧ IsIso (p • 𝟙 W')

private theorem pcs_both {X Y : DerivedCategory (ModuleCat.{u+1} A)}
    {b p : A} {s : X ⟶ Y} (hs : ClosedFibreIso b p s)
    (E : DerivedCategory (ModuleCat.{u+1} A)) (hb : IsDerivedCompleteAt E b)
    (hp : IsDerivedCompleteAt E p) :
    Function.Bijective fun q : Y ⟶ E => s ≫ q := by
  obtain ⟨W, v, w, ht, W', g, d, ht', hi⟩ := hs
  apply pcs_precomp_orthogonal ht E
  apply isLeftOrthogonalShifts_of_distTriang hb ht'
  obtain ⟨W'', v', w', ht''⟩ := distinguished_cocone_triangle (p • 𝟙 W')
  have hz : IsZero W'' := (Triangle.isZero₃_iff_isIso₁ _ ht'').mpr hi
  exact isLeftOrthogonalShifts_of_distTriang hp ht'' fun k q =>
    ((shiftFunctor _ k).map_isZero hz).eq_of_src _ _

private theorem pcs_dc_last {X Y W : DerivedCategory (ModuleCat.{u+1} A)}
    {u : X ⟶ Y} {g : Y ⟶ W} {d : W ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk u g d ∈ distTriang _) {b : A}
    (hx : IsDerivedCompleteAt X b) (hy : IsDerivedCompleteAt Y b) :
    IsDerivedCompleteAt W b :=
  isDerivedCompleteAt_of_distTriang
    (rot_of_distTriang _ (rot_of_distTriang _ ht))
    (isDerivedCompleteAt_map (shiftFunctor _ (1 : ℤ)) X b hx)
    (isDerivedCompleteAt_map (shiftFunctor _ (1 : ℤ)) Y b hy)

/-- A closed fibre equivalence between objects complete for the first
scalar has cone on which the second scalar acts invertibly. -/
theorem extend_closed_fibre {X Y Z : DerivedCategory (ModuleCat.{u+1} A)}
    {b p : A} {s : X ⟶ Z} (hs : ClosedFibreIso b p s) (u : X ⟶ Y)
    (hu : ∀ E, IsDerivedCompleteAt E b → Function.Bijective fun f : Y ⟶ E => u ≫ f)
    (hy : IsDerivedCompleteAt Y b) (hz : IsDerivedCompleteAt Z b) :
    ∃ t : Y ⟶ Z, u ≫ t = s ∧
      ∃ (W : DerivedCategory (ModuleCat.{u+1} A)) (v : Z ⟶ W) (w : W ⟶ Y⟦(1 : ℤ)⟧),
        Triangle.mk t v w ∈ distTriang _ ∧ IsIso (p • 𝟙 W) := by
  obtain ⟨t, ht⟩ := (hu Z hz).surjective s
  change u ≫ t = s at ht
  obtain ⟨W, v, w, hw⟩ := distinguished_cocone_triangle t
  refine ⟨t, ht, W, v, w, hw, ?_⟩
  let P := fun E : DerivedCategory (ModuleCat.{u+1} A) =>
    IsDerivedCompleteAt E b ∧ IsDerivedCompleteAt E p
  have hshift (E) (n : ℤ) (h : P E) : P (E⟦n⟧) :=
    ⟨isDerivedCompleteAt_map (shiftFunctor _ n) E b h.1,
      isDerivedCompleteAt_map (shiftFunctor _ n) E p h.2⟩
  have hbij (E) (h : P E) : Function.Bijective fun f : Z ⟶ E => t ≫ f := by
    apply (Function.Bijective.of_comp_iff' (hu E h.1) _).mp
    change Function.Bijective fun f : Z ⟶ E => u ≫ t ≫ f
    simp only [← Category.assoc, ht]
    exact pcs_both hs E h.1 h.2
  obtain ⟨Q, a, d, hq⟩ := distinguished_cocone_triangle (p • 𝟙 W)
  have ha := pcs_dc_last hw hy hz
  have hQ : P Q := ⟨pcs_dc_last hq ha ha, pcs_cone_complete p hq⟩
  have hv := pcs_cone_orthogonal hw P hshift hbij Q hQ a
  apply (Triangle.isZero₃_iff_isIso₁ _ hq).mp
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨c, hc⟩ := Triangle.yoneda_exact₃ _ hq (𝟙 Q) (by
    change a ≫ 𝟙 Q = 0
    rw [hv, zero_comp])
  let ad := (shiftEquiv (DerivedCategory (ModuleCat.{u+1} A)) (1 : ℤ)).toAdjunction
  have h0 : c = 0 := by
    apply (ad.homEquiv W Q).injective
    rw [pcs_cone_orthogonal hw P hshift hbij _ (hshift Q (-1) hQ) (ad.homEquiv W Q c)]
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_zero, comp_zero]
  exact hc.trans ((congrArg (d ≫ ·) h0).trans comp_zero)

/-- Completion still has the universal mapping property after lifting
the modules to the universe of the test category. -/
theorem raised_prime_bijective (X : DerivedCategory (ModuleCat.{u} A)) (p : A)
    (E : DerivedCategory (ModuleCat.{u+1} A)) (hE : IsDerivedCompleteAt E (p : A)) :
    Function.Bijective fun q : (raise A).obj
        ((completionFunctor (Ideal.span {(p : A)}) (Submodule.fg_span_singleton _)).obj X) ⟶ E =>
      (raise A).map ((completionUnit (Ideal.span {(p : A)})
        (Submodule.fg_span_singleton _)).app X) ≫ q := by
  obtain ⟨W, g, d, ht⟩ := distinguished_cocone_triangle
    ((completionUnit (Ideal.span {(p : A)}) (Submodule.fg_span_singleton _)).app X)
  have hi := pcs_invertible (p : A) X ht
  let U : ModuleCat.{u} A ⥤ ModuleCat.{u+1} A := ModuleCat.uliftFunctor.{u+1,u} A
  have hu := U.mapDerivedCategory.map_distinguished _ ht
  have h : IsIso (U.mapDerivedCategory.map ((p : A) • 𝟙 W)) := inferInstance
  rw [Functor.map_smul, CategoryTheory.Functor.map_id] at h
  exact prime_cone_bijective (η := U.mapDerivedCategory.map _) (g := U.mapDerivedCategory.map g)
    (d := U.mapDerivedCategory.map d ≫ (U.mapDerivedCategory.commShiftIso (1 : ℤ)).hom.app X) hu h E hE

private theorem pcs_preserves_products
    {C D E : Type*} [Category C] [Category D] [Category E]
    (J : Type) [HasProductsOfShape J C] [HasProductsOfShape J D]
    [HasProductsOfShape J E] (L : C ⥤ D) [L.EssSurj] (F : D ⥤ E)
    [PreservesLimitsOfShape (Discrete J) L]
    [PreservesLimitsOfShape (Discrete J) (L ⋙ F)] :
    PreservesLimitsOfShape (Discrete J) F := by
  apply Stacks.DerivedProducts.preservesLimitsOfShape_discrete_of_isIso_piComparison
  intro X
  let Y : J → C := fun j => L.objPreimage (X j)
  let e (j : J) : L.obj (Y j) ≅ X j := L.objObjPreimageIso (X j)
  have h : IsIso (piComparison (L ⋙ F) Y) := inferInstance
  rw [Stacks.DerivedProducts.piComparison_comp_eq] at h
  have : IsIso (piComparison F (fun j => L.obj (Y j))) :=
    IsIso.of_isIso_comp_left (F.map (piComparison L Y)) _
  have hi : IsIso (Limits.Pi.map (fun j => (e j).hom)) := by
    change IsIso (Limits.Pi.mapIso e).hom
    infer_instance
  have hj : IsIso (Limits.Pi.map (fun j => F.map (e j).hom)) := by
    change IsIso (Limits.Pi.mapIso (fun j => F.mapIso (e j))).hom
    infer_instance
  have hc : IsIso (F.map (Limits.Pi.map (fun j => (e j).hom)) ≫ piComparison F X) := by
    rw [← Stacks.DerivedProducts.piComparison_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (F.map (Limits.Pi.map (fun j => (e j).hom))) _

private theorem preservesProducts_mapDerivedCategory
    {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [Category D] [Abelian D] [HasDerivedCategory D]
    (J : Type) [HasProductsOfShape J C] [HasProductsOfShape J D]
    [HasExactLimitsOfShape (Discrete J) C] [HasExactLimitsOfShape (Discrete J) D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesLimitsOfShape (Discrete J) F] :
    PreservesLimitsOfShape (Discrete J) F.mapDerivedCategory := by
  let : HasProductsOfShape J (DerivedCategory C) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  let : HasProductsOfShape J (DerivedCategory D) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  let : PreservesLimitsOfShape (Discrete J) (DerivedCategory.Q (C := C)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  let : PreservesLimitsOfShape (Discrete J) (DerivedCategory.Q (C := D)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  let : PreservesLimitsOfShape (Discrete J) (DerivedCategory.Q ⋙ F.mapDerivedCategory) :=
    preservesLimitsOfShape_of_natIso F.mapDerivedCategoryFactors.symm
  exact pcs_preserves_products J DerivedCategory.Q F.mapDerivedCategory

private theorem pcs_raise_products (A : Type u) [CommRing A] :
    PreservesLimitsOfShape (Discrete ℕ) (ModuleCat.uliftFunctor.{v,u,u} A).mapDerivedCategory := by
  let U : ModuleCat.{u} A ⥤ ModuleCat.{max v u} A := ModuleCat.uliftFunctor.{v,u} A
  have : PreservesLimitsOfShape (Discrete ℕ) U := by
    have : PreservesLimitsOfShape (Discrete ℕ) (U ⋙ forget _) := by
      change PreservesLimitsOfShape _ (forget (ModuleCat.{u} A) ⋙ CategoryTheory.uliftFunctor.{v,u})
      infer_instance
    exact preservesLimitsOfShape_of_reflects_of_preserves U (forget _)
  exact preservesProducts_mapDerivedCategory ℕ U

/-- Transport the raised universal property to a concrete model of a
principal completion, using just the triangle under its source. -/
theorem raised_completion_reflection {X Y : DerivedCategory (ModuleCat.{u} A)}
    {I : Ideal A} {hI : I.FG} {b : A} (hb : I = Ideal.span {b}) (m : X ⟶ Y)
    (e : Y ≅ (completionFunctor I hI).obj X)
    (he : m ≫ e.hom = (completionUnit I hI).app X) :
    IsDerivedCompleteAt ((raise A).obj Y) b ∧
    ∀ E, IsDerivedCompleteAt E b → Function.Bijective
      fun q : (raise A).obj Y ⟶ E => (raise A).map m ≫ q := by
  subst I
  let P := raise A
  constructor
  · have := pcs_raise_products.{u,u+1} A
    apply isDerivedCompleteAt_map (ModuleCat.uliftFunctor.{u+1,u} A).mapDerivedCategory
    exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e b).mpr
      ((pcs_reflection _ hI).1 X b (Ideal.mem_span_singleton_self _))
  intro E hE
  let t := (P.mapIso e).hom
  have ht : Function.Bijective (fun q : P.obj ((completionFunctor _ hI).obj X) ⟶ E => t ≫ q) :=
    ⟨fun _ _ h => (cancel_epi t).mp h, fun q => ⟨(P.mapIso e).inv ≫ q, Iso.hom_inv_id_assoc _ _⟩⟩
  apply (Function.Bijective.of_comp_iff _ ht).mp
  change Function.Bijective fun q : P.obj ((completionFunctor _ hI).obj X) ⟶ E =>
    P.map m ≫ P.map e.hom ≫ q
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, he]
  exact raised_prime_bijective X b E hE

/-- The completed object remains complete after lifting universes. -/
private theorem raised_prime_complete (X : DerivedCategory (ModuleCat.{u} A)) (p : A) :
    IsDerivedCompleteAt ((raise A).obj
      ((completionFunctor (Ideal.span {p}) (Submodule.fg_span_singleton _)).obj X)) p := by
  let U : ModuleCat.{u} A ⥤ ModuleCat.{u+1} A := ModuleCat.uliftFunctor.{u+1,u} A
  have := pcs_raise_products.{u,u+1} A
  exact isDerivedCompleteAt_map U.mapDerivedCategory _ p
    ((pcs_reflection (Ideal.span {p}) (Submodule.fg_span_singleton _)).1 X p
      (Ideal.mem_span_singleton_self _))

private theorem pcs_universal_iso {C : Type*} [Category* C] {X Y Z : C}
    (g : X ⟶ Y) (t : X ⟶ Z)
    (h₁ : Function.Bijective fun a : Y ⟶ Y => g ≫ a)
    (h₂ : Function.Bijective fun a : Y ⟶ Z => g ≫ a)
    (h₃ : Function.Bijective fun a : Z ⟶ Y => t ≫ a)
    (h₄ : Function.Bijective fun a : Z ⟶ Z => t ≫ a) :
    ∃ e : Y ≅ Z, g ≫ e.hom = t := by
  obtain ⟨a, ha⟩ := h₂.surjective t
  obtain ⟨b, hb⟩ := h₃.surjective g
  change g ≫ a = t at ha
  change t ≫ b = g at hb
  have hab : a ≫ b = 𝟙 _ := h₁.injective ((Category.assoc g a b).symm.trans
    (by rw [ha, hb, Category.comp_id]))
  have hba : b ≫ a = 𝟙 _ := h₄.injective ((Category.assoc t b a).symm.trans
    (by rw [hb, ha, Category.comp_id]))
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

/-- A map to a complete target which becomes an isomorphism modulo the
scalar induces an isomorphism out of the raised completion. -/
theorem prime_iso_of_cone (X : DerivedCategory (ModuleCat.{u} A)) (p : A)
    {Y : DerivedCategory (ModuleCat.{u+1} A)} (t : (raise A).obj X ⟶ Y)
    (hy : IsDerivedCompleteAt Y p)
    (ht : ∃ (W : DerivedCategory (ModuleCat.{u+1} A)) (v : Y ⟶ W)
        (w : W ⟶ ((raise A).obj X)⟦(1 : ℤ)⟧),
        Triangle.mk t v w ∈ distTriang _ ∧ IsIso (p • 𝟙 W)) :
    ∃ e : (raise A).obj ((completionFunctor (Ideal.span {p})
      (Submodule.fg_span_singleton _)).obj X) ≅ Y,
      (raise A).map ((completionUnit (Ideal.span {p})
        (Submodule.fg_span_singleton _)).app X) ≫ e.hom = t := by
  obtain ⟨W, v, w, h, hp⟩ := ht
  have hc := raised_prime_complete X p
  exact pcs_universal_iso _ t
    (raised_prime_bijective X p _ hc) (raised_prime_bijective X p _ hy)
    (prime_cone_bijective h hp _ hc) (prime_cone_bijective h hp _ hy)

end

end Masullo.ADIV.PrimewiseComparisonUncompleted
