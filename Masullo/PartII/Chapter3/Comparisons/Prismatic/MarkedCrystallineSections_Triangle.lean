module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import StacksFrontier.Homology.DerivedComplete
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import StacksFrontier.Algebra.Homology.DerivedCategory.Products

/-!
# Distinguished triangles after an additive functor

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `F` be an additive functor of abelian categories and let `0 → X → Y → Z → 0` be exact. Any
comparison maps between K-injective resolutions of the three terms give a distinguished triangle
after application of `F`. No exact sequence of resolutions is needed.
We apply this to the sequence `X → ∏ Yₙ → ∏ Yₙ` of a tower, where the products of resolutions
are computed termwise. If `F` preserves countable products the result is a Milnor triangle for
the values of `F` on the resolutions, with the prescribed projections and transitions.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

section Resolved

variable {E D : Type*} [Category* E] [Abelian E] [Category* D] [Abelian D]
  [HasDerivedCategory D] (F : E ⥤ D) [F.Additive]

local notation "Kq" => HomotopyCategory.quotient E (ComplexShape.up ℤ)
local notation "single" => CochainComplex.singleFunctor E (0 : ℤ)
local notation "Fc" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

private theorem orthogonal_iso {X Y : HomotopyCategory E (ComplexShape.up ℤ)}
    [HasDerivedCategory E]
    (hX : (HomotopyCategory.subcategoryAcyclic E).rightOrthogonal X)
    (hY : (HomotopyCategory.subcategoryAcyclic E).rightOrthogonal Y)
    (c : X ⟶ Y) [IsIso (Qh.map c)] : IsIso c := by
  obtain ⟨d, hd⟩ := (hX.map_bijective_of_isTriangulated Qh Y).surjective (inv (Qh.map c))
  refine ⟨d, (hX.map_bijective_of_isTriangulated Qh _).injective ?_,
    (hY.map_bijective_of_isTriangulated Qh _).injective ?_⟩
  · rw [Functor.map_comp, hd, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  · rw [Functor.map_comp, hd, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

private theorem homotopy_triangle {S : ShortComplex E} (hS : S.ShortExact)
    {I J K : CochainComplex E ℤ} [I.IsKInjective] [J.IsKInjective] [K.IsKInjective]
    (i : (single).obj S.X₁ ⟶ I) (j : (single).obj S.X₂ ⟶ J) (k : (single).obj S.X₃ ⟶ K)
    [QuasiIso i] [QuasiIso j] [QuasiIso k] (a : I ⟶ J) (b : J ⟶ K)
    (ha : i ≫ a = (single).map S.f ≫ j) (hb : j ≫ b = (single).map S.g ≫ k) :
    ∃ δ, Triangle.mk ((Kq).map a) ((Kq).map b) δ ∈
      distTriang (HomotopyCategory E (ComplexShape.up ℤ)) := by
  let := HasDerivedCategory.standard E
  let q := quotientCompQhIso E
  obtain ⟨W, w, d, hT⟩ := distinguished_cocone_triangle₁ ((Kq).map b)
  have hW : (HomotopyCategory.subcategoryAcyclic E).rightOrthogonal W :=
    ObjectProperty.ext_of_isTriangulatedClosed₁ _ _ hT
      (CochainComplex.IsKInjective.rightOrthogonal J)
      (CochainComplex.IsKInjective.rightOrthogonal K)
  have hS' := triangleOfSES_distinguished (hS.map_of_exact (single))
  let ej : Q.obj ((single).obj S.X₂) ⟶ Qh.obj ((Kq).obj J) := Q.map j ≫ q.inv.app J
  let ek : Q.obj ((single).obj S.X₃) ⟶ Qh.obj ((Kq).obj K) := Q.map k ≫ q.inv.app K
  have hc : Q.map ((single).map S.g) ≫ ek = ej ≫ Qh.map ((Kq).map b) := by
    dsimp only [ej, ek]
    rw [← Q.map_comp_assoc, ← hb, Q.map_comp, Category.assoc, Category.assoc]
    exact congrArg (Q.map j ≫ ·) (q.inv.naturality b)
  obtain ⟨u, hu, hv⟩ := complete_distinguished_triangle_morphism₁ _ _ hS'
    (Qh.map_distinguished _ hT) ej ek hc
  have hiso : IsIso u := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ u ej ek hu hc hv) hS'
    (Qh.map_distinguished _ hT) (inferInstanceAs (IsIso ej)) (inferInstanceAs (IsIso ek))
  obtain ⟨c, hcu⟩ := (hW.map_bijective_of_isTriangulated Qh ((Kq).obj I)).surjective
    (q.hom.app I ≫ inv (Q.map i) ≫ u)
  have hci : IsIso (Qh.map c) := by rw [hcu]; infer_instance
  have hc' := orthogonal_iso (CochainComplex.IsKInjective.rightOrthogonal I) hW c
  have hcw : c ≫ w = (Kq).map a := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective _ J).injective
    have hu' : u ≫ Qh.map w = Q.map ((single).map S.f) ≫ ej := hu.symm
    rw [Functor.map_comp, hcu, Category.assoc, Category.assoc, hu']
    dsimp only [ej]
    rw [← Q.map_comp_assoc, ← ha, Q.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
    exact ((congrArg (q.hom.app I ≫ ·) (q.inv.naturality a)).trans
      (q.hom_inv_id_app_assoc I _))
  refine ⟨d ≫ (inv c)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (asIso c) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans hcw.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change (d ≫ (inv c)⟦(1 : ℤ)⟧') ≫ c⟦(1 : ℤ)⟧' = 𝟙 _ ≫ d
    rw [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]

/-- Comparison maps of K-injective resolutions of a short exact sequence give
a distinguished triangle after any additive functor. The third map is not specified. -/
theorem resolved_triangle {S : ShortComplex E} (hS : S.ShortExact)
    {I J K : CochainComplex E ℤ} [I.IsKInjective] [J.IsKInjective] [K.IsKInjective]
    (i : (single).obj S.X₁ ⟶ I) (j : (single).obj S.X₂ ⟶ J) (k : (single).obj S.X₃ ⟶ K)
    [QuasiIso i] [QuasiIso j] [QuasiIso k] (a : I ⟶ J) (b : J ⟶ K)
    (ha : i ≫ a = (single).map S.f ≫ j) (hb : j ≫ b = (single).map S.g ≫ k) :
    ∃ δ, Triangle.mk (Q.map ((Fc).map a)) (Q.map ((Fc).map b)) δ ∈
      distTriang (DerivedCategory D) := by
  obtain ⟨δ, hδ⟩ := homotopy_triangle hS i j k a b ha hb
  let H := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh
  have h := H.map_distinguished _ hδ
  let e : (Kq) ⋙ H ≅ Fc ⋙ Q := Functor.isoWhiskerLeft (Fc) (quotientCompQhIso D)
  refine ⟨(e.app K).inv ≫ (H.mapTriangle.obj (Triangle.mk ((Kq).map a) ((Kq).map b) δ)).mor₃ ≫
    (shiftFunctor _ (1 : ℤ)).map (e.app I).hom, isomorphic_distinguished _ h _
      (Triangle.isoMk _ _ (e.app I).symm (e.app J).symm (e.app K).symm ?_ ?_ ?_)⟩
  · exact e.inv.naturality a
  · exact e.inv.naturality b
  · simp only [Triangle.mk_mor₃, Category.assoc, ← Functor.map_comp, Iso.symm_hom,
      Iso.hom_inv_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

end Resolved

section Products

variable {E : Type*} [Category* E] [Abelian E] [HasProductsOfShape ℕ E]

local notation "single" => CochainComplex.singleFunctor E (0 : ℤ)

/-- Homotopies to zero can be chosen on every factor of a product of complexes. -/
theorem product_isKInjective (J : ℕ → CochainComplex E ℤ) [∀ n, (J n).IsKInjective] :
    (∏ᶜ J).IsKInjective where
  nonempty_homotopy_zero {K} g hK :=
    ⟨Stacks.DerivedProducts.homotopyPiOfComponents K J g 0 fun n =>
      (CochainComplex.IsKInjective.homotopyZero (g ≫ Pi.π J n) hK).trans
        (Homotopy.ofEq zero_comp.symm)⟩

/-- Termwise products of resolutions resolve the product. -/
theorem product_quasiIso [HasExactLimitsOfShape (Discrete ℕ) E] (Y : ℕ → E)
    (J : ℕ → CochainComplex E ℤ) (j : ∀ n, (single).obj (Y n) ⟶ J n) [∀ n, QuasiIso (j n)] :
    QuasiIso (Pi.lift (fun n => (single).map (Pi.π Y n) ≫ j n) :
      (single).obj (∏ᶜ Y) ⟶ ∏ᶜ J) := by
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape (A := E) (I := ℕ)
  have h : QuasiIso (Limits.Pi.map j) := by
    have hj (n : ℕ) : HomologicalComplex.quasiIso E (ComplexShape.up ℤ) (j n) :=
      inferInstanceAs (QuasiIso (j n))
    have e : Limits.Pi.map j = limMap (Discrete.natTrans fun n => j n.as) := rfl
    rw [e]
    exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso E (ComplexShape.up ℤ)) _
      (fun n => hj n.as)
  have : PreservesLimitsOfShape (Discrete ℕ) (single) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.single E (ComplexShape.up ℤ) 0))
  have e : (Pi.lift (fun n => (single).map (Pi.π Y n) ≫ j n) : (single).obj (∏ᶜ Y) ⟶ ∏ᶜ J) =
      piComparison (single) Y ≫ Limits.Pi.map j := by
    apply Pi.hom_ext
    intro n
    rw [Pi.lift_comp_π, Category.assoc, Pi.map_π, piComparison_comp_π_assoc]
  rw [e]
  infer_instance

end Products

section Milnor

variable {E D : Type*} [Category* E] [Abelian E] [Category* D] [Abelian D]
  [HasDerivedCategory D] (F : E ⥤ D) [F.Additive]
  [HasProductsOfShape ℕ E] [HasExactLimitsOfShape (Discrete ℕ) E]
  [HasProductsOfShape ℕ D] [HasExactLimitsOfShape (Discrete ℕ) D]
  [PreservesLimitsOfShape (Discrete ℕ) F] [HasProductsOfShape ℕ (DerivedCategory D)]

local notation "single" => CochainComplex.singleFunctor E (0 : ℤ)
local notation "Fc" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- An additive functor which preserves countable products carries the difference map
to the difference map. -/
theorem map_milnor {C C' : Type*} [Category* C] [Preadditive C] [Category* C'] [Preadditive C']
    [HasProductsOfShape ℕ C] [HasProductsOfShape ℕ C'] (H : C ⥤ C') [H.Additive]
    (U : ℕ → C) (t : ∀ n, U (n+1) ⟶ U n) :
    H.map (milnorMap U t) ≫ piComparison H U =
      piComparison H U ≫ milnorMap (fun n => H.obj (U n)) (fun n => H.map (t n)) := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, piComparison_comp_π, ← H.map_comp, Category.assoc, milnorMap_π, milnorMap_π,
    H.map_sub, H.map_comp, Preadditive.comp_sub, piComparison_comp_π, piComparison_comp_π_assoc]

/-- Let `0 → X → ∏ Yₙ → ∏ Yₙ → 0` be exact, where the second map is the difference map of a tower.
Any resolutions of `X` and `Yₙ` with comparison maps strictly compatible with the augmentations
give a Milnor triangle for the values of `F`, with these comparison maps as projections and
transitions. -/
theorem resolved_milnor {X : E} {Y : ℕ → E} (s : ∀ n, Y (n+1) ⟶ Y n) (a : ∀ n, X ⟶ Y n)
    (w : Pi.lift a ≫ milnorMap Y s = 0) (hS : (ShortComplex.mk _ _ w).ShortExact)
    {I : CochainComplex E ℤ} [I.IsKInjective] (i : (single).obj X ⟶ I) [QuasiIso i]
    {J : ℕ → CochainComplex E ℤ} [∀ n, (J n).IsKInjective]
    (j : ∀ n, (single).obj (Y n) ⟶ J n) [∀ n, QuasiIso (j n)]
    (α : ∀ n, I ⟶ J n) (σ : ∀ n, J (n+1) ⟶ J n)
    (hα : ∀ n, i ≫ α n = (single).map (a n) ≫ j n)
    (hσ : ∀ n, j (n+1) ≫ σ n = (single).map (s n) ≫ j n) :
    ∃ δ, Triangle.mk (Pi.lift fun n => Q.map ((Fc).map (α n)))
      (milnorMap (fun n => Q.obj ((Fc).obj (J n))) (fun n => Q.map ((Fc).map (σ n)))) δ ∈
        distTriang (DerivedCategory D) := by
  have := product_isKInjective J
  have := product_quasiIso Y J j
  obtain ⟨δ, hδ⟩ := resolved_triangle F hS i
    (Pi.lift (fun n => (single).map (Pi.π Y n) ≫ j n))
    (Pi.lift (fun n => (single).map (Pi.π Y n) ≫ j n)) (Pi.lift α) (milnorMap J σ) (by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, hα, ← Category.assoc,
        ← Functor.map_comp, Pi.lift_comp_π]) (by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, Category.assoc, milnorMap_π, Pi.lift_comp_π, Preadditive.comp_sub,
        Pi.lift_comp_π, Pi.lift_comp_π_assoc, Category.assoc, hσ, ← Category.assoc ((single).map _),
        ← Category.assoc ((single).map (milnorMap Y s)), ← Functor.map_comp, ← Functor.map_comp,
        milnorMap_π, Functor.map_sub, Preadditive.sub_comp])
  let H := (Fc) ⋙ Q (C := D)
  have : PreservesLimitsOfShape (Discrete ℕ) (Q (C := D)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have : PreservesLimitsOfShape (Discrete ℕ) H := comp_preservesLimitsOfShape _ _
  let e := asIso (piComparison H J)
  refine ⟨e.inv ≫ δ, isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm e.symm ?_ ?_ ?_)⟩
  · have h : H.map (Pi.lift α) ≫ e.hom = Pi.lift (fun n => H.map (α n)) := by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, Pi.lift_comp_π]
      change H.map _ ≫ piComparison H J ≫ Pi.π _ n = _
      rw [piComparison_comp_π, ← H.map_comp, Pi.lift_comp_π]
    change Pi.lift (fun n => H.map (α n)) ≫ e.inv = 𝟙 _ ≫ H.map (Pi.lift α)
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change milnorMap (fun n => H.obj (J n)) (fun n => H.map (σ n)) ≫ e.inv =
      e.inv ≫ H.map (milnorMap J σ)
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg (e.inv ≫ ·) (map_milnor H J σ)).trans (e.inv_hom_id_assoc _)).symm
  · change (e.inv ≫ δ) ≫ (shiftFunctor _ (1 : ℤ)).map (𝟙 _) = e.inv ≫ δ
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

end Milnor

section Transport

variable {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasProductsOfShape ℕ D]

/-- Transport of a Milnor triangle along isomorphisms of the limit and of all terms, which
commute with the projections and with the transitions. -/
theorem milnor_transport {U V : ℕ → D} (s : ∀ n, U (n+1) ⟶ U n) (t : ∀ n, V (n+1) ⟶ V n)
    {L M : D} (a : ∀ n, L ⟶ U n) (b : ∀ n, M ⟶ V n) (e : L ≅ M) (r : ∀ n, U n ≅ V n)
    (ha : ∀ n, a n ≫ (r n).hom = e.hom ≫ b n)
    (hs : ∀ n, s n ≫ (r n).hom = (r (n+1)).hom ≫ t n)
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap U s) δ ∈ distTriang D) :
    ∃ δ, Triangle.mk (Pi.lift b) (milnorMap V t) δ ∈ distTriang D := by
  obtain ⟨δ, hδ⟩ := h
  let R := Pi.mapIso r
  refine ⟨R.inv ≫ δ ≫ (shiftFunctor D (1 : ℤ)).map e.hom,
    isomorphic_distinguished _ hδ _ (Iso.symm (Triangle.isoMk _ _ e R R ?_ ?_ ?_))⟩
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₁, R, Category.assoc, Pi.mapIso_hom_π,
      Pi.lift_comp_π, Pi.lift_comp_π_assoc, ha]
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₂, R, Category.assoc, Pi.mapIso_hom_π, milnorMap_π,
      reassoc_of% milnorMap_π, Preadditive.comp_sub, Preadditive.sub_comp, Pi.mapIso_hom_π_assoc, hs]
  · simp only [Triangle.mk_mor₃, Iso.hom_inv_id_assoc]

/-- Two objects with Milnor triangles over isomorphic towers are isomorphic, by an isomorphism
compatible with all projections. It need not be unique. -/
theorem milnor_compare {U V : ℕ → D} (s : ∀ n, U (n+1) ⟶ U n) (t : ∀ n, V (n+1) ⟶ V n)
    {L M : D} (a : ∀ n, L ⟶ U n) (b : ∀ n, M ⟶ V n) (r : ∀ n, U n ≅ V n)
    (hs : ∀ n, s n ≫ (r n).hom = (r (n+1)).hom ≫ t n)
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap U s) δ ∈ distTriang D)
    (k : ∃ δ, Triangle.mk (Pi.lift b) (milnorMap V t) δ ∈ distTriang D) :
    ∃ e : L ≅ M, ∀ n, e.hom ≫ b n = a n ≫ (r n).hom := by
  obtain ⟨_, hδ⟩ := milnor_transport s t a (fun n => a n ≫ (r n).hom) (Iso.refl L) r
    (fun n => (Category.id_comp _).symm) hs h
  obtain ⟨_, hε⟩ := k
  have c := (Category.comp_id (milnorMap V t)).trans (Category.id_comp _).symm
  obtain ⟨u, hu, hv⟩ := complete_distinguished_triangle_morphism₁ _ _ hδ hε (𝟙 _) (𝟙 _) c
  have : IsIso u := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ u _ _ hu c hv)
    hδ hε (Iso.refl _).isIso_hom (Iso.refl _).isIso_hom
  refine ⟨asIso u, fun n => ?_⟩
  simpa only [Triangle.mk_mor₁, Category.comp_id, Category.assoc, Pi.lift_comp_π] using!
    congrArg (· ≫ Pi.π V n) hu.symm

/-- The same comparison for an isomorphism of the inverse systems defined by the transitions. -/
theorem milnor_compare_sequence {U V : ℕ → D} (s : ∀ n, U (n+1) ⟶ U n) (t : ∀ n, V (n+1) ⟶ V n)
    {L M : D} (a : ∀ n, L ⟶ U n) (b : ∀ n, M ⟶ V n)
    (i : Functor.ofOpSequence s ≅ Functor.ofOpSequence t)
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap U s) δ ∈ distTriang D)
    (k : ∃ δ, Triangle.mk (Pi.lift b) (milnorMap V t) δ ∈ distTriang D) :
    ∃ e : L ≅ M, ∀ n, e.hom ≫ b n = a n ≫ i.hom.app (Opposite.op n) :=
  milnor_compare s t a b (fun n => i.app (Opposite.op n)) (fun n => by
    simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
      i.hom.naturality (homOfLE (Nat.le_succ n)).op) h k

end Transport

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
