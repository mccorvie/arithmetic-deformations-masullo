module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Fixed
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixed
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_Semilinear
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# The fibre of the span presentation of Frobenius

Complete, Theorem II.3.8.4.1, p. 211. The sheaf-level fixed points are defined by the relation
`(a, b) ↦ (a - u b, v b - f a)`, where `v` is the comparison of the twisted resolution with a
resolution of the twist. When `v` is invertible in the derived category, this is the fibre of
`1 - ψ`, where `ψ` is the composite of `f`, the inverse of `v`, and `u`. We prove this in any
pretriangulated category, then apply it after an exact functor and derived reduction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyFibre

open CategoryTheory Category Limits Pretriangulated

section Triangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private def pairTriangle (S : Triangle D) (Y : D) : Bool → Triangle D
  | true => S
  | false => contractibleTriangle Y

private theorem pair_product (F : Bool → D) [HasProduct F] {W : D} (π : ∀ j, W ⟶ F j)
    (ι : ∀ j, F j ⟶ W) (ht : ι true ≫ π true = 𝟙 _) (hf : ι false ≫ π false = 𝟙 _)
    (htf : ι true ≫ π false = 0) (hft : ι false ≫ π true = 0)
    (h : π true ≫ ι true + π false ≫ ι false = 𝟙 W) : IsIso (Pi.lift π) := by
  have hp (j) : Pi.lift π ≫ Pi.π F j = π j := Pi.lift_comp_π _ _
  refine ⟨Pi.π F true ≫ ι true + Pi.π F false ≫ ι false, ?_, ?_⟩
  · rw [Preadditive.comp_add, reassoc_of% hp true, reassoc_of% hp false, h]
  · refine Pi.hom_ext _ _ fun j => ?_
    rw [assoc, hp, id_comp]
    cases j with
    | true => rw [Preadditive.add_comp, assoc, assoc, ht, hft, comp_zero, add_zero, comp_id]
    | false => rw [Preadditive.add_comp, assoc, assoc, htf, hf, comp_zero, zero_add, comp_id]

/-- Adding a contractible triangle does not change the cone. -/
private theorem cone_add_contractible (S : Triangle D) (hS : S ∈ distTriang D) (Y : D)
    (T₁ : Triangle D) (hT₁ : T₁ ∈ distTriang D)
    (a₁ : T₁.obj₁ ⟶ S.obj₁) (b₁ : T₁.obj₁ ⟶ Y) (a₂ : T₁.obj₂ ⟶ S.obj₂) (b₂ : T₁.obj₂ ⟶ Y)
    (i₁ : S.obj₁ ⟶ T₁.obj₁) (j₁ : Y ⟶ T₁.obj₁) (i₂ : S.obj₂ ⟶ T₁.obj₂) (j₂ : Y ⟶ T₁.obj₂)
    (h₁ : i₁ ≫ a₁ = 𝟙 _ ∧ j₁ ≫ b₁ = 𝟙 _ ∧ i₁ ≫ b₁ = 0 ∧ j₁ ≫ a₁ = 0 ∧ a₁ ≫ i₁ + b₁ ≫ j₁ = 𝟙 _)
    (h₂ : i₂ ≫ a₂ = 𝟙 _ ∧ j₂ ≫ b₂ = 𝟙 _ ∧ i₂ ≫ b₂ = 0 ∧ j₂ ≫ a₂ = 0 ∧ a₂ ≫ i₂ + b₂ ≫ j₂ = 𝟙 _)
    (ha : T₁.mor₁ ≫ a₂ = a₁ ≫ S.mor₁) (hb : T₁.mor₁ ≫ b₂ = b₁) :
    Nonempty (T₁.obj₃ ≅ S.obj₃) := by
  let F := pairTriangle S Y
  have hF : ∀ j, F j ∈ distTriang D
    | true => hS
    | false => contractible_distinguished Y
  let π₁ : ∀ j, T₁.obj₁ ⟶ (F j).obj₁
    | true => a₁
    | false => b₁
  let ι₁ : ∀ j, (F j).obj₁ ⟶ T₁.obj₁
    | true => i₁
    | false => j₁
  let π₂ : ∀ j, T₁.obj₂ ⟶ (F j).obj₂
    | true => a₂
    | false => b₂
  let ι₂ : ∀ j, (F j).obj₂ ⟶ T₁.obj₂
    | true => i₂
    | false => j₂
  have q₁ := pair_product (fun j => (F j).obj₁) π₁ ι₁ h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2
  have q₂ := pair_product (fun j => (F j).obj₂) π₂ ι₂ h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2
  have hc : ∀ j, T₁.mor₁ ≫ π₂ j = π₁ j ≫ (F j).mor₁
    | true => ha
    | false => hb.trans (comp_id _).symm
  have hsq : T₁.mor₁ ≫ Pi.lift π₂ = Pi.lift π₁ ≫ (productTriangle F).mor₁ := by
    refine Pi.hom_ext _ _ fun j => ?_
    have hp : (productTriangle F).mor₁ ≫ Pi.π (fun j => (F j).obj₂) j =
        Pi.π (fun j => (F j).obj₁) j ≫ (F j).mor₁ := (productTriangle.π F j).comm₁
    have r₁ : Pi.lift π₁ ≫ Pi.π (fun j => (F j).obj₁) j = π₁ j := Pi.lift_comp_π _ _
    have r₂ : Pi.lift π₂ ≫ Pi.π (fun j => (F j).obj₂) j = π₂ j := Pi.lift_comp_π _ _
    rw [assoc, assoc, hp, r₂, reassoc_of% r₁, hc]
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso T₁ (productTriangle F) hT₁
    (productTriangle_distinguished F hF)
    (Arrow.isoMk (@asIso _ _ _ _ (Pi.lift π₁) q₁) (@asIso _ _ _ _ (Pi.lift π₂) q₂) hsq.symm)
  let π₃ : ∀ j, S.obj₃ ⟶ (F j).obj₃
    | true => 𝟙 _
    | false => 0
  let ι₃ : ∀ j, (F j).obj₃ ⟶ S.obj₃
    | true => 𝟙 _
    | false => 0
  have q₃ := pair_product (fun j => (F j).obj₃) π₃ ι₃ (comp_id _) ((isZero_zero D).eq_of_src _ _)
    ((isZero_zero D).eq_of_tgt _ _) ((isZero_zero D).eq_of_src _ _)
    (by
      change 𝟙 S.obj₃ ≫ 𝟙 S.obj₃ + (0 : S.obj₃ ⟶ (contractibleTriangle Y).obj₃) ≫ 0 = 𝟙 _
      rw [comp_id, comp_zero, add_zero])
  exact ⟨Triangle.π₃.mapIso e ≪≫ (@asIso _ _ _ _ (Pi.lift π₃) q₃).symm⟩

/-- The cone of the span relation is the cone of `1 - ψ`. -/
theorem nonempty_cone_iso {X Y Z : D} {b : BinaryBicone X Y} (hb : b.IsBilimit)
    {c : BinaryBicone X Z} (hc : c.IsBilimit) (u : Y ⟶ X) (v : Y ⟶ Z) (f : X ⟶ Z) [IsIso v]
    (T₁ : Triangle D) (hT₁ : T₁ ∈ distTriang D) (S : Triangle D) (hS : S ∈ distTriang D)
    (e₁ : T₁.obj₁ ≅ b.pt) (e₂ : T₁.obj₂ ≅ c.pt) (s₁ : S.obj₁ ≅ X) (s₂ : S.obj₂ ≅ X)
    (h₁ : T₁.mor₁ ≫ e₂.hom ≫ c.fst = e₁.hom ≫ (b.fst - b.snd ≫ u))
    (h₂ : T₁.mor₁ ≫ e₂.hom ≫ c.snd = e₁.hom ≫ (b.snd ≫ v - b.fst ≫ f))
    (h₃ : S.mor₁ ≫ s₂.hom = s₁.hom ≫ (𝟙 X - f ≫ inv v ≫ u)) :
    Nonempty (T₁.obj₃ ≅ S.obj₃) := by
  have h₃' : s₁.inv ≫ S.mor₁ = (𝟙 X - f ≫ inv v ≫ u) ≫ s₂.inv := by
    rw [Iso.inv_comp_eq, ← assoc, ← h₃, assoc, Iso.hom_inv_id, comp_id]
  refine cone_add_contractible S hS Y T₁ hT₁
    (e₁.hom ≫ b.fst ≫ s₁.inv) (e₁.hom ≫ (b.snd - b.fst ≫ f ≫ inv v))
    (e₂.hom ≫ (c.fst + c.snd ≫ inv v ≫ u) ≫ s₂.inv) (e₂.hom ≫ c.snd ≫ inv v)
    (s₁.hom ≫ (b.inl + f ≫ inv v ≫ b.inr) ≫ e₁.inv) (b.inr ≫ e₁.inv)
    (s₂.hom ≫ c.inl ≫ e₂.inv) ((v ≫ c.inr - u ≫ c.inl) ≫ e₂.inv)
    ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · simp
  · simp
  · simp
  · simp
  · have h : b.fst ≫ (b.inl + f ≫ inv v ≫ b.inr) + (b.snd - b.fst ≫ f ≫ inv v) ≫ b.inr = 𝟙 _ := by
      rw [← IsBilimit.binary_total hb]
      simp only [Preadditive.comp_add, Preadditive.sub_comp, assoc]
      abel
    have h' := congrArg (fun z => e₁.hom ≫ z ≫ e₁.inv) h
    simpa only [assoc, Iso.inv_hom_id_assoc, Preadditive.add_comp, Preadditive.comp_add, id_comp,
      Iso.hom_inv_id] using h'
  · simp
  · simp
  · simp
  · simp
  · have h : (c.fst + c.snd ≫ inv v ≫ u) ≫ c.inl + (c.snd ≫ inv v) ≫ (v ≫ c.inr - u ≫ c.inl) =
        𝟙 _ := by
      rw [← IsBilimit.binary_total hc]
      simp only [Preadditive.comp_sub, Preadditive.add_comp, assoc, IsIso.inv_hom_id_assoc]
      abel
    have h' := congrArg (fun z => e₂.hom ≫ z ≫ e₂.inv) h
    simpa only [assoc, Iso.inv_hom_id_assoc, Preadditive.add_comp, Preadditive.comp_add, id_comp,
      Iso.hom_inv_id] using h'
  · rw [assoc, assoc, h₃']
    have h : T₁.mor₁ ≫ e₂.hom ≫ (c.fst + c.snd ≫ inv v ≫ u) =
        e₁.hom ≫ b.fst ≫ (𝟙 X - f ≫ inv v ≫ u) := by
      rw [Preadditive.comp_add, Preadditive.comp_add, h₁, reassoc_of% h₂]
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, assoc, IsIso.hom_inv_id_assoc, comp_id]
      abel
    have h' := congrArg (· ≫ s₂.inv) h
    simpa only [assoc] using h'
  · rw [reassoc_of% h₂]
    simp only [Preadditive.sub_comp, assoc, IsIso.hom_inv_id, comp_id]

end Triangulated

section Transport

variable {D : Type*} [Category* D] {P₁ P₂ P₃ R₁ R₂ R₃ K : D} (a : P₁ ≅ R₁) (b : P₂ ≅ R₂) (c : P₃ ≅ R₃)
  {f : P₁ ⟶ P₃} {v : P₂ ⟶ P₃} {w : P₂ ⟶ P₁} {f' : R₁ ⟶ R₃} {v' : R₂ ⟶ R₃} {w' : R₂ ⟶ R₁}

include b c in
private theorem isIso_transport (hv : v ≫ c.hom = b.hom ≫ v') (hi : IsIso v') : IsIso v := by
  rw [← Iso.eq_comp_inv] at hv
  rw [hv]
  infer_instance

private theorem span_transport (hf : f ≫ c.hom = a.hom ≫ f') (hv : v ≫ c.hom = b.hom ≫ v')
    (hw : w ≫ a.hom = b.hom ≫ w') [IsIso v] [hi : IsIso v'] (θ : R₁ ≅ K) (ψ : K ⟶ K)
    (hθ : (f' ≫ inv v' ≫ w') ≫ θ.hom = θ.hom ≫ ψ) :
    ψ ≫ (θ.symm ≪≫ a.symm).hom = (θ.symm ≪≫ a.symm).hom ≫ f ≫ inv v ≫ w := by
  have e₁ : inv v ≫ b.hom = c.hom ≫ inv v' := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hv, Category.assoc, IsIso.hom_inv_id, comp_id]
  have e₃ : θ.inv ≫ f' ≫ inv v' ≫ w' = ψ ≫ θ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc θ.hom, ← hθ, Category.assoc, Iso.hom_inv_id, comp_id]
  have e₂ : (f ≫ inv v ≫ w) ≫ a.hom = a.hom ≫ f' ≫ inv v' ≫ w' := by
    rw [Category.assoc, Category.assoc, hw, reassoc_of% e₁, reassoc_of% hf]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_mono a.hom, Category.assoc, Category.assoc, Category.assoc, e₂, Iso.inv_hom_id,
    comp_id, Category.assoc, Iso.inv_hom_id_assoc, e₃]

end Transport

section Values

attribute [local instance] HasDerivedCategory.standard

open NearbyTotal Masullo.ADIV.PrimeComparison CochainComplex ComplexShape HomologicalComplex

universe w

variable {C : Type*} [Category* C] [Abelian C] {D : Type*} [Category* D] [Abelian D]
  (E : C ⥤ D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

private theorem map_scalar {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (m : ℕ)
    (h : f ≫ (m • 𝟙 Y) = (m • 𝟙 X) ≫ f) :
    mappingCone.map f f (m • 𝟙 X) (m • 𝟙 Y) h = m • 𝟙 _ := by
  ext n
  simp [mappingCone.map, mappingCone.ext_from_iff _ (n + 1) n rfl]

private theorem nonempty_exchange {U V : CochainComplex C ℤ} (k : U ⟶ V) (m : ℕ) :
    Nonempty (mappingCone (reduceMap m k) ≅ mappingCone (m • 𝟙 (mappingCone k))) := by
  have h : k ≫ (m • 𝟙 V) = (m • 𝟙 U) ≫ k := by
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, comp_id, id_comp]
  have h' := map_scalar k m h
  exact ⟨FiniteFixed.exchangeIso (m • 𝟙 U) (m • 𝟙 V) k k h.symm ≪≫
    eqToIso (congrArg (fun z => mappingCone z) h')⟩

/-- A comparison of cones in the derived category passes to the cones after derived reduction. -/
theorem nonempty_reduced_cone_iso {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    {X' Y' : CochainComplex D ℤ} (g : X' ⟶ Y')
    (e : E.mapDerivedCategory.obj (DerivedCategory.Q.obj (mappingCone f)) ≅
      DerivedCategory.Q.obj (mappingCone g)) (m : ℕ) :
    Nonempty (E.mapDerivedCategory.obj (DerivedCategory.Q.obj (mappingCone (reduceMap m f))) ≅
      DerivedCategory.Q.obj (mappingCone (reduceMap m g))) := by
  let Q := DerivedCategory.Q (C := C)
  let Q' := DerivedCategory.Q (C := D)
  let R := E.mapDerivedCategory
  let S := R.mapTriangle.obj (Q.mapTriangle.obj (mappingCone.triangle (m • 𝟙 (mappingCone f))))
  let S' := Q'.mapTriangle.obj (mappingCone.triangle (m • 𝟙 (mappingCone g)))
  have hS : S ∈ distTriang _ :=
    R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _)
  have hS' : S' ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished _
  have hQ : R.map (Q.map (m • 𝟙 (mappingCone f))) = m • 𝟙 _ := by
    rw [Functor.map_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have hQ' : Q'.map (m • 𝟙 (mappingCone g)) = m • 𝟙 _ := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have sq : e.hom ≫ S'.mor₁ = S.mor₁ ≫ e.hom := by
    change e.hom ≫ Q'.map (m • 𝟙 (mappingCone g)) = R.map (Q.map (m • 𝟙 (mappingCone f))) ≫ e.hom
    rw [hQ, hQ', Preadditive.comp_nsmul, Preadditive.nsmul_comp, comp_id, id_comp]
  obtain ⟨t, -, -⟩ := exists_iso_of_arrow_iso S S' hS hS' (Arrow.isoMk e e sq)
  obtain ⟨a⟩ := nonempty_exchange f m
  obtain ⟨b⟩ := nonempty_exchange g m
  exact ⟨R.mapIso (Q.mapIso a) ≪≫ Triangle.π₃.mapIso t ≪≫ Q'.mapIso b.symm⟩

/-- The same statement for the fibres, which are the cones shifted by `-1`. -/
theorem nonempty_finiteFibre_iso {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    {X' Y' : CochainComplex D ℤ} (g : X' ⟶ Y')
    (e : E.mapDerivedCategory.obj (DerivedCategory.Q.obj (mappingCone f)) ≅
      DerivedCategory.Q.obj (mappingCone g)) (m : ℕ) :
    Nonempty (E.mapDerivedCategory.obj (DerivedCategory.Q.obj (finiteFibre m f)) ≅
      DerivedCategory.Q.obj (finiteFibre m g)) := by
  obtain ⟨t⟩ := nonempty_reduced_cone_iso E f g e m
  let s := CategoryTheory.shiftFunctor (DerivedCategory D) (-1 : ℤ)
  exact ⟨E.mapDerivedCategory.mapIso ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app _) ≪≫
    (E.mapDerivedCategory.commShiftIso (-1 : ℤ)).app _ ≪≫ s.mapIso t ≪≫
    ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app _).symm⟩

/-- An exact functor commutes with the cone of a map of complexes in the derived category. -/
theorem nonempty_mapped_cone_iso {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    Nonempty (E.mapDerivedCategory.obj (DerivedCategory.Q.obj (mappingCone f)) ≅
      DerivedCategory.Q.obj (mappingCone ((E.mapHomologicalComplex (.up ℤ)).map f))) := by
  let S := E.mapDerivedCategory.mapTriangle.obj
    (DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f))
  let S' := DerivedCategory.Q.mapTriangle.obj
    (mappingCone.triangle ((E.mapHomologicalComplex (.up ℤ)).map f))
  obtain ⟨t, -, -⟩ := exists_iso_of_arrow_iso S S'
    (E.mapDerivedCategory.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (Arrow.isoMk (E.mapDerivedCategoryFactors.app X) (E.mapDerivedCategoryFactors.app Y)
      (E.mapDerivedCategoryFactors.hom.naturality f).symm)
  exact ⟨Triangle.π₃.mapIso t⟩

/-- The fibre of `1 - ψ` after reduction is the complex of finite fixed points. -/
theorem finiteFibre_one_sub {K : CochainComplex AddCommGrpCat.{w} ℤ} (ψ : K ⟶ K) (m : ℕ) :
    finiteFibre m (𝟙 K - ψ) = finiteFixedPoints K ψ m := by
  have h : reduceMap m (𝟙 K - ψ) = 𝟙 _ - mappingCone.map (m • 𝟙 K) (m • 𝟙 K) ψ ψ (by simp) := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
    simp [reduceMap, mappingCone.map]
  exact congrArg (fun z => (mappingCone z)⟦(-1 : ℤ)⟧) h

section Relation

variable {A : Type*} [Category* A] [Abelian A] (T : A ⥤ A) [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] {M : A} (I : InjectiveResolution M) (J : InjectiveResolution (T.obj M))
  (G : A ⥤ C) [G.Additive] (u : T ⋙ G ⟶ G) (φ : M ⟶ T.obj M)

/-- The derived value of a complex of diagrams in nonnegative degrees. -/
private def valueFunctor : CochainComplex C ℕ ⥤ DerivedCategory D :=
  embeddingUpNat.extendFunctor C ⋙ DerivedCategory.Q ⋙ E.mapDerivedCategory

private theorem valueFunctor_additive : (valueFunctor E).Additive := by
  have : (embeddingUpNat.extendFunctor C).Additive := by infer_instance
  unfold valueFunctor
  infer_instance

private def valueIso : valueFunctor E ≅ derivedTerms E :=
  Functor.isoWhiskerLeft (embeddingUpNat.extendFunctor C) E.mapDerivedCategoryFactors ≪≫
    NatIso.ofComponents (fun K => DerivedCategory.Q.mapIso
        (mapHomologicalComplexExtendIso E K embeddingUpNat).symm)
      (fun {K _} f => (DerivedCategory.Q.map_comp _ _).symm.trans
        ((congrArg DerivedCategory.Q.map
          (mapHomologicalComplexExtendIso_inv_naturality E K f embeddingUpNat)).trans
          (DerivedCategory.Q.map_comp _ _)))

variable {T I J G u φ}

/-- Let `v` be the comparison of the twisted resolution with the resolution of the twist. If `v`
is invertible after evaluation by the exact functor `E`, and if the endomorphism `f ∘ v⁻¹ ∘ u` of
the derived value corresponds to a chain endomorphism `ψ` of `K`, then the value of the finite
fibre is the complex of finite fixed points of `ψ`. -/
theorem nonempty_value_iso (E : C ⥤ AddCommGrpCat.{w}) [E.Additive] [PreservesFiniteLimits E]
    [PreservesFiniteColimits E] {K : CochainComplex AddCommGrpCat.{w} ℤ} (ψ : K ⟶ K)
    (θ : (derivedTerms (G ⋙ E)).obj I.cocomplex ≅ DerivedCategory.Q.obj K)
    [hi : IsIso ((derivedTerms (G ⋙ E)).map (twistComparison T I J))]
    (hθ : ((derivedTerms (G ⋙ E)).map (InjectiveResolution.desc φ J I) ≫
        inv ((derivedTerms (G ⋙ E)).map (twistComparison T I J)) ≫
        DerivedCategory.Q.map (extendMap
          (untwistTerms (T := T) (G := G ⋙ E) (Functor.whiskerRight u E) I.cocomplex)
          embeddingUpNat)) ≫ θ.hom = θ.hom ≫ DerivedCategory.Q.map ψ) (m : ℕ) :
    Nonempty (E.mapDerivedCategory.obj (DerivedCategory.Q.obj
        (finiteFibre m (extendMap (fixedDifferential T I J G u φ) embeddingUpNat))) ≅
      DerivedCategory.Q.obj (finiteFixedPoints K ψ m)) := by
  rw [← finiteFibre_one_sub]
  refine (nonempty_finiteFibre_iso E _ _ ?_ m)
  apply Classical.choice
  let Λ := valueFunctor E
  have hΛ : Λ.Additive := valueFunctor_additive E
  let L := G.mapHomologicalComplex (.up ℕ)
  let ν := valueIso E
  let f := InjectiveResolution.desc φ J I
  let v := twistComparison T I J
  let w := untwistTerms u I.cocomplex
  have := preservesBinaryBiproduct_of_preservesBiproduct Λ (L.obj I.cocomplex)
    (L.obj ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex))
  have := preservesBinaryBiproduct_of_preservesBiproduct Λ (L.obj I.cocomplex) (L.obj J.cocomplex)
  let b := Λ.mapBinaryBicone (BinaryBiproduct.bicone (L.obj I.cocomplex)
    (L.obj ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)))
  let c := Λ.mapBinaryBicone (BinaryBiproduct.bicone (L.obj I.cocomplex) (L.obj J.cocomplex))
  have hb : b.IsBilimit := isBinaryBilimitOfPreserves Λ (BinaryBiproduct.isBilimit _ _)
  have hc : c.IsBilimit := isBinaryBilimitOfPreserves Λ (BinaryBiproduct.isBilimit _ _)
  let F := fixedDifferential T I J G u φ
  have hF₁ : F ≫ biprod.fst = biprod.fst - biprod.snd ≫ w := biprod.lift_fst _ _
  have hF₂ : F ≫ biprod.snd = biprod.snd ≫ L.map v - biprod.fst ≫ L.map f := biprod.lift_snd _ _
  let S₁ := E.mapDerivedCategory.mapTriangle.obj (DerivedCategory.Q.mapTriangle.obj
    (mappingCone.triangle (extendMap F embeddingUpNat)))
  let S₂ := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle (𝟙 K - ψ))
  have hS₁ : S₁ ∈ distTriang _ := E.mapDerivedCategory.map_distinguished _
    (DerivedCategory.mappingCone_triangle_distinguished _)
  have hS₂ : S₂ ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished _
  have nf : Λ.map (L.map f) ≫ ν.hom.app (L.obj J.cocomplex) =
      ν.hom.app (L.obj I.cocomplex) ≫ (derivedTerms (G ⋙ E)).map f := ν.hom.naturality (L.map f)
  have nv : Λ.map (L.map v) ≫ ν.hom.app (L.obj J.cocomplex) =
      ν.hom.app _ ≫ (derivedTerms (G ⋙ E)).map v := ν.hom.naturality (L.map v)
  let w' := DerivedCategory.Q.map (extendMap
    (untwistTerms (T := T) (G := G ⋙ E) (Functor.whiskerRight u E) I.cocomplex) embeddingUpNat)
  have nw : Λ.map w ≫ ν.hom.app (L.obj I.cocomplex) = ν.hom.app _ ≫ w' := ν.hom.naturality w
  have hv : IsIso (Λ.map (L.map v)) := isIso_transport (ν.app _) (ν.app _) nv hi
  let s : DerivedCategory.Q.obj K ≅ Λ.obj (L.obj I.cocomplex) :=
    θ.symm ≪≫ (ν.app (L.obj I.cocomplex)).symm
  have hs : DerivedCategory.Q.map ψ ≫ s.hom =
      s.hom ≫ Λ.map (L.map f) ≫ inv (Λ.map (L.map v)) ≫ Λ.map w :=
    span_transport (ν.app _) (ν.app _) (ν.app _) nf nv nw (hi := hi) θ (DerivedCategory.Q.map ψ) hθ
  refine nonempty_cone_iso hb hc (Λ.map w) (Λ.map (L.map v)) (Λ.map (L.map f)) S₁ hS₁ S₂ hS₂
    (Iso.refl _) (Iso.refl _) s s ?_ ?_ ?_
  · have h := congrArg Λ.map hF₁
    rw [Λ.map_comp, Λ.map_sub, Λ.map_comp] at h
    exact (congrArg (_ ≫ ·) (id_comp _)).trans (h.trans (id_comp _).symm)
  · have h := congrArg Λ.map hF₂
    rw [Λ.map_comp, Λ.map_sub, Λ.map_comp, Λ.map_comp] at h
    exact (congrArg (_ ≫ ·) (id_comp _)).trans (h.trans (id_comp _).symm)
  · change DerivedCategory.Q.map (𝟙 K - ψ) ≫ s.hom = _
    rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, hs, id_comp,
      Preadditive.comp_sub, comp_id]

end Relation

end Values

end Masullo.Foundations.PrismaticSite.NearbyFibre
