module

public import StacksFrontier.Homology.DerivedComplete.TriangulatedReflection

/-!
# Maps which are equivalences up to objects with an invertible scalar

Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.11) (proof). Let `a` be a scalar
acting on a triangulated category. A map whose cone has invertible `a` induces bijections on maps
into the derived `a`-complete objects. This applies to the unit of an extension of scalars `L ⊣ V`
which is an isomorphism on all objects killed by a power of `a`, and to the derived completion at
`a`. It lets us compute completions over the original base after passage to a completed base.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCompletionReflection

section Scalars

variable {A : Type*} [CommRing A] {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Linear A D]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup for (II.3.7.1.11)). A map is an equivalence
up to inverting `a` if the scalar `a` is invertible on a cone. -/
@[expose] def ScalarEquiv (a : A) {X Y : D} (s : X ⟶ Y) : Prop :=
  ∃ (W : D) (v : Y ⟶ W) (w : W ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk s v w ∈ distTriang D ∧ IsIso (a • 𝟙 W)

variable [∀ n : ℤ, (shiftFunctor D n).Linear A]

/-- A map with a fibre on which `a` is invertible is an equivalence up to inverting `a`. -/
theorem ScalarEquiv.of_fibre {a : A} {F X Y : D} {i : F ⟶ X} {s : X ⟶ Y} {d : Y ⟶ F⟦(1 : ℤ)⟧}
    (h : Triangle.mk i s d ∈ distTriang D) (hF : IsIso (a • 𝟙 F)) : ScalarEquiv a s :=
  ⟨_, _, _, rot_of_distTriang _ h, isIso_smul_shift (A := A) (N := F) (f := a) (1 : ℤ)⟩

/-- The image of an equivalence under a triangulated functor which is semilinear for the scalar. -/
theorem ScalarEquiv.map {A' D' : Type*} [CommRing A'] [Category* D'] [Preadditive D']
    [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [Pretriangulated D'] [Linear A' D'] (V : D ⥤ D') [V.CommShift ℤ] [V.IsTriangulated]
    {a : A} {a' : A'} (hV : ∀ Y : D, V.map (a • 𝟙 Y) = a' • 𝟙 (V.obj Y)) {X Y : D} {s : X ⟶ Y}
    (h : ScalarEquiv a s) : ScalarEquiv a' (V.map s) := by
  obtain ⟨W, v, w, hT, hi⟩ := h
  refine ⟨_, _, _, V.map_distinguished _ hT, ?_⟩
  have : IsIso (V.map (a • 𝟙 W)) := inferInstance
  rwa [hV] at this

omit [∀ n : ℤ, (shiftFunctor D n).Linear A] in
/-- An equivalence up to inverting `a` may be followed by an isomorphism. -/
theorem ScalarEquiv.comp_iso {a : A} {X Y Y' : D} {s : X ⟶ Y} (h : ScalarEquiv a s) (e : Y ≅ Y') :
    ScalarEquiv a (s ≫ e.hom) := by
  obtain ⟨W, v, w, hT, hi⟩ := h
  refine ⟨W, e.inv ≫ v, w, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_), hi⟩
  · simp
  · simp
  · simp

/-- The square of `a` is zero on a cone of `a`. -/
theorem square_smul_cone (a : A) {X Z : D} {g : X ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (a • 𝟙 X) g w ∈ distTriang D) : a ^ 2 • 𝟙 Z = 0 := by
  have hg : (a • 𝟙 X) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have hw : w ≫ (a • 𝟙 X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  rw [Linear.smul_comp, Category.id_comp] at hg
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at hw
  obtain ⟨c, hc⟩ := Triangle.yoneda_exact₃ _ hd (a • 𝟙 Z) (by
    change g ≫ (a • 𝟙 Z) = 0
    rw [Linear.comp_smul, Category.comp_id, hg])
  have hc' : a • 𝟙 Z = w ≫ c := hc
  rw [pow_two, mul_smul, hc', ← Linear.smul_comp, hw, zero_comp]

/-- Scalars which vanish on an object vanish on its shifts. -/
theorem smul_shift_zero {a : A} {Z : D} (h : a • 𝟙 Z = 0) (n : ℤ) : a • 𝟙 (Z⟦n⟧) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, h, Functor.map_zero]

/-- A map which induces bijections on maps into the objects killed by `a ^ 2` is an equivalence up
to inverting `a`. -/
theorem ScalarEquiv.of_torsion {a : A} {X Y : D} (s : X ⟶ Y)
    (h : ∀ T : D, a ^ 2 • 𝟙 T = 0 → Function.Bijective fun q : Y ⟶ T => s ≫ q) :
    ScalarEquiv a s := by
  obtain ⟨W, v, w, hT⟩ := distinguished_cocone_triangle s
  let ad := (shiftEquiv D (1 : ℤ)).toAdjunction
  have key (T : D) (ht : a ^ 2 • 𝟙 T = 0) (q : W ⟶ T) : q = 0 := by
    have h₁ : s ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h₃ : w ≫ s⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have h₂ : v ≫ q = 0 := (h T ht).injective (by
      rw [← Category.assoc, h₁, zero_comp, comp_zero])
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₃ _ hT q h₂
    have hr' : q = w ≫ r := hr
    obtain ⟨t, ht'⟩ := (h (T⟦(-1 : ℤ)⟧) (smul_shift_zero ht _)).surjective (ad.homEquiv X T r)
    have ht'' : s⟦(1 : ℤ)⟧' ≫ (ad.homEquiv Y T).symm t = r := by
      rw [← Adjunction.homEquiv_naturality_left_symm]
      exact (congrArg _ ht').trans ((ad.homEquiv X T).symm_apply_apply r)
    rw [hr', ← ht'', ← Category.assoc, h₃, zero_comp]
  refine ⟨W, v, w, hT, ?_⟩
  obtain ⟨Q, g, d, hq⟩ := distinguished_cocone_triangle (a • 𝟙 W)
  have hQ := square_smul_cone a hq
  apply (Triangle.isZero₃_iff_isIso₁ _ hq).mp
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨c, hc⟩ := Triangle.yoneda_exact₃ _ hq (𝟙 Q) (by
    change g ≫ 𝟙 Q = 0
    rw [key Q hQ g, zero_comp])
  have h₀ : c = 0 := by
    apply (ad.homEquiv W Q).injective
    rw [key _ (smul_shift_zero hQ _) (ad.homEquiv W Q c), Adjunction.homEquiv_unit,
      CategoryTheory.Functor.map_zero, comp_zero]
  exact hc.trans ((congrArg (d ≫ ·) h₀).trans comp_zero)

/-- The unit of an extension of scalars is an equivalence up to inverting `a`, as soon as it is an
isomorphism on the objects killed by a power of `a`. -/
theorem ScalarEquiv.unit {A' D' : Type*} [CommRing A'] [Category* D'] [Preadditive D']
    [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [Pretriangulated D'] [Linear A' D'] {L : D ⥤ D'} {V : D' ⥤ D} [L.CommShift ℤ]
    [L.IsTriangulated] [V.CommShift ℤ] [V.IsTriangulated] (ad : L ⊣ V) (φ : A →+* A')
    (hV : ∀ (c : A) (Y : D'), V.map (φ c • 𝟙 Y) = c • 𝟙 (V.obj Y)) (a : A)
    (h : ∀ (n : ℕ) (T : D), a ^ n • 𝟙 T = 0 → IsIso (ad.unit.app T)) (X : D) :
    ScalarEquiv a (ad.unit.app X) := by
  have hn {P Q : D} (f : P ⟶ Q) : f ≫ ad.unit.app Q = ad.unit.app P ≫ V.map (L.map f) :=
    ad.unit.naturality f
  refine .of_torsion _ fun T ht => ?_
  have hT := h 2 T ht
  have surj (P : D) (f : P ⟶ T) : ad.unit.app P ≫ V.map (L.map f) ≫ inv (ad.unit.app T) = f := by
    rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨fun g g' hg => ?_, fun f => ⟨_, surj X f⟩⟩
  rw [← sub_eq_zero]
  have hg₀ : ad.unit.app X ≫ (g - g') = 0 := by
    rw [Preadditive.comp_sub]
    exact sub_eq_zero.mpr hg
  generalize g - g' = g at hg₀
  obtain ⟨Z, i, δ, hd⟩ := distinguished_cocone_triangle ((a ^ 2) • 𝟙 X)
  have hZ : IsIso (ad.unit.app Z) := h 4 Z (by
    have := square_smul_cone (a ^ 2) hd
    rwa [← pow_mul] at this)
  have hL : L.map ((a ^ 2) • 𝟙 X) = φ (a ^ 2) • 𝟙 (L.obj X) := by
    apply (ad.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← hn, hV, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp]
    exact congrArg _ (Category.comp_id _).symm
  obtain ⟨g₁, hg₁⟩ := Triangle.yoneda_exact₂ _
    (V.map_distinguished _ (L.map_distinguished _ hd)) g (by
      change V.map (L.map ((a ^ 2) • 𝟙 X)) ≫ g = 0
      rw [hL, hV, Linear.smul_comp, Category.id_comp, ← Category.comp_id g, ← Linear.comp_smul, ht,
        comp_zero])
  have hg₂ : g = V.map (L.map i) ≫ g₁ := hg₁
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ hd (ad.unit.app Z ≫ g₁) (by
    change i ≫ ad.unit.app Z ≫ g₁ = 0
    rw [← Category.assoc, hn, Category.assoc, ← hg₂, hg₀])
  have hk' : ad.unit.app Z ≫ g₁ = δ ≫ k := hk
  have hk₂ : g₁ = V.map (L.map δ) ≫ V.map (L.map k) ≫ inv (ad.unit.app T) := by
    rw [← cancel_epi (ad.unit.app Z), hk', ← Category.assoc, ← hn, Category.assoc, surj]
  have hi : i ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hd
  rw [hg₂, hk₂, ← Category.assoc, ← V.map_comp, ← L.map_comp, hi, L.map_zero, V.map_zero, zero_comp]

section Complete

variable [HasProductsOfShape ℕ D]

/-- An equivalence up to inverting `a` induces bijections on maps into derived `a`-complete
objects. -/
theorem ScalarEquiv.bijective {a : A} {X Y E : D} {s : X ⟶ Y} (h : ScalarEquiv a s)
    (hE : IsDerivedCompleteAt E a) : Function.Bijective fun q : Y ⟶ E => s ≫ q := by
  obtain ⟨W, v, w, hT, hi⟩ := h
  refine ⟨fun q q' hq => ?_, fun q => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (q - q') (by
      change s ≫ (q - q') = 0
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr hq)
    rw [hr, hE.eq_zero_of_isIso_smul (N := W) r, comp_zero]
  · have := isIso_smul_shift (A := A) (N := W) (f := a) (-1 : ℤ)
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) q
      (hE.eq_zero_of_isIso_smul (N := W⟦(-1 : ℤ)⟧) _)
    exact ⟨r, hr.symm⟩

/-- A reflection into the derived `a`-complete objects is the completion map at `a`. -/
theorem exists_iso_cone {a : A} {X Y : D} {s : X ⟶ Y} (hY : IsDerivedCompleteAt Y a)
    (h : ∀ E : D, IsDerivedCompleteAt E a → Function.Bijective fun q : Y ⟶ E => s ≫ q) :
    ∃ e : coneObj X a ≅ Y, coneπ X a ≫ e.hom = s := by
  have hc := isDerivedCompleteAt_coneObj X a
  obtain ⟨t, ht⟩ := (bijective_precomp_coneπ X a hY).surjective s
  obtain ⟨t', ht'⟩ := (h _ hc).surjective (coneπ X a)
  change coneπ X a ≫ t = s at ht
  change s ≫ t' = coneπ X a at ht'
  refine ⟨⟨t, t', ?_, ?_⟩, ht⟩
  · apply (bijective_precomp_coneπ X a hc).injective
    change coneπ X a ≫ t ≫ t' = coneπ X a ≫ 𝟙 _
    rw [← Category.assoc, ht, ht', Category.comp_id]
  · apply (h Y hY).injective
    change s ≫ t' ≫ t = s ≫ 𝟙 _
    rw [← Category.assoc, ht', ht, Category.comp_id]

/-- A reflection into the derived `a`-complete objects is an equivalence up to inverting `a`. -/
theorem ScalarEquiv.of_reflection {a : A} {X Y : D} {s : X ⟶ Y} (hY : IsDerivedCompleteAt Y a)
    (h : ∀ E : D, IsDerivedCompleteAt E a → Function.Bijective fun q : Y ⟶ E => s ≫ q) :
    ScalarEquiv a s := by
  obtain ⟨e, he⟩ := exists_iso_cone hY h
  refine .of_fibre (F := fiberObj X a) (i := fiberProj X a) (d := e.inv ≫ coneδ X a) ?_
    (isIso_smul_fiber X a)
  refine isomorphic_distinguished _ (cone_distinguished X a) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm ?_ ?_ ?_)
  · simp
  · simp [← he]
  · simp

/-- A reflection into the derived `a`-complete objects preserves completeness at any scalar. -/
theorem complete_of_reflection {a b : A} {X Y : D} {s : X ⟶ Y} (hY : IsDerivedCompleteAt Y a)
    (h : ∀ E : D, IsDerivedCompleteAt E a → Function.Bijective fun q : Y ⟶ E => s ≫ q)
    (hX : IsDerivedCompleteAt X b) : IsDerivedCompleteAt Y b := by
  obtain ⟨e, -⟩ := exists_iso_cone hY h
  rw [isDerivedCompleteAt_iff_forall_eq_zero]
  intro N _ g
  have h₀ := (isDerivedCompleteAt_coneObj_of_isDerivedCompleteAt X a hX).eq_zero_of_isIso_smul
    (g ≫ e.inv)
  rw [← cancel_mono e.inv, h₀, zero_comp]

end Complete

end Scalars

/-- Two universal maps out of `X`, into objects with the same property, are uniquely isomorphic. -/
theorem existsUnique_iso_of_universal {C : Type*} [Category* C] (P : C → Prop) {X Y Z : C}
    {s : X ⟶ Y} {t : X ⟶ Z} (hY : P Y) (hZ : P Z)
    (hs : ∀ E, P E → Function.Bijective fun q : Y ⟶ E => s ≫ q)
    (ht : ∀ E, P E → Function.Bijective fun q : Z ⟶ E => t ≫ q) :
    ∃! e : Y ≅ Z, s ≫ e.hom = t := by
  obtain ⟨a, ha⟩ := (hs Z hZ).surjective t
  obtain ⟨b, hb⟩ := (ht Y hY).surjective s
  change s ≫ a = t at ha
  change t ≫ b = s at hb
  refine ⟨⟨a, b, ?_, ?_⟩, ha, fun e he => Iso.ext ((hs Z hZ).injective (he.trans ha.symm))⟩
  · apply (hs Y hY).injective
    change s ≫ a ≫ b = s ≫ 𝟙 _
    rw [← Category.assoc, ha, hb, Category.comp_id]
  · apply (ht Z hZ).injective
    change t ≫ b ≫ a = t ≫ 𝟙 _
    rw [← Category.assoc, hb, ha, Category.comp_id]

end Masullo.ADIV.CompletedEtaleComparison
