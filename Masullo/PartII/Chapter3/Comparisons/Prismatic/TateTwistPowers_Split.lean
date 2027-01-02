module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents

/-!
# Objects with two generating classes

Complete, Proposition II.3.8.3.2, p. 210, second assertion (setup). A pair of maps `a : X ⟶ K`,
`b : X' ⟶ K` is jointly universal if maps out of `K` are pairs of maps out of `X` and `X'`. This
property passes through a universal map and through additive functors. For the cohomology of the
projective line the two maps are the unit in degree `0` and a generator in degree `2`, and the property
shows that the class in degree `2` generates the cohomology of each base change.
-/

public section
noncomputable section

namespace Masullo.ADIV.TateTwist

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

section Pairs

variable {D D' : Type*} [Category* D] [Category* D'] {X X' K : D}

/-- Maps from `K` to objects with the property `P` are pairs of maps from `X` and `X'`. -/
@[expose] def JointlyUniversal (P : D → Prop) (a : X ⟶ K) (b : X' ⟶ K) : Prop :=
  ∀ E, P E → Function.Bijective fun t : K ⟶ E => (a ≫ t, b ≫ t)

/-- Jointly universal maps remain so after a universal map to a functor. -/
theorem JointlyUniversal.transfer {a : X ⟶ K} {b : X' ⟶ K}
    (h : JointlyUniversal (fun _ => True) a b) (V : D' ⥤ D) (Q : D' → Prop) {Y Y' T : D'}
    {τ : K ⟶ V.obj T} {s : X ⟶ V.obj Y} {s' : X' ⟶ V.obj Y'}
    (hτ : ∀ E, Q E → Function.Bijective fun t : T ⟶ E => τ ≫ V.map t)
    (hs : ∀ E, Q E → Function.Bijective fun t : Y ⟶ E => s ≫ V.map t)
    (hs' : ∀ E, Q E → Function.Bijective fun t : Y' ⟶ E => s' ≫ V.map t)
    {a' : Y ⟶ T} {b' : Y' ⟶ T} (ha : s ≫ V.map a' = a ≫ τ) (hb : s' ≫ V.map b' = b ≫ τ) :
    JointlyUniversal Q a' b' := by
  intro E hE
  have h₁ := (h (V.obj E) trivial).comp (hτ E hE)
  have h₂ : Function.Bijective fun q : (Y ⟶ E) × (Y' ⟶ E) => (s ≫ V.map q.1, s' ≫ V.map q.2) :=
    Function.Bijective.prodMap (hs E hE) (hs' E hE)
  refine (Function.Bijective.of_comp_iff' h₂ _).mp ?_
  refine cast (congrArg Function.Bijective (funext fun t => ?_)) h₁
  change (a ≫ τ ≫ V.map t, b ≫ τ ≫ V.map t) =
    (s ≫ V.map (a' ≫ t), s' ≫ V.map (b' ≫ t))
  rw [V.map_comp, V.map_comp, reassoc_of% ha, reassoc_of% hb]

/-- Jointly universal maps may be preceded by isomorphisms. -/
theorem JointlyUniversal.iso_comp {P : D → Prop} {a : X ⟶ K} {b : X' ⟶ K}
    (h : JointlyUniversal P a b) {Y Y' : D} (i : Y ⟶ X) (i' : Y' ⟶ X') [IsIso i] [IsIso i'] :
    JointlyUniversal P (i ≫ a) (i' ≫ b) := by
  intro E hE
  have h₂ : Function.Bijective fun q : (X ⟶ E) × (X' ⟶ E) => (i ≫ q.1, i' ≫ q.2) :=
    Function.Bijective.prodMap ((asIso i).homFromEquiv (Z := E)).symm.bijective
      ((asIso i').homFromEquiv (Z := E)).symm.bijective
  refine cast (congrArg Function.Bijective (funext fun t => ?_)) (h₂.comp (h E hE))
  change (i ≫ a ≫ t, i' ≫ b ≫ t) = ((i ≫ a) ≫ t, (i' ≫ b) ≫ t)
  rw [Category.assoc, Category.assoc]

variable [Preadditive D] [HasBinaryBiproducts D]

/-- Jointly universal maps identify `K` with the sum of `X` and `X'`. -/
theorem JointlyUniversal.isIso {P : D → Prop} {a : X ⟶ K} {b : X' ⟶ K}
    (h : JointlyUniversal P a b) (hK : P K) (hX : P (X ⊞ X')) : IsIso (biprod.desc a b) := by
  obtain ⟨t, ht⟩ := (h _ hX).surjective (biprod.inl, biprod.inr)
  have h₁ : a ≫ t = biprod.inl := congrArg Prod.fst ht
  have h₂ : b ≫ t = biprod.inr := congrArg Prod.snd ht
  refine ⟨t, ?_, (h K hK).injective (Prod.ext ?_ ?_)⟩
  · ext <;> simp [h₁, h₂]
  · simp [reassoc_of% h₁]
  · simp [reassoc_of% h₂]

theorem JointlyUniversal.of_isIso {a : X ⟶ K} {b : X' ⟶ K} (h : IsIso (biprod.desc a b)) :
    JointlyUniversal (fun _ => True) a b := by
  intro E _
  refine ⟨fun s t hst => ?_, fun q => ⟨inv (biprod.desc a b) ≫ biprod.desc q.1 q.2, ?_⟩⟩
  · rw [← cancel_epi (biprod.desc a b)]
    have h₁ : a ≫ s = a ≫ t := congrArg Prod.fst hst
    have h₂ : b ≫ s = b ≫ t := congrArg Prod.snd hst
    ext <;> simp [h₁, h₂]
  · have h₁ : a = biprod.inl ≫ biprod.desc a b := by simp
    have h₂ : b = biprod.inr ≫ biprod.desc a b := by simp
    refine Prod.ext ?_ ?_
    · exact (congrArg (· ≫ inv (biprod.desc a b) ≫ biprod.desc q.1 q.2) h₁).trans (by
        rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_desc])
    · exact (congrArg (· ≫ inv (biprod.desc a b) ≫ biprod.desc q.1 q.2) h₂).trans (by
        rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_desc])

variable [Preadditive D'] [HasBinaryBiproducts D'] (F : D ⥤ D') [F.Additive]

private theorem map_desc (a : X ⟶ K) (b : X' ⟶ K) :
    (F.mapBiprod X X').inv ≫ F.map (biprod.desc a b) = biprod.desc (F.map a) (F.map b) := by
  ext <;> simp [← F.map_comp]

/-- Additive functors preserve jointly universal maps. -/
theorem JointlyUniversal.map {a : X ⟶ K} {b : X' ⟶ K}
    (h : JointlyUniversal (fun _ => True) a b) :
    JointlyUniversal (fun _ => True) (F.map a) (F.map b) := by
  have := h.isIso trivial trivial
  refine .of_isIso ?_
  rw [← map_desc]
  infer_instance

/-- A conservative additive functor detects jointly universal maps. -/
theorem JointlyUniversal.of_map [F.ReflectsIsomorphisms] {a : X ⟶ K} {b : X' ⟶ K} {P : D' → Prop}
    (h : JointlyUniversal P (F.map a) (F.map b)) (hK : P (F.obj K)) (hX : P (F.obj (X ⊞ X')))
    (hP : ∀ E E', Nonempty (E ≅ E') → P E → P E') : JointlyUniversal (fun _ => True) a b := by
  have := h.isIso hK (hP _ _ ⟨F.mapBiprod X X'⟩ hX)
  refine .of_isIso ?_
  have h' : IsIso (F.map (biprod.desc a b)) := by
    rw [← isIso_comp_left_iff (F.mapBiprod X X').inv, map_desc]
    infer_instance
  exact isIso_of_reflects_iso _ F

end Pairs

section Basis

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D] {S : Type*} [CommRing S]
  [Linear S D] {X X' K : D}

/-- If there are no maps `X' ⟶ X`, and the endomorphisms of `X'` are the scalars, then the class of
`b` is a basis of the maps `X' ⟶ K`. -/
theorem JointlyUniversal.basis {a : X ⟶ K} {b : X' ⟶ K}
    (h : JointlyUniversal (fun _ => True) a b) (h₀ : ∀ f : X' ⟶ X, f = 0)
    (h₁ : Function.Bijective fun r : S => r • 𝟙 X') : Function.Bijective fun r : S => r • b := by
  have := h.isIso trivial trivial
  have hb : b = biprod.inr ≫ biprod.desc a b := by simp
  constructor
  · intro r r' hr
    apply h₁.injective
    have h₂ : (r • biprod.inr (X := X)) ≫ biprod.desc a b = (r' • biprod.inr (X := X)) ≫ biprod.desc a b := by
      rw [Linear.smul_comp, Linear.smul_comp, ← hb]
      exact hr
    have h₃ := congrArg (· ≫ biprod.snd) ((cancel_mono _).mp h₂)
    simpa using h₃
  · intro f
    obtain ⟨r, hr⟩ := h₁.surjective (f ≫ inv (biprod.desc a b) ≫ biprod.snd)
    refine ⟨r, ?_⟩
    have h₂ : f ≫ inv (biprod.desc a b) = r • biprod.inr := by
      ext
      · rw [h₀ ((f ≫ inv (biprod.desc a b)) ≫ biprod.fst)]
        simp
      · rw [Category.assoc, ← hr]
        simp
    change r • b = f
    calc r • b = (r • biprod.inr) ≫ biprod.desc a b := by rw [Linear.smul_comp, ← hb]
      _ = f := by rw [← h₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Basis

section Triangle

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If the third object of a triangle is isomorphic to `X'` by a map which lifts to the second
object, the first map and the lift are jointly universal. -/
theorem jointlyUniversal_of_triangle {X K W X' : D} {u : X ⟶ K} {j : K ⟶ W} {δ : W ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u j δ ∈ distTriang D) {g : X' ⟶ W} [IsIso g] {b : X' ⟶ K} (hb : b ≫ j = g) :
    JointlyUniversal (fun _ => True) u b := by
  have hδ : δ = 0 := by
    have h : j ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [← cancel_epi g, ← hb, Category.assoc, h, comp_zero, comp_zero]
  have hu : u ≫ j = 0 := comp_distTriang_mor_zero₁₂ _ hT
  intro E _
  refine ⟨fun s t hst => ?_, fun q => ?_⟩
  · have h₁ : u ≫ (s - t) = 0 := by
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr (congrArg Prod.fst hst)
    have h₂ : b ≫ (s - t) = 0 := by
      rw [Preadditive.comp_sub]
      exact sub_eq_zero.mpr (congrArg Prod.snd hst)
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ hT (s - t) h₁
    change s - t = j ≫ r at hr
    rw [hr, reassoc_of% hb] at h₂
    have hr₀ : r = 0 := by rwa [← cancel_epi g, comp_zero]
    rw [← sub_eq_zero, hr, hr₀, comp_zero]
  · obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) q.1 (by
      simp [Triangle.invRotate, hδ])
    replace ht : q.1 = u ≫ (show K ⟶ E from t) := ht
    let t' : K ⟶ E := t
    refine ⟨t' + j ≫ inv g ≫ (q.2 - b ≫ t'), Prod.ext ?_ ?_⟩
    · change u ≫ (_ + _) = q.1
      rw [Preadditive.comp_add, reassoc_of% hu, zero_comp, add_zero]
      exact ht.symm
    · change b ≫ (_ + _) = q.2
      rw [Preadditive.comp_add, reassoc_of% hb, IsIso.hom_inv_id_assoc, add_sub_cancel]

end Triangle

section Single

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] {S : Type*} [CommRing S]
  [Linear S C]

/-- The endomorphisms of an object placed in one degree. -/
theorem single_scalars {P : C} (h : Function.Bijective fun r : S => r • 𝟙 P) (q : ℤ) :
    Function.Bijective fun r : S => r • 𝟙 ((DerivedCategory.singleFunctor C q).obj P) := by
  have h' := (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor C q)).map_bijective P P
  refine cast (congrArg Function.Bijective (funext fun r => ?_)) (h'.comp h)
  change (DerivedCategory.singleFunctor C q).map (r • 𝟙 P) = _
  have hl : Functor.Linear S (DerivedCategory.singleFunctor C q) := inferInstance
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

theorem single_hom_zero {P Y : C} [Projective P] {q n : ℤ} (h : n < q)
    (f : (DerivedCategory.singleFunctor C q).obj P ⟶ (DerivedCategory.singleFunctor C n).obj Y) :
    f = 0 :=
  DerivedCategory.from_singleFunctor_obj_eq_zero_of_isLE_of_projective h _ f

end Single

end Masullo.ADIV.TateTwist
