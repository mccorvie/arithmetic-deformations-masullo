module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Descent

/-! Tensor products and restriction to whole charts for Complete III.4.3.1.3, p. 326. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals.Pullback

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open ModuleCat MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

-- On whole charts the scalar map is an isomorphism. Restriction of scalars
-- therefore has invertible tensor and unit comparisons, computed pointwise.
section Push

private theorem iso_eps {A B : Type} [CommRing A] [CommRing B] (f : A ≃+* B) :
    IsIso (ε (restrictScalars f.toRingHom)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ((show ⇑(ConcreteCategory.hom (ε (restrictScalars f.toRingHom))) = f from
      funext (restrictScalars_η _)) ▸ f.bijective)

private theorem iso_mu {A B : Type} [CommRing A] [CommRing B] (f : A ≃+* B) (P Q : ModuleCat.{0} B) :
    IsIso (μ (restrictScalars f.toRingHom) P Q) := by
  let a := extendRestrictScalarsAdj f.toRingHom
  have : (extendScalars f.toRingHom).IsEquivalence := a.isEquivalence_left_of_isEquivalence_right
  let := a.rightAdjointLaxMonoidal
  change IsIso (μ (restrictScalars f.toRingHom) P Q)
  simp only [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
  infer_instance

private theorem swap_mu {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (P Q : ModuleCat.{0} B) :
    μ (restrictScalars f) P Q ≫ (restrictScalars f).map (β_ P Q).hom =
      (β_ _ _).hom ≫ μ (restrictScalars f) Q P := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact (congrArg (β_ P Q).hom (restrictScalars_μ_tmul f P Q x y)).trans
    (restrictScalars_μ_tmul f Q P y x).symm

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {R : Dᵒᵖ ⥤ CommRingCat.{0}} {S : Cᵒᵖ ⥤ CommRingCat.{0}}
    (G : C ⥤ D) (α : S ⟶ G.op ⋙ R) [∀ i, IsIso (α.app i)]

private def push :
    PresheafOfModulesOfCommRing.{0} R ⥤ PresheafOfModulesOfCommRing.{0} S :=
  PresheafOfModules.pushforward (Functor.whiskerRight α (forget₂ _ RingCat))

private def eps : 𝟙_ _ ≅ (push G α).obj (𝟙_ _) :=
  PresheafOfModules.isoMk (fun i ↦ by
    have h : IsIso (ε (restrictScalars (α.app i).hom)) :=
      iso_eps (asIso (α.app i)).commRingCatIsoToRingEquiv
    exact @asIso _ _ _ _ _ h) fun {i j} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine (restrictScalars_η (α.app j).hom (S.map f x)).trans ?_
      exact (congrArg (fun z : S.obj i ⟶ (G.op ⋙ R).obj j ↦ z x)
        (α.naturality f)).trans
        (congrArg (R.map (G.op.map f)) (restrictScalars_η (α.app i).hom x).symm)

private def mu (P Q : PresheafOfModulesOfCommRing.{0} R) :
    (push G α).obj P ⊗ (push G α).obj Q ≅ (push G α).obj (P ⊗ Q) :=
  PresheafOfModules.isoMk (fun i ↦ by
    have h : IsIso (μ (restrictScalars (α.app i).hom) (P.obj (G.op.obj i)) (Q.obj (G.op.obj i))) :=
      iso_mu (asIso (α.app i)).commRingCatIsoToRingEquiv
      (P.obj (G.op.obj i)) (Q.obj (G.op.obj i))
    exact @asIso _ _ _ _ _ h)
    fun {i j} f ↦ by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro x y
      let k := G.op.map f
      refine (restrictScalars_μ_tmul (α.app j).hom (P.obj (G.op.obj j)) (Q.obj (G.op.obj j))
        (P.map k x) (Q.map k y)).trans ?_
      exact congrArg ((P ⊗ Q).map k)
        (restrictScalars_μ_tmul (α.app i).hom (P.obj (G.op.obj i)) (Q.obj (G.op.obj i)) x y).symm

@[instance_reducible] private def pushMonoidal : (push G α).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eps G α
      μIso := mu G α
      μIso_hom_natural_left := fun {_ _} f P ↦ by
        apply PresheafOfModules.hom_ext
        intro i
        exact μ_natural_left (restrictScalars (α.app i).hom) (f.app (G.op.obj i)) (P.obj (G.op.obj i))
      μIso_hom_natural_right := fun {_ _} P f ↦ by
        apply PresheafOfModules.hom_ext
        intro i
        exact μ_natural_right (restrictScalars (α.app i).hom) (P.obj (G.op.obj i)) (f.app (G.op.obj i))
      associativity := fun P Q T ↦ by
        apply PresheafOfModules.hom_ext
        intro i
        exact associativity (restrictScalars (α.app i).hom) (P.obj (G.op.obj i))
          (Q.obj (G.op.obj i)) (T.obj (G.op.obj i))
      left_unitality := fun P ↦ by
        apply PresheafOfModules.hom_ext
        intro i
        exact left_unitality (restrictScalars (α.app i).hom) (P.obj (G.op.obj i))
      right_unitality := fun P ↦ by
        apply PresheafOfModules.hom_ext
        intro i
        exact right_unitality (restrictScalars (α.app i).hom) (P.obj (G.op.obj i)) }

@[instance_reducible] private def pushBraided : (push G α).Braided where
  toMonoidal := pushMonoidal G α
  braided P Q := by
    apply PresheafOfModules.hom_ext
    intro i
    exact swap_mu (α.app i).hom (P.obj (G.op.obj i)) (Q.obj (G.op.obj i))

end Push

section Lift

variable {K P D : Type 1} [Category.{1} K] [Category.{1} P] [Category.{1} D]
    [MonoidalCategory K] [SymmetricCategory K] [MonoidalCategory P] [SymmetricCategory P]
    [MonoidalCategory D] [SymmetricCategory D]
    (I : K ⥤ P) (R : P ⥤ D) [R.Braided] [(I ⋙ R).Braided]

-- Check coherence after restriction by R. Faithfulness is only needed for
-- maps from objects satisfying A to objects in the image of I. In the
-- application A is affine base change, which is stable under tensor product.
private theorem lift_lax (A : P → Prop) (hi : ∀ X, A (I.obj X)) (hu : A (𝟙_ P))
    (ht : ∀ {x y}, A x → A y → A (x ⊗ y))
    (hf : ∀ {x : P} {Y : K}, A x → ∀ {a b : x ⟶ I.obj Y}, R.map a = R.map b → a = b)
    (u : 𝟙_ P ⟶ I.obj (𝟙_ K)) (m : ∀ X Y, I.obj X ⊗ I.obj Y ⟶ I.obj (X ⊗ Y))
    (eu : ε R ≫ R.map u = ε (I ⋙ R))
    (em : ∀ X Y, μ R (I.obj X) (I.obj Y) ≫ R.map (m X Y) = μ (I ⋙ R) X Y) :
    ∃ t : I.LaxBraided,
      letI := t
      ε I = u ∧ μ I = m := by
  have eh (X Y : K) {Z : D} (f : R.obj (I.obj (X ⊗ Y)) ⟶ Z) :
      μ R (I.obj X) (I.obj Y) ≫ R.map (m X Y) ≫ f = μ (I ⋙ R) X Y ≫ f := by
    rw [← Category.assoc, em]
  refine ⟨{ ε := u
            μ := m
            μ_natural_left := ?_
            μ_natural_right := ?_
            associativity := ?_
            left_unitality := ?_
            right_unitality := ?_
            braided := ?_ }, rfl, rfl⟩
  · intro X Y f Z
    apply hf (ht (hi X) (hi Z))
    rw [← cancel_epi (μ R (I.obj X) (I.obj Z)), R.map_comp, R.map_comp, eh,
      ← μ_natural_left_assoc, em]
    exact μ_natural_left (I ⋙ R) f Z
  · intro X Y Z f
    apply hf (ht (hi Z) (hi X))
    rw [← cancel_epi (μ R (I.obj Z) (I.obj X)), R.map_comp, R.map_comp, eh,
      ← μ_natural_right_assoc, em]
    exact μ_natural_right (I ⋙ R) Z f
  · intro X Y Z
    apply hf (ht (ht (hi X) (hi Y)) (hi Z))
    rw [← cancel_epi (μ R (I.obj X ⊗ I.obj Y) (I.obj Z)),
      ← cancel_epi (μ R (I.obj X) (I.obj Y) ▷ R.obj (I.obj Z))]
    simp only [R.map_comp]
    rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, em, eh, associativity_assoc,
      ← μ_natural_right_assoc, ← whiskerLeft_comp_assoc, em, em]
    exact associativity (I ⋙ R) X Y Z
  · intro X
    apply hf (ht hu (hi X))
    rw [← cancel_epi (μ R (𝟙_ P) (I.obj X)), ← cancel_epi (ε R ▷ R.obj (I.obj X)),
      ← left_unitality R, R.map_comp, R.map_comp, ← μ_natural_left_assoc,
      ← comp_whiskerRight_assoc, eu, eh]
    exact left_unitality (I ⋙ R) X
  · intro X
    apply hf (ht (hi X) hu)
    rw [← cancel_epi (μ R (I.obj X) (𝟙_ P)), ← cancel_epi (R.obj (I.obj X) ◁ ε R),
      ← right_unitality R, R.map_comp, R.map_comp, ← μ_natural_right_assoc,
      ← whiskerLeft_comp_assoc, eu, eh]
    exact right_unitality (I ⋙ R) X
  · intro X Y
    apply hf (ht (hi X) (hi Y))
    rw [← cancel_epi (μ R (I.obj X) (I.obj Y)), R.map_comp, R.map_comp, eh,
      Functor.LaxBraided.braided_assoc, em]
    exact Functor.LaxBraided.braided (F := I ⋙ R) X Y

end Lift

section Crystal

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (X : (smoothBSchemes H).FullSubcategory)

@[instance_reducible] private def wholeBraided : (wholeRestriction (M := M) (X := X)).Braided := by
  letI : ∀ i, IsIso ((chartRingsToSite M X).app i) := fun i ↦
    inferInstanceAs (IsIso (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M i.unop))).inv)
  exact pushBraided (wholeChartFunctor M X) (chartRingsToSite M X)

local notation "K" => ObjectProperty.FullSubcategory (IsCrystal M X)
local notation "I" => ObjectProperty.ι (IsCrystal M X)
local notation "R" => (wholeRestriction (M := M) (X := X))

/-- Lift the tensor comparisons of the equivalence on whole charts. The unit
comparison is invertible, and the tensor comparison is invertible on every affine. -/
theorem lift_tensor [MonoidalCategory K] [SymmetricCategory K] [(I ⋙ R).Braided] :
    ∃ t : (I).LaxBraided,
      letI := t
      IsIso (ε I) ∧ ∀ (A B : K) (o : DeformationSiteObj M X), IsAffine o.etale.left →
        IsIso (PresheafOfModules.Hom.app (μ I A B) (op o)) := by
  let := wholeBraided M X
  have hi (A : K) : OnAffines ((I).obj A) := A.property.2
  obtain ⟨u, hu⟩ := extend_map (unit_crystal M X).2 (𝟙_ K).property
    (inv (ε R) ≫ ε (I ⋙ R))
  have eu : ε R ≫ (R).map u = ε (I ⋙ R) := by rw [hu, IsIso.hom_inv_id_assoc]
  have he (A B : K) : ∃ m : (I).obj A ⊗ (I).obj B ⟶ (I).obj (A ⊗ B),
      (R).map m = inv (μ R ((I).obj A) ((I).obj B)) ≫ μ (I ⋙ R) A B :=
    extend_map ((hi A).tensor (hi B)) (A ⊗ B).property _
  choose m hm using he
  have em (A B : K) : μ R ((I).obj A) ((I).obj B) ≫ (R).map (m A B) = μ (I ⋙ R) A B := by
    rw [hm, IsIso.hom_inv_id_assoc]
  obtain ⟨t, ht, ht'⟩ := lift_lax I R OnAffines hi (unit_crystal M X).2
    (fun {_ _} ↦ OnAffines.tensor) (fun {_ Y} h ↦ map_ext h Y.property) u m eu em
  refine ⟨t, ?_, ?_⟩
  · rw [ht]
    exact iso_of_whole (unit_crystal M X) (𝟙_ K).property u (by rw [hu]; infer_instance)
  · intro A B o ho
    rw [ht']
    exact iso_on_affines ((hi A).tensor (hi B)) (A ⊗ B).property (m A B)
      (by rw [hm]; infer_instance) o ho
end Crystal

end Masullo.ADIII.LTCrystals.Pullback
