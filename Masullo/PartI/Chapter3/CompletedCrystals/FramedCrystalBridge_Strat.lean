module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedStratificationNerve

/-! The pointwise symmetric tensor structure for finite projective descent
on one nerve. We use the tensor and unit edges of I.2.2.1.1. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FrameChange
open CategoryTheory Masullo.ADII.Site.Lifting
open scoped Simplicial

-- The edge calculations specialize the private coherence arguments in
-- Chapter2/Crystals/Stratifications to the two vertex functors.
open MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open scoped TensorProduct ChangeOfRings

section
variable {E F : Type*} [Category* E] [Category* F] [MonoidalCategory E] [MonoidalCategory F]

/-- Tensor a pair of morphisms after identifying the two functor images of the tensor
with the tensor of their images. This also allows a change of the source category. -/
private def tensorTransport {E' : Type*} [Category* E'] [MonoidalCategory E']
    (P : E ⥤ F) (Q : E' ⥤ F) [P.Monoidal] [Q.Monoidal] {X Y : E} {X' Y' : E'}
    (x : P.obj X ⟶ Q.obj X') (y : P.obj Y ⟶ Q.obj Y') : P.obj (X ⊗ Y) ⟶ Q.obj (X' ⊗ Y') :=
  δ P X Y ≫ (x ⊗ₘ y) ≫ μ Q X' Y'

/-- The corresponding identification of the images of the tensor units. -/
private def unitTransport {E' : Type*} [Category* E'] [MonoidalCategory E']
    (P : E ⥤ F) (Q : E' ⥤ F) [P.Monoidal] [Q.Monoidal] :
    P.obj (𝟙_ E) ⟶ Q.obj (𝟙_ E') := η P ≫ ε Q

private theorem tensorTransport_natural (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    {X X' Y Y' : E} (f : X ⟶ X') (g : Y ⟶ Y') (x : P.obj X ⟶ Q.obj X)
    (x' : P.obj X' ⟶ Q.obj X') (y : P.obj Y ⟶ Q.obj Y) (y' : P.obj Y' ⟶ Q.obj Y')
    (hx : P.map f ≫ x' = x ≫ Q.map f) (hy : P.map g ≫ y' = y ≫ Q.map g) :
    P.map (f ⊗ₘ g) ≫ tensorTransport P Q x' y' =
      tensorTransport P Q x y ≫ Q.map (f ⊗ₘ g) := by
  simp only [tensorTransport, Category.assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, hx, hy,
    ← tensorHom_comp_tensorHom_assoc, μ_natural]

private theorem tensorTransport_associator (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    {X Y Z : E} (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y)
    (z : P.obj Z ⟶ Q.obj Z) :
    P.map (α_ X Y Z).hom ≫ tensorTransport P Q x (tensorTransport P Q y z) =
      tensorTransport P Q (tensorTransport P Q x y) z ≫ Q.map (α_ X Y Z).hom := by
  have hl : tensorTransport P Q (tensorTransport P Q x y) z =
      δ P (X ⊗ Y) Z ≫ δ P X Y ▷ P.obj Z ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫
        μ Q X Y ▷ Q.obj Z ≫ μ Q (X ⊗ Y) Z := by
    simp only [tensorTransport, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp]
  have hr : tensorTransport P Q x (tensorTransport P Q y z) =
      δ P X (Y ⊗ Z) ≫ P.obj X ◁ δ P Y Z ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫
        Q.obj X ◁ μ Q Y Z ≫ μ Q X (Y ⊗ Z) := by
    simp only [tensorTransport, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp]
  rw [hl, hr]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc, Functor.LaxMonoidal.associativity,
    associator_naturality_assoc]

private theorem tensorTransport_leftUnitor (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    {X : E} (x : P.obj X ⟶ Q.obj X) :
    P.map (λ_ X).hom ≫ x =
      tensorTransport P Q (unitTransport P Q) x ≫ Q.map (λ_ X).hom := by
  simp only [tensorTransport, unitTransport, Category.assoc]
  have h : (η P ≫ ε Q) ⊗ₘ x =
      η P ▷ P.obj X ≫ (𝟙_ F ◁ x) ≫ ε Q ▷ Q.obj X := by
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  rw [h, Category.assoc, Category.assoc, ← Functor.LaxMonoidal.left_unitality,
    leftUnitor_naturality, ← left_unitality_hom_assoc]

private theorem tensorTransport_rightUnitor (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    {X : E} (x : P.obj X ⟶ Q.obj X) :
    P.map (ρ_ X).hom ≫ x =
      tensorTransport P Q x (unitTransport P Q) ≫ Q.map (ρ_ X).hom := by
  simp only [tensorTransport, unitTransport, Category.assoc]
  have h : x ⊗ₘ (η P ≫ ε Q) =
      P.obj X ◁ η P ≫ (x ▷ 𝟙_ F) ≫ Q.obj X ◁ ε Q := by
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
  rw [h, Category.assoc, Category.assoc, ← Functor.LaxMonoidal.right_unitality,
    rightUnitor_naturality, ← right_unitality_hom_assoc]

end

section
variable {E F : Type*} [Category* E] [Category* F] [MonoidalCategory E] [MonoidalCategory F]
  [BraidedCategory E] [BraidedCategory F]

private theorem tensorTransport_braiding (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    {X Y : E} (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y)
    (hP : P.map (β_ X Y).hom ≫ δ P Y X = δ P X Y ≫ (β_ (P.obj X) (P.obj Y)).hom)
    (hQ : Q.map (β_ X Y).hom ≫ δ Q Y X = δ Q X Y ≫ (β_ (Q.obj X) (Q.obj Y)).hom) :
    P.map (β_ X Y).hom ≫ tensorTransport P Q y x =
      tensorTransport P Q x y ≫ Q.map (β_ X Y).hom := by
  apply (cancel_mono (δ Q Y X)).mp
  simp only [tensorTransport, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id, hQ,
    Functor.Monoidal.μ_δ_assoc]
  rw [← Category.assoc (P.map (β_ X Y).hom), hP, Category.assoc, ← BraidedCategory.braiding_naturality]

end

section
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
private theorem extendScalars_map_braiding (f : A →+* B) (M N : ModuleCat.{0} A) :
    (ModuleCat.extendScalars f).map (β_ M N).hom ≫ δ (ModuleCat.extendScalars f) N M =
      δ (ModuleCat.extendScalars f) M N ≫
        (β_ ((ModuleCat.extendScalars f).obj M) ((ModuleCat.extendScalars f).obj N)).hom := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  rfl

end

variable {B : SimplexCategory ⥤ CommRingCat.{0}}

/-- The tensor product uses the original two pullback identifications. -/
@[expose] def stratTensor (X Y : Strat B) : Strat B where
  M := X.M ⊗ Y.M
  fin := by
    have := X.fin
    have := Y.fin
    exact inferInstanceAs (Module.Finite _ (X.M ⊗[B.obj ⦋0⦌] Y.M))
  proj := by
    have := X.proj
    have := Y.proj
    exact inferInstanceAs (Module.Projective _ (X.M ⊗[B.obj ⦋0⦌] Y.M))
  σ := X.σ.tensor Y.σ

/-- The unit is the rank-one module with the canonical edge. -/
@[expose] def stratUnit (B : SimplexCategory ⥤ CommRingCat.{0}) : Strat B where
  M := 𝟙_ _
  fin := inferInstanceAs (Module.Finite (B.obj ⦋0⦌) (B.obj ⦋0⦌))
  proj := inferInstanceAs (Module.Projective (B.obj ⦋0⦌) (B.obj ⦋0⦌))
  σ := Stratification.unit B

local notation "pos(" i ")" => SimplexCategory.const ⦋0⦌ ⦋1⦌ i
local notation "P₁(" A ")" => ModuleCat.extendScalars
  (CommRingCat.Hom.hom (CategoryTheory.Functor.map A (pos(1))))
local notation "P₀(" A ")" => ModuleCat.extendScalars
  (CommRingCat.Hom.hom (CategoryTheory.Functor.map A (pos(0))))

@[expose] def tensorMap {X Y Z W : Strat B} (f : X ⟶ Y) (g : Z ⟶ W) :
    stratTensor X Z ⟶ stratTensor Y W :=
  ⟨f.hom ⊗ₘ g.hom, by
    exact tensorTransport_natural P₁(B) P₀(B) f.hom g.hom X.σ.ε.hom Y.σ.ε.hom
      Z.σ.ε.hom W.σ.ε.hom f.comm g.comm⟩

instance faithfulStratForget : (Strat.forget B).Faithful where
  map_injective h := Strat.Hom.ext h

instance stratMonoidalStruct : MonoidalCategoryStruct (Strat B) where
  tensorObj := stratTensor
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Z := tensorMap f (𝟙 Z)
  tensorHom := tensorMap
  tensorUnit := stratUnit B
  associator X Y Z := Strat.isoMk (α_ X.M Y.M Z.M) (by
    exact tensorTransport_associator P₁(B) P₀(B) (X := X.M) (Y := Y.M) (Z := Z.M)
      X.σ.ε.hom Y.σ.ε.hom Z.σ.ε.hom)
  leftUnitor X := Strat.isoMk (λ_ X.M) (by
    exact tensorTransport_leftUnitor P₁(B) P₀(B) (X := X.M) X.σ.ε.hom)
  rightUnitor X := Strat.isoMk (ρ_ X.M) (by
    exact tensorTransport_rightUnitor P₁(B) P₀(B) (X := X.M) X.σ.ε.hom)

@[expose] def stratForgetData (B : SimplexCategory ⥤ CommRingCat.{0}) :
    Monoidal.InducingFunctorData (Strat.forget B) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; erw [Category.id_comp, Category.comp_id]; rfl
  whiskerRight_eq := by intros; erw [Category.id_comp, Category.comp_id]; rfl
  tensorHom_eq := by intros; erw [Category.id_comp, Category.comp_id]; rfl
  associator_eq := by
    intros
    dsimp [Strat.forget, MonoidalCategoryStruct.tensorObj, stratTensor]
    simp
    rfl
  leftUnitor_eq := by
    intros
    dsimp [Strat.forget, MonoidalCategoryStruct.tensorObj, stratTensor,
      MonoidalCategoryStruct.tensorUnit, stratUnit]
    simp
    rfl
  rightUnitor_eq := by
    intros
    dsimp [Strat.forget, MonoidalCategoryStruct.tensorObj, stratTensor,
      MonoidalCategoryStruct.tensorUnit, stratUnit]
    simp
    rfl

instance stratMonoidal : MonoidalCategory (Strat B) :=
  Monoidal.induced (Strat.forget B) (stratForgetData B)

instance stratForgetMonoidal : (Strat.forget B).Monoidal :=
  Monoidal.fromInducedMonoidal _ (stratForgetData B)

instance stratBraided : BraidedCategory (Strat B) :=
  BraidedCategory.ofFaithful (Strat.forget B)
    (fun X Y => Strat.isoMk (β_ X.M Y.M)
      (by
        exact tensorTransport_braiding P₁(B) P₀(B) (X := X.M) (Y := Y.M) X.σ.ε.hom Y.σ.ε.hom
          (extendScalars_map_braiding _ _ _) (extendScalars_map_braiding _ _ _)))
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

instance stratForgetBraided : (Strat.forget B).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Symmetry on one completed nerve
is induced by symmetry on its vertex modules. -/
instance stratSymmetric : SymmetricCategory (Strat B) :=
  SymmetricCategory.ofFaithful (Strat.forget B)

-- Reflect the braiding along the equivalence, as in Chapter2/Crystals.

open Functor.LaxMonoidal Functor.Monoidal BraidedCategory

@[instance_reducible] def inverseBraided {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    (e : A ≌ B) [e.functor.Braided] : e.inverse.Braided := by
  let := e.inverseMonoidal
  refine { braided := ?_ }
  intro X Y
  apply e.functor.map_injective
  have hn : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
      e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
    e.counitIso.hom.naturality (β_ X Y).hom
  rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (e.counitIso.hom.app (Y ⊗ X)),
    Category.assoc, Category.assoc, hn, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
    ← Category.assoc, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
    Functor.map_braiding]
  simp only [Category.assoc, μ_δ_assoc]
  exact congrArg (fun f => Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X)
    (e.inverse.obj Y) ≫ f) (braiding_naturality (e.counitIso.hom.app X) (e.counitIso.hom.app Y))

/-- Reflect the braiding on the forward functor along the given inverse. -/
@[instance_reducible] def forwardBraided {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    (e : A ≌ B) [b : e.inverse.Braided] : e.functor.Braided :=
  letI : e.symm.functor.Braided := b
  inverseBraided e.symm

/-- The mate construction for the braiding uses the monoidal inverse
of the equivalence, so its unit and counit are monoidal as well. -/
theorem monoidal_of_inverse {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    (e : A ≌ B) [b : e.inverse.Braided] :
    letI : e.functor.Braided := forwardBraided e
    e.IsMonoidal := by
  let _ : e.symm.functor.Braided := b
  let _ := e.symm.inverseMonoidal
  have : e.symm.IsMonoidal := inferInstance
  exact Equivalence.isMonoidal_symm e.symm

-- Compatibility of the two extension factorizations, adapted from the
-- private chart square calculation in Chapter2/Crystals/Stratifications.
section
variable {E F : Type*} [Category* E] [Category* F] [MonoidalCategory E] [MonoidalCategory F]
private theorem tensorTransport_comp {E' E'' : Type*}
    [Category* E'] [Category* E''] [MonoidalCategory E'] [MonoidalCategory E'']
    (P : E ⥤ F) (Q : E' ⥤ F) (S : E'' ⥤ F) [P.Monoidal] [Q.Monoidal] [S.Monoidal]
    {X Y : E} {X' Y' : E'} {X'' Y'' : E''} (x : P.obj X ⟶ Q.obj X') (y : P.obj Y ⟶ Q.obj Y')
    (x' : Q.obj X' ⟶ S.obj X'') (y' : Q.obj Y' ⟶ S.obj Y'') :
    tensorTransport P Q x y ≫ tensorTransport Q S x' y' =
      tensorTransport P S (x ≫ x') (y ≫ y') := by
  simp only [tensorTransport, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    ← tensorHom_comp_tensorHom_assoc]

private theorem tensorTransport_comp3 {E₁ E₂ E₃ : Type*}
    [Category* E₁] [Category* E₂] [Category* E₃]
    [MonoidalCategory E₁] [MonoidalCategory E₂] [MonoidalCategory E₃]
    (P : E ⥤ F) (Q : E₁ ⥤ F) (S : E₂ ⥤ F) (T : E₃ ⥤ F)
    [P.Monoidal] [Q.Monoidal] [S.Monoidal] [T.Monoidal]
    {X Y : E} {X₁ Y₁ : E₁} {X₂ Y₂ : E₂} {X₃ Y₃ : E₃}
    (x : P.obj X ⟶ Q.obj X₁) (y : P.obj Y ⟶ Q.obj Y₁)
    (x' : Q.obj X₁ ⟶ S.obj X₂) (y' : Q.obj Y₁ ⟶ S.obj Y₂)
    (x'' : S.obj X₂ ⟶ T.obj X₃) (y'' : S.obj Y₂ ⟶ T.obj Y₃) :
    tensorTransport P Q x y ≫ tensorTransport Q S x' y' ≫ tensorTransport S T x'' y'' =
      tensorTransport P T (x ≫ x' ≫ x'') (y ≫ y' ≫ y'') := by
  rw [tensorTransport_comp, tensorTransport_comp]

private theorem tensorTransport_id (P : E ⥤ F) [P.Monoidal] (X Y : E) :
    tensorTransport P P (𝟙 (P.obj X)) (𝟙 (P.obj Y)) = 𝟙 _ := by
  simp only [tensorTransport, id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ]

private theorem unitTransport_comp {E' E'' : Type*}
    [Category* E'] [Category* E''] [MonoidalCategory E'] [MonoidalCategory E'']
    (P : E ⥤ F) (Q : E' ⥤ F) (S : E'' ⥤ F) [P.Monoidal] [Q.Monoidal] [S.Monoidal] :
    unitTransport P Q ≫ unitTransport Q S = unitTransport P S := by
  simp only [unitTransport, Category.assoc, Functor.Monoidal.ε_η_assoc]

private theorem unitTransport_comp3 {E₁ E₂ E₃ : Type*}
    [Category* E₁] [Category* E₂] [Category* E₃]
    [MonoidalCategory E₁] [MonoidalCategory E₂] [MonoidalCategory E₃]
    (P : E ⥤ F) (Q : E₁ ⥤ F) (S : E₂ ⥤ F) (T : E₃ ⥤ F)
    [P.Monoidal] [Q.Monoidal] [S.Monoidal] [T.Monoidal] :
    unitTransport P Q ≫ unitTransport Q S ≫ unitTransport S T = unitTransport P T := by
  rw [unitTransport_comp, unitTransport_comp]

private theorem unitTransport_id (P : E ⥤ F) [P.Monoidal] : unitTransport P P = 𝟙 _ := by
  exact Functor.Monoidal.η_ε P

private theorem tensorTransport_inv (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    {X Y : E} (x : P.obj X ≅ Q.obj X) (y : P.obj Y ≅ Q.obj Y)
    (t : P.obj (X ⊗ Y) ≅ Q.obj (X ⊗ Y))
    (h : t.hom = tensorTransport P Q x.hom y.hom) :
    t.inv = tensorTransport Q P x.inv y.inv := by
  apply (cancel_epi t.hom).mp
  rw [t.hom_inv_id, h, tensorTransport_comp, x.hom_inv_id, y.hom_inv_id, tensorTransport_id]

private theorem unitTransport_inv (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    (t : P.obj (𝟙_ E) ≅ Q.obj (𝟙_ E)) (h : t.hom = unitTransport P Q) :
    t.inv = unitTransport Q P := by
  apply (cancel_epi t.hom).mp
  rw [t.hom_inv_id, h, unitTransport_comp, unitTransport_id]

end

section
variable {E F G : Type*} [Category* E] [Category* F] [Category* G]
  [MonoidalCategory E] [MonoidalCategory F] [MonoidalCategory G]

private theorem tensorTransport_map (P Q : E ⥤ F) (H : F ⥤ G)
    [P.Monoidal] [Q.Monoidal] [H.Monoidal] {X Y : E}
    (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y) :
    H.map (tensorTransport P Q x y) =
      tensorTransport (P ⋙ H) (Q ⋙ H) (H.map x) (H.map y) := by
  simp only [tensorTransport, Functor.map_comp, Functor.OplaxMonoidal.comp_δ,
    Functor.LaxMonoidal.comp_μ, Category.assoc, δ_natural_assoc,
    Functor.Monoidal.δ_μ_assoc]

private theorem unitTransport_map (P Q : E ⥤ F) (H : F ⥤ G)
    [P.Monoidal] [Q.Monoidal] [H.Monoidal] :
    H.map (unitTransport P Q) = unitTransport (P ⋙ H) (Q ⋙ H) := by
  simp only [unitTransport, Functor.map_comp, Functor.OplaxMonoidal.comp_η,
    Functor.LaxMonoidal.comp_ε, Category.assoc, Functor.Monoidal.η_ε_assoc]

private theorem tensorTransport_map_tensor (P : E ⥤ F) (Q : F ⥤ G) [P.Monoidal] [Q.Monoidal]
    {X Y : E} {X' Y' : F} (x : P.obj X ⟶ X') (y : P.obj Y ⟶ Y') :
    Q.map (δ P X Y ≫ (x ⊗ₘ y)) =
      tensorTransport (P ⋙ Q) Q (Q.map x) (Q.map y) := by
  simp only [tensorTransport, Functor.OplaxMonoidal.comp_δ, Functor.map_comp,
    Category.assoc, δ_natural_assoc, Functor.Monoidal.δ_μ, Category.comp_id]

private theorem unitTransport_map_unit (P : E ⥤ F) (Q : F ⥤ G) [P.Monoidal] [Q.Monoidal] :
    Q.map (η P) = unitTransport (P ⋙ Q) Q := by
  simp only [unitTransport, Functor.OplaxMonoidal.comp_η, Category.assoc,
    Functor.Monoidal.η_ε, Category.comp_id]

-- For a monoidal natural transformation in the oplax orientation, its tensor component is
-- the transport of the two individual components.
private theorem tensorTransport_of_δ (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    {X Y : E} (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y)
    (t : P.obj (X ⊗ Y) ⟶ Q.obj (X ⊗ Y))
    (h : t ≫ δ Q X Y = δ P X Y ≫ (x ⊗ₘ y)) :
    t = tensorTransport P Q x y := by
  exact (cancel_mono (δ Q X Y)).mp (by
    rw [h, tensorTransport, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id])

private theorem unitTransport_of_η (P Q : E ⥤ F) [P.Monoidal] [Q.Monoidal]
    (t : P.obj (𝟙_ E) ⟶ Q.obj (𝟙_ E)) (h : t ≫ η Q = η P) :
    t = unitTransport P Q := by
  exact (cancel_mono (η Q)).mp (by
    rw [h, unitTransport, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id])

end

section
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]

/-- The canonical comparison for two successive extensions of scalars preserves tensor
products. It suffices to check its effect on the generators `1 ⊗ (m ⊗ n)`. -/
private theorem extendComp_inv_tensor (f : A →+* B) (g : B →+* D)
    (M N : ModuleCat.{0} A) :
    (ModuleCat.extendScalarsComp f g).hom.app (M ⊗ N) ≫
        (ModuleCat.extendScalars g).map (δ (ModuleCat.extendScalars f) M N) ≫
        δ (ModuleCat.extendScalars g) _ _ =
      δ (ModuleCat.extendScalars (g.comp f)) M N ≫
        ((ModuleCat.extendScalarsComp f g).hom.app M ⊗ₘ
         (ModuleCat.extendScalarsComp f g).hom.app N) := by
  let H := ModuleCat.extendScalarsComp f g
  let P := ModuleCat.extendScalars f
  let Q := ModuleCat.extendScalars g
  let S := ModuleCat.extendScalars (g.comp f)
  apply ((ModuleCat.extendRestrictScalarsAdj (g.comp f)).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  change (δ Q (P.obj M) (P.obj N))
      (Q.map (δ P M N) (H.hom.app (M ⊗ N) ((1 : D) ⊗ₜ[A,g.comp f] (m ⊗ₜ[A] n)))) =
    (H.hom.app M ⊗ₘ H.hom.app N)
      (δ S M N ((1 : D) ⊗ₜ[A,g.comp f] (m ⊗ₜ[A] n)))
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul f g (M ⊗ N) (m ⊗ₜ[A] n)
  have hM := ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m
  have hN := ModuleCat.extendScalarsComp_hom_app_one_tmul f g N n
  change H.hom.app _ _ = _ at h hM hN
  let uM : Q.obj (P.obj M) := (1 : D) ⊗ₜ[B,g] (((1 : B) ⊗ₜ[A,f] m) : P.obj M)
  let uN : Q.obj (P.obj N) := (1 : D) ⊗ₜ[B,g] (((1 : B) ⊗ₜ[A,f] n) : P.obj N)
  calc
    _ = δ Q (P.obj M) (P.obj N)
        (Q.map (δ P M N) ((1 : D) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[A,f] (m ⊗ₜ[A] n)))) :=
      congrArg (fun t => δ Q (P.obj M) (P.obj N) (Q.map (δ P M N) t)) h
    _ = uM ⊗ₜ[D] uN := rfl
    _ = (H.hom.app M ((1 : D) ⊗ₜ[A,g.comp f] m)) ⊗ₜ[D]
        (H.hom.app N ((1 : D) ⊗ₜ[A,g.comp f] n)) :=
      congrArg₂ (fun (a : Q.obj (P.obj M)) (b : Q.obj (P.obj N)) => a ⊗ₜ[D] b) hM.symm hN.symm
    _ = _ := rfl

/-- The same base-change comparison preserves the tensor unit. -/
private theorem extendComp_inv_unit (f : A →+* B) (g : B →+* D) :
    (ModuleCat.extendScalarsComp f g).hom.app (𝟙_ (ModuleCat.{0} A)) ≫
        (ModuleCat.extendScalars g).map (η (ModuleCat.extendScalars f)) ≫
        η (ModuleCat.extendScalars g) =
      η (ModuleCat.extendScalars (g.comp f)) := by
  let H := ModuleCat.extendScalarsComp f g
  let P := ModuleCat.extendScalars f
  let Q := ModuleCat.extendScalars g
  let S := ModuleCat.extendScalars (g.comp f)
  apply ModuleCat.ExtendScalars.hom_ext
  intro a
  change η Q (Q.map (η P) (H.hom.app _ ((1 : D) ⊗ₜ[A,g.comp f] a))) =
    η S ((1 : D) ⊗ₜ[A,g.comp f] a)
  have h := ModuleCat.extendScalarsComp_hom_app_one_tmul f g (𝟙_ (ModuleCat.{0} A)) a
  calc
    _ = η Q (Q.map (η P) ((1 : D) ⊗ₜ[B,g] ((1 : B) ⊗ₜ[A,f] a))) :=
      congrArg (fun t => η Q (Q.map (η P) t)) h
    _ = g (f a * 1) * 1 := rfl
    _ = (g.comp f) a * 1 := by simp only [mul_one, RingHom.comp_apply]
    _ = _ := rfl

end

section
variable {A B D : CommRingCat.{0}}

private theorem pullComp_inv_tensor (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)
    (hk : f ≫ g = k) (M N : ModuleCat.{0} A) :
    (pullComp f g k hk (M ⊗ N)).inv =
      tensorTransport (ModuleCat.extendScalars k.hom)
        (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom)
        (pullComp f g k hk M).inv (pullComp f g k hk N).inv := by
  subst k
  refine tensorTransport_of_δ (ModuleCat.extendScalars (f ≫ g).hom)
    (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom) (X := M) (Y := N)
    _ _ _ ?_
  simp only [pullComp, Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.id_comp,
    Iso.symm_inv, Functor.OplaxMonoidal.comp_δ, CategoryTheory.Iso.app_hom]
  exact extendComp_inv_tensor f.hom g.hom M N

private theorem pullComp_hom_tensor (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)
    (hk : f ≫ g = k) (M N : ModuleCat.{0} A) :
    (pullComp f g k hk (M ⊗ N)).hom =
      tensorTransport (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom)
        (ModuleCat.extendScalars k.hom)
        (pullComp f g k hk M).hom (pullComp f g k hk N).hom :=
  tensorTransport_inv (ModuleCat.extendScalars k.hom)
    (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom) (X := M) (Y := N)
    (pullComp f g k hk M).symm (pullComp f g k hk N).symm
    (pullComp f g k hk (M ⊗ N)).symm (pullComp_inv_tensor f g k hk M N)

private theorem pullComp_inv_unit (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)
    (hk : f ≫ g = k) :
    (pullComp f g k hk (𝟙_ (ModuleCat.{0} A))).inv =
      unitTransport (ModuleCat.extendScalars k.hom)
        (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom) := by
  subst k
  refine unitTransport_of_η (ModuleCat.extendScalars (f ≫ g).hom)
    (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom) _ ?_
  simp only [pullComp, Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.id_comp,
    Iso.symm_inv, Functor.OplaxMonoidal.comp_η, CategoryTheory.Iso.app_hom]
  exact extendComp_inv_unit f.hom g.hom

private theorem pullComp_hom_unit (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)
    (hk : f ≫ g = k) :
    (pullComp f g k hk (𝟙_ (ModuleCat.{0} A))).hom =
      unitTransport (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom)
        (ModuleCat.extendScalars k.hom) :=
  unitTransport_inv (ModuleCat.extendScalars k.hom)
    (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom) (pullComp f g k hk (𝟙_ (ModuleCat.{0} A))).symm
    (pullComp_inv_unit f g k hk)

end

section
variable {B : SimplexCategory ⥤ CommRingCat.{0}} {M N : ModuleCat.{0} (B.obj ⦋0⦌)}
/-- Extension of scalars along one position, considered as a monoidal functor. -/
private abbrev pullFunctor (B : SimplexCategory ⥤ CommRingCat.{0}) {n : ℕ}
    (i : Fin (n + 1)) : ModuleCat.{0} (B.obj ⦋0⦌) ⥤ ModuleCat.{0} (B.obj ⦋n⦌) :=
  ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom

private theorem stratTensorEps_hom {εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}
    {εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N} :
    (stratTensorEps εM εN).hom =
      tensorTransport (pullFunctor B (1 : Fin 2)) (pullFunctor B (0 : Fin 2)) εM.hom εN.hom :=
  rfl

private theorem stratUnitEps_hom :
    (stratUnitEps B).hom =
      unitTransport (pullFunctor B (1 : Fin 2)) (pullFunctor B (0 : Fin 2)) := rfl

end
section
variable {E : Type*} [Category* E] {A B D F : E}

private theorem comp3_congr {a a' : A ⟶ B} {b b' : B ⟶ D} {c c' : D ⟶ F}
    (ha : a = a') (hb : b = b') (hc : c = c') : a ≫ b ≫ c = a' ≫ b' ≫ c' := by
  rw [ha, hb, hc]

end
section
variable {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)

/-- The chart square compares two factorizations of one ring map, so both
comparisons are given by the canonical isomorphisms for successive base changes. -/
private theorem pullSwap_eq {n : ℕ} (i : Fin (n + 1)) (M : ModuleCat.{0} (B'.obj ⦋0⦌)) :
    pullSwap α (M' := M) i =
      pullComp (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) (α.app ⦋n⦌)
        (α.app ⦋0⦌ ≫ B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
        (α.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) M ≪≫
      (pullComp (α.app ⦋0⦌) (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
        (α.app ⦋0⦌ ≫ B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) rfl M).symm := by
  simp only [pullSwap, pullComp, eqToIso_refl, Iso.trans_refl, Iso.trans_assoc]
  rfl

private theorem pullSwap_hom_tensor {n : ℕ} (i : Fin (n + 1)) (M N : ModuleCat.{0} (B'.obj ⦋0⦌)) :
    (pullSwap α (M' := M ⊗ N) i).hom =
      tensorTransport (pullFunctor B' i ⋙ ModuleCat.extendScalars (α.app ⦋n⦌).hom)
        (ModuleCat.extendScalars (α.app ⦋0⦌).hom ⋙ pullFunctor B i)
        (pullSwap α (M' := M) i).hom (pullSwap α (M' := N) i).hom := by
  simp only [pullSwap_eq, Iso.trans_hom, Iso.symm_hom, pullComp_hom_tensor, pullComp_inv_tensor]
  exact tensorTransport_comp (pullFunctor B' i ⋙ ModuleCat.extendScalars (α.app ⦋n⦌).hom)
    (ModuleCat.extendScalars (α.app ⦋0⦌ ≫ B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom)
    (ModuleCat.extendScalars (α.app ⦋0⦌).hom ⋙ pullFunctor B i) (X := M) (Y := N) _ _ _ _

private theorem pullSwap_hom_unit {n : ℕ} (i : Fin (n + 1)) :
    (pullSwap α (M' := 𝟙_ (ModuleCat.{0} (B'.obj ⦋0⦌))) i).hom =
      unitTransport (pullFunctor B' i ⋙ ModuleCat.extendScalars (α.app ⦋n⦌).hom)
        (ModuleCat.extendScalars (α.app ⦋0⦌).hom ⋙ pullFunctor B i) := by
  simp only [pullSwap_eq, Iso.trans_hom, Iso.symm_hom, pullComp_hom_unit, pullComp_inv_unit]
  exact unitTransport_comp (pullFunctor B' i ⋙ ModuleCat.extendScalars (α.app ⦋n⦌).hom)
    (ModuleCat.extendScalars (α.app ⦋0⦌ ≫ B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom)
    (ModuleCat.extendScalars (α.app ⦋0⦌).hom ⋙ pullFunctor B i)

/-- Tensor products preserve a commuting chart square. -/
private theorem pullSwap_tensor_square {M' N' : ModuleCat.{0} (B'.obj ⦋0⦌)}
    {M N : ModuleCat.{0} (B.obj ⦋0⦌)}
    (a : (ModuleCat.extendScalars (α.app ⦋0⦌).hom).obj M' ⟶ M)
    (b : (ModuleCat.extendScalars (α.app ⦋0⦌).hom).obj N' ⟶ N)
    (t : (ModuleCat.extendScalars (α.app ⦋0⦌).hom).obj (M' ⊗ N') ⟶ M ⊗ N)
    (ht : t = δ (ModuleCat.extendScalars (α.app ⦋0⦌).hom) M' N' ≫ (a ⊗ₘ b))
    (eM' : pull B' (1 : Fin 2) M' ≅ pull B' (0 : Fin 2) M')
    (eN' : pull B' (1 : Fin 2) N' ≅ pull B' (0 : Fin 2) N')
    (eM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M)
    (eN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N)
    (hM : (pullSwap α (M' := M') 1).hom ≫ pullMap (B := B) 1 a ≫ eM.hom =
      (ModuleCat.extendScalars (α.app ⦋1⦌).hom).map eM'.hom ≫
        (pullSwap α (M' := M') 0).hom ≫ pullMap (B := B) 0 a)
    (hN : (pullSwap α (M' := N') 1).hom ≫ pullMap (B := B) 1 b ≫ eN.hom =
      (ModuleCat.extendScalars (α.app ⦋1⦌).hom).map eN'.hom ≫
        (pullSwap α (M' := N') 0).hom ≫ pullMap (B := B) 0 b) :
    (pullSwap α (M' := M' ⊗ N') 1).hom ≫
        pullMap (B := B) 1 t ≫
          (stratTensorEps eM eN).hom =
      (ModuleCat.extendScalars (α.app ⦋1⦌).hom).map (stratTensorEps eM' eN').hom ≫
        (pullSwap α (M' := M' ⊗ N') 0).hom ≫
          pullMap (B := B) 0 t := by
  let H₀ := ModuleCat.extendScalars (α.app ⦋0⦌).hom
  let H₁ := ModuleCat.extendScalars (α.app ⦋1⦌).hom
  let P₁ := pullFunctor B' (1 : Fin 2)
  let P₀ := pullFunctor B' (0 : Fin 2)
  let Q₁ := pullFunctor B (1 : Fin 2)
  let Q₀ := pullFunctor B (0 : Fin 2)
  have hl := tensorTransport_comp3 (P₁ ⋙ H₁) (H₀ ⋙ Q₁) Q₁ Q₀
    (X := M') (Y := N') (X₁ := M') (Y₁ := N') (X₂ := M) (Y₂ := N) (X₃ := M) (Y₃ := N)
    (pullSwap α (M' := M') 1).hom (pullSwap α (M' := N') 1).hom
    (Q₁.map a) (Q₁.map b) eM.hom eN.hom
  have hr := tensorTransport_comp3 (P₁ ⋙ H₁) (P₀ ⋙ H₁) (H₀ ⋙ Q₀) Q₀
    (X := M') (Y := N') (X₁ := M') (Y₁ := N') (X₂ := M') (Y₂ := N') (X₃ := M) (Y₃ := N)
    (H₁.map eM'.hom) (H₁.map eN'.hom)
    (pullSwap α (M' := M') 0).hom (pullSwap α (M' := N') 0).hom (Q₀.map a) (Q₀.map b)
  have hmid := congrArg₂
    (fun (p : (P₁ ⋙ H₁).obj M' ⟶ Q₀.obj M) (q : (P₁ ⋙ H₁).obj N' ⟶ Q₀.obj N) =>
      tensorTransport (P₁ ⋙ H₁) Q₀ (X := M') (Y := N') (X' := M) (Y' := N) p q)
    hM hN
  have left := comp3_congr (pullSwap_hom_tensor α (1 : Fin 2) M' N')
    ((congrArg Q₁.map ht).trans
      (tensorTransport_map_tensor H₀ Q₁ (X := M') (Y := N') (X' := M) (Y' := N) a b))
    (stratTensorEps_hom (εM := eM) (εN := eN))
  have right := comp3_congr (tensorTransport_map P₁ P₀ H₁ (X := M') (Y := N') eM'.hom eN'.hom)
    (pullSwap_hom_tensor α (0 : Fin 2) M' N')
    ((congrArg Q₀.map ht).trans
      (tensorTransport_map_tensor H₀ Q₀ (X := M') (Y := N') (X' := M) (Y' := N) a b))
  exact left.trans (hl.trans (hmid.trans (hr.symm.trans right.symm)))

private theorem pullSwap_unit_square
    (t : (ModuleCat.extendScalars (α.app ⦋0⦌).hom).obj (𝟙_ (ModuleCat.{0} (B'.obj ⦋0⦌))) ⟶
      𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌)))
    (ht : t = η (ModuleCat.extendScalars (α.app ⦋0⦌).hom)) :
    (pullSwap α (M' := 𝟙_ (ModuleCat.{0} (B'.obj ⦋0⦌))) 1).hom ≫
      pullMap (B := B) 1 t ≫ (stratUnitEps B).hom =
    (ModuleCat.extendScalars (α.app ⦋1⦌).hom).map (stratUnitEps B').hom ≫
      (pullSwap α (M' := 𝟙_ (ModuleCat.{0} (B'.obj ⦋0⦌))) 0).hom ≫
        pullMap (B := B) 0 t := by
  let H₀ := ModuleCat.extendScalars (α.app ⦋0⦌).hom
  let H₁ := ModuleCat.extendScalars (α.app ⦋1⦌).hom
  let P₁ := pullFunctor B' (1 : Fin 2)
  let P₀ := pullFunctor B' (0 : Fin 2)
  let Q₁ := pullFunctor B (1 : Fin 2)
  let Q₀ := pullFunctor B (0 : Fin 2)
  have left := comp3_congr (pullSwap_hom_unit α (1 : Fin 2))
    ((congrArg Q₁.map ht).trans (unitTransport_map_unit H₀ Q₁)) (stratUnitEps_hom (B := B))
  have right := comp3_congr (unitTransport_map P₁ P₀ H₁)
    (pullSwap_hom_unit α (0 : Fin 2)) ((congrArg Q₀.map ht).trans (unitTransport_map_unit H₀ Q₀))
  exact left.trans ((unitTransport_comp3 (P₁ ⋙ H₁) (H₀ ⋙ Q₁) Q₁ Q₀).trans
    ((unitTransport_comp3 (P₁ ⋙ H₁) (P₀ ⋙ H₁) (H₀ ⋙ Q₀) Q₀).symm.trans right.symm))

local notation "H₀" => ModuleCat.extendScalars (CommRingCat.Hom.hom (NatTrans.app α ⦋0⦌))
local notation "H₁" => ModuleCat.extendScalars (CommRingCat.Hom.hom (NatTrans.app α ⦋1⦌))

private theorem swap_edge (X : Strat B') :
    (pullSwap α (M' := X.M) 1).hom ≫ pullMap (B := B) 1 (𝟙 ((H₀).obj X.M)) ≫ (bcEdge α X).hom =
      (H₁).map X.σ.ε.hom ≫ (pullSwap α (M' := X.M) 0).hom ≫ pullMap (B := B) 0 (𝟙 ((H₀).obj X.M)) := by
  have he (i : Fin 2) : pullMap (B := B) i (𝟙 ((H₀).obj X.M)) = 𝟙 _ :=
    (ModuleCat.extendScalars (B.map (pos(i))).hom).map_id _
  rw [he, he, Category.id_comp, Category.comp_id]
  exact (pullSwap α (M' := X.M) (1 : Fin 2)).hom_inv_id_assoc _

private theorem commute {X : Strat B'} {Y : Strat B} (t : (H₀).obj X.M ⟶ Y.M)
    (e : (pullSwap α (M' := X.M) 1).hom ≫ pullMap (B := B) 1 t ≫ Y.σ.ε.hom =
      (H₁).map X.σ.ε.hom ≫ (pullSwap α (M' := X.M) 0).hom ≫ pullMap (B := B) 0 t) :
    pullMap (B := B) 1 t ≫ Y.σ.ε.hom = (bcEdge α X).hom ≫ pullMap (B := B) 0 t := by
  apply (cancel_epi (pullSwap α (M' := X.M) 1).hom).mp
  simp only [e, bcEdge, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- Pullback respects the tensor on the actual normalized edges. -/
@[expose] def bcTensor (X Y : Strat B') :
    (bc α).obj (X ⊗ Y) ≅ (bc α).obj X ⊗ (bc α).obj Y :=
  Strat.isoMk (Functor.Monoidal.μIso H₀ X.M Y.M).symm (by
    apply commute α (X := X ⊗ Y) (Y := (bc α).obj X ⊗ (bc α).obj Y)
    exact pullSwap_tensor_square α (𝟙 _) (𝟙 _) (δ H₀ X.M Y.M)
      (by rw [id_tensorHom_id, Category.comp_id]) X.σ.ε Y.σ.ε (bcEdge α X) (bcEdge α Y)
      (swap_edge α X) (swap_edge α Y))

/-- Pullback of the unit carries the canonical unit edge. -/
@[expose] def bcUnit : (bc α).obj (𝟙_ _) ≅ 𝟙_ _ :=
  Strat.isoMk (Functor.Monoidal.εIso H₀).symm (by
    exact commute α (X := 𝟙_ _) (Y := 𝟙_ _) _ (pullSwap_unit_square α _ rfl))

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Scalar extension is strong
monoidal with exactly the scalar-extension unit and tensor constraints. -/
instance bcMonoidal : (bc α).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := (bcUnit α).symm
    μIso X Y := (bcTensor α X Y).symm
    μIso_hom_natural_left f X := Strat.Hom.ext (μ_natural_left H₀ f.hom X.M)
    μIso_hom_natural_right X f := Strat.Hom.ext (μ_natural_right H₀ X.M f.hom)
    associativity X Y Z := Strat.Hom.ext (Functor.LaxMonoidal.associativity H₀ X.M Y.M Z.M)
    left_unitality X := Strat.Hom.ext (Functor.LaxMonoidal.left_unitality H₀ X.M)
    right_unitality X := Strat.Hom.ext (Functor.LaxMonoidal.right_unitality H₀ X.M) }

instance bcBraided : (bc α).Braided where
  braided X Y := by
    apply Strat.Hom.ext
    apply (cancel_mono (δ H₀ Y.M X.M)).mp
    change (μ H₀ X.M Y.M ≫ (H₀).map (β_ X.M Y.M).hom) ≫ _ =
      ((β_ ((H₀).obj X.M) ((H₀).obj Y.M)).hom ≫ μ H₀ Y.M X.M) ≫ _
    rw [Category.assoc, extendScalars_map_braiding, μ_δ_assoc,
      Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

end
end Masullo.Complete.Crystals.FrameChange
