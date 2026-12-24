module

public import Masullo.PartI.Chapter2.Crystals.Charts
public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Masullo.PartI.Chapter2.Crystals.Stratifications_Imports

/-! Stratification data of §I.2.2.1: modules `M_c` over the chart rings in degree zero, with
an isomorphism `ε₀₁ : p₁^* M_c → p₀^* M_c` over the first diagonal, normalized and satisfying
the cocycle condition over the second diagonal, compatible with the chart arrows. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory SimplexCategory Masullo.ADII.Site Masullo.ADII.Affine
open scoped Simplicial

variable {C : Type} [SmallCategory C]

section Pull

variable {A B D : CommRingCat.{0}}

/-- Base change along a composite of ring maps is the iterated base change. -/
@[expose] def pullComp (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (hk : f ≫ g = k)
    (M : ModuleCat.{0} A) :
    (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M) ≅
      (ModuleCat.extendScalars k.hom).obj M :=
  ((ModuleCat.extendScalarsComp f.hom g.hom).app M).symm ≪≫
    eqToIso (by subst hk; rfl)

end Pull

section MonoidalCoherence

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

private theorem tensorTransport_conjugation (P Q : E ⥤ F) (H : F ⥤ G)
    (U V : E ⥤ G) [P.Monoidal] [Q.Monoidal] [H.Monoidal] [U.Monoidal] [V.Monoidal]
    {X Y : E} (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y)
    (a : U.obj X ⟶ (P ⋙ H).obj X) (a' : U.obj Y ⟶ (P ⋙ H).obj Y)
    (b : (Q ⋙ H).obj X ⟶ V.obj X) (b' : (Q ⋙ H).obj Y ⟶ V.obj Y) :
    tensorTransport U (P ⋙ H) a a' ≫ H.map (tensorTransport P Q x y) ≫
        tensorTransport (Q ⋙ H) V b b' =
      tensorTransport U V (a ≫ H.map x ≫ b) (a' ≫ H.map y ≫ b') := by
  rw [tensorTransport_map, tensorTransport_comp, tensorTransport_comp]

private theorem unitTransport_map (P Q : E ⥤ F) (H : F ⥤ G)
    [P.Monoidal] [Q.Monoidal] [H.Monoidal] :
    H.map (unitTransport P Q) = unitTransport (P ⋙ H) (Q ⋙ H) := by
  simp only [unitTransport, Functor.map_comp, Functor.OplaxMonoidal.comp_η,
    Functor.LaxMonoidal.comp_ε, Category.assoc, Functor.Monoidal.η_ε_assoc]

private theorem unitTransport_conjugation (P Q : E ⥤ F) (H : F ⥤ G)
    (U V : E ⥤ G) [P.Monoidal] [Q.Monoidal] [H.Monoidal] [U.Monoidal] [V.Monoidal] :
    unitTransport U (P ⋙ H) ≫ H.map (unitTransport P Q) ≫ unitTransport (Q ⋙ H) V =
      unitTransport U V := by
  rw [unitTransport_map, unitTransport_comp, unitTransport_comp]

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
variable {A B : Type} [CommRing A] [CommRing B]

private theorem extendScalars_map_braiding (f : A →+* B) (M N : ModuleCat.{0} A) :
    (ModuleCat.extendScalars f).map (β_ M N).hom ≫ δ (ModuleCat.extendScalars f) N M =
      δ (ModuleCat.extendScalars f) M N ≫
        (β_ ((ModuleCat.extendScalars f).obj M) ((ModuleCat.extendScalars f).obj N)).hom := by
  apply ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  rfl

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

end MonoidalCoherence

section Cosimplicial

variable (B : SimplexCategory ⥤ CommRingCat.{0})

/-- The pullback `p_i^* M` of a module over `B^0` along the position `i` of `[0] → [n]`. -/
@[expose] def pull {n : ℕ} (i : Fin (n + 1)) (M : ModuleCat.{0} (B.obj ⦋0⦌)) :
    ModuleCat.{0} (B.obj ⦋n⦌) :=
  (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).obj M

/-- Pulling `p_i^* M` back along `θ : [m] → [n]` gives `p_{θ(i)}^* M`. -/
@[expose] def pullTrans {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) (M : ModuleCat.{0} (B.obj ⦋0⦌)) :
    (ModuleCat.extendScalars (B.map θ).hom).obj (pull B i M) ≅ pull B (θ.toOrderHom i) M :=
  pullComp (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) (B.map θ)
    (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))) (by rw [← B.map_comp]; rfl) M

/-- Equal positions give equal pullbacks. -/
@[expose] def pullCongr {n : ℕ} {i j : Fin (n + 1)} (h : i = j) (M : ModuleCat.{0} (B.obj ⦋0⦌)) :
    pull B i M ≅ pull B j M := eqToIso (by rw [h])

/-- The pullback along the unique position of `[0] → [0]` is the identity. -/
@[expose] def pullZero (M : ModuleCat.{0} (B.obj ⦋0⦌)) : pull B (0 : Fin 1) M ≅ M :=
  eqToIso (by
    show (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom).obj M = _
    rw [SimplexCategory.const_eq_id, B.map_id]
    rfl) ≪≫ (ModuleCat.extendScalarsId _).app M

end Cosimplicial

section Strat

variable (B : SimplexCategory ⥤ CommRingCat.{0}) {M : ModuleCat.{0} (B.obj ⦋0⦌)}

/-- The isomorphism `ε` pulled back along `θ : [1] → [2]`, as an isomorphism between the
pullbacks of `M` along the positions `θ(1)` and `θ(0)` of the second diagonal. -/
@[expose] def stratAlong (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) (θ : ⦋1⦌ ⟶ ⦋2⦌) :
    pull B (θ.toOrderHom 1) M ≅ pull B (θ.toOrderHom 0) M :=
  (pullTrans B θ 1 M).symm ≪≫ (ModuleCat.extendScalars (B.map θ).hom).mapIso ε ≪≫
    pullTrans B θ 0 M

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The pullback `ε_{01}` over `B^2`, along the
positions `0, 1` of `[2]`. -/
@[expose] def stratEps01 (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    pull B (1 : Fin 3) M ≅ pull B (0 : Fin 3) M :=
  pullCongr B (by decide : (1 : Fin 3) = (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1) M ≪≫
    stratAlong B ε (SimplexCategory.δ (2 : Fin 3)) ≪≫
    pullCongr B (by decide : (SimplexCategory.δ (2 : Fin 3)).toOrderHom 0 = 0) M

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The pullback `ε_{12}` over `B^2`, along the
positions `1, 2` of `[2]`. -/
@[expose] def stratEps12 (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    pull B (2 : Fin 3) M ≅ pull B (1 : Fin 3) M :=
  pullCongr B (by decide : (2 : Fin 3) = (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1) M ≪≫
    stratAlong B ε (SimplexCategory.δ (0 : Fin 3)) ≪≫
    pullCongr B (by decide : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 1) M

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The pullback `ε_{02}` over `B^2`, along the
positions `0, 2` of `[2]`. -/
@[expose] def stratEps02 (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    pull B (2 : Fin 3) M ≅ pull B (0 : Fin 3) M :=
  pullCongr B (by decide : (2 : Fin 3) = (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1) M ≪≫
    stratAlong B ε (SimplexCategory.δ (1 : Fin 3)) ≪≫
    pullCongr B (by decide : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0) M

/-- Paper: Complete Proposition I.2.2.1.1 (i), p. 57. The pullback of `ε₀₁` by the
codegeneracy `[1] → [0]` is the identity. -/
@[expose] def StratNormalized (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) : Prop :=
  (pullTrans B (SimplexCategory.σ (0 : Fin 1)) 1 M).inv ≫
      (ModuleCat.extendScalars (B.map (SimplexCategory.σ (0 : Fin 1))).hom).map ε.hom ≫
      (pullTrans B (SimplexCategory.σ (0 : Fin 1)) 0 M).hom =
    (pullCongr B ((by decide : ∀ a b : Fin (0 + 1), a = b) _ _) M).hom

/-- Paper: Complete Proposition I.2.2.1.1 (i), p. 57. Over `B^2` the three pullbacks satisfy
`ε₀₁ ε₁₂ = ε₀₂`. -/
@[expose] def StratCocycle (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) : Prop :=
  (stratEps12 B ε).hom ≫ (stratEps01 B ε).hom = (stratEps02 B ε).hom

variable (M) in
/-- Paper: Complete Proposition I.2.2.1.1 (i), p. 57. A stratification of a module `M` over
`B^0` (for a cosimplicial ring `B`): an isomorphism `ε₀₁ : p₁^* M → p₀^* M` over `B^1`, whose
pullback by the codegeneracy `[1] → [0]` is the identity, and with
`ε₀₁ ε₁₂ = ε₀₂` over `B^2`. -/
structure Stratification where
  ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M
  normalized : StratNormalized B ε
  cocycle : StratCocycle B ε

end Strat

section Naturality

variable {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)

/-- Base change along a map of cosimplicial rings `α : B' → B` commutes with the pullbacks
along the positions of `[n]`. -/
@[expose] def pullSwap {M' : ModuleCat.{0} (B'.obj ⦋0⦌)} {n : ℕ} (i : Fin (n + 1)) :
    (ModuleCat.extendScalars (α.app ⦋n⦌).hom).obj (pull B' i M') ≅
      pull B i ((ModuleCat.extendScalars (α.app ⦋0⦌).hom).obj M') :=
  pullComp (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) (α.app ⦋n⦌)
      (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ α.app ⦋n⦌) rfl M' ≪≫
    eqToIso (by rw [α.naturality]) ≪≫
    (pullComp (α.app ⦋0⦌) (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
      (α.app ⦋0⦌ ≫ B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) rfl M').symm

/-- The functor `p_i^*` applied to an isomorphism of modules over `B^0`. -/
@[expose] def pullMapIso {M N : ModuleCat.{0} (B.obj ⦋0⦌)} {n : ℕ} (i : Fin (n + 1)) (τ : M ≅ N) :
    pull B i M ≅ pull B i N :=
  (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).mapIso τ

/-- The functor `p_i^*` applied to a morphism of modules over `B^0`. -/
@[expose] def pullMap {M N : ModuleCat.{0} (B.obj ⦋0⦌)} {n : ℕ} (i : Fin (n + 1)) (φ : M ⟶ N) :
    pull B i M ⟶ pull B i N :=
  (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).map φ

end Naturality

section Cartesian

variable {D : Type*} [Category* D] {B : Dᵒᵖ ⥤ CommRingCat.{0}} {M : PresheafOfModulesOfCommRing.{0} B}

/-- Paper: Complete Proposition I.2.2.1.1 (ii), p. 57. For a Cartesian module the base-change
map along an arrow is an isomorphism `B_{c'} ⊗_{B_c} M_c ≅ M_{c'}`. -/
@[expose] def cartIso (hM : Cartesian B M) {X Z : Dᵒᵖ} (f : X ⟶ Z) :
    (ModuleCat.extendScalars (B.map f).hom).obj (M.obj X) ≅ M.obj Z :=
  @asIso _ _ _ _ _ (hM f)

end Cartesian

section Systems

variable (R : C ⥤ smoothRings.FullSubcategory)

variable {R} in
/-- Paper: Complete Proposition I.2.2.1.1 (ii), p. 57. The base change isomorphisms along arrows
of charts respect the isomorphisms `ε₀₁` on the first diagonal. -/
@[expose] def StratNatural (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (cart : finiteCartesian (chartRings0 R) M)
    (strat : ∀ c : Chart R, Stratification (cosimp R c) (M.obj (Opposite.op c))) : Prop :=
  ∀ {c c' : Chart R} (f : c ⟶ c'),
    (pullSwap (cosimpMap R f) (M' := M.obj (Opposite.op c')) 1 ≪≫
      pullMapIso (B := cosimp R c) 1 (cartIso cart.1 f.op) ≪≫ (strat c).ε).hom =
    ((ModuleCat.extendScalars ((cosimpMap R f).app ⦋1⦌).hom).mapIso (strat c').ε ≪≫
      pullSwap (cosimpMap R f) (M' := M.obj (Opposite.op c')) 0 ≪≫
      pullMapIso (B := cosimp R c) 0 (cartIso cart.1 f.op)).hom

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The data (i)–(ii) of the proposition:
for every chart `c`, a finite projective `B^0_c`-module `M_c` with an isomorphism
`ε₀₁ : p₁^*M_c → p₀^*M_c` over `B^1_c` (normalized, and satisfying the cocycle condition
over `B^2_c`); for every arrow `c ⟶ c'` of charts (a change of étale chart, a substitution of
generators, or a reduction of precision) an isomorphism `B^0_{c'} ⊗_{B^0_c} M_c ≅ M_{c'}` (in
the direction of ring maps), satisfying the identity and composition laws and respecting the
isomorphisms `ε₀₁` on the first diagonal.

The modules with their base change maps and the identity and composition laws are a finite
projective Cartesian presheaf of modules `M` over the degree zero rings `B^0_c`. -/
structure Stratified where
  M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)
  cart : finiteCartesian (chartRings0 R) M
  strat : ∀ c : Chart R, Stratification (cosimp R c) (M.obj (Opposite.op c))
  natural : StratNatural M cart strat

variable {R}

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. "Morphisms commute with all the indicated
isomorphisms": a morphism of the underlying presheaves of modules commuting with the
isomorphisms `ε₀₁` of every chart. -/
@[ext] structure Stratified.Hom (X Y : Stratified R) where
  hom : X.M ⟶ Y.M
  comm : ∀ c : Chart R,
    pullMap (B := cosimp R c) 1 (hom.app (Opposite.op c)) ≫ (Y.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (hom.app (Opposite.op c))

section

/-- The two pullback functors on the degree zero presheaves at a chart. -/
private def chartPull (c : Chart R) (i : Fin 2) :
    PresheafOfModulesOfCommRing.{0} (chartRings0 R) ⥤ ModuleCat.{0} ((cosimp R c).obj ⦋1⦌) :=
  (show PresheafOfModulesOfCommRing.{0} (chartRings0 R) ⥤
      ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) from
    PresheafOfModules.evaluation (chartRings0 R ⋙ forget₂ _ _) (Opposite.op c)) ⋙
      ModuleCat.extendScalars ((cosimp R c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom

end

section
variable {E F : Type*} [Category* E] [Category* F]

private theorem map_comm_id (P Q : E ⥤ F) (X : E) (x : P.obj X ⟶ Q.obj X) :
    P.map (𝟙 X) ≫ x = x ≫ Q.map (𝟙 X) := by
  rw [P.map_id, Q.map_id, Category.id_comp, Category.comp_id]

private theorem map_comm_comp (P Q : E ⥤ F) {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y) (z : P.obj Z ⟶ Q.obj Z)
    (hf : P.map f ≫ y = x ≫ Q.map f) (hg : P.map g ≫ z = y ≫ Q.map g) :
    P.map (f ≫ g) ≫ z = x ≫ Q.map (f ≫ g) := by
  rw [P.map_comp, Q.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

private theorem map_comm_inv (P Q : E ⥤ F) {X Y : E} (e : X ≅ Y)
    (x : P.obj X ⟶ Q.obj X) (y : P.obj Y ⟶ Q.obj Y)
    (h : P.map e.hom ≫ y = x ≫ Q.map e.hom) :
    P.map e.inv ≫ x = y ≫ Q.map e.inv := by
  have h₀ := (Q.mapIso e).hom_inv_id
  have h₁ := (P.mapIso e).inv_hom_id
  change Q.map e.hom ≫ Q.map e.inv = 𝟙 _ at h₀
  change P.map e.inv ≫ P.map e.hom = 𝟙 _ at h₁
  calc
    _ = P.map e.inv ≫ (x ≫ Q.map e.hom) ≫ Q.map e.inv := by
      simp only [Category.assoc, h₀, Category.comp_id]
    _ = _ := by rw [← h, ← Category.assoc, ← Category.assoc, h₁, Category.id_comp]

end

theorem Stratified.comm_id (X : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((𝟙 X.M : X.M ⟶ X.M).app (Opposite.op c)) ≫ (X.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 ((𝟙 X.M : X.M ⟶ X.M).app (Opposite.op c)) := by
  exact map_comm_id (chartPull c 1) (chartPull c 0) X.M (X.strat c).ε.hom

theorem Stratified.comm_comp {X Y Z : Stratified R} (f : Stratified.Hom X Y) (g : Stratified.Hom Y Z)
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((f.hom ≫ g.hom).app (Opposite.op c)) ≫ (Z.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 ((f.hom ≫ g.hom).app (Opposite.op c)) := by
  exact map_comm_comp (chartPull c 1) (chartPull c 0) f.hom g.hom
    (X.strat c).ε.hom (Y.strat c).ε.hom (Z.strat c).ε.hom (f.comm c) (g.comm c)

instance instCategoryStratified : Category (Stratified R) where
  Hom := Stratified.Hom
  id X := ⟨𝟙 X.M, Stratified.comm_id X⟩
  comp f g := ⟨f.hom ≫ g.hom, Stratified.comm_comp f g⟩
  id_comp f := Stratified.Hom.ext (Category.id_comp f.hom)
  comp_id f := Stratified.Hom.ext (Category.comp_id f.hom)
  assoc f g h := Stratified.Hom.ext (Category.assoc f.hom g.hom h.hom)

theorem Stratified.comp_hom {X Y Z : Stratified R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl

theorem Stratified.id_hom (X : Stratified R) : (𝟙 X : X ⟶ X).hom = 𝟙 X.M := by rfl

section Monoidal

open MonoidalCategory

variable (B : SimplexCategory ⥤ CommRingCat.{0})

/-- Base change is monoidal: `p_i^*(M ⊗ N) ≅ p_i^*M ⊗ p_i^*N`. -/
@[expose] def pullTensor (M N : ModuleCat.{0} (B.obj ⦋0⦌)) {n : ℕ} (i : Fin (n + 1)) :
    pull B i (M ⊗ N) ≅ pull B i M ⊗ pull B i N :=
  (Functor.Monoidal.μIso (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom)
    M N).symm

/-- Base change preserves the tensor unit: `p_i^* 𝟙 ≅ 𝟙`. -/
@[expose] def pullUnit {n : ℕ} (i : Fin (n + 1)) : pull B i (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) ≅ 𝟙_ _ :=
  (Functor.Monoidal.εIso (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom)).symm

variable {B} {M N : ModuleCat.{0} (B.obj ⦋0⦌)}

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The isomorphism of a tensor product of
stratified modules: `ε_M ⊗ ε_N`. -/
@[expose] def stratTensorEps (εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M)
    (εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N) :
    pull B (1 : Fin 2) (M ⊗ N) ≅ pull B (0 : Fin 2) (M ⊗ N) :=
  pullTensor B M N 1 ≪≫ tensorIso εM εN ≪≫ (pullTensor B M N 0).symm

section

/-- Extension of scalars along one position, considered as a monoidal functor. -/
private abbrev pullFunctor (B : SimplexCategory ⥤ CommRingCat.{0}) {n : ℕ}
    (i : Fin (n + 1)) : ModuleCat.{0} (B.obj ⦋0⦌) ⥤ ModuleCat.{0} (B.obj ⦋n⦌) :=
  ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom

private theorem stratTensorEps_hom {εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}
    {εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N} :
    (stratTensorEps εM εN).hom =
      tensorTransport (pullFunctor B (1 : Fin 2)) (pullFunctor B (0 : Fin 2)) εM.hom εN.hom :=
  rfl

private theorem pullTrans_inv_tensor {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (pullTrans B θ i (M ⊗ N)).inv =
      tensorTransport (pullFunctor B (θ.toOrderHom i))
        (pullFunctor B i ⋙ ModuleCat.extendScalars (B.map θ).hom)
        (pullTrans B θ i M).inv (pullTrans B θ i N).inv :=
  pullComp_inv_tensor _ _ _ _ _ _

private theorem pullTrans_hom_tensor {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (pullTrans B θ i (M ⊗ N)).hom =
      tensorTransport (pullFunctor B i ⋙ ModuleCat.extendScalars (B.map θ).hom)
        (pullFunctor B (θ.toOrderHom i))
        (pullTrans B θ i M).hom (pullTrans B θ i N).hom :=
  pullComp_hom_tensor _ _ _ _ _ _

/-- The pullback of an edge morphism along any operator out of the first diagonal. -/
private def pullEpsHom {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌)
    (e : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    pull B (θ.toOrderHom 1) M ⟶ pull B (θ.toOrderHom 0) M :=
  (pullTrans B θ 1 M).inv ≫
    (ModuleCat.extendScalars (B.map θ).hom).map e.hom ≫
    (pullTrans B θ 0 M).hom

private theorem pullEpsHom_tensor {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌)
    (e : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M)
    (e' : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N) :
    pullEpsHom θ (stratTensorEps e e') =
      tensorTransport (pullFunctor B (θ.toOrderHom 1)) (pullFunctor B (θ.toOrderHom 0))
        (pullEpsHom θ e) (pullEpsHom θ e') := by
  simp only [pullEpsHom, pullTrans_inv_tensor, pullTrans_hom_tensor, stratTensorEps_hom]
  exact tensorTransport_conjugation (pullFunctor B (1 : Fin 2)) (pullFunctor B (0 : Fin 2))
    (ModuleCat.extendScalars (B.map θ).hom) (pullFunctor B (θ.toOrderHom 1))
    (pullFunctor B (θ.toOrderHom 0)) (X := M) (Y := N) e.hom e'.hom
    (pullTrans B θ 1 M).inv (pullTrans B θ 1 N).inv
    (pullTrans B θ 0 M).hom (pullTrans B θ 0 N).hom

private theorem stratEps01_hom_eq (e : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    (stratEps01 B e).hom = pullEpsHom (SimplexCategory.δ (2 : Fin 3)) e := by
  change (𝟙 (pull B (1 : Fin 3) M)) ≫
      (pullEpsHom (SimplexCategory.δ (2 : Fin 3)) e) ≫ (𝟙 (pull B (0 : Fin 3) M)) = _
  exact (Category.id_comp _).trans (Category.comp_id (pullEpsHom (SimplexCategory.δ (2 : Fin 3)) e))

private theorem stratEps12_hom_eq (e : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    (stratEps12 B e).hom = pullEpsHom (SimplexCategory.δ (0 : Fin 3)) e := by
  change (𝟙 (pull B (2 : Fin 3) M)) ≫
      (pullEpsHom (SimplexCategory.δ (0 : Fin 3)) e) ≫ (𝟙 (pull B (1 : Fin 3) M)) = _
  exact (Category.id_comp _).trans (Category.comp_id (pullEpsHom (SimplexCategory.δ (0 : Fin 3)) e))

private theorem stratEps02_hom_eq (e : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    (stratEps02 B e).hom = pullEpsHom (SimplexCategory.δ (1 : Fin 3)) e := by
  change (𝟙 (pull B (2 : Fin 3) M)) ≫
      (pullEpsHom (SimplexCategory.δ (1 : Fin 3)) e) ≫ (𝟙 (pull B (0 : Fin 3) M)) = _
  exact (Category.id_comp _).trans (Category.comp_id (pullEpsHom (SimplexCategory.δ (1 : Fin 3)) e))

private theorem normalized_iff (e : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    StratNormalized B e ↔
      pullEpsHom (SimplexCategory.σ (0 : Fin 1)) e = 𝟙 (pull B (0 : Fin 1) M) :=
  Iff.rfl

end

theorem stratTensorEps_normalized {εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}
    {εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N}
    (hM : StratNormalized B εM) (hN : StratNormalized B εN) :
    StratNormalized B (stratTensorEps εM εN) := by
  rw [normalized_iff] at hM hN ⊢
  rw [pullEpsHom_tensor, hM, hN]
  exact tensorTransport_id (pullFunctor B (0 : Fin 1)) M N

theorem stratTensorEps_cocycle {εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}
    {εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N}
    (hM : StratCocycle B εM) (hN : StratCocycle B εN) :
    StratCocycle B (stratTensorEps εM εN) := by
  simp only [StratCocycle, stratEps12_hom_eq, stratEps01_hom_eq, stratEps02_hom_eq] at hM hN ⊢
  rw [pullEpsHom_tensor, pullEpsHom_tensor, pullEpsHom_tensor]
  exact (tensorTransport_comp (pullFunctor B (2 : Fin 3)) (pullFunctor B (1 : Fin 3))
    (pullFunctor B (0 : Fin 3)) (X := M) (Y := N)
    (pullEpsHom (SimplexCategory.δ (0 : Fin 3)) εM)
    (pullEpsHom (SimplexCategory.δ (0 : Fin 3)) εN)
    (pullEpsHom (SimplexCategory.δ (2 : Fin 3)) εM)
    (pullEpsHom (SimplexCategory.δ (2 : Fin 3)) εN)).trans
      (congrArg₂ (fun (a : pull B (2 : Fin 3) M ⟶ pull B (0 : Fin 3) M)
          (b : pull B (2 : Fin 3) N ⟶ pull B (0 : Fin 3) N) =>
        tensorTransport (pullFunctor B (2 : Fin 3)) (pullFunctor B (0 : Fin 3))
          (X := M) (Y := N) a b) hM hN)

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The tensor product of stratifications. -/
@[expose] def Stratification.tensor (σM : Stratification B M) (σN : Stratification B N) :
    Stratification B (M ⊗ N) where
  ε := stratTensorEps σM.ε σN.ε
  normalized := stratTensorEps_normalized σM.normalized σN.normalized
  cocycle := stratTensorEps_cocycle σM.cocycle σN.cocycle

variable (B) in
/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The unit stratification of the ring `B^0`. -/
@[expose] def stratUnitEps : pull B (1 : Fin 2) (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) ≅
    pull B (0 : Fin 2) (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) :=
  pullUnit B 1 ≪≫ (pullUnit B 0).symm

section

private theorem stratUnitEps_hom :
    (stratUnitEps B).hom =
      unitTransport (pullFunctor B (1 : Fin 2)) (pullFunctor B (0 : Fin 2)) := rfl

private theorem pullTrans_inv_unit {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (pullTrans B θ i (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌)))).inv =
      unitTransport (pullFunctor B (θ.toOrderHom i))
        (pullFunctor B i ⋙ ModuleCat.extendScalars (B.map θ).hom) :=
  pullComp_inv_unit _ _ _ _

private theorem pullTrans_hom_unit {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (pullTrans B θ i (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌)))).hom =
      unitTransport (pullFunctor B i ⋙ ModuleCat.extendScalars (B.map θ).hom)
        (pullFunctor B (θ.toOrderHom i)) :=
  pullComp_hom_unit _ _ _ _

private theorem pullEpsHom_unit {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    pullEpsHom θ (stratUnitEps B) =
      unitTransport (pullFunctor B (θ.toOrderHom 1)) (pullFunctor B (θ.toOrderHom 0)) := by
  simp only [pullEpsHom, pullTrans_inv_unit, pullTrans_hom_unit, stratUnitEps_hom]
  exact unitTransport_conjugation (pullFunctor B (1 : Fin 2)) (pullFunctor B (0 : Fin 2))
    (ModuleCat.extendScalars (B.map θ).hom) (pullFunctor B (θ.toOrderHom 1))
    (pullFunctor B (θ.toOrderHom 0))

end

theorem stratUnitEps_normalized : StratNormalized B (stratUnitEps B) := by
  rw [normalized_iff, pullEpsHom_unit]
  exact unitTransport_id (pullFunctor B (0 : Fin 1))

theorem stratUnitEps_cocycle : StratCocycle B (stratUnitEps B) := by
  simp only [StratCocycle, stratEps12_hom_eq, stratEps01_hom_eq, stratEps02_hom_eq,
    pullEpsHom_unit]
  exact unitTransport_comp (pullFunctor B (2 : Fin 3)) (pullFunctor B (1 : Fin 3))
    (pullFunctor B (0 : Fin 3))

variable (B) in
/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The unit stratification. -/
@[expose] def Stratification.unit : Stratification B (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) where
  ε := stratUnitEps B
  normalized := stratUnitEps_normalized
  cocycle := stratUnitEps_cocycle

end Monoidal

section
variable {E : Type*} [Category* E] {A B D F : E}

private theorem comp3_congr {a a' : A ⟶ B} {b b' : B ⟶ D} {c c' : D ⟶ F}
    (ha : a = a') (hb : b = b') (hc : c = c') : a ≫ b ≫ c = a' ≫ b' ≫ c' := by
  rw [ha, hb, hc]

end

section ChartCoherence

open MonoidalCategory Functor.OplaxMonoidal
open scoped TensorProduct ChangeOfRings

section
variable {D : Type*} [Category* D] {B : Dᵒᵖ ⥤ CommRingCat.{0}}
  {X Z : Dᵒᵖ} (f : X ⟶ Z)

private theorem cartIso_hom_adj (M : PresheafOfModulesOfCommRing.{0} B) (hM : Cartesian B M) :
    ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _) (cartIso hM f).hom =
      M.map f :=
  Equiv.apply_symm_apply _ _

private theorem cartIso_hom_one_tmul (M : PresheafOfModulesOfCommRing.{0} B) (hM : Cartesian B M)
    (m : M.obj X) :
    (cartIso hM f).hom ((1 : B.obj Z) ⊗ₜ[B.obj X,(B.map f).hom] m) = M.map f m :=
  congrArg (fun h => h m) (cartIso_hom_adj f M hM)

/-- The Cartesian comparison of a tensor product is the tensor of the Cartesian
comparisons, following the pointwise tensor object of presheaves of modules. -/
private theorem cartIso_hom_tensor (M N : PresheafOfModulesOfCommRing.{0} B)
    (hM : Cartesian B M) (hN : Cartesian B N) (hT : Cartesian B (M ⊗ N)) :
    (cartIso hT f).hom =
      δ (ModuleCat.extendScalars (B.map f).hom) (M.obj X) (N.obj X) ≫
        ((cartIso hM f).hom ⊗ₘ (cartIso hN f).hom) := by
  apply ((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv _ _).injective
  rw [cartIso_hom_adj f (M ⊗ N) hT]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact (congrArg₂ (fun (a : M.obj Z) (b : N.obj Z) => a ⊗ₜ[B.obj Z] b)
    (cartIso_hom_one_tmul f M hM m) (cartIso_hom_one_tmul f N hN n)).symm

private theorem cartIso_hom_unit (hU : Cartesian B (PresheafOfModulesOfCommRing.unit B)) :
    (cartIso hU f).hom = η (ModuleCat.extendScalars (B.map f).hom) := by
  let adj := ModuleCat.extendRestrictScalarsAdj (B.map f).hom
  apply adj.homEquiv _ _ |>.injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact (cartIso_hom_one_tmul f _ hU a).trans ((mul_one ((B.map f).hom a)).symm)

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

end

end ChartCoherence

section StratifiedMonoidal

open MonoidalCategory

theorem Stratified.tensor_natural (X Y : Stratified R) :
    StratNatural (X.M ⊗ Y.M) ((tensor_closed (chartRings0 R)).prop_tensor _ _ X.cart Y.cart)
      (fun c => Stratification.tensor (X.strat c) (Y.strat c)) := by
  intro c c' f
  let t := (tensor_closed (chartRings0 R)).prop_tensor _ _ X.cart Y.cart
  exact pullSwap_tensor_square (cosimpMap R f)
    (M' := X.M.obj (Opposite.op c')) (N' := Y.M.obj (Opposite.op c'))
    (M := X.M.obj (Opposite.op c)) (N := Y.M.obj (Opposite.op c))
    (cartIso X.cart.1 f.op).hom (cartIso Y.cart.1 f.op).hom (cartIso t.1 f.op).hom
    (cartIso_hom_tensor f.op X.M Y.M X.cart.1 Y.cart.1 t.1)
    (X.strat c').ε (Y.strat c').ε (X.strat c).ε (Y.strat c).ε (X.natural f) (Y.natural f)

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The tensor product of stratified modules,
computed chartwise with `ε_M ⊗ ε_N`. -/
@[expose] def Stratified.tensor (X Y : Stratified R) : Stratified R where
  M := X.M ⊗ Y.M
  cart := (tensor_closed (chartRings0 R)).prop_tensor _ _ X.cart Y.cart
  strat c := Stratification.tensor (X.strat c) (Y.strat c)
  natural := Stratified.tensor_natural X Y

theorem Stratified.unit_natural :
    StratNatural (PresheafOfModulesOfCommRing.unit (chartRings0 R)) (unit_cartesian (chartRings0 R))
      (fun c => Stratification.unit (cosimp R c)) := by
  intro c c' f
  exact pullSwap_unit_square (cosimpMap R f)
    (cartIso (unit_cartesian (chartRings0 R)).1 f.op).hom
    (cartIso_hom_unit f.op (unit_cartesian (chartRings0 R)).1)

variable (R) in
/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The unit stratified module: the structure
sheaf with the identity stratification. -/
@[expose] def Stratified.unit : Stratified R where
  M := PresheafOfModulesOfCommRing.unit (chartRings0 R)
  cart := unit_cartesian (chartRings0 R)
  strat c := Stratification.unit (cosimp R c)
  natural := Stratified.unit_natural

end StratifiedMonoidal

section StratifiedSymmetric

open MonoidalCategory

/-- The underlying degree zero presheaf of a stratified module. -/
@[expose] def Stratified.forgetM : Stratified R ⥤ PresheafOfModulesOfCommRing.{0} (chartRings0 R) where
  obj X := X.M
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulStratifiedForgetM : (Stratified.forgetM (R := R)).Faithful where
  map_injective h := Stratified.Hom.ext h

/-- An isomorphism of the underlying presheaves of modules that commutes with the isomorphisms
`ε₀₁` of every chart is an isomorphism of stratified modules: its inverse commutes as well. -/
theorem Stratified.comm_inv (X Y : Stratified R) (e : X.M ≅ Y.M)
    (h : ∀ c : Chart R, pullMap (B := cosimp R c) 1 (e.hom.app (Opposite.op c)) ≫
      (Y.strat c).ε.hom = (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (e.hom.app (Opposite.op c)))
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 (e.inv.app (Opposite.op c)) ≫ (X.strat c).ε.hom =
      (Y.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (e.inv.app (Opposite.op c)) := by
  exact map_comm_inv (chartPull c 1) (chartPull c 0) e
    (X.strat c).ε.hom (Y.strat c).ε.hom (h c)

/-- An isomorphism of stratified modules from a commuting isomorphism of the underlying
presheaves of modules. -/
@[expose] def Stratified.isoMk (X Y : Stratified R) (e : X.M ≅ Y.M)
    (h : ∀ c : Chart R, pullMap (B := cosimp R c) 1 (e.hom.app (Opposite.op c)) ≫
      (Y.strat c).ε.hom = (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (e.hom.app (Opposite.op c))) :
    X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, Stratified.comm_inv X Y e h⟩
  hom_inv_id := Stratified.Hom.ext e.hom_inv_id
  inv_hom_id := Stratified.Hom.ext e.inv_hom_id

theorem Stratified.isoMk_hom_hom (X Y : Stratified R) (e : X.M ≅ Y.M) (h) :
    (Stratified.isoMk X Y e h).hom.hom = e.hom := by rfl

/-! The obligations that the structure morphisms of the presheaf of modules commute with the
isomorphisms `ε₀₁` (the tensor product of stratifications is `ε_M ⊗ ε_N`). -/

theorem Stratified.whiskerLeft_comm (X : Stratified R) {Y Z : Stratified R} (f : Y ⟶ Z)
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((X.M ◁ f.hom).app (Opposite.op c)) ≫
      ((Stratified.tensor X Z).strat c).ε.hom =
    ((Stratified.tensor X Y).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((X.M ◁ f.hom).app (Opposite.op c)) := by
  let P := pullFunctor (cosimp R c) (1 : Fin 2)
  let Q := pullFunctor (cosimp R c) (0 : Fin 2)
  let x : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := X.M.obj (Opposite.op c)
  let y : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := Y.M.obj (Opposite.op c)
  let z : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := Z.M.obj (Opposite.op c)
  let g : y ⟶ z := f.hom.app (Opposite.op c)
  exact tensorTransport_natural P Q (𝟙 x) g (X.strat c).ε.hom (X.strat c).ε.hom
    (Y.strat c).ε.hom (Z.strat c).ε.hom (map_comm_id P Q x (X.strat c).ε.hom) (f.comm c)

theorem Stratified.whiskerRight_comm {X Y : Stratified R} (f : X ⟶ Y) (Z : Stratified R)
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((f.hom ▷ Z.M).app (Opposite.op c)) ≫
      ((Stratified.tensor Y Z).strat c).ε.hom =
    ((Stratified.tensor X Z).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((f.hom ▷ Z.M).app (Opposite.op c)) := by
  let P := pullFunctor (cosimp R c) (1 : Fin 2)
  let Q := pullFunctor (cosimp R c) (0 : Fin 2)
  let x : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := X.M.obj (Opposite.op c)
  let y : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := Y.M.obj (Opposite.op c)
  let z : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := Z.M.obj (Opposite.op c)
  let g : x ⟶ y := f.hom.app (Opposite.op c)
  exact tensorTransport_natural P Q g (𝟙 z) (X.strat c).ε.hom (Y.strat c).ε.hom
    (Z.strat c).ε.hom (Z.strat c).ε.hom (f.comm c) (map_comm_id P Q z (Z.strat c).ε.hom)

theorem Stratified.associator_comm (X Y Z : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((α_ X.M Y.M Z.M).hom.app (Opposite.op c)) ≫
      ((Stratified.tensor X (Stratified.tensor Y Z)).strat c).ε.hom =
    ((Stratified.tensor (Stratified.tensor X Y) Z).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((α_ X.M Y.M Z.M).hom.app (Opposite.op c)) := by
  exact tensorTransport_associator (pullFunctor (cosimp R c) (1 : Fin 2))
    (pullFunctor (cosimp R c) (0 : Fin 2)) (X := X.M.obj (Opposite.op c))
    (Y := Y.M.obj (Opposite.op c)) (Z := Z.M.obj (Opposite.op c))
    (X.strat c).ε.hom (Y.strat c).ε.hom (Z.strat c).ε.hom

theorem Stratified.leftUnitor_comm (X : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((λ_ X.M).hom.app (Opposite.op c)) ≫ (X.strat c).ε.hom =
    ((Stratified.tensor (Stratified.unit R) X).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((λ_ X.M).hom.app (Opposite.op c)) := by
  exact tensorTransport_leftUnitor (pullFunctor (cosimp R c) (1 : Fin 2))
    (pullFunctor (cosimp R c) (0 : Fin 2)) (X := X.M.obj (Opposite.op c)) (X.strat c).ε.hom

theorem Stratified.rightUnitor_comm (X : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((ρ_ X.M).hom.app (Opposite.op c)) ≫ (X.strat c).ε.hom =
    ((Stratified.tensor X (Stratified.unit R)).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((ρ_ X.M).hom.app (Opposite.op c)) := by
  exact tensorTransport_rightUnitor (pullFunctor (cosimp R c) (1 : Fin 2))
    (pullFunctor (cosimp R c) (0 : Fin 2)) (X := X.M.obj (Opposite.op c)) (X.strat c).ε.hom

theorem Stratified.braiding_comm (X Y : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((β_ X.M Y.M).hom.app (Opposite.op c)) ≫
      ((Stratified.tensor Y X).strat c).ε.hom =
    ((Stratified.tensor X Y).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((β_ X.M Y.M).hom.app (Opposite.op c)) := by
  let P := pullFunctor (cosimp R c) (1 : Fin 2)
  let Q := pullFunctor (cosimp R c) (0 : Fin 2)
  let x : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := X.M.obj (Opposite.op c)
  let y : ModuleCat.{0} ((cosimp R c).obj ⦋0⦌) := Y.M.obj (Opposite.op c)
  exact tensorTransport_braiding P Q (X := x) (Y := y) (X.strat c).ε.hom (Y.strat c).ε.hom
    (extendScalars_map_braiding _ x y) (extendScalars_map_braiding _ x y)

/-- The data of the monoidal structure on stratified modules: the tensor product
`Stratified.tensor` and the unit `Stratified.unit`, with the structure morphisms of presheaves of
modules (which commute with the isomorphisms `ε₀₁` by the obligations above). -/
instance instMonoidalCategoryStructStratified : MonoidalCategoryStruct (Stratified R) where
  tensorObj := Stratified.tensor
  whiskerLeft X _ _ f := ⟨X.M ◁ f.hom, Stratified.whiskerLeft_comm X f⟩
  whiskerRight f Z := ⟨f.hom ▷ Z.M, Stratified.whiskerRight_comm f Z⟩
  tensorUnit := Stratified.unit R
  associator X Y Z := Stratified.isoMk _ _ (α_ X.M Y.M Z.M) (Stratified.associator_comm X Y Z)
  leftUnitor X := Stratified.isoMk _ _ (λ_ X.M) (Stratified.leftUnitor_comm X)
  rightUnitor X := Stratified.isoMk _ _ (ρ_ X.M) (Stratified.rightUnitor_comm X)

/-- The inducing data of `Stratified.forgetM`: the underlying presheaf of a tensor product is
the tensor product of the underlying presheaves, on the nose. -/
@[expose] def Stratified.forgetMData : Monoidal.InducingFunctorData (Stratified.forgetM (R := R)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  whiskerRight_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  tensorHom_eq := by
    intros
    erw [Category.id_comp, Category.comp_id]
    exact (tensorHom_def (C := PresheafOfModulesOfCommRing.{0} (chartRings0 R)) _ _).symm
  associator_eq := by
    intros; dsimp [Stratified.forgetM, MonoidalCategoryStruct.tensorObj, Stratified.tensor]
    simp; rfl
  leftUnitor_eq := by
    intros
    dsimp [Stratified.forgetM, MonoidalCategoryStruct.tensorObj, Stratified.tensor,
      MonoidalCategoryStruct.tensorUnit, Stratified.unit]
    simp; rfl
  rightUnitor_eq := by
    intros
    dsimp [Stratified.forgetM, MonoidalCategoryStruct.tensorObj, Stratified.tensor,
      MonoidalCategoryStruct.tensorUnit, Stratified.unit]
    simp; rfl

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The monoidal structure on stratified modules,
induced by the faithful forgetful functor to presheaves of modules. -/
instance instMonoidalCategoryStratified : MonoidalCategory (Stratified R) :=
  Monoidal.induced Stratified.forgetM Stratified.forgetMData

/-- `Stratified.forgetM` is a strong monoidal functor (the identity on the underlying objects). -/
instance instMonoidalStratifiedForgetM : (Stratified.forgetM (R := R)).Monoidal :=
  Monoidal.fromInducedMonoidal _ Stratified.forgetMData

/-- The braiding of stratified modules is the braiding of the underlying presheaves of modules. -/
instance instBraidedCategoryStratified : BraidedCategory (Stratified R) :=
  BraidedCategory.ofFaithful Stratified.forgetM
    (fun X Y => Stratified.isoMk _ _ (β_ X.M Y.M) (Stratified.braiding_comm X Y))
    (fun X Y => (Category.id_comp _).trans (Category.comp_id _).symm)

instance instBraidedStratifiedForgetM : (Stratified.forgetM (R := R)).Braided where
  braided X Y := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. Stratified modules form a symmetric monoidal
category (the tensor product `ε_M ⊗ ε_N` and unit `Stratified.unit`). -/
instance instSymmetricCategoryStratified : SymmetricCategory (Stratified R) :=
  SymmetricCategory.ofFaithful Stratified.forgetM

end StratifiedSymmetric

end Systems

end Masullo.Complete.Crystals
