module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Descent
import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Products_Imports

/-! # Products of cartesian systems on a finite disjoint union -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale.Products
open CategoryTheory Limits Opposite Masullo.ADII.Site Lifting ListDescent
open scoped TensorProduct
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

section
variable {I : Type} (B : I → CommRingCat.{0})

/-- Product ring with its explicit coordinate projections. -/
@[expose] def ring : CommRingCat.{0} := CommRingCat.of (∀ i, B i)

@[expose] def proj (i : I) : ring B ⟶ B i :=
  CommRingCat.ofHom (Pi.evalRingHom (fun i => ↥(B i)) i)

@[expose] def join {A : CommRingCat.{0}} (p : ∀ i, A ⟶ B i) : A ⟶ ring B :=
  CommRingCat.ofHom (RingHom.pi fun i => (p i).hom)

private theorem localizes [DecidableEq I] (i : I) :
    letI : Algebra (∀ i, B i) (B i) := (proj B i).hom.toAlgebra
    IsLocalization.Away (Pi.single i 1 : ∀ i, B i) (B i) := by
  refine @IsLocalization.away_of_isIdempotentElem (∀ i, B i) (B i) _ _
    (proj B i).hom.toAlgebra _ ?_ (RingHom.ker_evalRingHom (fun i => ↥(B i)) i)
    ((Pi.evalRingHom (fun i => ↥(B i)) i).surjective)
  funext j
  change (Pi.single i 1 : ∀ i, B i) j * (Pi.single i 1 : ∀ i, B i) j = _
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

open ModuleCat
variable (N : (i : I) → ModuleCat.{0} (B i))

@[expose] def modules : ModuleCat.{0} (ring B) :=
  ModuleCat.of (∀ i, B i) (∀ i, N i)

theorem base_proj (i : I) : Base (proj B i).hom
    (fun x : modules B N => (x : ∀ i, N i) i) := by
  classical
  refine EtaleDescent.Patch.base_local (p := (proj B i).hom) (Pi.single i 1 : ∀ i, B i) (localizes B i)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_
  · intro y
    exact ⟨0, Pi.single i _ , Pi.single_eq_same _ _⟩
  · intro x y h
    refine ⟨1, ?_⟩
    let z : ring B := (Pi.single i 1 : ∀ i, B i)
    refine (congrArg (fun a : ring B => a • x) (pow_one z)).trans
      (Eq.trans ?_ (congrArg (fun a : ring B => a • y) (pow_one z)).symm)
    change (Pi.single i 1 : ∀ i, B i) • (fun j => (x : ∀ i, N i) j) =
      (Pi.single i 1 : ∀ i, B i) • (fun j => (y : ∀ i, N i) j)
    funext j
    change (Pi.single i 1 : ∀ i, B i) j • (x : ∀ i, N i) j =
      (Pi.single i 1 : ∀ i, B i) j • (y : ∀ i, N i) j
    by_cases e : j = i
    · subst j
      exact congrArg ((Pi.single i 1 : ∀ i, B i) i • ·) h
    · simp only [Pi.single_eq_of_ne e, zero_smul]

theorem fp [Finite I] (h : ∀ i, Step.FP (N i)) : Step.FP (modules B N) := by
  classical
  exact EtaleDescent.Patch.finite _ _ (Ideal.span_single_eq_top (fun i => ↥(B i))) B
    (fun i => (proj B i).hom) (localizes B) N _ (base_proj B N) h

theorem base_pi [Finite I] {A : CommRingCat.{0}} {p : A ⟶ ring B}
    {M : ModuleCat.{0} A} {f : M → modules B N}
    (h : ∀ i, Base (p ≫ proj B i).hom (fun x => (f x : ∀ i, N i) i)) :
    Base p.hom f := by
  classical
  let v : M ⟶ (restrictScalars p.hom).obj (modules B N) :=
    ModuleCat.ofHom (X := M) (Y := (restrictScalars p.hom).obj (modules B N)) {
      toFun := f
      map_add' := fun x y => by
        funext i
        obtain ⟨u,hu⟩ := (h i).hom
        exact (hu _).symm.trans ((u.hom.map_add _ _).trans (congrArg₂ (· + ·) (hu _) (hu _)))
      map_smul' := fun r x => by
        funext i
        obtain ⟨u,hu⟩ := (h i).hom
        exact (hu _).symm.trans ((u.hom.map_smul _ _).trans
          (congrArg ((p ≫ proj B i).hom r • ·) (hu _))) }
  exact EtaleDescent.Patch.base_of_cover _ (Ideal.span_single_eq_top (fun i => ↥(B i)))
    B (fun i => (proj B i).hom) (localizes B) N _ (base_proj B N) v h

end

section
variable {R A : CommRingCat.{0}} {I : Type} [Finite I] {B D : I → CommRingCat.{0}}
  {p : R ⟶ A} {q : ∀ i, R ⟶ B i} {u : ∀ i, A ⟶ D i} {v : ∀ i, B i ⟶ D i}

/-- Base change of the product of a finite family of affine maps. -/
theorem pushout_pi (h : ∀ i, IsPushout p (q i) (u i) (v i)) :
    IsPushout p (join B q) (join D u) (join D fun i => proj B i ≫ v i) := by
  classical
  let := Fintype.ofFinite I
  let := p.hom.toAlgebra
  let : ∀ i, Algebra R (B i) := fun i => (q i).hom.toAlgebra
  let H (i : I) := CommRingCat.isPushout_tensorProduct R A (B i)
  let e (i : I) : CommRingCat.of (A ⊗[R] B i) ≅ D i := (H i).isoIsPushout _ _ (h i)
  let k : (A ⊗[R] (∀ i, B i)) ≃+* (∀ i, D i) :=
    (Algebra.TensorProduct.piRight R A A (fun i => ↥(B i))).toRingEquiv.trans
      (RingEquiv.piCongrRight fun i => (e i).commRingCatIsoToRingEquiv)
  refine (CommRingCat.isPushout_tensorProduct R A (∀ i, B i)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) k.toCommRingCatIso rfl rfl ?_ ?_
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    exact CategoryTheory.congr_fun ((H i).inl_isoIsPushout_hom _ _ (h i)) x
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    exact CategoryTheory.congr_fun ((H i).inr_isoIsPushout_hom _ _ (h i)) (x i)

end

section
variable {I : Type} {K : Type} [SmallCategory K]
  {A : Kᵒᵖ ⥤ CommRingCat.{0}} (B : I → Kᵒᵖ ⥤ CommRingCat.{0})

@[expose] def diagram : Kᵒᵖ ⥤ CommRingCat.{0} where
  obj s := ring fun i => (B i).obj s
  map {s t} g := join _ fun i => proj (fun j => (B j).obj s) i ≫ (B i).map g
  map_id s := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    exact CategoryTheory.congr_fun ((B i).map_id s) (x i)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    exact CategoryTheory.congr_fun ((B i).map_comp f g) (x i)

@[expose] def project (i : I) : diagram B ⟶ B i where
  app s := proj (fun j => (B j).obj s) i
  naturality _ _ _ := rfl

variable {B}

@[expose] def tuple (p : ∀ i, A ⟶ B i) : A ⟶ diagram B where
  app s := join _ fun i => (p i).app s
  naturality s t g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    exact CategoryTheory.congr_fun ((p i).naturality g) x

theorem ext {f g : A ⟶ diagram B} (h : ∀ i, f ≫ project B i = g ≫ project B i) :
    f = g := by
  refine NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun x => ?_)
  funext i
  exact CategoryTheory.congr_fun (NatTrans.congr_app (h i) s) x

open ModuleCat

variable (Y : (i : I) → Cart (B i))

@[expose] def transition {s t} (g : s ⟶ t) :
    modules (fun i => (B i).obj s) (fun i => (Y i).obj.obj s) ⟶
    (restrictScalars (join (fun i => (B i).obj t) (fun i => proj (fun j => (B j).obj s) i ≫ (B i).map g)).hom).obj
      (modules (fun i => (B i).obj t) fun i => (Y i).obj.obj t) :=
  ModuleCat.ofHom (R := ring (fun i => (B i).obj s))
    (X := modules (fun i => (B i).obj s) fun i => (Y i).obj.obj s)
    (Y := (restrictScalars (join (fun i => (B i).obj t) (fun i => proj (fun j => (B j).obj s) i ≫ (B i).map g)).hom).obj
      (modules (fun i => (B i).obj t) fun i => (Y i).obj.obj t)) {
    toFun := fun x => fun i => (Y i).obj.map g (x i)
    map_add' := fun x y => by funext i; exact ((Y i).obj.map g).hom.map_add _ _
    map_smul' := fun r x => by funext i; exact ((Y i).obj.map g).hom.map_smul (r i) _ }

@[expose] def system : PresheafOfModulesOfCommRing.{0} (diagram B) :=
  PresheafOfModulesOfCommRing.mk
    (fun s => modules _ fun i => (Y i).obj.obj s)
    (fun g => transition Y g)
    (fun s => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      funext i
      change (Y i).obj.map (𝟙 s) (x i) = _
      simp only [PresheafOfModules.map_id]
      rfl)
    (fun f g => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      funext i
      exact PresheafOfModules.map_comp_apply (Y i).obj f g (x i))

variable [Finite I]

@[expose] def bundle : Cart (diagram B) := by
  refine ⟨system Y,?_,fun s => fp _ _ fun i => (Y i).property.2 s⟩
  intro s t g
  apply (base_iff _ _).mp
  refine base_pi _ (fun i => (Y i).obj.obj t) ?_
  intro i
  exact (base_proj _ (fun j => (Y j).obj.obj s) i).comp
    ((base_iff _ _).mpr ((Y i).property.1 g)) rfl

@[expose] def projection (i : I) : Move (project B i) (bundle Y) (Y i) where
  app _ x := x i
  base _ := base_proj _ _ i
  nat _ _ := rfl

@[expose] def assemble {M : Cart A} {p : ∀ i, A ⟶ B i} (a : ∀ i, Move (p i) M (Y i)) :
    Move (tuple p) M (bundle Y) where
  app s x i := (a i).app s x
  base s := base_pi _ (fun i => (Y i).obj.obj s) fun i => (a i).base s
  nat g x := funext fun i => (a i).nat g x

end
end Masullo.Complete.Crystals.FramedEtale.Products
