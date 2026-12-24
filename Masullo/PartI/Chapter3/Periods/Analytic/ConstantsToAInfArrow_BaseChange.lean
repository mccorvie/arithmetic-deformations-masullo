module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Analytic

/-!
# Extending coefficients before taking the derived limit

Paper: BMS Theorem 5.7. Tensor each finite constant module over ℤₚ with
the period ring. The action on the truncated Witt sheaf is induced by
the given map from the period ring to the full Witt sheaf.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
open CategoryTheory CategoryTheory.Limits Opposite ProEtale
attribute [local instance] HasDerivedCategory.standard enoughSheaves enoughTowers enoughModuleTowers

section

variable {B : Type 1} [Category.{0} B] {J : GrothendieckTopology B}
    (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const Bᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)

local notation "R" => (ULift ℤ_[p] : Type 1)

/-- The action of the period ring through truncation of the full Witt vectors. -/
@[expose] def periodAction (k : ℕ) (V : Bᵒᵖ) : A →+* TruncatedWittVector p k (F.obj.obj V) :=
  (WittVector.truncate k).comp (b.app V).hom

/-- The truncated Witt presheaf with the period ring action. -/
@[expose] def periodPresheaf (k : ℕ) : Bᵒᵖ ⥤ ModuleCat.{1} A where
  obj V := via (periodAction p F b k V)
  map {U V} g := overMap _ _ (TruncatedWittVector.map k (F.obj.map g).hom) (by
    apply RingHom.ext
    intro x
    have h := b.naturality g
    erw [Functor.const_obj_map, Category.id_comp] at h
    exact (TruncatedWittVector.map_wittVector_truncate k (F.obj.map g).hom _).trans
      (congrArg (WittVector.truncate k) (RingHom.congr_fun (congrArg CommRingCat.Hom.hom h.symm) x)))
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    change TruncatedWittVector.map k (F.obj.map (𝟙 V)).hom x = x
    rw [F.obj.map_id, CommRingCat.hom_id, TruncatedWittVector.map_id]
    rfl
  map_comp {U V W} g h := by
    apply ConcreteCategory.hom_ext
    intro x
    change TruncatedWittVector.map k (F.obj.map (g ≫ h)).hom x = _
    rw [F.obj.map_comp, CommRingCat.hom_comp, TruncatedWittVector.map_comp]
    rfl

/-- Descent is unchanged by the new scalar action. -/
@[expose] def periodTrunc (k : ℕ) : Sheaf J (ModuleCat.{1} A) where
  obj := periodPresheaf p F b k
  property := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat A))).mpr
    exact (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat R))).mp
      (truncSheaf p F a k).property

/-- Successive truncation is linear over the full period ring. -/
@[expose] def periodTruncation (k : ℕ) :
    periodTrunc p F a b (k+1) ⟶ periodTrunc p F a b k :=
  ⟨{ app := fun V => overMap _ _ (TruncatedWittVector.truncate k.le_succ) (by
       apply RingHom.ext
       intro x
       exact TruncatedWittVector.truncate_wittVector_truncate k.le_succ ((b.app V).hom x))
     naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun x =>
       (TruncatedWittVector.map_truncate (p := p) k.le_succ (F.obj.map g).hom x).symm }⟩

variable (f : ULift.{1} ℤ_[p] →+* A)

/-- The scalar homomorphism as a map to the restriction of the Witt module. -/
@[expose] def restrictedSections (k : ℕ) (V : Bᵒᵖ) :
    via (modPower p k) ⟶ (ModuleCat.restrictScalars f).obj ((periodTrunc p F a b k).obj.obj V) :=
  overMap (modPower p k) ((periodAction p F b k V).comp f) (finiteScalar p k (a V))
    (RingHom.ext fun x => (truncate_padic (a V) ((b.app V).hom.comp f) k x).symm)

/-- The extended map is adjoint to the finite constants. -/
@[expose] def extendedSections (k : ℕ) (V : Bᵒᵖ) :
    (ModuleCat.extendScalars f).obj (via (modPower p k)) ⟶ (periodTrunc p F a b k).obj.obj V :=
  ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv _ _).symm
    (restrictedSections p F a b f k V)

theorem extendedSections_reduce (k : ℕ) (V : Bᵒᵖ) :
    (ModuleCat.extendScalars f).map (reduce p k) ≫ extendedSections p F a b f k V =
      extendedSections p F a b f (k+1) V ≫ (periodTruncation p F a b k).hom.app V :=
  (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv_naturality_right_square
    (Y := (periodTrunc p F a b (k+1)).obj.obj V) (Y' := (periodTrunc p F a b k).obj.obj V)
    (reduce p k) (restrictedSections p F a b f k V) (restrictedSections p F a b f (k+1) V)
    ((periodTruncation p F a b k).hom.app V)
    (ConcreteCategory.hom_ext _ _ fun x => (finiteScalar_reduce p k (a V) x).symm)

end

section

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
    (p : ℕ) [Fact p.Prime] (F : Sheaf (ProEtaleSite S) CommRingCat.{1})
    (a : ∀ V, ZMod p →+* F.obj.obj V) {A : Type 1} [CommRing A]
    (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶
      (wittSheaf p F).obj) (f : ULift.{1} ℤ_[p] →+* A)

local notation "U" => op (Functor.obj (ν S) (⊤_ C))
local notation "P" => directImage S A
local notation "G" => global S A

/-- Extend finite coefficients and form the associated constant sheaf. -/
@[expose] def extendedConstant :
    ModuleCat.{1} (ULift.{1} ℤ_[p]) ⥤ Sheaf (EtaleSite S) (ModuleCat.{1} A) :=
  ModuleCat.extendScalars.{1,1,1} f ⋙ constantSheaf (EtaleSite S) (ModuleCat.{1} A)

local notation "T" => extendedConstant S p f

/-- The finite coefficient map after extending constants over the p-adic integers. -/
@[expose] def extendedSheafArrow (k : ℕ) :
    (T).obj (via (modPower p k)) ⟶ (P).obj (periodTrunc p F a b k) :=
  ((constantSheafAdj (EtaleSite S) (ModuleCat.{1} A) (terminalIsTerminal (C := C))).homEquiv _ _).symm
    (extendedSections p F a b f k U)

theorem extendedSheafArrow_reduce (k : ℕ) :
    (T).map (reduce p k) ≫ extendedSheafArrow S p F a b f k =
      extendedSheafArrow S p F a b f (k+1) ≫ (P).map (periodTruncation p F a b k) :=
  (constantSheafAdj (EtaleSite S) (ModuleCat.{1} A)
    (terminalIsTerminal (C := C))).homEquiv_naturality_right_square
    (Y := (P).obj (periodTrunc p F a b (k+1))) (Y' := (P).obj (periodTrunc p F a b k))
    ((ModuleCat.extendScalars f).map (reduce p k)) (extendedSections p F a b f k U)
    (extendedSections p F a b f (k+1) U) ((P).map (periodTruncation p F a b k))
    (extendedSections_reduce p F a b f k U)

/-- Constant coefficients extended to the period ring at each precision. -/
@[expose] def extendedTower : ℕᵒᵖ ⥤ Sheaf (EtaleSite S) (ModuleCat.{1} A) :=
  Functor.ofOpSequence (X := fun k => (T).obj (via (modPower p k))) (fun k => (T).map (reduce p k))

/-- The truncated Witt tower over the period ring. -/
@[expose] def periodTower : ℕᵒᵖ ⥤ Sheaf (ProEtaleSite S) (ModuleCat.{1} A) :=
  Functor.ofOpSequence (X := fun k => periodTrunc p F a b k) (periodTruncation p F a b)

/-- The maps at finite precision assemble before passing to cohomology. -/
@[expose] def extendedTowerArrow :
    extendedTower S p f ⟶ (levelwise P).obj (periodTower S p F a b) :=
  NatTrans.ofOpSequence (fun k => extendedSheafArrow S p F a b f k) (by
    intro k
    change (extendedTower S p f).map _ ≫ _ = _ ≫
      (P).map ((periodTower S p F a b).map (homOfLE (k.le_add_right 1)).op)
    simp only [extendedTower, periodTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact extendedSheafArrow_reduce S p F a b f k)

/-- Derived inverse limit of the cohomology comparison with coefficients
extended at each level. Both sides are complexes of period modules. -/
@[expose] def extendedLimitArrow :
    (RlimModules A).obj ((derivedSections (levelwise G)).obj (extendedTower S p f)) ⟶
      (RlimModules A).obj
        ((derivedSections (levelwise P ⋙ levelwise G)).obj (periodTower S p F a b)) :=
  (RlimModules A).map (onSections (levelwise P) (levelwise G) (extendedTowerArrow S p F a b f))

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsArrow
