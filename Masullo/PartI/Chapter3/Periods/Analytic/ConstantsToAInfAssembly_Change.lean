module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Acyclic
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Arrow

/-!
# The finite coefficient square on the two sites
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers levelLex levelRex

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [u.IsContinuous J K] (R : Type 1) [CommRing R]

/-- Restrict a section over the image of the chosen object. -/
@[expose] def sectionsChangeOf {X : C} {Y : D} (t : Y ⟶ u.obj X) :
    u.sheafPushforwardContinuous (ModuleCat.{1} R) J K ⋙
      (sheafSections J (ModuleCat.{1} R)).obj (op X) ⟶
    (sheafSections K (ModuleCat.{1} R)).obj (op Y) where
  app M := M.obj.map t.op
  naturality _ _ g := (g.hom.naturality t.op).symm

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [HasFiniteLimits C] [HasFiniteLimits D] (S : Data C) (T : Data D)
    (u : C ⥤ D) [u.IsContinuous (EtaleSite S) (EtaleSite T)]
    (v : (objects S).FullSubcategory ⥤ (objects T).FullSubcategory)
    [v.IsContinuous (ProEtaleSite S) (ProEtaleSite T)]
    (β : ν S ⋙ v ≅ u ⋙ ν T)

local notation "U" r:max => u.sheafPushforwardContinuous (ModuleCat r) (EtaleSite S) (EtaleSite T)
local notation "V" r:max => v.sheafPushforwardContinuous (ModuleCat r) (ProEtaleSite S) (ProEtaleSite T)
section

variable {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

/-- Exchange the horizontal and vertical direct images using the square of sites. -/
@[expose] def exchange : push T f ⋙ U R ⟶ V A ⋙ push S f where
  app M := ⟨{
    app := fun X => (ModuleCat.restrictScalars f).map (M.obj.map (β.hom.app X.unop).op)
    naturality := by
      intro X Y g
      exact (Functor.whiskerRight (NatTrans.op β.hom)
        (M.obj ⋙ ModuleCat.restrictScalars f)).naturality g }⟩
  naturality M N g := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    have h := congrArg (ModuleCat.restrictScalars.{1} f).map
      (g.hom.naturality (β.hom.app X.unop).op).symm
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

end

section

variable (p : ℕ) [Fact p.Prime]

local notation "R" => (ULift ℤ_[p] : Type 1)

/-- Pullback of a constant sheaf, adjoint to the section of constants. -/
@[expose] def constantChange (M : ModuleCat.{1} R) :
    (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).obj M ⟶ (U R).obj ((constantSheaf (EtaleSite T) (ModuleCat.{1} R)).obj M) :=
  ((constantSheafAdj (EtaleSite S) (ModuleCat.{1} R) (terminalIsTerminal (C := C))).homEquiv _ _).symm ((constantSheafAdj (EtaleSite T) (ModuleCat.{1} R) (terminalIsTerminal (C := D))).unit.app M ≫
    ((constantSheaf (EtaleSite T) (ModuleCat.{1} R)).obj M).obj.map (terminal.from (u.obj (⊤_ C))).op)

theorem constantChange_nat {M N : ModuleCat.{1} R} (g : M ⟶ N) :
    (constantSheaf (EtaleSite S) (ModuleCat.{1} R)).map g ≫ constantChange S T u p N =
      constantChange S T u p M ≫ (U R).map ((constantSheaf (EtaleSite T) (ModuleCat.{1} R)).map g) := by
  apply (constantSheafAdj (EtaleSite S) (ModuleCat.{1} R) (terminalIsTerminal (C := C))).homEquiv_naturality_right_square
  erw [← Category.assoc, (constantSheafAdj (EtaleSite T) (ModuleCat.{1} R) (terminalIsTerminal (C := D))).unit.naturality g, Category.assoc, Category.assoc,
    ← ((constantSheaf (EtaleSite T) (ModuleCat.{1} R)).map g).hom.naturality]
  rfl

@[expose] def constantsChange :
    constantTower S p ⟶ (levelwise (U R)).obj (constantTower T p) :=
  NatTrans.ofOpSequence (fun k => constantChange S T u p (via (modPower p k))) (by
    intro k
    change (constantTower S p).map _ ≫ _ = _ ≫
      (U R).map ((constantTower T p).map (homOfLE (k.le_add_right 1)).op)
    simp only [constantTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact constantChange_nat S T u p (reduce p k))

end

section

variable (p : ℕ) [Fact p.Prime] {A : Type 1} [CommRing A]
  (F : Sheaf (ProEtaleSite S) CommRingCat.{1}) (F' : Sheaf (ProEtaleSite T) CommRingCat.{1})
  (a : ∀ X, ZMod p →+* F.obj.obj X) (a' : ∀ X, ZMod p →+* F'.obj.obj X)
  (b : (Functor.const (objects S).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F).obj)
  (b' : (Functor.const (objects T).FullSubcategoryᵒᵖ).obj (CommRingCat.of A) ⟶ (wittSheaf p F').obj)
  (α : F.obj ⟶ v.op ⋙ F'.obj)

local notation "R" => (ULift ℤ_[p] : Type 1)
local notation "W" => periodTower S p F a b
local notation "W'" => periodTower T p F' a' b'
/-- Preservation of the Witt scalar action under pullback. -/
@[expose] def Compatible : Prop := ∀ X x, WittVector.map (α.app X).hom ((b.app X).hom x) =
    (b'.app (v.op.obj X)).hom x

/-- The component of the change of coefficients, with linearity supplied
by compatibility of the full Witt action. -/
@[expose] def changeFinite (h : Compatible S T v p F F' b b' α) (k : ℕ) :
    periodTrunc p F a b k ⟶ (V A).obj (periodTrunc p F' a' b' k) where
  hom := {
    app := fun X => overMap _ _ (TruncatedWittVector.map k (α.app X).hom) (by
      apply RingHom.ext
      intro x
      exact (TruncatedWittVector.map_wittVector_truncate k (α.app X).hom _).trans
        (congrArg (WittVector.truncate k) (h X x)))
    naturality := by
      intro X Y g
      apply ConcreteCategory.hom_ext
      intro x
      have he := congrArg CommRingCat.Hom.hom (α.naturality g)
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at he
      have e := congrArg (TruncatedWittVector.map (p := p) k) he
      rw [TruncatedWittVector.map_comp, TruncatedWittVector.map_comp] at e
      exact RingHom.congr_fun e x }

/-- The Witt coefficient pullback respects all truncation maps. -/
@[expose] def changeTower (h : Compatible S T v p F F' b b' α) :
    W ⟶ (levelwise (V A)).obj W' :=
  NatTrans.ofOpSequence (fun k => changeFinite S T v p F F' a a' b b' α h k) (by
    intro k
    change (W).map _ ≫ _ = _ ≫ (V A).map ((W').map (homOfLE (k.le_add_right 1)).op)
    simp only [periodTower, Functor.ofOpSequence_map_homOfLE_succ]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    exact ConcreteCategory.hom_ext _ _ fun x =>
      TruncatedWittVector.map_truncate (p := p) k.le_succ (α.app X).hom x)

variable (f : ULift.{1} ℤ_[p] →+* A)

/-- The square at finite precision. It can be checked on the section
of the constant sheaf picked out by adjunction. -/
theorem finiteSquare (h : Compatible S T v p F F' b b' α) (k : ℕ) :
    constantChange S T u p (via (modPower p k)) ≫
      (U R).map (restrictedFinite T p F' a' b' f k) ≫
      (exchange S T u v β f).app (periodTrunc p F' a' b' k) =
    restrictedFinite S p F a b f k ≫
      (push S f).map (changeFinite S T v p F F' a a' b b' α h k) := by
  let X := via (modPower p k)
  let L := constantSheaf (EtaleSite T) (ModuleCat.{1} R)
  let adj := constantSheafAdj (EtaleSite S) (ModuleCat.{1} R) (terminalIsTerminal (C := C))
  let adj' := constantSheafAdj (EtaleSite T) (ModuleCat.{1} R) (terminalIsTerminal (C := D))
  let t := (terminal.from (u.obj (⊤_ C))).op
  let r := restrictedFinite T p F' a' b' f k
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right (constantChange S T u p X),
    adj.homEquiv_naturality_right (restrictedFinite S p F a b f k)]
  have h₁ : (adj.homEquiv X ((U R).obj (L.obj X))) (constantChange S T u p X) =
      adj'.unit.app X ≫ (L.obj X).obj.map t := (adj.homEquiv X _).apply_symm_apply _
  have h₂ : (adj.homEquiv X ((push S f).obj (periodTrunc p F a b k)))
      (restrictedFinite S p F a b f k) = restrictedSections p F a b f k (op ((ν S).obj (⊤_ C))) :=
    (adj.homEquiv X _).apply_symm_apply _
  rw [h₁, h₂]
  let Y := (push T f).obj (periodTrunc p F' a' b' k)
  have e : (adj').unit.app X ≫ r.hom.app (op (⊤_ D)) =
      restrictedSections p F' a' b' f k (op ((ν T).obj (⊤_ D))) :=
    (adj'.homEquiv X Y).apply_symm_apply _
  erw [Functor.map_comp, Category.assoc, ← Category.assoc ((L.obj X).obj.map t),
    r.hom.naturality t, ← Category.assoc, ← Category.assoc, e]
  apply ConcreteCategory.hom_ext
  intro x
  let i := op ((ν T).obj (⊤_ D))
  let j := op ((ν T).obj (u.obj (⊤_ C)))
  let z := op ((ν S).obj (⊤_ C))
  let d := (F'.obj.map ((ν T).map t.unop).op).hom
  let g := (F'.obj.map (β.hom.app (⊤_ C)).op).hom
  exact (congrArg (TruncatedWittVector.map k g)
      (RingHom.congr_fun (finiteScalar_map p k (a' i) (a' j) d) x)).trans
    ((RingHom.congr_fun (finiteScalar_map p k (a' j) (a' (v.op.obj z)) g) x).trans
      (RingHom.congr_fun (finiteScalar_map p k (a z) (a' (v.op.obj z)) (α.app z).hom) x).symm)

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
