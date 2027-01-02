module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricSigma
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineGeometricCochainsRestriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Evaluation

/-!
# Geometric Frobenius on evaluated crystalline cochains

Complete, Theorem II.3.8.2.1, pp. 208–209. A family of lifts on the joint
diagram of precisions and charts gives a transformation on all big modules.
Applying it to a resolution and then comparing resolutions gives a strict
map of towers of cochains. The scalar twist is pointwise restriction.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

universe u v

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat instHasSheafifyBigAddCommGrpCat

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Twist

/-- Pointwise scalar restriction on both levels of a tower. -/
@[expose] def twist (C : Type u) [SmallCategory C] {D : Type u} [CommRing D] (σ : D →+* D) :
    (ℕᵒᵖ ⥤ C ⥤ ModuleCat.{v} D) ⥤ ℕᵒᵖ ⥤ C ⥤ ModuleCat.{v} D :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj
    ((Functor.whiskeringRight C _ _).obj (ModuleCat.restrictScalars σ))

instance twist_additive (C : Type u) [SmallCategory C] {D : Type u} [CommRing D] (σ : D →+* D) :
    (twist.{u,v} C σ).Additive where
  map_add := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    (ModuleCat.restrictScalars σ).map_add))

private theorem pull_smul {B : Type*} [Category* B] {O : Bᵒᵖ ⥤ RingCat.{u}}
    (M : PresheafOfModules.{v} O) {a b : Bᵒᵖ} (t : a ⟶ b) (r : O.obj a) (s : O.obj b)
    (h : O.map t r = s) (x : M.obj a) :
    M.presheaf.map t (r • x) = s • (show M.obj b from M.presheaf.map t x) := by
  subst s
  exact M.map_smul t r x

/-- The constant tower on a module, for the source of a section-evaluation cone. -/
@[expose] def constantTower (C : Type u) [SmallCategory C] (D : Type u) [CommRing D] :
    ModuleCat.{u+1} D ⥤ ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} D :=
  Functor.const C ⋙ Functor.const ℕᵒᵖ

instance constantTower_additive (C : Type u) [SmallCategory C] (D : Type u) [CommRing D] :
    (constantTower C D).Additive where
  map_add := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => rfl))

/-- Restrict a semilinear map of complexes around a commuting scalar square. -/
@[expose] def restrictCochains {D A : Type u} [CommRing D] [CommRing A]
    (ρ : D →+* A) (φ : A →+* A) (σ : D →+* D) (h : φ.comp ρ = ρ.comp σ)
    {X Y : CochainComplex (ModuleCat.{u+1} A) ℤ}
    (k : X ⟶ (mc (ModuleCat.restrictScalars φ)).obj Y) :
    (mc (ModuleCat.restrictScalars ρ)).obj X ⟶
      (mc (ModuleCat.restrictScalars σ)).obj ((mc (ModuleCat.restrictScalars ρ)).obj Y) :=
  (mc (ModuleCat.restrictScalars ρ)).map k ≫
    (((ModuleCat.restrictScalarsComp ρ φ).inv ≫
      (ModuleCat.restrictScalarsComp' σ ρ (φ.comp ρ) h).hom).mapHomologicalComplex (.up ℤ)).app Y

end Twist

section Comparison

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  {P : A ⥤ A} {E : A ⥤ B} {U : B ⥤ B} [P.PreservesZeroMorphisms]
  [E.PreservesZeroMorphisms] [U.PreservesZeroMorphisms]

/-- Apply a natural transformation degreewise and follow it by a comparison of complexes. -/
private def mapWithComparison (α : E ⟶ P ⋙ E ⋙ U) {X Y : CochainComplex A ℤ}
    (τ : (mc P).obj X ⟶ Y) :
    (mc E).obj X ⟶ (mc U).obj ((mc E).obj Y) :=
  (α.mapHomologicalComplex (.up ℤ)).app X ≫ (mc U).map ((mc E).map τ)

private theorem comparison_zero (α : E ⟶ P ⋙ E ⋙ U) {X Y : CochainComplex A ℤ}
    (τ : (mc P).obj X ⟶ Y) {M : A} (i : M ⟶ X.X 0) (j : P.obj M ⟶ Y.X 0)
    (h : P.map i ≫ τ.f 0 = j) :
    E.map i ≫ (mapWithComparison α τ).f 0 = α.app M ≫ U.map (E.map j) := by
  change E.map i ≫ α.app _ ≫ U.map (E.map (τ.f 0)) = _
  rw [← Category.assoc, α.naturality i, Category.assoc, Functor.comp_map, Functor.comp_map,
    ← U.map_comp, ← E.map_comp, h]

end Comparison

section Diagram

variable {D : Type u} [CommRing D] {p : Nat.Primes}
local instance cochainsPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}
  {C : Type u} [SmallCategory C]

local notation "S" => site p γ g
local notation "R" => moduleRestrictι (site p γ g)

/-- Lifts over the given base Frobenius, compatible with every arrow of the
joint diagram, including arrows changing precision. -/
structure LiftFamily (T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ) (σ : D →+* D) where
  dp : γ.IsDPMorphism γ σ
  modPrime : ∀ x, ∃ y, σ x - x ^ p.val = p.val * y
  lift (a : ℕᵒᵖ × C) : GeometricLift (geometricSituation p γ g σ dp modPrime) (T.obj a).unop
  natural {a b : ℕᵒᵖ × C} (f : a ⟶ b) :
    (lift b).ambient ≫ (T.map f).unop.hom.targetHom =
      (T.map f).unop.hom.targetHom ≫ (lift a).ambient

variable {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ} {σ : D →+* D}
  (L : LiftFamily T σ)

local notation "F" => geometricSituation p γ g σ L.dp L.modPrime

/-- Change of base on big modules for the Frobenius of the family. -/
@[expose] def LiftFamily.pullback : BigModuleSheaf S ⥤ BigModuleSheaf S :=
  changeBaseBigModulePullback (F).global (F).global (F).specSigma (F).frobenius
    (F).toClosedFiber_comp_closedFiberMap_specSigma

instance LiftFamily.pullback_additive : L.pullback.Additive where
  map_add := by intros; rfl

local notation "P" => LiftFamily.pullback L
local notation "E" => moduleRestrictι (site p γ g) ⋙ evaluate T
local notation "V" M:arg a:arg =>
  valueModule p γ g (Functor.obj (moduleRestrictι (site p γ g)) M) (Functor.obj T a)

/-- The square of pullbacks in the big site, in the direction used by presheaves. -/
theorem LiftFamily.square {a b : ℕᵒᵖ × C} (f : a ⟶ b) :
    ((T.map f).unop.hom).op ≫ (L.lift b).hom.op =
      (L.lift a).hom.op ≫ ((F).frobeniusChangeBase.map (T.map f).unop.hom).op :=
  congrArg Quiver.Hom.op ((L.lift b).natural (L.lift a) (T.map f).unop (L.natural f))

/-- Pullback on values is semilinear over the given endomorphism of the base ring. -/
@[expose] def pullValue (M : BigModuleSheaf S) (a : ℕᵒᵖ × C) :
    V M a ⟶ (ModuleCat.restrictScalars σ).obj (V ((P).obj M) a) :=
  ModuleCat.ofHom (X := V M a) (Y := (ModuleCat.restrictScalars σ).obj (V ((P).obj M) a))
    { toFun := fun x => M.val.presheaf.map (L.lift a).hom.op x
      map_add' := fun x y => map_add (M.val.presheaf.map (L.lift a).hom.op).hom x y
      map_smul' := fun d x => by
          exact pull_smul M.val (L.lift a).hom.op (scalarsAt p γ g (T.obj a) d)
            (scalarsAt p γ g (T.obj a) (σ d)) ((L.lift a).sectionScalars_map L.dp L.modPrime d) x }

/-- The value before applying the comparison of resolutions. -/
theorem pullValue_apply (M : BigModuleSheaf S) (a : ℕᵒᵖ × C) (x : V M a) :
    pullValue L M a x = M.val.presheaf.map (L.lift a).hom.op x := rfl

/-- Pullback is natural simultaneously in the chart and precision variables. -/
theorem pullValue_natural (M : BigModuleSheaf S) {a b : ℕᵒᵖ × C} (f : a ⟶ b) :
    valueRestrict p γ g ((R).obj M) (T.map f) ≫ pullValue L M b =
      pullValue L M a ≫ (ModuleCat.restrictScalars σ).map
        (valueRestrict p γ g ((R).obj ((P).obj M)) (T.map f)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have e := congrArg M.val.presheaf.map (L.square f)
  exact ConcreteCategory.congr_hom (((M.val.presheaf.map_comp _ _).symm.trans e).trans
    (M.val.presheaf.map_comp _ _)) x

/-- Geometric pullback on the tower obtained by evaluating a restricted big module. -/
@[expose] def pullTower : E ⟶ P ⋙ E ⋙ twist C σ where
  app M := Functor.curry.map (X := T ⋙ (values p γ g).obj ((R).obj M))
    (Y := T ⋙ (values p γ g).obj ((R).obj ((P).obj M)) ⋙ ModuleCat.restrictScalars σ)
    { app := pullValue L M
      naturality := fun _ _ t => pullValue_natural L M t }
  naturality _ _ k := NatTrans.ext (funext fun n => NatTrans.ext (funext fun c =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (PresheafOfModules.naturality_apply k.val (L.lift (n, c)).hom.op x).symm)))

local notation "O" => crystallineStructureSheaf (site p γ g)
local notation "B" => Functor.obj (bigModuleULift (site p γ g)) (SheafOfModules.unit O)
local notation "U" => twist C σ

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The action of the ambient
divided power lifts on the tower of functions. -/
@[expose] def functionMap : functionTower T ⟶ (twist C σ).obj (functionTower T) :=
  Functor.curry.map (X := T ⋙ functions p γ g)
    (Y := T ⋙ functions p γ g ⋙ ModuleCat.restrictScalars σ)
    { app := fun a => ModuleCat.ofHom (X := (functions p γ g).obj (T.obj a))
        (Y := (ModuleCat.restrictScalars σ).obj ((functions p γ g).obj (T.obj a)))
        { toFun := (GlobalCrystallineSituation.structureSheaf S).map (L.lift a).hom.op
          map_add' := map_add ((GlobalCrystallineSituation.structureSheaf S).map
            (L.lift a).hom.op).hom
          map_smul' := fun d x =>
            (map_mul ((GlobalCrystallineSituation.structureSheaf S).map
              (L.lift a).hom.op).hom (scalarsAt p γ g (T.obj a) d) x).trans
              (congrArg (· * (L.lift a).ambient.hom.appTop x)
                ((L.lift a).sectionScalars_map L.dp L.modPrime d)) }
      naturality := fun a b t => ModuleCat.hom_ext (LinearMap.ext fun x => by
        let H := GlobalCrystallineSituation.structureSheaf S
        have e := congrArg H.map (L.square t)
        exact ConcreteCategory.congr_hom (((H.map_comp _ _).symm.trans e).trans
          (H.map_comp _ _)) x) }

/-- Functions transform by pullback along the given ambient lift. -/
theorem functionMap_apply (m : ℕᵒᵖ) (c : C) (x : ((functionTower T).obj m).obj c) :
    ((functionMap L).app m).app c x = (L.lift (m, c)).ambient.hom.appTop x := rfl

/-- On the lifted unit the transformation is the universe lift of the action on functions. -/
theorem pullTower_unit :
    (pullTower L).app B = (towerLift C D).map (functionMap L) := by
  exact NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

section Resolutions

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The strict semilinear map
of complexes of towers, before taking any limits. -/
def towerMap (I J : CochainComplex (BigModuleSheaf S) ℤ)
    (τ : (mc (P)).obj I ⟶ J) :
    (mc (E)).obj I ⟶ (mc (U)).obj ((mc (E)).obj J) :=
  mapWithComparison (pullTower L) τ

/-- First pull a value back to the changed thickening, then compare at the original one. -/
theorem towerMap_apply (I J : CochainComplex (BigModuleSheaf S) ℤ)
    (τ : (mc (P)).obj I ⟶ J)
    (n : ℤ) (m : ℕᵒᵖ) (c : C) (x : V (I.X n) (m, c)) :
    (((towerMap L I J τ).f n).app m).app c x =
      (τ.f n).val.app (op (T.obj (m, c)).unop.obj)
        ((I.X n).val.presheaf.map (L.lift (m, c)).hom.op x) := by rfl

/-- The square with the degree zero inclusions commutes strictly on the whole tower. -/
theorem towerMap_inclusion (I J : CochainComplex (BigModuleSheaf S) ℤ)
    (τ : (mc (P)).obj I ⟶ J)
    (i : B ⟶ I.X 0) (j : (P).obj B ⟶ J.X 0)
    (hτ : (P).map i ≫ τ.f 0 = j) :
    (E).map i ≫ (towerMap L I J τ).f 0 =
      (towerLift C D).map (functionMap L) ≫ (U).map ((E).map j) :=
  (comparison_zero (pullTower L) τ i j hτ).trans
    (congrArg (· ≫ (U).map ((E).map j)) (pullTower_unit L))

/-- For the two resolutions of the lifted unit, the comparison condition in
`exists_comparison` suffices for compatibility with the inclusions. -/
theorem towerMap_inclusionZero (I : InjectiveResolution B) (J : InjectiveResolution ((P).obj B))
    (τ : (mc (P)).obj I.cochainComplex ⟶ J.cochainComplex)
    (hτ : (P).map I.inclusionZero ≫ τ.f 0 = J.inclusionZero) :
    (E).map I.inclusionZero ≫ (towerMap L I.cochainComplex J.cochainComplex τ).f 0 =
      (towerLift C D).map (functionMap L) ≫ (U).map ((E).map J.inclusionZero) :=
  towerMap_inclusion L _ _ τ I.inclusionZero J.inclusionZero hτ

/-- Naturality on the joint index for an arbitrary change of precision and chart. -/
theorem towerMap_natural (I J : CochainComplex (BigModuleSheaf S) ℤ)
    (τ : (mc (P)).obj I ⟶ J) (n : ℤ) {a b : ℕᵒᵖ × C} (f : a ⟶ b) :
    valueRestrict p γ g ((R).obj (I.X n)) (T.map f) ≫
        (((towerMap L I J τ).f n).app b.1).app b.2 =
      (((towerMap L I J τ).f n).app a.1).app a.2 ≫
        (ModuleCat.restrictScalars σ).map
          (valueRestrict p γ g ((R).obj (J.X n)) (T.map f)) := by
  let k := (values p γ g).map ((R).map (τ.f n))
  let q := ModuleCat.restrictScalars.{u+1} σ
  exact (Category.assoc _ (pullValue L (I.X n) b) (q.map (k.app (T.obj b)))).symm.trans
    ((congrArg (· ≫ q.map (k.app (T.obj b))) (pullValue_natural L (I.X n) f)).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullValue L (I.X n) a ≫ ·)
        (((q.map_comp _ _).symm.trans (congrArg q.map (k.naturality (T.map f)))).trans
          (q.map_comp _ _))).trans (Category.assoc _ _ _).symm)))

/-- The scalar in the original target module is acted on by σ. -/
theorem towerMap_smul (I J : CochainComplex (BigModuleSheaf S) ℤ)
    (τ : (mc (P)).obj I ⟶ J) (n : ℤ) (m : ℕᵒᵖ) (c : C) (d : D) (x : V (I.X n) (m, c)) :
    (((towerMap L I J τ).f n).app m).app c (d • x) =
      σ d • (show V (J.X n) (m, c) from (((towerMap L I J τ).f n).app m).app c x) :=
  map_smul ((((towerMap L I J τ).f n).app m).app c).hom d x

/-- The differential square commutes as an equality of maps of towers. -/
theorem towerMap_comm (I J : CochainComplex (BigModuleSheaf S) ℤ)
    (τ : (mc (P)).obj I ⟶ J) (n k : ℤ) :
    (towerMap L I J τ).f n ≫ (U).map ((E).map (J.d n k)) =
      (E).map (I.d n k) ≫ (towerMap L I J τ).f k :=
  (towerMap L I J τ).comm n k

end Resolutions

section Cones

local notation "ρ" => scalars p γ g
local notation "ΓD" => bigBaseModuleGlobalSections (site p γ g) ⋙ ModuleCat.restrictScalars ρ
local notation "Δ" => constantTower C D

variable (T)

/-- The tautological cone over all precisions and charts, natural in the small module. -/
@[expose] def smallCone : sections p γ g ⋙ Δ ⟶ evaluate T where
  app M :=
    { app := fun n =>
        { app := fun c => ModuleCat.ofHom (X := (sections p γ g).obj M)
            (Y := valueModule p γ g M (T.obj (n, c)))
            { toFun := fun x => (show M.sections from x).val (T.obj (n, c))
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          naturality := fun c d t => ModuleCat.hom_ext (LinearMap.ext fun x =>
            ((show M.sections from x).property (T.map (X := (n, c)) (Y := (n, d)) (𝟙 n, t))).symm) }
      naturality := fun n m t => NatTrans.ext (funext fun c =>
        ModuleCat.hom_ext (LinearMap.ext fun x =>
          ((show M.sections from x).property (T.map (X := (n, c)) (Y := (m, c)) (t, 𝟙 c))).symm)) }
  naturality _ _ _ := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- Evaluate a big section by restricting it to the small site and taking the small cone. -/
@[expose] def bigCone : ΓD ⋙ Δ ⟶ E where
  app M :=
    { app := fun n =>
        { app := fun c => ModuleCat.ofHom (X := (ΓD).obj M)
            (Y := V M (n, c))
            { toFun := fun x => (show M.sections from x).val (op (T.obj (n, c)).unop.obj)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          naturality := fun c d t => ModuleCat.hom_ext (LinearMap.ext fun x =>
            ((show M.sections from x).property
              (T.map (X := (n, c)) (Y := (n, d)) (𝟙 n, t)).unop.hom.op).symm) }
      naturality := fun n m t => NatTrans.ext (funext fun c =>
        ModuleCat.hom_ext (LinearMap.ext fun x =>
          ((show M.sections from x).property
            (T.map (X := (n, c)) (Y := (m, c)) (t, 𝟙 c)).unop.hom.op).symm)) }
  naturality _ _ _ := NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

/-- The cone reads the component at the underlying big thickening. -/
theorem bigCone_apply (M : BigModuleSheaf S) (x : M.sections) (m : ℕᵒᵖ) (c : C) :
    (((bigCone T).app M).app m).app c x = x.val (op (T.obj (m, c)).unop.obj) := rfl

variable {T}

/-- Evaluating a section after geometric pullback just reads the same section
at the Frobenius-changed thickening. -/
theorem pullValue_section (M : BigModuleSheaf S) (x : M.sections) (m : ℕᵒᵖ) (c : C) :
    pullValue L M (m, c) ((((bigCone T).app M).app m).app c x) =
      x.val (op ((F).frobeniusChangeBase.obj (T.obj (m, c)).unop.obj)) :=
  (pullValue_apply L M (m, c) _).trans (x.property (L.lift (m, c)).hom.op)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The geometric action on big
sections intertwines the tautological cones in every degree and at every
joint index. The equality is before passage to cohomology. -/
theorem towerMap_cones (I : InjectiveResolution B) (J : InjectiveResolution ((P).obj B))
    (τ : (mc (P)).obj I.cochainComplex ⟶ J.cochainComplex)
    (n : ℤ) (x : (I.cochainComplex.X n).sections) (m : ℕᵒᵖ) (c : C) :
    (((towerMap L I.cochainComplex J.cochainComplex τ).f n).app m).app c
      ((((bigCone T).app (I.cochainComplex.X n)).app m).app c x) =
    (((bigCone T).app (J.cochainComplex.X n)).app m).app c
      (show (J.cochainComplex.X n).sections from (cochainMap F I J τ).f n x) := by
  refine (towerMap_apply L _ _ τ n m c _).trans ?_
  refine (congrArg (fun y => (τ.f n).val.app (op (T.obj (m, c)).unop.obj) y)
    (pullValue_section L _ x m c)).trans ?_
  exact ((bigCone_apply T _ _ m c).trans
    (cochainMap_apply F I J τ n x (op (T.obj (m, c)).unop.obj))).symm

/-- The big section map over the original affine base, with its scalar twist. -/
@[expose] def sectionAction (I : InjectiveResolution B) (J : InjectiveResolution ((P).obj B))
    (τ : (mc (P)).obj I.cochainComplex ⟶ J.cochainComplex) :
    (mc (ΓD)).obj I.cochainComplex ⟶
      (mc (ModuleCat.restrictScalars σ)).obj ((mc (ΓD)).obj J.cochainComplex) :=
  restrictCochains ρ (baseChangeRingHom («S» := (F).global) (S' := (F).global) (F).specSigma)
    σ ((congrArg (fun φ => RingHom.comp φ ρ) (baseChangeRingHom_specSigma F)).trans
      (geometricSituation_sigma_scalars p γ g σ L.dp L.modPrime)) (cochainMap F I J τ)

/-- The cone comparison as an equality of morphisms of complexes of towers. -/
theorem towerMap_square (I : InjectiveResolution B) (J : InjectiveResolution ((P).obj B))
    (τ : (mc (P)).obj I.cochainComplex ⟶ J.cochainComplex) :
    ((bigCone T).mapHomologicalComplex (.up ℤ)).app I.cochainComplex ≫
      towerMap L I.cochainComplex J.cochainComplex τ =
    (mc (Δ)).map (sectionAction L I J τ) ≫
      (mc (U)).map (((bigCone T).mapHomologicalComplex (.up ℤ)).app J.cochainComplex) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact NatTrans.ext (funext fun m => NatTrans.ext (funext fun c =>
    ModuleCat.hom_ext (LinearMap.ext fun x => towerMap_cones L I J τ n x m c)))

/-- Restriction and comparison of resolutions intertwine the big and small cones. -/
theorem restrictionMap_square (I : InjectiveResolution B)
    (K : InjectiveResolution ((R).obj B)) (t : (mc (R)).obj I.cochainComplex ⟶ K.cochainComplex) :
    ((bigCone T).mapHomologicalComplex (.up ℤ)).app I.cochainComplex ≫
      (mc (evaluate T)).map t =
    (mc (Δ)).map ((mc (ModuleCat.restrictScalars ρ)).map (restrictionMap F I K t)) ≫
      ((smallCone T).mapHomologicalComplex (.up ℤ)).app K.cochainComplex := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact NatTrans.ext (funext fun m => NatTrans.ext (funext fun c =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (restrictionMap_apply F I K t n x (T.obj (m, c))).symm)))

end Cones

end Diagram

end Masullo.ADIV.PrimeComparison.CrystallineTower.Geometric
