module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Canonical
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTowerComparison_Evaluation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_PrecisionLimit

/-!
# The canonical map from the crystalline tower to a tower of functions

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `T` be a diagram of affine thickenings in the small crystalline site over `D`, indexed by the
precisions and by a small category `C`, which satisfies `Reaches`. Let `F` be a tower of diagrams of
`D`-modules with a map `e` from the tower of functions on `T`. Let `R` be a resolution of the
structure sheaf and `J` a resolution of `F`. We construct the map `towerMap` from `siteTower R` to
`coherentPlus J` in the derived category of towers:

* restrict sections over the finite sites to `T` (`sectionMap`);
* the evaluation of `R` on `T` resolves the functions (`evaluate_quasiIso`), so `e` extends to a map
  from it to `J` in the next module universe, unique up to homotopy;
* take limits over `C`.

The map does not depend on the extension, and it is compatible with changes of `R` and `J`. Its
level `n` is the map `levelMap`, given by the same construction at the single precision `n`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
attribute [local instance] HasDerivedCategory.standard

universe u

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

attribute [local instance] largeModules_limits

section Family

variable {V : Type u} [CommRing V] {M : Type*} [Category* M] [Abelian M]
  {C : Type u} [SmallCategory C] {X : ℕ → M ⥤ ModuleCat.{u+1} V} [∀ n, (X n).Additive]
  (s : (n : ℕ) → (X (n+1) ⟶ X n)) {E : M ⥤ ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u+1} V} [E.Additive]
  {N : M} {F : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} V}

private theorem paste_level {A : Type*} [Category* A] {x y z w v : A} (i : x ≅ y) (k : y ≅ z)
    (f : w ≅ z) {m : x ⟶ v} {c : y ⟶ v} {c' : z ⟶ v} (h : m = i.hom ≫ c) (h' : k.hom ≫ c' = c) :
    (i ≪≫ k ≪≫ f.symm).inv ≫ m = f.hom ≫ c' := by
  subst h h'
  simp

private theorem family_factor (K : CochainComplex M ℤ) (n : ℕ) :
    (familyDerivedLevel s K n).hom = ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj
      (op n)).mapDerivedCategoryFactors.hom.app (familyComplex s K) :=
  (congrArg (_ ≫ ·) (Q.map_id _)).trans (Category.comp_id _)

-- The level of the canonical map, for the tower of values of a sequence of functors.
private theorem family_level
    (R₀ : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor M 0).obj N))
    {W : ℕ → DerivedCategory (ModuleCat.{u+1} V)}
    (f : (n : ℕ) → (W n ≅ Q.obj ((mc (X n)).obj R₀.cocomplex)))
    (R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor M 0).obj N))
    (e : E.obj N ⟶ (towerLift C V).obj F) (J : InjectiveResolution F)
    (a : familyTower s ⟶ E ⋙ (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u+1} V) _).obj lim)
    {n : ℕ} (b : X n ⟶ (E ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} V)).obj (op n)) ⋙ lim)
    (hb : ∀ A, (a.app A).app (op n) = b.app A)
    (hR : QuasiIso ((mc E).map R.ι)) (hR₀ : QuasiIso ((mc E).map R₀.ι))
    (L : InjectiveResolution (F.obj (op n))) :
    (modelLevelIso s R₀ f R n).inv ≫ ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).map
        (canonicalMap (X := familyTower s) (U := towerLift C V)
          (L := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u+1} V) _).obj lim)
          (G := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u} V) _).obj (largeLimit C V))
          R e J a (towerLimitLift C V).hom hR)).app (op n) ≫
          (towerValueLevelIso (largeLimit C V) (op n) J L).hom =
      (f n).hom ≫ canonicalMap (X := X n)
        (E := E ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} V)).obj (op n)) (U := diagramLift C V)
        (L := lim) (G := largeLimit C V) R₀ (e.app (op n)) L b (largeLimitLift C V).hom
        (level_quasiIso R₀ hR₀ (op n)) := by
  have : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagramLift C V)).PreservesInjectiveObjects :=
    towerLift_injective C V
  obtain rfl : Functor.whiskerRight a ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op n)) = b :=
    NatTrans.ext (funext hb)
  have h₁ := canonicalMap_level (U := diagramLift C V) (L := lim) (G := largeLimit C V) R
    e J a (largeLimitLift C V).hom hR (op n) L
  have h₂ := canonicalMap_source (X := X n)
    (E := E ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} V)).obj (op n))
    (U := diagramLift C V) (L := lim) (G := largeLimit C V) R R₀ (e.app (op n)) L
    (Functor.whiskerRight a ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op n)))
    (largeLimitLift C V).hom (level_quasiIso R hR (op n)) (level_quasiIso R₀ hR₀ (op n))
    (compareMap R R₀) (compareMap_spec R R₀)
  refine paste_level (familyDerivedLevel s R.cocomplex n) (compareIso (X n) R R₀) (f n)
    (h₁.trans ?_) h₂
  exact congrArg (· ≫ _) (family_factor s R.cocomplex n).symm

end Family

variable {D : Type u} [CommRing D] {p : Nat.Primes}
local instance towerMapFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  {γ : DividedPowers (Ideal.span {(p.val : D)})}
  {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)}))}

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat

variable {C : Type u} [SmallCategory C]
  {T : ℕᵒᵖ × C ⥤ (CrystallineThickening (site p γ g))ᵒᵖ}
  {F F' : ℕᵒᵖ ⥤ C ⥤ ModuleCat.{u} D}

section Tower

/-- The values of the structure sheaf on `T`, mapped to `F` in the next module universe. -/
@[expose] def unitMap (e : functionTower T ⟶ F) :
    (evaluate T).obj (Stacks.SheafOfModules.uliftUnit.{u+1}
      (SmallSite.structureSheaf (site p γ g))) ⟶ (towerLift C D).obj F :=
  (evaluateUnit T).hom ≫ (towerLift C D).map e

private theorem unitMap_comp (e : functionTower T ⟶ F) (k : F ⟶ F') :
    unitMap e ≫ (towerLift C D).map k = unitMap (e ≫ k) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((towerLift C D).map_comp e k).symm)

variable (R R' : SiteResolution p γ g) (e : functionTower T ⟶ F) (J : InjectiveResolution F)
  (J' : InjectiveResolution F')

/-- The map of the next definition, between the objects of the unbounded derived category. -/
@[expose] def towerMapUnbounded
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T) :
    Plus.ι.obj (siteTower R) ⟶ Plus.ι.obj (coherentPlus J) :=
  canonicalMap (X := sectionTower p γ g) (E := evaluate T) (U := towerLift C D)
    (L := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D) _).obj lim)
    (G := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u} D) _).obj (largeLimit C D))
    R (unitMap e) J (sectionMap hr) (towerLimitLift C D).hom (evaluate_quasiIso T hT R)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical map in the derived category of towers
from the tower of the small crystalline site to the coherent derived sections of `F`, given by
evaluation at the affine thickenings of `T`. -/
@[expose] def towerMap
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T) :
    siteTower R ⟶ coherentPlus J :=
  Plus.ι.preimage (towerMapUnbounded R e J hT hr)

/-- The underlying map in the unbounded derived category. -/
theorem towerMap_underlying
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T) :
    Plus.ι.map (towerMap R e J hT hr) = towerMapUnbounded R e J hT hr :=
  Plus.ι.map_preimage _

/-- The canonical map is represented by a strict map of complexes of towers, for every extension `y`
of `e` to the resolutions. -/
theorem towerMap_strict
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (y : (mc (evaluate T)).obj R.cocomplex ⟶ (mc (towerLift C D)).obj J.cochainComplex)
    (hy : Extends R (unitMap e) J y) : Plus.ι.map (towerMap R e J hT hr) =
      Q.map (strictMap (X := sectionTower p γ g)
        (L := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D) _).obj lim)
        (G := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u} D) _).obj (largeLimit C D))
        R J (sectionMap hr) (towerLimitLift C D).hom y) :=
  (towerMap_underlying R e J hT hr).trans
    (canonicalMap_eq R (unitMap e) J _ _ (evaluate_quasiIso T hT R) y hy)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical map is compatible with a change of the
resolution of the structure sheaf. -/
theorem towerMap_siteChange
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T) :
    (siteChange R R').hom ≫ towerMap R' e J hT hr = towerMap R e J hT hr := by
  refine Plus.ι.map_injective ((Plus.ι.map_comp _ _).trans ?_)
  rw [towerMap_underlying, towerMap_underlying,
    siteChange_eq R R' (compareMap R R') (compareMap_spec R R')]
  exact canonicalMap_source R R' (unitMap e) J _ _ (evaluate_quasiIso T hT R)
    (evaluate_quasiIso T hT R') (compareMap R R') (compareMap_spec R R')

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The canonical map is compatible with maps of towers
`F ⟶ F'`, for arbitrary resolutions of `F` and `F'`. -/
theorem towerMap_target
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (k : F ⟶ F') :
    towerMap R e J hT hr ≫ towerValuePlusMap (largeLimit C D) k J J' =
      towerMap R (e ≫ k) J' hT hr := by
  refine Plus.ι.map_injective ((Plus.ι.map_comp _ _).trans ?_)
  have h₁ := canonicalMap_target (X := sectionTower p γ g) (E := evaluate T)
    (U := towerLift C D) (L := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D) _).obj lim)
    (G := (Functor.whiskeringRight ℕᵒᵖ (C ⥤ ModuleCat.{u} D) _).obj (largeLimit C D))
    R (unitMap e) J J' (sectionMap hr) (towerLimitLift C D).hom k (evaluate_quasiIso T hT R)
  rw [unitMap_comp] at h₁
  exact (congrArg₂ (fun a b => a ≫ b) (towerMap_underlying R e J hT hr)
    (towerValuePlusMap_eq (largeLimit C D) k J J')).trans
      (h₁.trans (towerMap_underlying R (e ≫ k) J' hT hr).symm)

/-- The canonical map is compatible with a change of the resolution of `F`. -/
theorem towerMap_resolution
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (K : InjectiveResolution F) :
    towerMap R e J hT hr ≫ (towerValuePlusIso (largeLimit C D) (Iso.refl F) J K).hom =
      towerMap R e K hT hr :=
  (towerMap_target R e J K hT hr (𝟙 F)).trans
    (congrArg (fun t => towerMap R t K hT hr) (Category.comp_id e))

end Tower

section Levels

variable (R : SiteResolution p γ g) (e : functionTower T ⟶ F) (J : InjectiveResolution F) (n : ℕ)
  (L : InjectiveResolution (F.obj (op n)))

/-- The canonical map at the single precision `n`, from the sections of `R` over the finite site
`Tₙ` to the derived limit over `C` of the level `n` of `F`. -/
@[expose] def levelMap
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T) :
    Q.obj ((mc (levelSections p γ g n)).obj R.cocomplex) ⟶
    resolved (largeLimit C D) L :=
  canonicalMap (X := levelSections p γ g n)
    (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
    (U := diagramLift C D) (L := lim) (G := largeLimit C D) R ((unitMap e).app (op n)) L
    (sectionLevel hr n) (largeLimitLift C D).hom
    (level_quasiIso R (evaluate_quasiIso T hT R) (op n))

/-- The strict map of complexes at the precision `n`, for an extension `y` of `e` to the
resolutions: restrict the sections of `R` over `Tₙ` to the thickenings of `T`, apply `y` and take
the limit over `C`. -/
@[expose] def levelStrict (hr : Reaches T)
    (y : (mc (evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))).obj R.cocomplex ⟶
      (mc (diagramLift C D)).obj L.cochainComplex) :
    (mc (levelSections p γ g n)).obj R.cocomplex ⟶ (mc (largeLimit C D)).obj L.cochainComplex :=
  strictMap (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
    (L := lim) R L (sectionLevel hr n) (largeLimitLift C D).hom y

/-- Extensions of the level `n` of `e` exist. -/
theorem levelExtension_exists
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) : ∃ y, Extends
    (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
    (U := diagramLift C D) R ((unitMap e).app (op n)) L y :=
  extends_exists (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
    (U := diagramLift C D) R ((unitMap e).app (op n)) L
    (level_quasiIso R (evaluate_quasiIso T hT R) (op n))

/-- Every extension of the level `n` of `e` computes the canonical map. -/
theorem levelMap_strict
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (y : (mc (evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))).obj R.cocomplex ⟶
      (mc (diagramLift C D)).obj L.cochainComplex)
    (hy : Extends (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
      (U := diagramLift C D) R ((unitMap e).app (op n)) L y) :
    levelMap R e n L hT hr = Q.map (levelStrict R n L hr y) :=
  canonicalMap_eq (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
    (U := diagramLift C D) (L := lim) R ((unitMap e).app (op n)) L (sectionLevel hr n)
    (largeLimitLift C D).hom (level_quasiIso R (evaluate_quasiIso T hT R) (op n)) y hy

/-- The canonical map at the precision `n` is an isomorphism if and only if the strict map of
complexes is a quasi-isomorphism. -/
theorem levelMap_isIso_iff
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (y : (mc (evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))).obj R.cocomplex ⟶
      (mc (diagramLift C D)).obj L.cochainComplex)
    (hy : Extends (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
      (U := diagramLift C D) R ((unitMap e).app (op n)) L y) :
    IsIso (levelMap R e n L hT hr) ↔ QuasiIso (levelStrict R n L hr y) := by
  rw [levelMap_strict R e n L hT hr y hy]
  exact isIso_Q_map_iff_quasiIso (ModuleCat.{u+1} D) (levelStrict R n L hr y)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The level `n` of the canonical map of towers is the
canonical map at the precision `n`, computed by the resolution which defines the finite crystalline
term. The resolution `L` is arbitrary. -/
theorem towerMap_level
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T) :
    (siteLevelIso R n).inv ≫ ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).map
        (Plus.ι.map (towerMap R e J hT hr))).app (op n) ≫
          (towerValueLevelIso (largeLimit C D) (op n) J L).hom =
      (finiteIso p γ g n).hom ≫ levelMap (resolution p γ g) e n L hT hr := by
  rw [towerMap_underlying]
  exact family_level (SiteTower.restrictStep p γ g) (resolution p γ g) (finiteIso p γ g) R
    (unitMap e) J (sectionMap hr) (sectionLevel hr n) (fun _ => rfl)
    (evaluate_quasiIso T hT R) (evaluate_quasiIso T hT (resolution p γ g)) L

end Levels

section Precision

variable (p γ g) in
/-- The strict complex of sections over the finite site `Tₙ` which computes the finite crystalline
term at the precision `n+1`. -/
@[expose] def finiteComplex (n : ℕ) : CochainComplex (ModuleCat.{u+1} D) ℤ :=
  (mc (levelSections p γ g n)).obj (resolution p γ g).cocomplex

variable (p γ g) in
/-- The finite crystalline term is computed by this complex. -/
@[expose] def finiteComplexIso (n : ℕ) : level p γ g n ≅ Q.obj (finiteComplex p γ g n) :=
  finiteIso p γ g n

variable {P : PrecisionData (Ideal.span {(p.val : D)}) C} (R : SiteResolution p γ g)
  (e : functionTower T ⟶ P.positiveTower) (J : InjectiveResolution P.positiveTower) (n : ℕ)
  (H : InjectiveResolution (P.diagram (n+1)))
  (L : InjectiveResolution (P.diagram (n+1) ⋙
    ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {(p.val : D)} ^ (n+1)))))

/-- The extensions of the level `n` of `e` to the evaluated resolution of the structure sheaf and to
the resolution `L`. They are unique up to homotopy. -/
structure LevelExtension where
  /-- The map of complexes of diagrams. -/
  map : (mc (evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))).obj
    (resolution p γ g).cocomplex ⟶ (mc (diagramLift C D)).obj L.cochainComplex
  /-- On the structure sheaf it is the level `n` of `e`, up to homotopy. -/
  extends_unit : Extends (E := evaluate T ⋙ (evaluation ℕᵒᵖ (C ⥤ ModuleCat.{u+1} D)).obj (op n))
    (U := diagramLift C D) (resolution p γ g) ((unitMap e).app (op n)) L map

/-- Extensions exist. -/
theorem levelExtension_nonempty
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) :
    Nonempty (LevelExtension e n L) :=
  let ⟨y, hy⟩ := levelExtension_exists (resolution p γ g) e n L hT
  ⟨⟨y, hy⟩⟩

variable {e n L} in
/-- The strict map of complexes at the precision `n+1`. It restricts the sections over `Tₙ` to the
thickenings of `T`, applies the extension `y` and takes the limit over `C`. -/
@[expose] def precisionStrict (hr : Reaches T) (y : LevelExtension e n L) :
    finiteComplex p γ g n ⟶ (mc (largeLimit C D)).obj L.cochainComplex :=
  levelStrict (F := P.positiveTower) (resolution p γ g) n L hr y.map

private theorem paste_precision {A : Type*} [Category* A] {x y z w v r : A} {i : x ⟶ y} {m : y ⟶ z}
    {t : z ⟶ v} {t' : z ⟶ w} {k : w ⟶ v} {f : x ⟶ r} {c : r ⟶ w} (h : t = t' ≫ k)
    (h' : i ≫ m ≫ t' = f ≫ c) : i ≫ m ≫ t = f ≫ c ≫ k := by
  rw [h, ← Category.assoc, ← Category.assoc, Category.assoc i, h', Category.assoc]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The level `n` of the canonical map to a tower of
reductions `P` is given by the strict map at the precision `n+1`, read over `D/pⁿ⁺¹`. All
resolutions and the extension `y` are arbitrary. -/
theorem towerMap_precision
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (y : LevelExtension e n L) :
    (siteLevelIso R n).inv ≫ ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).map
        (Plus.ι.map (towerMap R e J hT hr))).app (op n) ≫ (coherentLevelIso P J n H).hom =
      (finiteComplexIso p γ g n).hom ≫ Q.map (precisionStrict hr y) ≫
        (restrictedLevelIso (Ideal.Quotient.mk (Ideal.span {(p.val : D)} ^ (n+1))) L H).hom :=
  (paste_precision (coherentLevelIso_eq P J n H L) (towerMap_level R e J n L hT hr)).trans
    (congrArg (fun t => (finiteIso p γ g n).hom ≫ t ≫ (restrictedLevelIso (Ideal.Quotient.mk
      (Ideal.span {(p.val : D)} ^ (n+1))) L H).hom)
        (levelMap_strict (resolution p γ g) e n L hT hr y.map y.extends_unit))

private theorem isIso_outer {A : Type*} [Category* A] {x y z w : A} (i : x ≅ y) (m : y ⟶ z)
    (k : z ≅ w) : IsIso (i.hom ≫ m ≫ k.hom) ↔ IsIso m := by
  refine ⟨fun h => ?_, fun h => inferInstance⟩
  have e : m = i.inv ≫ (i.hom ≫ m ≫ k.hom) ≫ k.inv := by simp
  rw [e]
  infer_instance

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The level `n` of the canonical map is an isomorphism
if and only if the strict map of complexes at the precision `n+1` is a quasi-isomorphism. -/
theorem towerMap_precision_isIso_iff
    (hT : ∀ x, IsAffine (T.obj x).unop.obj.thickening.target.scheme) (hr : Reaches T)
    (y : LevelExtension e n L) :
    IsIso ((siteLevelIso R n).inv ≫ ((underlying ℕᵒᵖ (ModuleCat.{u+1} D)).map
        (Plus.ι.map (towerMap R e J hT hr))).app (op n) ≫ (coherentLevelIso P J n H).hom) ↔
      QuasiIso (precisionStrict hr y) := by
  rw [towerMap_precision R e J n H L hT hr y]
  exact (isIso_outer (finiteComplexIso p γ g n) _ _).trans
    (isIso_Q_map_iff_quasiIso (ModuleCat.{u+1} D) (precisionStrict hr y))

end Precision

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
