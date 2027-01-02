module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Derived
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Resolutions

/-!
# The tower defined by a resolution

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `Lₙ` be a tower of additive functors from `C` to `V`-modules, as in
`CrystallineSiteTower_Families`, and let `R` be an injective resolution of a complex in `C`. The
values of all `Lₙ` on `R` form an object `modelTower s R` of the derived category of towers. We
show that it does not depend on `R` up to one canonical isomorphism, and we identify its levels, its
transitions and its derived limit with objects computed by another resolution `R₀`.

Scope: general homological algebra, applied to the sections over the finite crystalline sites.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower

open CategoryTheory CategoryTheory.Limits DerivedCategory Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
attribute [local instance] HasDerivedCategory.standard

universe u

variable {V : Type u} [CommRing V] {C : Type*} [Category* C] [Abelian C]
  {L : C ⥤ ModuleCat.{u+1} V} {X : ℕ → C ⥤ ModuleCat.{u+1} V}
  (s : (n : ℕ) → (X (n+1) ⟶ X n)) (a : (n : ℕ) → (L ⟶ X n)) [L.Additive] [∀ n, (X n).Additive]
  {Z : CochainComplex C ℤ}

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Construction

/-- The bounded below complex of a resolution. -/
@[expose] def resolutionPlus (R : CochainComplex.InjectiveResolution Z) :
    CochainComplex.Plus C := ⟨R.cocomplex, R.boundedBelow⟩

/-- The tower of the values of all functors on a resolution, in the derived category of towers. -/
@[expose] def modelTower (R : CochainComplex.InjectiveResolution Z) :
    DerivedCategory.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) :=
  Plus.Q.obj (familyPlus s (resolutionPlus R))

/-- The isomorphism between the towers of two resolutions. -/
@[expose] def modelChange (R R' : CochainComplex.InjectiveResolution Z) :
    modelTower s R ≅ modelTower s R' :=
  Plus.ι.preimageIso (compareIso (familyTower s) R R')

/-- Any map of resolutions over the identity, up to homotopy, induces this isomorphism. -/
theorem modelChange_eq (R R' : CochainComplex.InjectiveResolution Z)
    (x : R.cocomplex ⟶ R'.cocomplex) (h : Nonempty (Homotopy (R.ι ≫ x) R'.ι)) :
    Plus.ι.map (modelChange s R R').hom = Q.map ((mc (familyTower s)).map x) :=
  (Plus.ι.map_preimage _).trans (compareMap_eq (familyTower s) x h)

private theorem modelChange_map (R R' : CochainComplex.InjectiveResolution Z) :
    Plus.ι.map (modelChange s R R').hom = Q.map ((mc (familyTower s)).map (compareMap R R')) :=
  Plus.ι.map_preimage _

/-- The change from a resolution to itself is the identity. -/
theorem modelChange_refl (R : CochainComplex.InjectiveResolution Z) :
    modelChange s R R = Iso.refl _ :=
  Iso.ext (Plus.ι.map_injective ((modelChange_map s R R).trans (compareMap_refl _ R)))

/-- Changes of resolutions compose. -/
theorem modelChange_trans (R R' R'' : CochainComplex.InjectiveResolution Z) :
    modelChange s R R' ≪≫ modelChange s R' R'' = modelChange s R R'' := by
  refine Iso.ext (Plus.ι.map_injective ?_)
  refine (Plus.ι.map_comp _ _).trans ?_
  rw [modelChange_map, modelChange_map, modelChange_map]
  exact compareMap_trans _ R R' R''

end Construction

section Levels

variable (R₀ : CochainComplex.InjectiveResolution Z) {U : ℕ → DerivedCategory (ModuleCat.{u+1} V)}
  (f : (n : ℕ) → (U n ≅ Q.obj ((mc (X n)).obj R₀.cocomplex)))

/-- The level `n` of the tower, for an object `U n` computed by the resolution `R₀`. -/
@[expose] def modelLevelIso (R : CochainComplex.InjectiveResolution Z) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (Plus.ι.obj (modelTower s R))).obj (op n) ≅ U n :=
  familyDerivedLevel s R.cocomplex n ≪≫ compareIso (X n) R R₀ ≪≫ (f n).symm

private theorem paste_level {A : Type*} [Category* A] {x x' y y' z z' w w' : A} {a : x ⟶ x'}
    {e : x ⟶ y} {e' : x' ⟶ y'} {b : y ⟶ y'} {k : y ⟶ z} {k' : y' ⟶ z'} {c : z ⟶ z'}
    (i : w ≅ z) (i' : w' ≅ z') {t : w ⟶ w'} (ht : t = i.hom ≫ c ≫ i'.inv) (h : a ≫ e' = e ≫ b)
    (h' : b ≫ k' = k ≫ c) : a ≫ e' ≫ k' ≫ i'.inv = (e ≫ k ≫ i.inv) ≫ t := by
  subst ht
  simp only [Category.assoc, i.inv_hom_id_assoc]
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc b, h', Category.assoc]

/-- The transitions of the tower are those computed by `R₀`. -/
theorem modelLevelIso_transition (t : ∀ n, U (n+1) ⟶ U n)
    (ht : ∀ n, t n = (f (n+1)).hom ≫
      Q.map ((NatTrans.mapHomologicalComplex (s n) (.up ℤ)).app R₀.cocomplex) ≫ (f n).inv)
    (R : CochainComplex.InjectiveResolution Z) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).obj (Plus.ι.obj (modelTower s R))).map (stepDown n) ≫
        (modelLevelIso s R₀ f R n).hom =
      (modelLevelIso s R₀ f R (n+1)).hom ≫ t n :=
  paste_level (f (n+1)) (f n) (ht n) (familyDerivedLevel_step s R.cocomplex n)
    (compareIso_natural (s n) R R₀)

private theorem paste_change {A : Type*} [Category* A] {x x' y y' z w : A} {a : x ⟶ x'}
    {e : x ⟶ y} {e' : x' ⟶ y'} {b : y ⟶ y'} {k : y ⟶ z} {k' : y' ⟶ z} {i : z ⟶ w}
    (h : a ≫ e' = e ≫ b) (h' : b ≫ k' = k) : a ≫ e' ≫ k' ≫ i = e ≫ k ≫ i := by
  subst h'
  rw [← Category.assoc, h, Category.assoc, Category.assoc]

/-- The identification of the levels does not depend on the resolution. -/
theorem modelLevelIso_change (R R' : CochainComplex.InjectiveResolution Z) (n : ℕ) :
    ((underlying ℕᵒᵖ (ModuleCat.{u+1} V)).map (Plus.ι.map (modelChange s R R').hom)).app (op n) ≫
        (modelLevelIso s R₀ f R' n).hom =
      (modelLevelIso s R₀ f R n).hom := by
  rw [modelChange_map]
  exact paste_change (familyDerivedLevel_natural s (compareMap R R') n)
    (compareMap_trans (X n) R R' R₀)

end Levels

section System

variable {W : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{u+1} V)}
  {U : ℕ → DerivedCategory (ModuleCat.{u+1} V)}
  {t : (n : ℕ) → (U (n+1) ⟶ U n)} (e : (n : ℕ) → (W.obj (op n) ≅ U n))

/-- Identifications of the levels which commute with the transitions give an isomorphism of
inverse systems. -/
@[expose] def sequenceIso (h : ∀ n, W.map (stepDown n) ≫ (e n).hom = (e (n+1)).hom ≫ t n) :
    W ≅ Functor.ofOpSequence t :=
  NatIso.ofComponents (fun n => e n.unop) (fun k => by
    exact (NatTrans.ofOpSequence (F := W) (G := Functor.ofOpSequence t) (fun n => (e n).hom)
      (fun n => (h n).trans (congrArg ((e (n+1)).hom ≫ ·)
        (Functor.ofOpSequence_map_homOfLE_succ t n).symm))).naturality k)

/-- The components of this isomorphism. -/
theorem sequenceIso_app (h : ∀ n, W.map (stepDown n) ≫ (e n).hom = (e (n+1)).hom ≫ t n) (n : ℕ) :
    (sequenceIso e h).hom.app (op n) = (e n).hom := rfl

end System

section Limit

variable (R₀ : CochainComplex.InjectiveResolution Z) {O : DerivedCategory (ModuleCat.{u+1} V)}
  (b : O ≅ Q.obj ((mc L).obj R₀.cocomplex)) {U : ℕ → DerivedCategory (ModuleCat.{u+1} V)}
  (f : (n : ℕ) → (U n ≅ Q.obj ((mc (X n)).obj R₀.cocomplex)))

/-- The derived limit of the tower, for an object `O` computed by the resolution `R₀`. -/
@[expose] def modelLimitIso (ha : ∀ n, a (n+1) ≫ s n = a n)
    (R : CochainComplex.InjectiveResolution Z)
    (hs : SurjectiveSteps (familyComplex s R.cocomplex))
    (hR : IsIso (familyLimitMap s a ha R.cocomplex)) :
    O ≅ Plus.ι.obj ((towerLimit (ModuleCat.{u+1} V)).obj (modelTower s R)) :=
  b ≪≫ compareIso L R₀ R ≪≫ familyDerivedLimit s a ha (resolutionPlus R) hs hR

private theorem paste_limit {A : Type*} [Category* A] {o x y l m v z w : A} {b : o ⟶ x} {c : x ⟶ y}
    {d : y ⟶ l} {t : l ⟶ m} {k : m ⟶ v} {c' : v ⟶ z} {i : z ⟶ w} {q : y ⟶ v} {q' : x ⟶ z}
    (h : d ≫ t ≫ k = q) (h' : c ≫ q ≫ c' = q') :
    (b ≫ c ≫ d) ≫ t ≫ k ≫ c' ≫ i = b ≫ q' ≫ i := by
  subst h h'
  simp only [Category.assoc]

/-- The projections of the derived limit are the maps computed by `R₀`. -/
theorem modelLimitIso_leg (ha : ∀ n, a (n+1) ≫ s n = a n)
    (R : CochainComplex.InjectiveResolution Z)
    (hs : SurjectiveSteps (familyComplex s R.cocomplex))
    (hR : IsIso (familyLimitMap s a ha R.cocomplex)) (n : ℕ) :
    (modelLimitIso s a R₀ b ha R hs hR).hom ≫ towerLimitLeg (op n) (modelTower s R) ≫
        (modelLevelIso s R₀ f R n).hom =
      b.hom ≫ Q.map ((NatTrans.mapHomologicalComplex (a n) (.up ℤ)).app R₀.cocomplex) ≫
        (f n).inv := by
  have h := compareIso_natural (a n) R R₀
  have e := (compareIso L R R₀).inv_hom_id
  refine paste_limit (familyDerivedLimit_leg s a ha (resolutionPlus R) hs hR n) ?_
  exact (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e).trans (Category.id_comp _)))

private theorem paste_limit_change {A : Type*} [Category* A] {o x y y' l l' : A} {b : o ⟶ x}
    {c : x ⟶ y} {c' : x ⟶ y'} {r : y ⟶ y'} {d : y ⟶ l} {d' : y' ⟶ l'} {t : l ⟶ l'}
    (h : r ≫ d' = d ≫ t) (h' : c ≫ r = c') : (b ≫ c ≫ d) ≫ t = b ≫ c' ≫ d' := by
  subst h'
  simp only [Category.assoc, h]

/-- The identification of the derived limit does not depend on the resolution. -/
theorem modelLimitIso_change (ha : ∀ n, a (n+1) ≫ s n = a n)
    (R R' : CochainComplex.InjectiveResolution Z)
    (hs : SurjectiveSteps (familyComplex s R.cocomplex))
    (hR : IsIso (familyLimitMap s a ha R.cocomplex))
    (hs' : SurjectiveSteps (familyComplex s R'.cocomplex))
    (hR' : IsIso (familyLimitMap s a ha R'.cocomplex)) :
    (modelLimitIso s a R₀ b ha R hs hR).hom ≫
        Plus.ι.map ((towerLimit (ModuleCat.{u+1} V)).map (modelChange s R R').hom) =
      (modelLimitIso s a R₀ b ha R' hs' hR').hom := by
  let x : resolutionPlus R ⟶ resolutionPlus R' := ObjectProperty.homMk (compareMap R R')
  exact paste_limit_change
    (familyDerivedLimit_natural s a ha hs hR hs' hR' x (modelChange s R R').hom
      (modelChange_map s R R')) (compareMap_trans L R₀ R R')

end Limit

end Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
