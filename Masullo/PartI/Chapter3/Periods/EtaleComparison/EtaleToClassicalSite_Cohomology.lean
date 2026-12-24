module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_Universe
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.IntegralEtaleBetti
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.SingularSheafComparison

/-!
# The map from étale to classical cohomology

Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Apply the exact inverse image
to an extension of the constant integer sheaf by the coefficient sheaf, then
transport both endpoints along the canonical constant-sheaf isomorphisms.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace HomologicalComplex
open Masullo.ADI.Scholze BettiLattices BettiLattices.EtaleComparison

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "C(" s ")" => complexPointSpace s
local notation "U₁" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

attribute [local instance] HasDerivedCategory.standard HasExt.standard

section General

variable {X : Scheme.{0}} (s : X ⟶ pt)

/-- Pull back a class with arbitrary sheaf coefficients along the comparison morphism. -/
@[expose] public def imageClass (F : Sheaf X.smallEtaleTopology Ab₁) (n : ℕ) :
    Sheaf.H.{2} F n →+ Sheaf.H.{2} ((inverseImage s).obj F) n :=
  ((Ext.mk₀.{2} ((constantIso s).inv.app Z₁)).precomp _ (zero_add n)).comp
    ((inverseImage s).mapExtAddHom.{2,2} _ F n)

/-- Naturality of the exact inverse-image map in the coefficient sheaf. -/
public theorem imageClass_map {F G : Sheaf X.smallEtaleTopology Ab₁} (u : F ⟶ G)
    (n : ℕ) (x : Sheaf.H.{2} F n) :
    imageClass s G n (Sheaf.H.map.{2} u n x) =
      Sheaf.H.map.{2} ((inverseImage s).map u) n (imageClass s F n x) := by
  have h (D : Sheaf X.smallEtaleTopology Ab₁) (y : Sheaf.H.{2} D n) :
      imageClass s D n y = (Ext.mk₀.{2} ((constantIso s).inv.app Z₁)).comp
        (Ext.mapExactFunctor.{2,2} (inverseImage s) y) (zero_add n) := rfl
  rw [h, h, Sheaf.H.map_apply, Sheaf.H.map_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

/-- The exact inverse-image map, keeping the coefficient universe fixed. -/
@[expose] public def comparisonMap (A : Ab₁) (n : ℕ) :
    Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf J(C(s)) Ab₁).obj A) n :=
  (Sheaf.H.map.{2} ((constantIso s).hom.app A) n).comp (imageClass s _ n)

/-- The endpoint identifications in the inverse-image formula. -/
public theorem comparisonMap_apply (A : Ab₁) (n : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj A) n) :
    comparisonMap s A n x =
      (Ext.mk₀.{2} ((constantIso s).inv.app Z₁)).comp
        ((Ext.mapExactFunctor.{2,2} (inverseImage s) x).comp
          (Ext.mk₀.{2} ((constantIso s).hom.app A)) (add_zero n)) (zero_add n) := by
  exact Ext.comp_assoc_of_third_deg_zero (Ext.mk₀.{2} ((constantIso s).inv.app Z₁))
    (Ext.mapExactFunctor.{2,2} (inverseImage s) x)
    (Ext.mk₀.{2} ((constantIso s).hom.app A)) (zero_add n)

/-- Naturality of the comparison for arbitrary morphisms of abelian coefficients. -/
public theorem comparisonMap_map {A B : Ab₁} (u : A ⟶ B) (n : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj A) n) :
    comparisonMap s B n ((finiteEtaleFunctor X n).map u x) =
      Sheaf.H.map.{2} ((constantSheaf J(C(s)) Ab₁).map u) n (comparisonMap s A n x) := by
  have h (D : Ab₁) (y : Sheaf.H.{2} ((constantSheaf X.smallEtaleTopology Ab₁).obj D) n) :
      comparisonMap s D n y = Sheaf.H.map.{2} ((constantIso s).hom.app D) n
        (imageClass s _ n y) := rfl
  let f := (constantSheaf X.smallEtaleTopology Ab₁).map u
  refine (h B (Sheaf.H.map.{2} f n x)).trans ?_
  rw [h A x, imageClass_map, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
  exact congrArg (fun g ↦ Sheaf.H.map.{2} g n (imageClass s _ n x))
    ((constantIso s).hom.naturality u)

end General

section Finite

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)
local notation "S(" X ")" => pullback.snd (CategoryTheory.Over.hom X) (complexSpec _)
local notation "F(" X "," p "," k ")" =>
  Functor.obj (constantSheaf J(complexPoints (CategoryTheory.Over.hom X)) Ab₀) (AddCommGrpCat.of M(p,k))

variable {N : ℕ+} (X : Over Base(N)) (p : Nat.Primes)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The canonical map on the actual
finite coefficients of the complex fibre, in the classical coefficient universe. -/
@[expose] public def etaleToClassical (k n : ℕ) :
    FinEtC p X.hom k n →+ Sheaf.H.{0} F(X,p,k) n :=
  (liftComparison (complexPoints X.hom) (AddCommGrpCat.of M(p,k)) n).symm.toAddMonoidHom.comp
    (comparisonMap S(X) (coeff p k) n)

/-- Reduction at any pair of levels, lifted for the étale coefficients. -/
@[expose] public def reduceLE {i k : ℕ} (h : i ≤ k) : coeff p k ⟶ coeff p i :=
  (U₁).map (AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p.val h) M(p,i)).toAddMonoidHom)

/-- Coefficient compatibility before passage to singular cochains. -/
public theorem etaleToClassical_reduce {i k : ℕ} (h : i ≤ k) (n : ℕ)
    (x : FinEtC p X.hom k n) :
    etaleToClassical X p i n
      ((finiteEtaleFunctor (pullback X.hom (complexSpec N)) n).map (reduceLE p h) x) =
      Sheaf.H.map.{0} ((constantSheaf J(complexPoints X.hom) Ab₀).map
        (AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p.val h) M(p,i)).toAddMonoidHom))
        n (etaleToClassical X p k n x) := by
  let T := complexPoints X.hom
  let v := AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p.val h) M(p,i)).toAddMonoidHom
  have he (a : ℕ) (y : FinEtC p X.hom a n) :
      liftComparison T (AddCommGrpCat.of M(p,a)) n (etaleToClassical X p a n y) =
        comparisonMap S(X) (coeff p a) n y :=
    (liftComparison T (AddCommGrpCat.of M(p,a)) n).apply_symm_apply _
  apply (liftComparison T (AddCommGrpCat.of M(p,i)) n).injective
  refine (he i _).trans ((comparisonMap_map S(X) (reduceLE p h) n x).trans ?_)
  exact (congrArg (Sheaf.H.map.{2} ((constantSheaf J(T) Ab₁).map (reduceLE p h)) n)
    (he k x).symm).trans (liftComparison_map T v n (etaleToClassical X p k n x)).symm

/-- The adjacent levels use the same transition as the integral comparison. -/
public theorem reduceLE_succ (k : ℕ) : reduceLE p k.le_succ = reduce p k := by
  apply AddCommGrpCat.ext
  intro x
  rfl

variable [Smooth X.hom] [IsProper X.hom]

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. Comparison with singular
cochains, using the inverse of the singular-to-sheaf comparison. -/
@[expose] public def etaleToSingular (k n : ℕ) :
    FinEtC p X.hom k n →+
      (Coefficients.cochains (singularChains X.hom) M(p,k)).homology n :=
  (SingularSheafComparison.finite X p n k).symm.toAddMonoidHom.comp (etaleToClassical X p k n)

/-- Applying the singular comparison recovers the classical class. -/
public theorem etaleToSingular_apply (k n : ℕ) (x : FinEtC p X.hom k n) :
    SingularSheafComparison.finite X p n k (etaleToSingular X p k n x) =
      etaleToClassical X p k n x :=
  AddEquiv.apply_symm_apply _ _

/-- Reduction compatibility for all levels in the singular presentation. -/
public theorem etaleToSingular_reduce {i k : ℕ} (h : i ≤ k) (n : ℕ)
    (x : FinEtC p X.hom k n) :
    etaleToSingular X p i n
      ((finiteEtaleFunctor (pullback X.hom (complexSpec N)) n).map (reduceLE p h) x) =
      homologyMap (Coefficients.postcompose (singularChains X.hom)
        (ZMod.castHom (pow_dvd_pow p.val h) M(p,i)).toAddMonoidHom.toIntLinearMap) n
        (etaleToSingular X p k n x) := by
  apply (SingularSheafComparison.finite X p n i).injective
  refine (etaleToSingular_apply X p i n _).trans ((etaleToClassical_reduce X p h n x).trans ?_)
  let v := (ZMod.castHom (pow_dvd_pow p.val h) M(p,i)).toAddMonoidHom
  exact (congrArg (Sheaf.H.map.{0}
    ((constantSheaf J(complexPoints X.hom) Ab₀).map (AddCommGrpCat.ofHom v)) n)
      (etaleToSingular_apply X p k n x).symm).trans
    (SingularSheafComparison.comparisonCoeffs_map (SingularSheafComparison.good_complexPoints X)
      v.toIntLinearMap n (etaleToSingular X p k n x))

/-- Transition compatibility in the tower used in `ArtinFiniteComparison`. -/
public theorem etaleToSingular_transition (k n : ℕ) (x : FinEtC p X.hom (k + 1) n) :
    etaleToSingular X p k n
      ((finiteEtaleFunctor (pullback X.hom (complexSpec N)) n).map (reduce p k) x) =
      homologyMap (Coefficients.transition (singularChains X.hom) p k) n
        (etaleToSingular X p (k + 1) n x) := by
  rw [← reduceLE_succ]
  exact etaleToSingular_reduce X p k.le_succ n x

end Finite

end Masullo.Complete.EtaleToClassicalSite
