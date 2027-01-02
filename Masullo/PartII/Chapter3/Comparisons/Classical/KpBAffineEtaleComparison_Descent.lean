module

public import Masullo.PartII.Chapter3.Comparisons.Classical.KpBMarkedComparison
public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentCompletedComparison_Frobenius
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison

/-!
# The Frobenius of `K_p` in the universe of the scheme

Complete, Theorem II.3.8.4.1, p. 211, and Equation (II.3.8.4.2), pp. 210–211.

The `B`-linear complex `KpB` and its semilinear Frobenius `KpBFrobenius` live one universe above the
scheme. The complex descends to `KpSmall` along the fully faithful lift `raise`, and here we descend
the Frobenius. The definition uses only `KpBFrobenius` and the identification `raiseKp`. No chart,
resolution or marked diagram occurs in it, and `KpSmallFrobenius_unique` characterizes the result.

For a smooth affine `Spec R` and a Čech–Alexander diagram `D` of marked prisms we then descend the
isomorphism `kpIsoSpec`. The descended isomorphism `kpSmallIso` carries the descended Frobenius to
the Frobenius of the δ-structures of `D`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.KpBMarked

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.SmallModel
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

local notation:max "res" r:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars r)

section Descend

variable {S : Type u} [CommRing S] (σ : S →+* S)
  {K K' : DerivedCategory (ModuleCat.{u} S)} {L L' : DerivedCategory (ModuleCat.{u+1} S)}

/-- Descent of a semilinear endomorphism along the universe lift. The object `K` is a model of `L`
in the lower universe. -/
@[expose] def descendSemilinear (i : (raise S).obj K ≅ L)
    (F : L ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj L) :
    K ⟶ (res σ).obj K :=
  (raiseFullyFaithful S).preimage
    (i.hom ≫ F ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.inv ≫
      (restrictRaise σ).inv.app K)

/-- The universe lift of the descended semilinear map is the given one. -/
theorem raise_descendSemilinear (i : (raise S).obj K ≅ L)
    (F : L ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj L) :
    (raise S).map (descendSemilinear σ i F) ≫ (restrictRaise σ).hom.app K ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.hom =
      i.hom ≫ F := by
  have h := (raiseFullyFaithful S).map_preimage
    (i.hom ≫ F ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.inv ≫
      (restrictRaise σ).inv.app K)
  have h' : (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.inv ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.hom = 𝟙 _ := by
    rw [← Functor.map_comp, i.inv_hom_id]
    exact CategoryTheory.Functor.map_id _ _
  refine (congrArg (· ≫ _) h).trans ?_
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, h',
    Category.comp_id]

/-- A semilinear map is determined by its universe lift. -/
theorem descendSemilinear_unique (i : (raise S).obj K ≅ L)
    (F : L ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj L)
    (a : K ⟶ (res σ).obj K)
    (h : (raise S).map a ≫ (restrictRaise σ).hom.app K ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.hom = i.hom ≫ F) :
    a = descendSemilinear σ i F := by
  apply (raise S).map_injective
  have : IsIso ((restrictRaise σ).hom.app K ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.hom) := inferInstance
  exact (cancel_mono ((restrictRaise σ).hom.app K ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.hom)).mp
    (h.trans (raise_descendSemilinear σ i F).symm)

/-- Let `F` be the universe lift of a semilinear map `a` and let `g` have the universe lift `e`. If
`e` intertwines `F` and the lift of `b`, then `g` intertwines `a` and `b`. -/
theorem descend_square {i : (raise S).obj K ≅ L}
    {F : L ⟶ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.obj L}
    {a : K ⟶ (res σ).obj K} {b : K' ⟶ (res σ).obj K'} {e : L ⟶ (raise S).obj K'} {g : K ⟶ K'}
    (ha : (raise S).map a ≫ (restrictRaise σ).hom.app K ≫
      (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map i.hom = i.hom ≫ F)
    (hg : (raise S).map g = i.hom ≫ e)
    (he : F ≫ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map e =
      e ≫ (raise S).map b ≫ (restrictRaise σ).hom.app K') :
    a ≫ (res σ).map g = g ≫ b := by
  apply (raise S).map_injective
  apply (cancel_mono ((restrictRaise σ).hom.app K')).mp
  have n : (raise S).map ((res σ).map g) ≫ (restrictRaise σ).hom.app K' =
      (restrictRaise σ).hom.app K ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map ((raise S).map g) :=
    (restrictRaise σ).hom.naturality g
  have h₁ := congrArg (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map hg
  rw [Functor.map_comp] at h₁
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, n, h₁, hg,
    Category.assoc, ← he, ← Category.assoc i.hom, ← ha, Category.assoc, Category.assoc]

end Descend

section Kp

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)

local notation "𝐁" => CompletedBase (JointCompletion.prism J) p
local notation "φB" => completedFrobenius p (JointCompletion.normalization J)

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The semilinear Frobenius of `K_p` in the
universe of the scheme. It is the descent of the named Frobenius `KpBFrobenius` along `raiseKp`, and
depends on no chart or resolution. -/
@[expose] def KpSmallFrobenius [Smooth f] :
    KpSmall f N k p J ⟶ (res φB).obj (KpSmall f N k p J) :=
  descendSemilinear φB (raiseKp f N k p J) (KpBFrobenius f N k p J)

/-- The universe lift of `KpSmallFrobenius` is `KpBFrobenius`. -/
theorem raise_KpSmallFrobenius [Smooth f] :
    (raise 𝐁).map (KpSmallFrobenius f N k p J) ≫ (restrictRaise φB).hom.app _ ≫
        (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map (raiseKp f N k p J).hom =
      (raiseKp f N k p J).hom ≫ KpBFrobenius f N k p J :=
  raise_descendSemilinear φB _ _

/-- `KpSmallFrobenius` is the only semilinear map with universe lift `KpBFrobenius`. -/
theorem KpSmallFrobenius_unique [Smooth f]
    (a : KpSmall f N k p J ⟶ (res φB).obj (KpSmall f N k p J))
    (h : (raise 𝐁).map a ≫ (restrictRaise φB).hom.app _ ≫
        (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map (raiseKp f N k p J).hom =
      (raiseKp f N k p J).hom ≫ KpBFrobenius f N k p J) :
    a = KpSmallFrobenius f N k p J :=
  descendSemilinear_unique φB _ _ a h

end Kp

section Marked

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G} {p : Nat.Primes}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : PrimeComparison.Chart G R}

/-- The two constructions of the Frobenius of the affine complex of a marked diagram agree. Both
are given by the Frobenius of the δ-rings in every cosimplicial degree. -/
theorem markedFrobenius_eq (D : MarkedDiagram N V p) :
    markedFrobenius D = D.affineFrobenius := by
  rfl

end Marked

section Spec

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {N : AllOrders.Normalized G}
  (k : AllOrders.Choice) {p : Nat.Primes} [Fact p.val.Prime] (J : JointCompletion N)
  {R : Type u} [CommRing R] (g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  [Algebra (AdicCompletion G.I A ⧸ J.prism.I) R] {V : PrimeComparison.Chart J.prism R}

local notation "𝐁" => CompletedBase (JointCompletion.prism J) p
local notation "φB" => completedFrobenius p (JointCompletion.normalization J)
local notation "A₁" => AdicCompletion G.I A ⧸ J.prism.I

section Model

variable {K : DerivedCategory (ModuleCat.{u} (CompletedBase J.prism p))}

/-- A model `K` of `KpB` in the universe of the scheme is isomorphic to the affine complex of every
Čech–Alexander diagram. The universe lift of this isomorphism is the identification of `K` with
`KpB` followed by `kpIsoSpec`. -/
@[expose] def kpModelIso [Smooth g] (i : (raise 𝐁).obj K ≅ KpB g N k p J)
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    K ≅ affineComplex D.algebras :=
  (raiseFullyFaithful 𝐁).preimageIso (i ≪≫ kpIsoSpec k J g hR D hD)

/-- The universe lift of `kpModelIso`. -/
theorem raise_kpModelIso [Smooth g] (i : (raise 𝐁).obj K ≅ KpB g N k p J)
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    (raise 𝐁).map (kpModelIso k J g i hR D hD).hom = i.hom ≫ (kpIsoSpec k J g hR D hD).hom :=
  (raiseFullyFaithful 𝐁).map_preimage _

/-- Let `a` be a semilinear map on a model of `KpB` whose universe lift is `KpBFrobenius`. Then
`kpModelIso` carries `a` to the Frobenius of the δ-structures of the diagram. -/
theorem kpModelIso_frobenius [Smooth g] (i : (raise 𝐁).obj K ≅ KpB g N k p J)
    (a : K ⟶ (res φB).obj K)
    (ha : (raise 𝐁).map a ≫ (restrictRaise φB).hom.app K ≫
        (ModuleCat.restrictScalars.{u+1} φB).mapDerivedCategory.map i.hom =
      i.hom ≫ KpBFrobenius g N k p J)
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    a ≫ (res φB).map (kpModelIso k J g i hR D hD).hom =
      (kpModelIso k J g i hR D hD).hom ≫ D.affineFrobenius :=
  (descend_square φB ha (raise_kpModelIso k J g i hR D hD)
    (kpIsoSpec_frobenius k J g hR D hD)).trans
      (congrArg ((kpModelIso k J g i hR D hD).hom ≫ ·) (markedFrobenius_eq D))

end Model

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On a smooth affine `Spec R` the complex `KpSmall` is
the affine complex of every Čech–Alexander diagram of `R`, with no universe lift. -/
@[expose] def kpSmallIso [Smooth g]
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    KpSmall g N k p J ≅ affineComplex D.algebras :=
  kpModelIso k J g (raiseKp g N k p J) hR D hD

/-- The universe lift of `kpSmallIso` is `raiseKp` followed by `kpIsoSpec`. -/
theorem raise_kpSmallIso [Smooth g]
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    (raise 𝐁).map (kpSmallIso k J g hR D hD).hom =
      (raiseKp g N k p J).hom ≫ (kpIsoSpec k J g hR D hD).hom :=
  raise_kpModelIso k J g _ hR D hD

/-- Paper: Complete Equation (II.3.8.4.2), pp. 210–211. The isomorphism `kpSmallIso` carries the
descended Frobenius to the Frobenius of the δ-structures of the diagram. -/
theorem kpSmallIso_frobenius [Smooth g]
    (hR : Spec.map (CommRingCat.ofHom (algebraMap A₁ R)) = J.structureMap g)
    (D : MarkedDiagram J.normalization V p) (hD : D.IsCechAlexander) :
    KpSmallFrobenius g N k p J ≫ (res φB).map (kpSmallIso k J g hR D hD).hom =
      (kpSmallIso k J g hR D hD).hom ≫ D.affineFrobenius :=
  kpModelIso_frobenius k J g _ _ (raise_KpSmallFrobenius g N k p J) hR D hD

end Spec

end Masullo.ADIV.PrimeComparison.KpBMarked
