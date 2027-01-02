module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasLevels_Arrow
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasSecond_CartierDerived

/-!
# The two arrows on derived algebras, normalized on the affine complexes

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206, and Equation
(II.2.3.1.1), p. 164. The derived commutative algebras over `B` of the completed factorial site, of
the completed étale site and of prismatic cohomology, and the arrows `firstArrow` and `secondArrow`
between them, are those already constructed. Here the complex underlying the étale algebra is
identified with the completion of `C_A^et(X)` by `etaleAffineIso`, which is normalized on the affine
complexes `C_{H_A}(R)` (`levelsUnderlying`).

With this identification the map underlying the first arrow is the completion of
`viaLevels : C_A^fac(X) ⟶ C_A^et(X)` (`firstArrow_viaLevels`), and the map underlying the second
arrow is `levelsEtaleComparison` (`secondArrow_viaLevels`). Both equations are given for the ideal
`(p, J_p)` as well, and the change of ideal is the canonical isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)`.

Scope: the maps are written with `viaLevels`, not with `facToEt`. The two differ by the automorphism
`siteDefect` of `C_A^fac(X)`, and no statement is made here about its effect after completion.
Étale restriction of the arrows of derived algebras is not treated.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.ViaLevels

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
open UncompletedSiteCompletion UncompletedProper CompletedEtaleComparison EtaleNorm
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory

section Categories
variable {C D : Type*} [Category* C] [Category* D]

private theorem map_square (P : C ⥤ D) {X₁ X₂ Y₁ Y₂ : C} {r : X₁ ⟶ X₂} {m : X₁ ≅ Y₁}
    {m' : X₂ ≅ Y₂} {s : Y₁ ⟶ Y₂} (h : r ≫ m'.hom = m.hom ≫ s) :
    P.map r ≫ (P.mapIso m').hom = (P.mapIso m).hom ≫ P.map s :=
  (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (P.map_comp _ _))

private theorem map_two (P : C ⥤ D) {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) : P.map a ≫ P.map b = P.map c :=
  (P.map_comp _ _).symm.trans (congrArg P.map h)

private theorem paste_inverse {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C} {r : X₁ ⟶ X₂} {m : X₁ ≅ Y₁} {m' : X₂ ≅ Y₂}
    {s : Y₁ ⟶ Y₂} {i : Z₁ ≅ Y₁} {i' : Z₂ ≅ Y₂} {t : Z₁ ⟶ Z₂} (h : r ≫ m'.hom = m.hom ≫ s)
    (h' : t ≫ i'.hom = i.hom ≫ s) :
    r ≫ (m' ≪≫ i'.symm).hom = (m ≪≫ i.symm).hom ≫ t := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, h,
    Category.assoc, Category.assoc, ← (Iso.inv_comp_eq i).mpr h', Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private theorem unit_inverse {W X₁ Y₁ Z₁ : C} {u : W ⟶ Z₁} {v : W ⟶ Y₁} {m : X₁ ≅ Y₁}
    {i : Z₁ ≅ Y₁} (h : u ≫ i.hom = v) : u ≫ (m ≪≫ i.symm).inv ≫ m.hom = v := by
  rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id, h]

/-- The underlying map of an arrow `s` with `a ≫ s ≫ d = 𝟙`, from those of `a` and `d`. -/
private theorem second_underlying (F : C ⥤ D) {S E P : C} {a : S ⟶ E} {s : E ⟶ P} {d : P ⟶ S}
    (ha : IsIso a) (h : a ≫ s ≫ d = 𝟙 S) {S' E' P' K' : D} {u : F.obj S ≅ S'} {v : F.obj E ≅ E'}
    {w : F.obj P ≅ P'} {a' : S' ≅ E'} {r : S' ≅ K'} {c : P' ≅ K'}
    (h₁ : F.map a ≫ v.hom = u.hom ≫ a'.hom) (h₂ : F.map d ≫ u.hom ≫ r.hom = w.hom ≫ c.hom) :
    F.map s ≫ w.hom = v.hom ≫ a'.inv ≫ r.hom ≫ c.inv := by
  have e : F.map s ≫ F.map d = inv (F.map a) := by
    rw [← Functor.map_comp, ← Functor.map_inv]
    exact congrArg F.map (IsIso.eq_inv_of_hom_inv_id h)
  have h₃ : v.hom ≫ a'.inv = inv (F.map a) ≫ u.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h₁, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc v.hom, h₃, ← e, Category.assoc, Category.assoc, ← Category.assoc u.hom,
    ← Category.assoc (F.map d), h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The underlying map of `s'` from those of `c` and `c ≫ s'`. -/
private theorem change_source (F : C ⥤ D) {S S' P : C} {c : S ⟶ S'} {s : S ⟶ P} {s' : S' ⟶ P}
    (hc : IsIso c) (h : c ≫ s' = s) {X X' Y : D} {u : F.obj S ⟶ X} {u' : F.obj S' ⟶ X'}
    {w : F.obj P ⟶ Y} {t : X ⟶ X'} {e : X ⟶ Y} {e' : X' ⟶ Y} (h₁ : F.map c ≫ u' = u ≫ t)
    (h₂ : F.map s ≫ w = u ≫ e) (h₃ : t ≫ e' = e) : F.map s' ≫ w = u' ≫ e' := by
  rw [← cancel_epi (F.map c), ← Category.assoc, ← F.map_comp, h, h₂, ← Category.assoc, h₁,
    Category.assoc, h₃]

/-- The underlying map of `a'` in a square with invertible change `c`. -/
private theorem change_square (F : C ⥤ D) {S S' E E' : C} {c : S ⟶ S'} {d : E ⟶ E'} {a : S ⟶ E}
    {a' : S' ⟶ E'} (hc : IsIso c) (h : a ≫ d = c ≫ a') {X X' Y Y' : D} {u : F.obj S ⟶ X}
    {u' : F.obj S' ⟶ X'} {v : F.obj E ⟶ Y} {v' : F.obj E' ⟶ Y'} {t : X ⟶ X'} {r : Y ⟶ Y'}
    {x : X ⟶ Y} {x' : X' ⟶ Y'} (h₁ : F.map c ≫ u' = u ≫ t) (h₂ : F.map d ≫ v' = v ≫ r)
    (h₃ : F.map a ≫ v = u ≫ x) (h₄ : x ≫ r = t ≫ x') : F.map a' ≫ v' = u' ≫ x' := by
  rw [← cancel_epi (F.map c), ← Category.assoc, ← F.map_comp, ← h, F.map_comp, Category.assoc, h₂,
    ← Category.assoc, h₃, Category.assoc, h₄, ← Category.assoc, ← h₁, Category.assoc]

private theorem two_arrows (F : C ⥤ D) {S E P : C} {a : S ⟶ E} {s : E ⟶ P} {X Y Z : D}
    {u : F.obj S ⟶ X} {v : F.obj E ⟶ Y} {w : F.obj P ⟶ Z} {x : X ⟶ Y} {y : Y ⟶ Z} {z : X ⟶ Z}
    (h₁ : F.map a ≫ v = u ≫ x) (h₂ : F.map s ≫ w = v ≫ y) (h₃ : x ≫ y = z) :
    F.map (a ≫ s) ≫ w = u ≫ z := by
  rw [F.map_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc, h₃]

end Categories

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  [Smooth f]

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "V" => restrictAdicRaised G
local notation "under" => algebraToDerived Bc
local notation "EM" => etaleSiteModel f N k p J
local notation "EMJ" => etaleCartierModel f N k p J
local notation "EA" => etaleAlgebra f N k p J
local notation "EAJ" => etaleCartierAlgebra f N k p J
local notation "Ce" => etaleCohomology f N k
local notation "Cf" => siteCohomology f N k
local notation "Ra" => raise A
local notation "χ(" M ")" => NatTrans.app (Iso.hom (completeAtChange G p)) M
local notation "Fo" => ((under ⋙ raise B) ⋙ Rs) ⋙ V

/-! ### The ideal `(p, I)` -/

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Equation (II.2.3.1.1), p. 164. Over the
original base, the complex underlying the algebra of the étale site is the completion of
`C_A^et(X)`. The identification is normalized on the affine complexes. -/
@[expose] def levelsUnderlying :
    (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk EA)))) ≅
      (Ra).obj ((completeAtPrime G p).obj Ce) :=
  (V).mapIso ((Rs).mapIso (modelUnderlying EM)) ≪≫ (etaleAffineIso f N k p J).symm

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Equation (II.2.3.1.1), p. 164. On the
affine complexes, the identification of the étale algebra is the comparison with strings followed by
the completion of the étale ring at the last vertex. -/
theorem levelsUnderlying_affine :
    affineToCompletion f N k p ≫ (levelsUnderlying f N k p J).inv ≫
        (V).map ((Rs).map (modelUnderlying EM).hom) = affineToAlgebra f N k p J :=
  unit_inverse (m := (V).mapIso ((Rs).mapIso (modelUnderlying EM)))
    (etaleAffineIso_affine f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. After the product is
forgotten and scalars are restricted to `A`, the first arrow is the derived `(p, I)`-completion of
the map `viaLevels : C_A^fac(X) → C_A^et(X)`. -/
theorem firstArrow_viaLevels :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (firstArrow f N k p J))))) ≫
        (levelsUnderlying f N k p J).hom =
      (siteAlgebraUnderlying f N k p J).hom ≫
        (Ra).map ((completeAtPrime G p).map (viaLevels f N k)) :=
  paste_inverse (map_square (V) (map_square (Rs) (firstArrow_represents f N k p J).underlying))
    (etaleAffineIso_first f N k p J)

private theorem alpha_base :
    (Fo).map (homMk (alphaOnSite f N k p J)) ≫ (siteAlgebraUnderlying f N k p J).hom ≫
        (raisedSiteIso f N k p).hom =
      (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) ≫
        (V).map (canonicalAlpha f N k p J).hom :=
  (congrArg (_ ≫ ·) (siteAlgebraUnderlying_Kp f N k p J)).trans
    (((V).map_comp _ _).symm.trans ((congrArg (V).map (alphaOnSite_underlying f N k p J)).trans
      ((V).map_comp _ _)))

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. After the product is
forgotten and scalars are restricted to `A`, the second arrow is the comparison
`levelsEtaleComparison` from the derived `(p, I)`-completion of `C_A^et(X)` to prismatic
cohomology. -/
theorem secondArrow_viaLevels :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (secondArrow f N k p J))))) ≫
        (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
      (levelsUnderlying f N k p J).hom ≫ (levelsEtaleComparison f N k p J).hom :=
  second_underlying (Fo) (firstArrow_isIso f N k p J) (secondArrow_cycle f N k p J)
    (w := (V).mapIso ((Rs).mapIso (prismaticAlgebraUnderlying f N p J)))
    (a' := (Ra).mapIso (levelsIso f N k p)) (c := (V).mapIso (canonicalAlpha f N k p J))
    (firstArrow_viaLevels f N k p J) (alpha_base f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The two arrows together
are, on underlying complexes over `A`, the comparison of the factorial site with prismatic
cohomology. -/
theorem firstArrow_secondArrow_viaLevels :
    (V).map ((Rs).map ((raise B).map ((under).map
        (homMk (firstArrow f N k p J) ≫ homMk (secondArrow f N k p J))))) ≫
        (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
      (siteAlgebraUnderlying f N k p J).hom ≫ (siteComparison f N k p J).hom :=
  two_arrows (Fo) (firstArrow_viaLevels f N k p J) (secondArrow_viaLevels f N k p J)
    (levelsEtaleComparison_first f N k p J)

/-! ### The ideal `(p, J_p)` -/

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the complex
underlying the algebra of the étale site at `(p, J_p)` is `LΛ_(p,J_p) C_A^et(X)`. The identification
is normalized on the affine complexes. -/
@[expose] def levelsCartierUnderlying :
    (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk EAJ)))) ≅
      (Ra).obj ((completeAtCartier G p).obj Ce) :=
  (V).mapIso ((Rs).mapIso (modelUnderlying EMJ)) ≪≫ (etaleAffineCartierIso f N k p J).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. On the affine complexes, the
identification of the étale algebra at `(p, J_p)` is the comparison with strings followed by the
completion map at `(p, J_p)` of the étale ring at the last vertex. -/
theorem levelsCartierUnderlying_affine :
    affineToCartierCompletion f N k p ≫ (levelsCartierUnderlying f N k p J).inv ≫
        (V).map ((Rs).map (modelUnderlying EMJ).hom) = affineToCartierAlgebra f N k p J :=
  unit_inverse (m := (V).mapIso ((Rs).mapIso (modelUnderlying EMJ)))
    (etaleAffineCartierIso_affine f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the change of
ideal on the étale algebra is the canonical isomorphism
`LΛ_(p,I) C_A^et(X) ≅ LΛ_(p,J_p) C_A^et(X)`, for the identifications normalized on the affine
complexes. -/
theorem etaleAlgebraChange_viaLevels :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (etaleAlgebraChange f N k p J))))) ≫
        (levelsCartierUnderlying f N k p J).hom =
      (levelsUnderlying f N k p J).hom ≫ (Ra).map χ(Ce) :=
  paste_inverse
    (map_square (V) (map_square (Rs) (etaleAlgebraChange_represents f N k p J).underlying))
    (etaleAffineCartierIso_change f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the first
arrow for `(p, J_p)` is the derived `(p, J_p)`-completion of the map
`viaLevels : C_A^fac(X) → C_A^et(X)`. -/
theorem firstCartierArrow_viaLevels :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (firstCartierArrow f N k p J))))) ≫
        (levelsCartierUnderlying f N k p J).hom =
      (siteCartierUnderlying f N k p J).hom ≫
        (Ra).map ((completeAtCartier G p).map (viaLevels f N k)) :=
  change_square (Fo) (siteAlgebraChange_isIso f N k p J) (firstArrow_change f N k p J)
    (siteAlgebraChange_underlying f N k p J) (etaleAlgebraChange_viaLevels f N k p J)
    (firstArrow_viaLevels f N k p J)
    ((map_two (Ra) ((completeAtChange G p).hom.naturality (viaLevels f N k))).trans
      ((Ra).map_comp _ _))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. After the product is forgotten and
scalars are restricted to `A`, the second arrow for `(p, J_p)` is the comparison
`levelsEtaleComparisonCartier` from `LΛ_(p,J_p) C_A^et(X)` to prismatic cohomology. -/
theorem secondCartierArrow_viaLevels :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (secondCartierArrow f N k p J))))) ≫
        (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
      (levelsCartierUnderlying f N k p J).hom ≫ (levelsEtaleComparisonCartier f N k p J).hom :=
  change_source (Fo) (etaleAlgebraChange_isIso f N k p J) (secondArrow_change f N k p J)
    (etaleAlgebraChange_viaLevels f N k p J) (secondArrow_viaLevels f N k p J)
    (levelsEtaleComparison_change f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The two arrows for `(p, J_p)`
together are, on underlying complexes over `A`, the comparison of the factorial site with prismatic
cohomology. -/
theorem firstCartierArrow_secondCartierArrow_viaLevels :
    (V).map ((Rs).map ((raise B).map ((under).map
        (homMk (firstCartierArrow f N k p J) ≫ homMk (secondCartierArrow f N k p J))))) ≫
        (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
      (siteCartierUnderlying f N k p J).hom ≫ (siteComparisonCartier f N k p J).hom :=
  two_arrows (Fo) (firstCartierArrow_viaLevels f N k p J) (secondCartierArrow_viaLevels f N k p J)
    (levelsEtaleComparisonCartier_first f N k p J)

/-! ### One pair of arrows -/

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The first and second
arrows are equivalences of derived commutative algebras over `B`. For one identification `e` of the
complex underlying the étale algebra with `LΛ_(p,I) C_A^et(X)`, which is normalized on the affine
complexes, their underlying maps are the completion of `viaLevels` and `levelsEtaleComparison`. -/
theorem arrows_viaLevels :
    (firstArrow f N k p J).IsEquivalence ∧ (secondArrow f N k p J).IsEquivalence ∧
      ∃ e : (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk EA)))) ≅
          (Ra).obj ((completeAtPrime G p).obj Ce),
        affineToCompletion f N k p ≫ e.inv ≫ (V).map ((Rs).map (modelUnderlying EM).hom) =
            affineToAlgebra f N k p J ∧
          (V).map ((Rs).map ((raise B).map ((under).map (homMk (firstArrow f N k p J))))) ≫ e.hom =
            (siteAlgebraUnderlying f N k p J).hom ≫
              (Ra).map ((completeAtPrime G p).map (viaLevels f N k)) ∧
          (V).map ((Rs).map ((raise B).map ((under).map (homMk (secondArrow f N k p J))))) ≫
              (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
            e.hom ≫ (levelsEtaleComparison f N k p J).hom :=
  ⟨firstArrow_isEquivalence f N k p J, secondArrow_isEquivalence f N k p J,
    levelsUnderlying f N k p J, levelsUnderlying_affine f N k p J, firstArrow_viaLevels f N k p J,
    secondArrow_viaLevels f N k p J⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The arrows for the ideal `(p, J_p)`
are equivalences of derived commutative algebras over `B`. For one identification `e` of the complex
underlying the étale algebra with `LΛ_(p,J_p) C_A^et(X)`, which is normalized on the affine
complexes and compatible with the change of ideal, their underlying maps are the completion of
`viaLevels` and `levelsEtaleComparisonCartier`. -/
theorem cartierArrows_viaLevels :
    (firstCartierArrow f N k p J).IsEquivalence ∧ (secondCartierArrow f N k p J).IsEquivalence ∧
      ∃ e : (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk EAJ)))) ≅
          (Ra).obj ((completeAtCartier G p).obj Ce),
        affineToCartierCompletion f N k p ≫ e.inv ≫
              (V).map ((Rs).map (modelUnderlying EMJ).hom) = affineToCartierAlgebra f N k p J ∧
          (V).map ((Rs).map ((raise B).map ((under).map
              (homMk (etaleAlgebraChange f N k p J))))) ≫ e.hom =
            (levelsUnderlying f N k p J).hom ≫ (Ra).map χ(Ce) ∧
          (V).map ((Rs).map ((raise B).map ((under).map
              (homMk (firstCartierArrow f N k p J))))) ≫ e.hom =
            (siteCartierUnderlying f N k p J).hom ≫
              (Ra).map ((completeAtCartier G p).map (viaLevels f N k)) ∧
          (V).map ((Rs).map ((raise B).map ((under).map
              (homMk (secondCartierArrow f N k p J))))) ≫
              (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
            e.hom ≫ (levelsEtaleComparisonCartier f N k p J).hom :=
  ⟨firstCartierArrow_isEquivalence f N k p J, secondCartierArrow_isEquivalence f N k p J,
    levelsCartierUnderlying f N k p J, levelsCartierUnderlying_affine f N k p J,
    etaleAlgebraChange_viaLevels f N k p J, firstCartierArrow_viaLevels f N k p J,
    secondCartierArrow_viaLevels f N k p J⟩

end Masullo.ADIV.CompletedSiteAlgebras.ViaLevels
