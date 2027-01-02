module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasSecond
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasSecond_Cartier

/-!
# The two arrows on derived commutative algebras for the ideal `(p, J_p)`

Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence: the ideal `(p, I)` in Equation
(II.3.7.1.10) may be replaced by `(p, J_p)`. The rings of the factorial site and of the étale site,
completed at `(p, J_p)`, give derived commutative algebras over `B`. The change of ideal is an
equivalence from the algebras completed at `(p, I)`. Over the original base it is the canonical
isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)`, and it carries the completion maps at `(p, I)` to those at
`(p, J_p)`.

Both arrows of (II.3.7.1.10) are then given for `(p, J_p)`, as equivalences of derived commutative
algebras compatible with the change of ideal. Their underlying maps are the completion of
`C_A^fac(X) → C_A^et(X)` and the comparison `etaleComparisonCartier` with prismatic cohomology.

Scope: as for `(p, I)`, the étale algebra is normalized on the cohomology of the factorial site. Its
restriction to sections of the étale hypersheaf is not treated.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory Opposite TauCeti SSet SSet.HomotopyCategory
open Masullo.Complete.EInfinity Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.CAlgEndpoint
open Masullo.Complete.EInfinity.SectionLimit
open scoped Simplicial
open Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.CompletedSupplements PrimeComparison
open Masullo.ADIV.PrimeComparison.Prismatic Masullo.ADIV.SmallModel
open UncompletedSiteCompletion UncompletedProper CompletedEtaleComparison
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
attribute [local instance] HasDerivedCategory.standard uliftCategory

section Categories

variable {C D : Type*} [Category* C] [Category* D]

private theorem map_square (P : C ⥤ D) {X₁ X₂ Y₁ Y₂ : C} {r : X₁ ⟶ X₂} {m : X₁ ≅ Y₁}
    {m' : X₂ ≅ Y₂} {s : Y₁ ⟶ Y₂} (h : r ≫ m'.hom = m.hom ≫ s) :
    P.map r ≫ (P.mapIso m').hom = (P.mapIso m).hom ≫ P.map s :=
  (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (P.map_comp _ _))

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

private theorem unit_change {W X₁ X₂ Z₁ Z₂ : C} {r : X₁ ⟶ X₂} {a : X₁ ≅ Z₁} {a' : X₂ ≅ Z₂}
    {t : Z₁ ⟶ Z₂} {u : W ⟶ Z₁} {u' : W ⟶ Z₂} (h : r ≫ a'.hom = a.hom ≫ t) (hu : u ≫ t = u') :
    u ≫ a.inv ≫ r = u' ≫ a'.inv := by
  rw [← hu, Category.assoc]
  refine congrArg (u ≫ ·) ?_
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem map_unit (P : C ⥤ D) {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) : P.map a ≫ P.map b = P.map c :=
  (P.map_comp _ _).symm.trans (congrArg P.map h)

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

private theorem exists_after {S S' P : C} {c : S ⟶ S'} {s : S ⟶ P} (hc : IsIso c) (hs : IsIso s) :
    ∃ s' : S' ⟶ P, IsIso s' ∧ c ≫ s' = s :=
  ⟨inv c ≫ s, inferInstance, IsIso.hom_inv_id_assoc _ _⟩

private theorem after_comp {S S' E E' P K : C} {c : S ⟶ S'} {d : E ⟶ E'} {a : S ⟶ E}
    {a' : S' ⟶ E'} {s : E ⟶ P} {s' : E' ⟶ P} {b : P ⟶ K} {m : S ⟶ K} (h : a ≫ d = c ≫ a')
    (hs : d ≫ s' = s) (hm : a ≫ s ≫ b = m) : c ≫ a' ≫ s' ≫ b = m := by
  rw [← Category.assoc c, ← h, Category.assoc, ← Category.assoc d, hs, hm]

end Categories

variable {A : Type} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) [Fact p.val.Prime] (J : JointCompletion N)
  [Smooth f]

local notation "B" => CompletedBase (JointCompletion.prism J) p
local notation "Bc" => CommRingCat.of B
local notation "TC" => total B
local notation "Rs" => restrictBase (JointCompletion.prism J) p
local notation "V" => restrictAdicRaised G
local notation "under" => algebraToDerived Bc
local notation "FSJ" => siteCartierCochains f N k p J
local notation "FEJ" => etaleCartierCochains f N k p J
local notation "SM" => siteModel f N k p J
local notation "EM" => etaleSiteModel f N k p J
local notation "SA" => KpSiteAlgebra f N k p J
local notation "EA" => etaleAlgebra f N k p J
local notation "PA" => prismaticAlgebra f N p J
local notation "Cf" => siteCohomology f N k
local notation "Ce" => etaleCohomology f N k
local notation "Ra" => raise A
local notation "η(" M ")" => NatTrans.app (primeCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "ηJ(" M ")" => NatTrans.app (cartierCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "χ(" M ")" => NatTrans.app (Iso.hom (completeAtChange G p)) M
local notation "Fo" => ((under ⋙ raise B) ⋙ Rs) ⋙ V

/-- The algebra of the factorial site completed at `(p, J_p)` has small cohomology. -/
theorem siteCartier_small : HasSmallCohomology ((TC).obj FSJ) :=
  .of_iso ((TC).mapIso (siteChange f N k p J)) (site_small f N k p J)

/-- The algebra of the étale site completed at `(p, J_p)` has small cohomology. -/
theorem etaleCartier_small : HasSmallCohomology ((TC).obj FEJ) :=
  .of_iso ((TC).mapIso (etaleChange f N k p J)) (etale_small f N k p J)

/-- A small subalgebra of the cosimplicial algebra of the factorial site at `(p, J_p)`. -/
def siteCartierModel : Model FSJ := (model_nonempty (siteCartier_small f N k p J)).some

/-- A small subalgebra of the cosimplicial algebra of the étale site at `(p, J_p)`. -/
def etaleCartierModel : Model FEJ := (model_nonempty (etaleCartier_small f N k p J)).some

local notation "SMJ" => siteCartierModel f N k p J
local notation "EMJ" => etaleCartierModel f N k p J

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The derived commutative algebra over
`B` of the factorial site completed at `(p, J_p)`. -/
@[expose] def siteCartierAlgebra : (TotalLoc.derivedAlgebras Bc).obj _⦋0⦌ :=
  derivedAlgebra (SMJ).alg

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The derived commutative algebra over
`B` of the étale site completed at `(p, J_p)`. -/
@[expose] def etaleCartierAlgebra : (TotalLoc.derivedAlgebras Bc).obj _⦋0⦌ :=
  derivedAlgebra (EMJ).alg

local notation "SAJ" => siteCartierAlgebra f N k p J
local notation "EAJ" => etaleCartierAlgebra f N k p J

/-- The algebra of the factorial site at `(p, J_p)` is the limit of its cosimplicial diagram of
algebras. -/
theorem siteCartierAlgebra_isLimit :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Bc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Bc (SMJ).alg ∧ IsLimitCone c ∧ apex c = SAJ :=
  derivedAlgebra_isLimit _

/-- The algebra of the étale site at `(p, J_p)` is the limit of its cosimplicial diagram of
algebras. -/
theorem etaleCartierAlgebra_isLimit :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Bc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Bc (EMJ).alg ∧ IsLimitCone c ∧ apex c = EAJ :=
  derivedAlgebra_isLimit _

/-- Over the original base, the complex underlying the algebra of the factorial site at `(p, J_p)`
is `LΛ_(p,J_p) C_A^fac(X)`. -/
@[expose] def siteCartierUnderlying :
    (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk SAJ)))) ≅
      (Ra).obj ((completeAtCartier G p).obj Cf) :=
  (V).mapIso ((Rs).mapIso (modelUnderlying SMJ)) ≪≫ (siteCartierIso f N k p J).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the complex
underlying the algebra of the étale site at `(p, J_p)` is `LΛ_(p,J_p) C_A^et(X)`. -/
@[expose] def etaleCartierUnderlying :
    (V).obj ((Rs).obj ((raise B).obj ((under).obj (.mk EAJ)))) ≅
      (Ra).obj ((completeAtCartier G p).obj Ce) :=
  (V).mapIso ((Rs).mapIso (modelUnderlying EMJ)) ≪≫ (etaleCartierIso f N k p J).symm

/-- On the cohomology of the factorial site, the identification of its algebra at `(p, J_p)` is the
completion map at `(p, J_p)` on strings of charts. -/
theorem siteCartierUnderlying_unit :
    (Ra).map ηJ(Cf) ≫ (siteCartierUnderlying f N k p J).inv ≫
        (V).map ((Rs).map (modelUnderlying SMJ).hom) = fromSiteCartier f N k p J :=
  unit_inverse (m := (V).mapIso ((Rs).mapIso (modelUnderlying SMJ)))
    (siteCartierIso_unit f N k p J)

/-- On the cohomology of the factorial site, the identification of the étale algebra at `(p, J_p)`
is `C_A^fac(X) → C_A^et(X)` followed by the completion map at `(p, J_p)` on strings of charts. -/
theorem etaleCartierUnderlying_unit :
    (Ra).map (DerivedCategory.Plus.ι.map (facToEt f N k) ≫ ηJ(Ce)) ≫
        (etaleCartierUnderlying f N k p J).inv ≫ (V).map ((Rs).map (modelUnderlying EMJ).hom) =
      etaleFromSiteCartier f N k p J :=
  unit_inverse (m := (V).mapIso ((Rs).mapIso (modelUnderlying EMJ)))
    (etaleCartierIso_unit f N k p J)

section Change

theorem exists_siteAlgebraChange :
    ∃ e : Edge SA SAJ, e.IsEquivalence ∧
      Model.Represents SM SMJ (siteChange f N k p J).hom (homMk e) :=
  (exists_equivalence SM SMJ (siteChange f N k p J).hom (by infer_instance)
    (siteCartier_small f N k p J)).imp fun _ a => ⟨a.1, a.2.1⟩

theorem exists_etaleAlgebraChange :
    ∃ e : Edge EA EAJ, e.IsEquivalence ∧
      Model.Represents EM EMJ (etaleChange f N k p J).hom (homMk e) :=
  (exists_equivalence EM EMJ (etaleChange f N k p J).hom (by infer_instance)
    (etaleCartier_small f N k p J)).imp fun _ a => ⟨a.1, a.2.1⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal from `(p, I)` to
`(p, J_p)` on the derived commutative algebra of the factorial site. -/
def siteAlgebraChange : Edge SA SAJ := (exists_siteAlgebraChange f N k p J).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal from `(p, I)` to
`(p, J_p)` on the derived commutative algebra of the étale site. -/
def etaleAlgebraChange : Edge EA EAJ := (exists_etaleAlgebraChange f N k p J).choose

theorem siteAlgebraChange_isEquivalence : (siteAlgebraChange f N k p J).IsEquivalence :=
  (exists_siteAlgebraChange f N k p J).choose_spec.1

theorem etaleAlgebraChange_isEquivalence : (etaleAlgebraChange f N k p J).IsEquivalence :=
  (exists_etaleAlgebraChange f N k p J).choose_spec.1

/-- The change of ideal on the factorial algebra is induced by the isomorphisms of completed
rings. -/
theorem siteAlgebraChange_represents :
    Model.Represents SM SMJ (siteChange f N k p J).hom (homMk (siteAlgebraChange f N k p J)) :=
  (exists_siteAlgebraChange f N k p J).choose_spec.2

/-- The change of ideal on the étale algebra is induced by the isomorphisms of completed rings. -/
theorem etaleAlgebraChange_represents :
    Model.Represents EM EMJ (etaleChange f N k p J).hom (homMk (etaleAlgebraChange f N k p J)) :=
  (exists_etaleAlgebraChange f N k p J).choose_spec.2

/-- In the homotopy category of algebras the change of ideal on the étale algebra is determined by
the isomorphisms of completed rings. -/
theorem etaleAlgebraChange_unique (e : Edge EA EAJ)
    (he : Model.Represents EM EMJ (etaleChange f N k p J).hom (homMk e)) :
    homMk e = homMk (etaleAlgebraChange f N k p J) :=
  he.unique (etaleAlgebraChange_represents f N k p J) (etaleCartier_small f N k p J)

/-- The change of ideal on the factorial algebra is invertible in the homotopy category. -/
theorem siteAlgebraChange_isIso : IsIso (homMk (siteAlgebraChange f N k p J)) := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (siteAlgebraChange_isEquivalence f N k p J).isIso_homotopyCategoryHomMk

/-- The change of ideal on the étale algebra is invertible in the homotopy category. -/
theorem etaleAlgebraChange_isIso : IsIso (homMk (etaleAlgebraChange f N k p J)) := by
  have := (TotalLoc.derivedAlgebras Bc).property
  exact (etaleAlgebraChange_isEquivalence f N k p J).isIso_homotopyCategoryHomMk

/-- Over the original base, the change of ideal on the factorial algebra is the canonical
isomorphism `LΛ_(p,I) C_A^fac(X) ≅ LΛ_(p,J_p) C_A^fac(X)`. -/
theorem siteAlgebraChange_underlying :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (siteAlgebraChange f N k p J))))) ≫
        (siteCartierUnderlying f N k p J).hom =
      (siteAlgebraUnderlying f N k p J).hom ≫ (Ra).map χ(Cf) :=
  paste_inverse
    (map_square (V) (map_square (Rs) (siteAlgebraChange_represents f N k p J).underlying))
    (siteCartierIso_change f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the change of
ideal on the étale algebra is the canonical isomorphism
`LΛ_(p,I) C_A^et(X) ≅ LΛ_(p,J_p) C_A^et(X)`. -/
theorem etaleAlgebraChange_underlying :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (etaleAlgebraChange f N k p J))))) ≫
        (etaleCartierUnderlying f N k p J).hom =
      (etaleAlgebraUnderlying f N k p J).hom ≫ (Ra).map χ(Ce) :=
  paste_inverse
    (map_square (V) (map_square (Rs) (etaleAlgebraChange_represents f N k p J).underlying))
    (etaleCartierIso_change f N k p J)

/-- The change of ideal on the factorial algebra carries the completion map at `(p, I)` to the
completion map at `(p, J_p)`. -/
theorem siteAlgebraChange_unit :
    (Ra).map η(Cf) ≫ (siteAlgebraUnderlying f N k p J).inv ≫
        (V).map ((Rs).map ((raise B).map ((under).map (homMk (siteAlgebraChange f N k p J))))) =
      (Ra).map ηJ(Cf) ≫ (siteCartierUnderlying f N k p J).inv :=
  unit_change (siteAlgebraChange_underlying f N k p J)
    (map_unit (Ra) (completeAtChange_unit G p Cf))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal on the étale
algebra carries the completion map `C_A^et(X) → LΛ_(p,I) C_A^et(X)` to the completion map
`C_A^et(X) → LΛ_(p,J_p) C_A^et(X)`. -/
theorem etaleAlgebraChange_unit :
    (Ra).map η(Ce) ≫ (etaleAlgebraUnderlying f N k p J).inv ≫
        (V).map ((Rs).map ((raise B).map ((under).map (homMk (etaleAlgebraChange f N k p J))))) =
      (Ra).map ηJ(Ce) ≫ (etaleCartierUnderlying f N k p J).inv :=
  unit_change (etaleAlgebraChange_underlying f N k p J)
    (map_unit (Ra) (completeAtChange_unit G p Ce))

end Change

section First

theorem exists_firstCartierArrow :
    ∃ e : Edge SAJ EAJ, e.IsEquivalence ∧
      Model.Represents SMJ EMJ (firstCartierCochains f N k p J) (homMk e) :=
  (exists_equivalence SMJ EMJ (firstCartierCochains f N k p J)
    (firstCartierCochains_isIso f N k p J) (etaleCartier_small f N k p J)).imp
      fun _ a => ⟨a.1, a.2.1⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The first arrow of (II.3.7.1.10) for
the ideal `(p, J_p)`, as a map of derived commutative algebras over `B`. -/
def firstCartierArrow : Edge SAJ EAJ := (exists_firstCartierArrow f N k p J).choose

theorem firstCartierArrow_isEquivalence : (firstCartierArrow f N k p J).IsEquivalence :=
  (exists_firstCartierArrow f N k p J).choose_spec.1

/-- The first arrow for `(p, J_p)` is induced by the strict map of cosimplicial algebras. -/
theorem firstCartierArrow_represents :
    Model.Represents SMJ EMJ (firstCartierCochains f N k p J)
      (homMk (firstCartierArrow f N k p J)) :=
  (exists_firstCartierArrow f N k p J).choose_spec.2

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. In the homotopy category of algebras
the first arrow commutes with the change of ideal. -/
theorem firstArrow_change :
    homMk (firstArrow f N k p J) ≫ homMk (etaleAlgebraChange f N k p J) =
      homMk (siteAlgebraChange f N k p J) ≫ homMk (firstCartierArrow f N k p J) := by
  have h := (firstArrow_represents f N k p J).comp (etaleAlgebraChange_represents f N k p J)
    (etaleCartier_small f N k p J)
  rw [firstCochains_change] at h
  exact h.unique ((siteAlgebraChange_represents f N k p J).comp
    (firstCartierArrow_represents f N k p J) (etaleCartier_small f N k p J))
      (etaleCartier_small f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. Over the original base, the first
arrow for `(p, J_p)` is the derived `(p, J_p)`-completion of `C_A^fac(X) → C_A^et(X)`. -/
theorem firstCartierArrow_underlying :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (firstCartierArrow f N k p J))))) ≫
        (etaleCartierUnderlying f N k p J).hom =
      (siteCartierUnderlying f N k p J).hom ≫
        (Ra).map ((completeAtCartier G p).map (facToEt f N k)) :=
  change_square (Fo) (siteAlgebraChange_isIso f N k p J) (firstArrow_change f N k p J)
    (siteAlgebraChange_underlying f N k p J) (etaleAlgebraChange_underlying f N k p J)
    (firstArrow_facToEt f N k p J)
    ((map_unit (Ra) ((completeAtChange G p).hom.naturality (facToEt f N k))).trans
      ((Ra).map_comp _ _))

end First

section Second

theorem exists_secondCartierArrow :
    ∃ e : Edge EAJ PA, e.IsEquivalence ∧
      homMk (etaleAlgebraChange f N k p J) ≫ homMk e = homMk (secondArrow f N k p J) := by
  have : Quasicategory (TotalLoc.derivedAlgebras Bc).obj := (TotalLoc.derivedAlgebras Bc).property
  obtain ⟨s, hs, h⟩ := exists_after (etaleAlgebraChange_isIso f N k p J)
    (secondArrow_isIso f N k p J)
  obtain ⟨e, rfl⟩ := homMk_surjective s
  exact ⟨e, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).mpr hs, h⟩

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The second arrow of (II.3.7.1.10) for
the ideal `(p, J_p)`, from the derived commutative algebra of the étale site to that of prismatic
cohomology, over `B`. -/
def secondCartierArrow : Edge EAJ PA := (exists_secondCartierArrow f N k p J).choose

theorem secondCartierArrow_isEquivalence : (secondCartierArrow f N k p J).IsEquivalence :=
  (exists_secondCartierArrow f N k p J).choose_spec.1

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. In the homotopy category of algebras,
the change of ideal followed by the second arrow for `(p, J_p)` is the second arrow for `(p, I)`. -/
theorem secondArrow_change :
    homMk (etaleAlgebraChange f N k p J) ≫ homMk (secondCartierArrow f N k p J) =
      homMk (secondArrow f N k p J) :=
  (exists_secondCartierArrow f N k p J).choose_spec.2

/-- Compatibility with the change of ideal determines the second arrow for `(p, J_p)` in the
homotopy category of algebras. -/
theorem secondCartierArrow_unique (e : Edge EAJ PA)
    (he : homMk (etaleAlgebraChange f N k p J) ≫ homMk e = homMk (secondArrow f N k p J)) :
    homMk e = homMk (secondCartierArrow f N k p J) := by
  have := etaleAlgebraChange_isIso f N k p J
  exact (cancel_epi (homMk (etaleAlgebraChange f N k p J))).mp
    (he.trans (secondArrow_change f N k p J).symm)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. In the homotopy category of algebras,
the change of ideal on the factorial algebra, the two arrows for `(p, J_p)` and the primewise
comparison compose to the comparison of the factorial site with the marked charts. -/
theorem secondCartierArrow_comp :
    homMk (siteAlgebraChange f N k p J) ≫ homMk (firstCartierArrow f N k p J) ≫
        homMk (secondCartierArrow f N k p J) ≫ homMk (alphaDerived f N k p J) =
      homMk (siteEquivalence f N k p J) :=
  after_comp (firstArrow_change f N k p J) (secondArrow_change f N k p J)
    (secondArrow_comp f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. After the product is forgotten and
scalars are restricted to `A`, the second arrow for `(p, J_p)` is the comparison
`etaleComparisonCartier` from `LΛ_(p,J_p) C_A^et(X)` to prismatic cohomology. -/
theorem secondCartierArrow_underlying :
    (V).map ((Rs).map ((raise B).map ((under).map (homMk (secondCartierArrow f N k p J))))) ≫
        (V).map ((Rs).map (prismaticAlgebraUnderlying f N p J).hom) =
      (etaleCartierUnderlying f N k p J).hom ≫ (etaleComparisonCartier f N k p J).hom :=
  change_source (Fo) (etaleAlgebraChange_isIso f N k p J) (secondArrow_change f N k p J)
    (etaleAlgebraChange_underlying f N k p J) (secondArrow_underlying f N k p J)
    (etaleComparison_change f N k p J)

end Second

end Masullo.ADIV.CompletedSiteAlgebras
