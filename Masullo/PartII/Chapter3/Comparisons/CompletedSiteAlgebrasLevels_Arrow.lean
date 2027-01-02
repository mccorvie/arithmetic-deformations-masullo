module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Completion
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasSecond_Cartier

/-!
# The first comparison through strings of charts

Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206, and Equation
(II.2.3.1.1), p. 164. The map `viaLevels : C_A^fac(X) ⟶ C_A^et(X)` is the comparison with the
complexes `C_{H_A,V}(R)` through strings of charts (`levelsComparison`), then the map to the affine
complexes `C_{H_A}(R)`, then the map to the sections of the étale hypersheaf. It does not use the
isomorphism chosen in `comparison_natural`. The map `facToEt` is the composite of the automorphism
`siteDefect` of `C_A^fac(X)` with `viaLevels` (`siteDefect_viaLevels`).

The completion of `viaLevels` at `(p, I)` is an isomorphism (`levelsIso`). Under the isomorphism
`etaleAffineIso`, which is normalized on the affine complexes, it is the map of cosimplicial
algebras `firstCochains` (`etaleAffineIso_first`). The composite of its inverse with the comparison
of the factorial site is the comparison of the completed étale site with prismatic cohomology
(`levelsEtaleComparison`). On the complexes `C_{H_A,V}(R)` this is the joint completion of strings
of charts (`levelsEtaleComparison_levels`).

The same statements hold for the ideal `(p, J_p)`, and the canonical isomorphism
`LΛ_(p,I) ≅ LΛ_(p,J_p)` carries one set of maps to the other.

Scope: the underlying objects of the derived categories of modules.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.ViaLevels

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 StringCobar CompletedSupplements PrimeComparison
open UncompletedSiteCompletion UncompletedProper Masullo.PartII.Chapter3.EtaleRestriction
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
open PrimewiseComparisonUncompleted.AdamsPullback
open CompletedEtaleComparison EtaleNorm
open Masullo.Foundations.PrismaticSite Masullo.ADIV.PrimeComparison.Prismatic
open DerivedCategory.Plus (Q)

universe u

attribute [local instance] HasDerivedCategory.standard

section General
variable {C D : Type*} [Category* C] [Category* D]

private theorem through {S L K E : C} {s : S ⟶ S} {c c₀ : S ⟶ L} {a : L ⟶ K} {b : K ⟶ E}
    {r : S ⟶ E} (h : s ≫ c = c₀) (h' : (c₀ ≫ a) ≫ b = r) : s ≫ c ≫ a ≫ b = r := by
  rw [← h', ← h, Category.assoc, Category.assoc]

private theorem isIso_map (P : C ⥤ D) {S S' E : C} (s : S ≅ S') {v : S' ⟶ E} {r : S ⟶ E}
    (h : s.hom ≫ v = r) (hr : IsIso (P.map r)) : IsIso (P.map v) := by
  have e : P.map v = P.map s.inv ≫ P.map r := by
    rw [← P.map_comp, ← h, Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

private theorem map_two (P : C ⥤ D) {X Y Z : C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Z}
    (h : a ≫ b = c) : P.map a ≫ P.map b = P.map c :=
  (P.map_comp _ _).symm.trans (congrArg P.map h)

private theorem map_then (P : C ⥤ D) {X Y Z : C} {W : D} {i : X ⟶ Y} {e : Y ⟶ Z} {a : X ⟶ Z}
    (h : i ≫ e = a) (t : P.obj Z ⟶ W) : P.map i ≫ P.map e ≫ t = P.map a ≫ t := by
  rw [← h, P.map_comp, Category.assoc]

private theorem follow {S X Y Z : C} {u : S ⟶ X} {v : X ⟶ Y} {w : S ⟶ Y} (h : u ≫ v = w)
    (t : Y ⟶ Z) : u ≫ v ≫ t = w ≫ t := by
  rw [← h, Category.assoc]

private theorem injective_of {S X Y T : C} {u : S ⟶ X} (e : X ≅ Y) {w : S ⟶ Y}
    (h : u ≫ e.hom = w) (hu : Function.Bijective fun q : X ⟶ T => u ≫ q) :
    Function.Bijective fun q : Y ⟶ T => w ≫ q := by
  have hw : (fun q : Y ⟶ T => w ≫ q) = (fun q => u ≫ q) ∘ e.symm.homFromEquiv :=
    funext fun q => by
      rw [← h, Category.assoc]
      rfl
  exact hw ▸ hu.comp e.symm.homFromEquiv.bijective

private theorem unit_square {S X Y Z W : C} {u : S ⟶ X} {l : X ⟶ Y} {a : Y ⟶ Z} {s : X ⟶ W}
    {c : W ⟶ Z} {w : S ⟶ Y} {m : S ⟶ W} {n : S ⟶ Z} (h : u ≫ l = w) (ha : w ≫ a = n)
    (hs : u ≫ s = m) (hc : m ≫ c = n) : u ≫ l ≫ a = u ≫ s ≫ c := by
  rw [follow h, ha, follow hs, hc]

private theorem conj_unique {P : C ⥤ D} {S X₁ X₂ : C} {s : S ⟶ X₁} {c : X₁ ≅ X₂} {s' : S ⟶ X₂}
    (h : s ≫ c.hom = s') {Y₁ Y₂ : D} {e : P.obj X₁ ≅ Y₁} {d : Y₁ ≅ Y₂} {m : P.obj S ⟶ Y₁}
    {m' : P.obj S ⟶ Y₂} (hu : ∀ t : P.obj X₁ ⟶ Y₁, P.map s ≫ t = m → t = e.hom)
    (hm : m ≫ d.hom = m') (t : P.obj X₂ ⟶ Y₂) (ht : P.map s' ≫ t = m') :
    t = (P.mapIso c.symm ≪≫ e ≪≫ d).hom := by
  have h₁ : P.map c.hom ≫ t ≫ d.inv = e.hom := hu _ (by
    rw [← Category.assoc, ← P.map_comp, h, ← Category.assoc, ht, ← hm, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
  rw [Iso.trans_hom, Iso.trans_hom, ← h₁, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact ((P.mapIso c).inv_hom_id_assoc t).symm

private theorem conj_change {P : C ⥤ D} {X₁ X₂ : C} {c : X₁ ≅ X₂} {Y₁ Y₂ : D}
    {e : P.obj X₁ ≅ Y₁} {d : Y₁ ≅ Y₂} :
    P.map c.hom ≫ (P.mapIso c.symm ≪≫ e ≪≫ d).hom = e.hom ≫ d.hom :=
  (P.mapIso c).hom_inv_id_assoc _

/-- A square of isomorphisms with the change `c`, `c'` on the sources, and a common target. -/
private theorem change_inverse {P : C ⥤ D} {X Y X' Y' : C} {Z : D} (l : X ≅ Y) (l' : X' ≅ Y')
    {c : X ⟶ X'} {d : Y ⟶ Y'} (h : l.hom ≫ d = c ≫ l'.hom) {s : P.obj X ≅ Z} {s' : P.obj X' ≅ Z}
    (hs : P.map c ≫ s'.hom = s.hom) :
    P.map d ≫ (P.mapIso l'.symm ≪≫ s').hom = (P.mapIso l.symm ≪≫ s).hom := by
  have h₁ : l.inv ≫ c = d ≫ l'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : P.map d ≫ P.map l'.inv ≫ s'.hom = P.map l.inv ≫ P.map c ≫ s'.hom := by
    rw [← Category.assoc, ← P.map_comp, ← h₁, P.map_comp, Category.assoc]
  exact h₂.trans (congrArg (_ ≫ ·) hs)

/-- Two composites with the inverse of `l` and of `s ≫ l` agree exactly when `s` is invisible. -/
private theorem inverse_iff {X Y Z : C} {s : X ⟶ X} {l r : X ≅ Y} (h : s ≫ l.hom = r.hom)
    (q : X ⟶ Z) : l.inv ≫ q = r.inv ≫ q ↔ s ≫ q = q := by
  rw [Iso.inv_comp_eq]
  have e : l.hom ≫ r.inv ≫ s = 𝟙 X := by
    rw [← cancel_mono l.hom, Category.assoc, Category.assoc, h, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]
  have e' : s ≫ l.hom ≫ r.inv = 𝟙 X := by rw [← Category.assoc, h, Iso.hom_inv_id]
  constructor
  · intro hq
    calc s ≫ q = (s ≫ l.hom ≫ r.inv) ≫ q := by
          rw [Category.assoc, Category.assoc, ← hq]
      _ = q := by rw [e', Category.id_comp]
  · intro hq
    calc q = (l.hom ≫ r.inv ≫ s) ≫ q := by rw [e, Category.id_comp]
      _ = l.hom ≫ r.inv ≫ q := by rw [Category.assoc, Category.assoc, hq]

private theorem strings_change {S X₁ X₂ X₃ X₄ X₅ : C} {s : S ⟶ X₁}
    {a : X₁ ⟶ X₂} {e : X₂ ⟶ X₃} {r : X₃ ⟶ X₄} {b : X₂ ⟶ X₅} {e' : X₅ ⟶ X₄} {c : X₁ ⟶ X₅}
    (h : e ≫ r = b ≫ e') (h' : a ≫ b = c) : (s ≫ a ≫ e) ≫ r = s ≫ c ≫ e' := by
  rw [Category.assoc, Category.assoc, h, ← Category.assoc a, h']

private theorem cancel_levels {S L K P M T : C} (c : S ≅ L) {a : L ⟶ K} {d : K ⟶ P}
    {q : P ⟶ T} {l : L ⟶ M} {m : M ⟶ T} {u : S ⟶ P} {s : S ⟶ M} (h : (c.hom ≫ a) ≫ d = u)
    (hl : c.hom ≫ l = s) (hq : u ≫ q = s ≫ m) : a ≫ d ≫ q = l ≫ m := by
  rw [← cancel_epi c.hom, follow hl, ← hq, ← h]
  simp only [Category.assoc]

end General

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N) [Smooth f]

local notation "base" => (Ideal.span (singleton (p.val : A) : Set A) ⊔ G.I)
local notation "B" => CompletedBase J.prism p
local notation "TC" => total B
local notation "Rs" => restrictBase J.prism p
local notation "V" => restrictAdicRaised G
local notation "FS" => siteAlgebra f N k p J
local notation "FE" => etaleSiteAlgebra f N k p J
local notation "FSJ" => siteCartierCochains f N k p J
local notation "FEJ" => etaleCartierCochains f N k p J
local notation "Ra" => raise A
local notation "Λ" => completeAtPrime G p
local notation "ΛJ" => completeAtCartier G p
local notation "Cf" => siteCohomology f N k
local notation "Ce" => etaleCohomology f N k
local notation "ι" => DerivedCategory.Plus.ι
local notation "St" => stringTotal A
local notation "E" => etaleRings f N k
local notation "η(" M ")" => NatTrans.app (primeCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "ηJ(" M ")" => NatTrans.app (cartierCompletionUnitO G p)
  (Functor.obj DerivedCategory.Plus.ι M)
local notation "χ(" M ")" => NatTrans.app (Iso.hom (completeAtChange G p)) M

/-! ### The map before completion -/

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Equation (II.2.3.1.1), p. 164. The map
`C_A^fac(X) → C_A^et(X)` through strings of charts: the comparison with the complexes
`C_{H_A,V}(R)`, the map to the affine complexes `C_{H_A}(R)`, and the map to the sections of the
étale hypersheaf. -/
@[expose] def viaLevels : Cf ⟶ Ce :=
  (EtaleNorm.levelsComparison f N k).hom ≫ levelsToAffine f N k ≫ affineToEtale f N k

/-- The map `facToEt` is the automorphism `siteDefect` of `C_A^fac(X)` followed by the map through
strings. -/
theorem siteDefect_viaLevels : (siteDefect f N k).hom ≫ viaLevels f N k = facToEt f N k :=
  through (siteDefect_comp f N k) (facToEt_affine f N k)

/-- The map through strings is the only map whose composite with `siteDefect` is `facToEt`. -/
theorem viaLevels_unique (t : Cf ⟶ Ce) (ht : (siteDefect f N k).hom ≫ t = facToEt f N k) :
    t = viaLevels f N k :=
  (cancel_epi (siteDefect f N k).hom).mp (ht.trans (siteDefect_viaLevels f N k).symm)

/-! ### Completion at `(p, I)` -/

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The map through strings becomes an isomorphism
after derived completion at `(p, I)`. -/
theorem completeAtPrime_viaLevels_isIso : IsIso ((Λ).map (viaLevels f N k)) :=
  isIso_map (Λ) (siteDefect f N k) (siteDefect_viaLevels f N k)
    (completeAtPrime_facToEt_isIso f N k p)

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206, first equivalence. The
derived `(p, I)`-completion of the map `C_A^fac(X) → C_A^et(X)` through strings. -/
@[expose] def levelsIso : (Λ).obj Cf ≅ (Λ).obj Ce :=
  haveI := completeAtPrime_viaLevels_isIso f N k p
  asIso ((Λ).map (viaLevels f N k))

theorem levelsIso_hom : (levelsIso f N k p).hom = (Λ).map (viaLevels f N k) := by rfl

/-- The completion of `facToEt` is the completion of `siteDefect` followed by the first
equivalence through strings. -/
theorem levelsIso_defect :
    (Λ).map (siteDefect f N k).hom ≫ (levelsIso f N k p).hom = (factorialEtaleIso f N k p).hom :=
  map_two (Λ) (siteDefect_viaLevels f N k)

/-- The first equivalence extends the map through strings. -/
theorem levelsIso_unit :
    η(Cf) ≫ (levelsIso f N k p).hom = (ι).map (viaLevels f N k) ≫ η(Ce) :=
  ((primeCompletionUnitO G p).naturality ((ι).map (viaLevels f N k))).symm

omit [Smooth f] in
private theorem comparison_algebra :
    (Ra).map ((ι).map ((EtaleNorm.levelsComparison f N k).hom ≫ levelsToAffine f N k)) ≫
      affineToAlgebra f N k p J = etaleFromSite f N k p J := by
  have e : (Ra).map ((ι).map ((EtaleNorm.levelsComparison f N k).hom ≫ levelsToAffine f N k)) =
      (Ra).map ((ι).map (EtaleNorm.levelsComparison f N k).hom) ≫
        (Ra).map ((ι).map (levelsToAffine f N k)) :=
    (congrArg (Ra).map ((ι).map_comp _ _)).trans ((Ra).map_comp _ _)
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) (levelsToAffine_algebra f N k p J)).trans
    (levelsComparison_algebra f N k p J)

/-- On the cohomology of the factorial site, the map from the affine complexes to the completion of
`C_A^et(X)` is the map through strings followed by the completion map. -/
theorem viaLevels_completion :
    (Ra).map ((ι).map ((EtaleNorm.levelsComparison f N k).hom ≫ levelsToAffine f N k)) ≫
      affineToCompletion f N k p = (Ra).map ((ι).map (viaLevels f N k) ≫ η(Ce)) := by
  refine ((Ra).map_comp _ _).symm.trans (congrArg (Ra).map ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η(Ce)) ?_)
  exact ((ι).map_comp _ _).symm.trans (congrArg (ι).map (Category.assoc _ _ _))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Under the identification of the completion of
`C_A^et(X)` with the étale algebra which is normalized on the affine complexes, the map through
strings is the map `etaleFromSite` given on every string by the étale ring at the last vertex. -/
theorem etaleAffineIso_viaLevels :
    (Ra).map ((ι).map (viaLevels f N k) ≫ η(Ce)) ≫ (etaleAffineIso f N k p J).hom =
      etaleFromSite f N k p J :=
  (congrArg (· ≫ _) (viaLevels_completion f N k p).symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (etaleAffineIso_affine f N k p J)).trans (comparison_algebra f N k p J)))

/-- Maps from the completion of `C_A^et(X)` to a complete object are determined on the cohomology
of the factorial site, through strings. -/
theorem viaLevels_universal {T : DerivedCategory (ModuleCat.{u + 1} A)}
    (hT : _root_.IsDerivedComplete base T) :
    Function.Bijective fun q : (Ra).obj ((Λ).obj Ce) ⟶ T =>
      (Ra).map ((ι).map (viaLevels f N k) ≫ η(Ce)) ≫ q :=
  injective_of ((Ra).mapIso (levelsIso f N k p)) (map_two (Ra) (levelsIso_unit f N k p))
    (site_universal f N k p hT)

/-- The identification `etaleAffineIso` is determined by its restriction along the map through
strings. -/
theorem etaleAffineIso_viaLevels_unique
    (t : (Ra).obj ((Λ).obj Ce) ⟶ (V).obj ((Rs).obj ((TC).obj FE)))
    (ht : (Ra).map ((ι).map (viaLevels f N k) ≫ η(Ce)) ≫ t = etaleFromSite f N k p J) :
    t = (etaleAffineIso f N k p J).hom :=
  (viaLevels_universal f N k p (etaleSiteAlgebra_complete f N k p J)).injective
    (ht.trans (etaleAffineIso_viaLevels f N k p J).symm)

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206. The first equivalence
through strings is the map underlying the first arrow of cosimplicial algebras, when the étale side
is normalized on the affine complexes. -/
theorem etaleAffineIso_first :
    (Ra).map (levelsIso f N k p).hom ≫ (etaleAffineIso f N k p J).hom =
      (siteAlgebraIso f N k p J).hom ≫
        (V).map ((Rs).map ((TC).map (firstCochains f N k p J))) :=
  (site_universal f N k p (etaleSiteAlgebra_complete f N k p J)).injective
    (unit_square (map_two (Ra) (levelsIso_unit f N k p)) (etaleAffineIso_viaLevels f N k p J)
      (siteAlgebraIso_unit f N k p J) (fromSite_first f N k p J))

/-! ### The change of ideal to `(p, J_p)` -/

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The map through strings becomes an
isomorphism after derived completion at `(p, J_p)`. -/
theorem completeAtCartier_viaLevels_isIso : IsIso ((ΛJ).map (viaLevels f N k)) :=
  (NatIso.isIso_map_iff (completeAtChange G p) (viaLevels f N k)).mp
    (completeAtPrime_viaLevels_isIso f N k p)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The first equivalence for the ideal
`(p, J_p)`: the derived completion of the map through strings. -/
@[expose] def levelsCartierIso : (ΛJ).obj Cf ≅ (ΛJ).obj Ce :=
  haveI := completeAtCartier_viaLevels_isIso f N k p
  asIso ((ΛJ).map (viaLevels f N k))

theorem levelsCartierIso_hom :
    (levelsCartierIso f N k p).hom = (ΛJ).map (viaLevels f N k) := by rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The canonical isomorphism
`LΛ_(p,I) ≅ LΛ_(p,J_p)` carries the first equivalence at `(p, I)` to the one at `(p, J_p)`. -/
theorem levelsIso_change :
    (levelsIso f N k p).hom ≫ χ(Ce) = χ(Cf) ≫ (levelsCartierIso f N k p).hom :=
  (completeAtChange G p).hom.naturality (viaLevels f N k)

/-- The first equivalence for `(p, J_p)` extends the map through strings. -/
theorem levelsCartierIso_unit :
    ηJ(Cf) ≫ (levelsCartierIso f N k p).hom = (ι).map (viaLevels f N k) ≫ ηJ(Ce) :=
  ((cartierCompletionUnitO G p).naturality ((ι).map (viaLevels f N k))).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The map from the affine complexes to
the derived `(p, J_p)`-completion of `C_A^et(X)`. -/
@[expose] def affineToCartierCompletion :
    (Ra).obj ((ι).obj (affineLimit f N k)) ⟶ (Ra).obj ((ΛJ).obj Ce) :=
  (Ra).map ((ι).map (affineToEtale f N k) ≫ ηJ(Ce))

/-- The map from the affine complexes to the complex underlying the étale algebra completed at
`(p, J_p)`: the comparison with strings, and the completion map at `(p, J_p)` of the étale ring at
the last vertex. -/
@[expose] def affineToCartierAlgebra :
    (Ra).obj ((ι).obj (affineLimit f N k)) ⟶ (V).obj ((Rs).obj ((TC).obj FEJ)) :=
  (ι).map (affineStrings f N k) ≫ (St).map (stringMap (cartierModuleUnit E N p J)) ≫
    (baseStrings p J (etaleCartierRings f N k p J)).hom

private theorem completion_change :
    ((ι).map (affineToEtale f N k) ≫ η(Ce)) ≫ χ(Ce) = (ι).map (affineToEtale f N k) ≫ ηJ(Ce) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (completeAtChange_unit G p Ce))

private theorem viaLevels_change :
    ((ι).map (viaLevels f N k) ≫ η(Ce)) ≫ χ(Ce) = (ι).map (viaLevels f N k) ≫ ηJ(Ce) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (completeAtChange_unit G p Ce))

/-- On the affine complexes, the change of ideal carries the completion map at `(p, I)` to the one
at `(p, J_p)`. -/
theorem affineToCompletion_change :
    affineToCompletion f N k p ≫ (Ra).map χ(Ce) = affineToCartierCompletion f N k p :=
  map_two (Ra) (completion_change f N k p)

omit [Smooth f] in
/-- On the affine complexes, the change of ideal on the étale algebra carries the completion maps of
the étale rings at `(p, I)` to those at `(p, J_p)`. -/
theorem affineToAlgebra_change :
    affineToAlgebra f N k p J ≫ (etaleChangeBase f N k p J).hom =
      affineToCartierAlgebra f N k p J :=
  strings_change (baseStrings_map p J (etaleRingsChange f N k p J).hom)
    (((St).map_comp _ _).symm.trans (congrArg (fun t => (St).map (stringMap t))
      (jointModuleUnit_change E N p J)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The derived `(p, J_p)`-completion of
`C_A^et(X)` is the complex underlying the étale algebra completed at `(p, J_p)`. The isomorphism is
normalized on the affine complexes. -/
@[expose] def etaleAffineCartierIso :
    (Ra).obj ((ΛJ).obj Ce) ≅ (V).obj ((Rs).obj ((TC).obj FEJ)) :=
  (Ra).mapIso ((completeAtChange G p).app Ce).symm ≪≫ etaleAffineIso f N k p J ≪≫
    etaleChangeBase f N k p J

/-- The canonical isomorphism `LΛ_(p,I) ≅ LΛ_(p,J_p)` at `C_A^et(X)` is the change of ideal on the
étale algebras, for the identifications normalized on the affine complexes. -/
theorem etaleAffineCartierIso_change :
    (Ra).map χ(Ce) ≫ (etaleAffineCartierIso f N k p J).hom =
      (etaleAffineIso f N k p J).hom ≫ (etaleChangeBase f N k p J).hom :=
  conj_change (c := (completeAtChange G p).app Ce)

/-- On the affine complexes the identification for `(p, J_p)` is the comparison with strings,
followed by the completion of the étale rings at `(p, J_p)`. -/
theorem etaleAffineCartierIso_affine :
    affineToCartierCompletion f N k p ≫ (etaleAffineCartierIso f N k p J).hom =
      affineToCartierAlgebra f N k p J :=
  (congrArg (· ≫ _) (affineToCompletion_change f N k p).symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (etaleAffineCartierIso_change f N k p J)).trans
      ((follow (etaleAffineIso_affine f N k p J) _).trans (affineToAlgebra_change f N k p J))))

/-- The identification for `(p, J_p)` is determined by its restriction to the affine complexes. -/
theorem etaleAffineCartierIso_unique
    (t : (Ra).obj ((ΛJ).obj Ce) ⟶ (V).obj ((Rs).obj ((TC).obj FEJ)))
    (ht : affineToCartierCompletion f N k p ≫ t = affineToCartierAlgebra f N k p J) :
    t = (etaleAffineCartierIso f N k p J).hom :=
  conj_unique (c := (completeAtChange G p).app Ce) (completion_change f N k p)
    (etaleAffineIso_unique f N k p J) (affineToAlgebra_change f N k p J) t ht

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The identification for `(p, J_p)`
carries the map through strings to the map `etaleFromSiteCartier` given by completed étale rings. -/
theorem etaleAffineCartierIso_viaLevels :
    (Ra).map ((ι).map (viaLevels f N k) ≫ ηJ(Ce)) ≫ (etaleAffineCartierIso f N k p J).hom =
      etaleFromSiteCartier f N k p J :=
  (congrArg (· ≫ _) (map_two (Ra) (viaLevels_change f N k p)).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (etaleAffineCartierIso_change f N k p J)).trans
      ((follow (etaleAffineIso_viaLevels f N k p J) _).trans (etaleFromSite_change f N k p J))))

/-! ### The comparison with prismatic cohomology -/

section Prismatic
variable [Fact p.val.Prime]

local notation "Δ(" f ")" => RGammaDelta (completedBP p (JointCompletion.normalization J))
  (adamsOver p (JointCompletion.normalization J) (JointCompletion.structureMap J f))
local notation "charts" => stringMap (jointMap f N k p J (markedCharts f N k p J))

/-- Paper: Complete Theorem II.3.7.1.4, Equation (II.3.7.1.10), pp. 205–206, second equivalence. The
comparison `LΛ_(p,I) C_A^et(X) ≃ RΓ_Δ(X_p^(1)/B)` over the original base: the inverse of the first
equivalence through strings, then the comparison of the factorial site. -/
@[expose] def levelsEtaleComparison : (Ra).obj ((Λ).obj Ce) ≅ (V).obj ((Rs).obj Δ(f)) :=
  (Ra).mapIso (levelsIso f N k p).symm ≪≫ siteComparison f N k p J

/-- The second equivalence after the first one is the comparison of the factorial site. -/
theorem levelsEtaleComparison_first :
    (Ra).map (levelsIso f N k p).hom ≫ (levelsEtaleComparison f N k p J).hom =
      (siteComparison f N k p J).hom :=
  ((Ra).mapIso (levelsIso f N k p)).hom_inv_id_assoc _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The second equivalence, restricted along the map
through strings and evaluated on marked charts, is the joint completion at the last vertex of every
string of charts. -/
theorem levelsEtaleComparison_charts :
    (Ra).map ((ι).map (viaLevels f N k) ≫ η(Ce)) ≫ (levelsEtaleComparison f N k p J).hom ≫
        (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫ (St).map charts ≫ (markedValue f N k p J).hom := by
  have h := follow (levelsEtaleComparison_first f N k p J)
    ((V).map ((Rs).map (adamsAlphaB f N k p J).hom))
  exact (map_then (Ra) (levelsIso_unit f N k p) _).symm.trans ((congrArg (_ ≫ ·) h).trans
    (siteComparison_charts f N k p J))

/-- The equation on strings of charts determines the second equivalence. -/
theorem levelsEtaleComparison_unique (t : (Ra).obj ((Λ).obj Ce) ⟶ (V).obj ((Rs).obj Δ(f)))
    (ht : (Ra).map ((ι).map (viaLevels f N k) ≫ η(Ce)) ≫ t ≫
        (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (siteStrings f N k).hom ≫ (St).map charts ≫ (markedValue f N k p J).hom) :
    t = (levelsEtaleComparison f N k p J).hom := by
  have h := siteComparison_hom_unique f N k p J ((Ra).map (levelsIso f N k p).hom ≫ t)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((map_then (Ra) (levelsIso_unit f N k p) _).trans ht))
  exact (Iso.eq_inv_comp ((Ra).mapIso (levelsIso f N k p))).mpr h

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206, and Equation (II.2.3.1.1), p. 164. On the
complexes `C_{H_A,V}(R)` mapped to the affine complexes, the second equivalence evaluated on marked
charts is the joint completion at the last vertex of every string. The cohomology of the factorial
site does not occur in this equation. -/
theorem levelsEtaleComparison_levels :
    (Ra).map ((ι).map (levelsToAffine f N k)) ≫ affineToCompletion f N k p ≫
        (levelsEtaleComparison f N k p J).hom ≫ (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (ι).map (levelsStrings f N k) ≫ (St).map charts ≫ (markedValue f N k p J).hom := by
  have e : (Ra).map ((ι).map ((EtaleNorm.levelsComparison f N k).hom ≫ levelsToAffine f N k)) =
      (Ra).map ((ι).map (EtaleNorm.levelsComparison f N k).hom) ≫
        (Ra).map ((ι).map (levelsToAffine f N k)) :=
    (congrArg (Ra).map ((ι).map_comp _ _)).trans ((Ra).map_comp _ _)
  exact cancel_levels ((Ra).mapIso ((ι).mapIso (EtaleNorm.levelsComparison f N k)))
    ((congrArg (· ≫ _) e.symm).trans (viaLevels_completion f N k p))
    (levelsComparison_strings f N k) (levelsEtaleComparison_charts f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Followed by the primewise comparison, the second
equivalence is the inverse of the first one and the identification with `K_p(X)`. -/
theorem levelsEtaleComparison_alpha :
    (levelsEtaleComparison f N k p J).hom ≫ (V).map (adamsAlpha f N k p J).hom =
      (Ra).map (levelsIso f N k p).inv ≫ (raisedSiteIso f N k p).hom :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (siteComparison_alpha f N k p J))

/-- The second equivalence through strings is `etaleComparison` if and only if the completion of
`siteDefect` has no effect on the comparison of the factorial site. This last equation is not
proved here. -/
theorem levelsEtaleComparison_eq_iff :
    (levelsEtaleComparison f N k p J).hom = (etaleComparison f N k p J).hom ↔
      (Ra).map ((Λ).map (siteDefect f N k).hom) ≫ (siteComparison f N k p J).hom =
        (siteComparison f N k p J).hom :=
  inverse_iff (l := (Ra).mapIso (levelsIso f N k p)) (r := (Ra).mapIso (factorialEtaleIso f N k p))
    (map_two (Ra) (levelsIso_defect f N k p)) _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The second equivalence for the ideal
`(p, J_p)`: the inverse of the first equivalence through strings, then the comparison of the
factorial site. -/
@[expose] def levelsEtaleComparisonCartier :
    (Ra).obj ((ΛJ).obj Ce) ≅ (V).obj ((Rs).obj Δ(f)) :=
  (Ra).mapIso (levelsCartierIso f N k p).symm ≪≫ siteComparisonCartier f N k p J

/-- The second equivalence for `(p, J_p)` after the first one is the comparison of the factorial
site. -/
theorem levelsEtaleComparisonCartier_first :
    (Ra).map (levelsCartierIso f N k p).hom ≫ (levelsEtaleComparisonCartier f N k p J).hom =
      (siteComparisonCartier f N k p J).hom :=
  ((Ra).mapIso (levelsCartierIso f N k p)).hom_inv_id_assoc _

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence. The change of ideal followed by the
second equivalence for `(p, J_p)` is the second equivalence for `(p, I)`. -/
theorem levelsEtaleComparison_change :
    (Ra).map χ(Ce) ≫ (levelsEtaleComparisonCartier f N k p J).hom =
      (levelsEtaleComparison f N k p J).hom :=
  change_inverse (levelsIso f N k p) (levelsCartierIso f N k p) (levelsIso_change f N k p)
    (siteComparison_change f N k p J)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, last sentence, and Equation (II.2.3.1.1), p. 164. On
the complexes `C_{H_A,V}(R)` mapped to the affine complexes, the second equivalence for `(p, J_p)`
evaluated on marked charts is the joint completion at the last vertex of every string. -/
theorem levelsEtaleComparisonCartier_levels :
    (Ra).map ((ι).map (levelsToAffine f N k)) ≫ affineToCartierCompletion f N k p ≫
        (levelsEtaleComparisonCartier f N k p J).hom ≫
          (V).map ((Rs).map (adamsAlphaB f N k p J).hom) =
      (ι).map (levelsStrings f N k) ≫ (St).map charts ≫ (markedValue f N k p J).hom := by
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (levelsEtaleComparison_levels f N k p J)
  exact (follow (affineToCompletion_change f N k p) _).symm.trans
    (congrArg (_ ≫ ·) (follow (levelsEtaleComparison_change f N k p J) _))

end Prismatic

end Masullo.ADIV.CompletedSiteAlgebras.ViaLevels
