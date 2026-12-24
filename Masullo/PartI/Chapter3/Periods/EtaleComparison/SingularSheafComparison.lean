module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.SingularSheafComparison_Presheaf
public import Mathlib.Topology.Sheaves.Functors
public import Masullo.Foundations.ChartSite.Comparison
public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Singular
public import Masullo.PartI.Chapter3.Periods.BettiPullbacksExact_Coefficients
import Masullo.PartI.Chapter3.Periods.EtaleComparison.SingularSheafComparison_Imports

/-!
# Classical sheaf cohomology and singular cohomology

Complete, Theorem I.3.5.3.2, pp. 103–104. The comparison sends a singular
cocycle to its section of the cocycle sheaf and then applies the connecting
maps of the resolution. We use Mathlib's native sheaf cohomology throughout.

* `comparison` works for any `Good` space, in particular for any locally
  contractible metrizable space by `Good.of_metrizable`.
* `naturality` treats changes of space and coefficients simultaneously.
* `comparisonCoeffs` uses the linear maps of the Betti complex. The
  specializations `integral` and `finite` commute with pullback, coefficient
  reduction and the transition maps for powers of a prime.
-/

noncomputable section

namespace Masullo.Complete.SingularSheafComparison

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Topology
open HomologicalComplex
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "Zc" => ModuleCat.of ℤ ℤ
local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "Sh(" X ")" => Sheaf J(X) Ab
local notation "C(" X "," M ")" => TopCat.singularCochainComplex Zc ℤ M X
local notation "A" => forget₂ ModZ Ab
local notation "P(" X ")" => TopCat.Presheaf Ab X
local notation "S(" X ")" => presheafToSheaf J(X) Ab

open Sheaf

local notation "F(" X "," M ")" =>
  CategoryTheory.Functor.obj (constantSheaf J(X) Ab) (CategoryTheory.Functor.obj A M)

section Comparison

variable {X : TopCat.{0}}

private def shift (hX : Good X) (M : ModZ) (k i : ℕ) :
    H.{0} (cocycleSheaf X M (k+1)) i →+ H.{0} (cocycleSheaf X M k) (i+1) :=
  H.δ (shortExact hX M k) i (i+1) rfl

private lemma shift_surj (hX : Good X) (M : ModZ) (k i : ℕ) : Function.Surjective (shift hX M k i) := by
  intro y
  have h : Subsingleton (H.{0} (sequence X M k).X₂ (i+1)) := acyclic hX M k i
  exact H.longSequence_exact₁ (shortExact hX M k) y (h.elim _ _) (n₀ := i) rfl

private lemma shift_inj (hX : Good X) (M : ModZ) (k i : ℕ) : Function.Injective (shift hX M k (i+1)) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨y, hy⟩ := H.longSequence_exact₃ (shortExact hX M k) x rfl hx
  have h : Subsingleton (H.{0} (sequence X M k).X₂ (i+1)) := acyclic hX M k i
  exact hy.symm.trans ((congrArg _ (h.elim y 0)).trans (map_zero _))

private def iter (hX : Good X) (M : ModZ) (j k : ℕ) : ∀ (i : ℕ), i+k = j →
    H.{0} (cocycleSheaf X M k) i →+ H.{0} (cocycleSheaf X M 0) j := by
  induction k with
  | zero => intro i h; rw [add_zero] at h; subst i; exact AddMonoidHom.id _
  | succ k ih => exact fun i h ↦ (ih (i+1) (by omega)).comp (shift hX M k i)

private lemma iter_surj (hX : Good X) (M : ModZ) (j k i : ℕ) (e : i+k = j) :
    Function.Surjective (iter hX M j k i e) := by
  induction k generalizing i with
  | zero =>
    subst j
    exact Function.surjective_id
  | succ k ih =>
    exact (ih (i+1) (by omega)).comp (shift_surj hX M k i)

private lemma iter_inj (hX : Good X) (M : ModZ) (j k i : ℕ) (e : i+1+k = j) :
    Function.Injective (iter hX M j k (i+1) e) := by
  induction k generalizing i with
  | zero =>
    subst j
    exact Function.injective_id
  | succ k ih =>
    exact (ih (i+1) (by omega)).comp (shift_inj hX M k i)

private def edge (hX : Good X) (M : ModZ) (n : ℕ) : C(X, M).cycles n →+ H.{0} (cocycleSheaf X M 0) n :=
  (iter hX M n n 0 (zero_add n)).comp
    ((H.equiv₀ (cocycleSheaf X M n) isTerminalTop).symm.toAddMonoidHom.comp
      (cycleSection X M n).hom)

private lemma edge_surj (hX : Good X) (M : ModZ) (n : ℕ) : Function.Surjective (edge hX M n) :=
  (iter_surj hX M n n 0 (zero_add n)).comp
    ((H.equiv₀ (cocycleSheaf X M n) isTerminalTop).symm.surjective.comp
      (cycleSection_surjective hX M n))

private lemma edge_zero (hX : Good X) (M : ModZ) (n : ℕ) (z : C(X, M).cycles n) :
    edge hX M n z = 0 ↔ C(X, M).homologyπ n z = 0 := by
  cases n with
  | zero =>
    constructor
    · intro hz
      have he : cycleSection X M 0 z = 0 := by
        apply (H.equiv₀ (cocycleSheaf X M 0) isTerminalTop).symm.injective
        rw [map_zero]
        exact hz
      apply locallyZero_class
      rw [← cycleSection_incl, he]
      exact map_zero (ConcreteCategory.hom ((sequence X M 0).f.hom.app (op ⊤)))
    · intro hz
      rw [zero_injective _ (hz.trans (map_zero _).symm), map_zero]
  | succ k =>
    let T := sequence X M k
    let d := shift hX M k 0
    let u := (H.equiv₀ T.X₃ isTerminalTop).symm
    have he : edge hX M (k+1) z = 0 ↔ d (u (cycleSection X M (k+1) z)) = 0 := by
      let l := iter hX M (k+1) k 1 (by omega)
      change l (d (u (cycleSection X M (k+1) z))) = 0 ↔ _
      rw [← map_zero l, (iter_inj hX M (k+1) k 0 (by omega)).eq_iff]
    rw [he]
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := H.longSequence_equiv₀_exact₃ (shortExact hX M k) isTerminalTop
        (cycleSection X M (k+1) z) hz
      have := hX.t2
      have := hX.para ⊤
      obtain ⟨a, rfl⟩ := sectionMap_surjective M k (⊤ : Opens X) s
      let b := C(X, M).toCycles k (k+1) a
      have hb : cycleSection X M (k+1) b = cycleSection X M (k+1) z :=
        (sectionMap_coboundary a).symm.trans hs
      have hd : C(X, M).homologyπ (k+1) (z - b) = 0 := by
        apply locallyZero_class
        rw [← cycleSection_incl, map_sub, hb, sub_self]
        exact map_zero (ConcreteCategory.hom ((sequence X M (k+1)).f.hom.app (op ⊤)))
      rw [map_sub, sub_eq_zero] at hd
      rw [hd]
      exact (C(X, M).moduleCat_homologyπ_eq_zero_iff (m := k) (by simp) b).2 ⟨a, rfl⟩
    · intro hz
      obtain ⟨a, rfl⟩ := (C(X, M).moduleCat_homologyπ_eq_zero_iff (m := k) (by simp) z).1 hz
      rw [← sectionMap_coboundary]
      exact (congrArg d (H.equiv₀_symm_naturality isTerminalTop T.g
        (sectionMap M k ⊤ a)).symm).trans (delta_map (shortExact hX M k) 0 _)

end Comparison

section Descent

variable {X : TopCat.{0}}

private lemma descend {B D E : Type} [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]
    (p : B →+ D) (q : B →+ E) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x, q x = 0 ↔ p x = 0) : ∃ e : D ≃+ E, ∀ x, e (p x) = q x := by
  let g : {g : B →+ E // p.ker ≤ g.ker} := ⟨q, fun x hx ↦ (he x).2 hx⟩
  let f := p.liftOfSurjective hp g
  have h (x) : f (p x) = q x :=
    p.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hp) g x
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).2
    intro y
    obtain ⟨x, rfl⟩ := hp y
    rw [h]
    exact (he x).1
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := hq z
    exact ⟨_, h x⟩
  exact ⟨AddEquiv.ofBijective f ⟨hi, hs⟩, h⟩

private def augIso (hX : Good X) (M : ModZ) : F(X,M) ≅ cocycleSheaf X M 0 :=
  have := augmentation_isIso hX M
  asIso (augmentation X M)

private lemma H_bijective {F G : Sh(X)} (e : F ≅ G) (n : ℕ) :
    Function.Bijective (H.map.{0} e.hom n) := by
  have l : Function.LeftInverse (H.map.{0} e.inv n) (H.map.{0} e.hom n) := by
    intro x
    rw [← H.map_comp_apply, e.hom_inv_id, H.map_id_apply]
  have r : Function.RightInverse (H.map.{0} e.inv n) (H.map.{0} e.hom n) := by
    intro x
    rw [← H.map_comp_apply, e.inv_hom_id, H.map_id_apply]
  exact ⟨l.injective, r.surjective⟩

private lemma comparison_exists (hX : Good X) (M : ModZ) (n : ℕ) :
    ∃ e : X.singularCohomology Zc ℤ M n ≃+ H.{0} F(X,M) n, ∀ z : C(X,M).cycles n,
      H.map (augmentation X M) n (e (C(X,M).homologyπ n z)) = edge hX M n z := by
  obtain ⟨e, he⟩ := descend (C(X,M).homologyπ n).hom.toAddMonoidHom (edge hX M n)
    (C(X,M).moduleCat_homologyπ_surjective n) (edge_surj hX M n) (edge_zero hX M n)
  let u := AddEquiv.ofBijective _ (H_bijective (augIso hX M) n)
  exact ⟨e.trans u.symm, fun z ↦ (u.apply_symm_apply _).trans (he z)⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The classical comparison
from singular cohomology to cohomology of the constant sheaf. The cocycle
formula characterizes the map independently of all shrinking choices. -/
public def comparison (hX : Good X) (M : ModZ) (n : ℕ) :
    X.singularCohomology Zc ℤ M n ≃+ H.{0} F(X,M) n :=
  (comparison_exists hX M n).choose

private lemma comparison_apply (hX : Good X) (M : ModZ) (n : ℕ) (z : C(X,M).cycles n) :
    H.map (augmentation X M) n (comparison hX M n (C(X,M).homologyπ n z)) = edge hX M n z :=
  (comparison_exists hX M n).choose_spec z

end Descent

open Abelian

section Pullback

variable {X Y : TopCat.{0}}

/-- The inverse image on the sites of opens. -/
@[expose] public def inverseImage (f : X ⟶ Y) : Sh(Y) ⥤ Sh(X) :=
  TopCat.Sheaf.pullback Ab f

/-- The corresponding direct image. -/
@[expose] public def directImage (f : X ⟶ Y) : Sh(X) ⥤ Sh(Y) :=
  TopCat.Sheaf.pushforward Ab f

private def adj (f : X ⟶ Y) : inverseImage f ⊣ directImage f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction Ab f

private instance inverseLimits (f : X ⟶ Y) : PreservesFiniteLimits (inverseImage f) := by
  apply CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits

private instance inverseColimits (f : X ⟶ Y) : PreservesFiniteColimits (inverseImage f) :=
  inferInstanceAs (PreservesFiniteColimits (TopCat.Sheaf.pullback Ab f))

private instance inverseAdd (f : X ⟶ Y) : (inverseImage f).Additive := by
  have : (inverseImage f).PreservesZeroMorphisms :=
    inferInstanceAs ((TopCat.Sheaf.pullback Ab f).PreservesZeroMorphisms)
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (inverseImage f)
  exact CategoryTheory.Functor.additive_of_preservesBinaryBiproducts _

local notation "Z(" X ")" => CategoryTheory.Functor.obj (constantSheaf J(X) Ab)
  (AddCommGrpCat.of (ULift ℤ))

private def globalUnit (X : TopCat.{0}) : Z(X).obj.obj (op ⊤) :=
  H.equiv₀.{0} Z(X) isTerminalTop (Ext.mk₀ (𝟙 _))

private def base (f : X ⟶ Y) : Z(X) ⟶ (inverseImage f).obj Z(Y) :=
  Ext.homEquiv₀ ((H.equiv₀.{0} _ isTerminalTop).symm
    (((adj f).unit.app Z(Y)).hom.app (op ⊤) (globalUnit Y)))

private def pull (f : X ⟶ Y) (G : Sh(Y)) (n : ℕ) :
    H.{0} G n →+ H.{0} ((inverseImage f).obj G) n :=
  ((Ext.mk₀ (base f)).precomp _ (zero_add n)).comp
    ((inverseImage f).mapExtAddHom Z(Y) G n)

private lemma pull_delta (f : X ⟶ Y) {T : ShortComplex Sh(Y)} (h : T.ShortExact)
    (n : ℕ) (x : H.{0} T.X₃ n) :
    pull f _ (n+1) (H.δ h n (n+1) rfl x) =
      H.δ (h.map_of_exact (inverseImage f)) n (n+1) rfl (pull f _ n x) := by
  let L := inverseImage f
  change (Ext.mk₀ (base f)).comp ((Ext.comp x h.extClass rfl).mapExactFunctor L) (zero_add (n+1)) =
    ((Ext.mk₀ (base f)).comp (Ext.mapExactFunctor L x) (zero_add n)).comp (h.map_of_exact L).extClass rfl
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)]

private lemma pull_map (f : X ⟶ Y) {G G' : Sh(Y)} (g : G ⟶ G')
    (n : ℕ) (x : H.{0} G n) :
    pull f _ n (H.map g n x) = H.map ((inverseImage f).map g) n (pull f _ n x) := by
  let L := inverseImage f
  change (Ext.mk₀ (base f)).comp ((Ext.comp x (Ext.mk₀ g) (add_zero n)).mapExactFunctor L) (zero_add n) =
    ((Ext.mk₀ (base f)).comp (Ext.mapExactFunctor L x) (zero_add n)).comp (Ext.mk₀ (L.map g)) (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)]

private lemma pull_id (f : X ⟶ Y) :
    H.equiv₀ _ isTerminalTop (pull f Z(Y) 0 (Ext.mk₀ (𝟙 _))) =
      ((adj f).unit.app Z(Y)).hom.app (op ⊤) (globalUnit Y) := by
  have he : pull f Z(Y) 0 (Ext.mk₀ (𝟙 _)) = Ext.mk₀ (base f) := by
    change (Ext.mk₀ (base f)).comp (Ext.mapExactFunctor (inverseImage f)
      (Ext.mk₀ (𝟙 Z(Y)))) (zero_add 0) = _
    rw [Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]
  rw [he, base, Ext.mk₀_homEquiv₀_apply]
  exact (H.equiv₀.{0} _ isTerminalTop).apply_symm_apply _

private lemma pull_zero (f : X ⟶ Y) (G : Sh(Y)) (x : H.{0} G 0) :
    H.equiv₀ _ isTerminalTop (pull f G 0 x) =
      ((adj f).unit.app G).hom.app (op ⊤) (H.equiv₀ G isTerminalTop x) := by
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  have hg : Ext.mk₀ g = H.map.{0} g 0 (Ext.mk₀ (𝟙 Z(Y))) :=
    (Ext.mk₀_id_comp _).symm
  rw [hg, pull_map, ← H.equiv₀_naturality, pull_id, ← H.equiv₀_naturality]
  have he := (adj f).unit.naturality g
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun a ↦ a.hom) he.symm) (op ⊤)) (globalUnit Y)

/-- The map on sheaf cohomology for a map `G ⟶ f_* F`. Apply the exact inverse
image to extensions, precompose with the canonical map of constant ℤ-sheaves
and postcompose with the adjoint morphism. -/
public def siteMap (f : X ⟶ Y) {G : Sh(Y)} {F : Sh(X)}
    (a : G ⟶ (directImage f).obj F) (n : ℕ) : H.{0} G n →+ H.{0} F n :=
  (H.map (((adj f).homEquiv G F).symm a) n).comp (pull f G n)

/-- Pull back an extension along the inverse image, using the adjunction unit
on the integer sheaf and the transpose of the given coefficient map. -/
public theorem siteMap_apply (f : X ⟶ Y) {G : Sh(Y)} {F : Sh(X)}
    (a : G ⟶ (directImage f).obj F) (n : ℕ) (x : H.{0} G n)
    [PreservesFiniteLimits (inverseImage f)] [PreservesFiniteColimits (inverseImage f)]
    [(inverseImage f).Additive] :
    let d := TopCat.Sheaf.pullbackPushforwardAdjunction Ab f
    let z := H.equiv₀.{0} Z(Y) isTerminalTop (Ext.mk₀ (𝟙 _))
    let b : Z(X) ⟶ (inverseImage f).obj Z(Y) :=
      Ext.homEquiv₀ ((H.equiv₀.{0} _ isTerminalTop).symm
        ((d.unit.app Z(Y)).hom.app (op ⊤) z))
    siteMap f a n x = H.map.{0} ((d.homEquiv G F).symm a) n
      ((Ext.mk₀ b).comp (Ext.mapExactFunctor.{0,0} (inverseImage f) x) (zero_add n)) := by
  rfl

private lemma siteMap_zero (f : X ⟶ Y) {G : Sh(Y)} {F : Sh(X)}
    (a : G ⟶ (directImage f).obj F) (x : G.obj.obj (op ⊤)) :
    siteMap f a 0 ((H.equiv₀ G isTerminalTop).symm x) =
      (H.equiv₀ F isTerminalTop).symm (a.hom.app (op ⊤) x) := by
  apply (H.equiv₀ F isTerminalTop).injective
  rw [siteMap, AddMonoidHom.comp_apply, ← H.equiv₀_naturality, pull_zero,
    AddEquiv.apply_symm_apply]
  refine Eq.trans ?_ ((H.equiv₀.{0} F isTerminalTop).apply_symm_apply _).symm
  have he := ((adj f).homEquiv G F).apply_symm_apply a
  rw [Adjunction.homEquiv_unit] at he
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun b ↦ b.hom) he) (op ⊤)) x

private lemma adj_square (f : X ⟶ Y) {G G' : Sh(Y)} {F F' : Sh(X)}
    {a : G ⟶ (directImage f).obj F} {b : G' ⟶ (directImage f).obj F'}
    {i : G ⟶ G'} {j : F ⟶ F'} (h : a ≫ (directImage f).map j = i ≫ b) :
    ((adj f).homEquiv G F).symm a ≫ j =
      (inverseImage f).map i ≫ ((adj f).homEquiv G' F').symm b := by
  apply ((adj f).homEquiv G F').injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]

private lemma siteMap_square (f : X ⟶ Y) {G G' : Sh(Y)} {F F' : Sh(X)}
    {a : G ⟶ (directImage f).obj F} {b : G' ⟶ (directImage f).obj F'}
    {i : G ⟶ G'} {j : F ⟶ F'} (h : a ≫ (directImage f).map j = i ≫ b)
    (n : ℕ) (x : H.{0} G n) :
    H.map j n (siteMap f a n x) = siteMap f b n (H.map i n x) := by
  rw [siteMap, siteMap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    pull_map, ← H.map_comp_apply, ← H.map_comp_apply, adj_square f h]

private lemma siteMap_delta (f : X ⟶ Y) {T : ShortComplex Sh(Y)} {U : ShortComplex Sh(X)}
    (hT : T.ShortExact) (hU : U.ShortExact)
    (a : T.X₁ ⟶ (directImage f).obj U.X₁) (b : T.X₂ ⟶ (directImage f).obj U.X₂)
    (c : T.X₃ ⟶ (directImage f).obj U.X₃)
    (hab : a ≫ (directImage f).map U.f = T.f ≫ b)
    (hbc : b ≫ (directImage f).map U.g = T.g ≫ c) (n : ℕ) (x : H.{0} T.X₃ n) :
    siteMap f a (n+1) (H.δ hT n (n+1) rfl x) =
      H.δ hU n (n+1) rfl (siteMap f c n x) := by
  let t : T.map (inverseImage f) ⟶ U := ShortComplex.homMk
    (((adj f).homEquiv _ _).symm a) (((adj f).homEquiv _ _).symm b)
    (((adj f).homEquiv _ _).symm c) (adj_square f hab) (adj_square f hbc)
  rw [siteMap, siteMap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, pull_delta]
  exact (H.δ_naturality n (n+1) rfl (hT.map_of_exact (inverseImage f)) hU t (pull f _ n x)).symm

end Pullback

section Transport

variable {X Y : TopCat.{0}} {M N : ModZ} (f : X ⟶ Y)

private def extend {P : P(Y)} {Q : P(X)} (a : P ⟶ (Opens.map f).op ⋙ Q) :
    S(Y).obj P ⟶ (directImage f).obj (S(X).obj Q) :=
  ⟨sheafifyLift J(Y) (a ≫ Functor.whiskerLeft _ (toSheafify J(X) Q))
    ((directImage f).obj (S(X).obj Q)).property⟩

private lemma extend_unit {P : P(Y)} {Q : P(X)} (a : P ⟶ (Opens.map f).op ⋙ Q) :
    toSheafify J(Y) P ≫ (extend f a).hom =
      a ≫ Functor.whiskerLeft _ (toSheafify J(X) Q) :=
  toSheafify_sheafifyLift _ _ _

private lemma extend_square {P P' : P(Y)} {Q Q' : P(X)}
    (a : P ⟶ (Opens.map f).op ⋙ Q) (b : P' ⟶ (Opens.map f).op ⋙ Q')
    (i : P ⟶ P') (j : Q ⟶ Q') (h : a ≫ Functor.whiskerLeft _ j = i ≫ b) :
    extend f a ≫ (directImage f).map (S(X).map j) = S(Y).map i ≫ extend f b := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J(Y) _ _ ((directImage f).obj (S(X).obj Q')).property
  change toSheafify J(Y) P ≫ (extend f a).hom ≫ Functor.whiskerLeft _ (sheafifyMap J(X) j) =
    toSheafify J(Y) P ≫ sheafifyMap J(Y) i ≫ (extend f b).hom
  erw [← Category.assoc, extend_unit, Category.assoc, ← Functor.whiskerLeft_comp,
    ← toSheafify_naturality, Functor.whiskerLeft_comp, ← Category.assoc, h,
    Category.assoc, ← Category.assoc (toSheafify J(Y) P), ← toSheafify_naturality,
    Category.assoc, extend_unit]
  rfl

private def overOpen (U : Opens Y) :
    (Opens.toTopCat X).obj ((Opens.map f).obj U) ⟶ (Opens.toTopCat Y).obj U :=
  TopCat.ofHom ⟨fun x ↦ ⟨f x.val, x.property⟩,
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

private def changeMap (u : M ⟶ N) : C(Y,M) ⟶ C(X,N) :=
  TopCat.singularCochainComplexMap f ≫
    ((TopCat.toSSet.obj X).chainComplex Zc).linearYonedaObjMap ℤ u

private lemma change_square {X' Y' : TopCat.{0}} (g : X' ⟶ Y') (u : M ⟶ N)
    (i : Y' ⟶ Y) (j : X' ⟶ X) (h : g ≫ i = j ≫ f) :
    TopCat.singularCochainComplexMap i ≫ changeMap g u =
      changeMap f u ≫ TopCat.singularCochainComplexMap j := by
  have he : ((TopCat.toSSet.obj X).chainComplex Zc).linearYonedaObjMap ℤ u ≫
      TopCat.singularCochainComplexMap j =
      TopCat.singularCochainComplexMap j ≫
        ((TopCat.toSSet.obj X').chainComplex Zc).linearYonedaObjMap ℤ u :=
    ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map ℤ
      (SSet.chainComplexMap (TopCat.toSSet.map j) Zc) u
  rw [changeMap, changeMap, Category.assoc, he, ← Category.assoc, ← Category.assoc,
    ← TopCat.singularCochainComplexMap_comp, ← TopCat.singularCochainComplexMap_comp, h]

private def cochainMap (u : M ⟶ N) (n : ℕ) :
    cochains Y M n ⟶ (Opens.map f).op ⋙ cochains X N n where
  app U := (A).map ((changeMap (overOpen f U.unop) u).f n)
  naturality U V i := by
    have he := change_square (overOpen f U.unop) (overOpen f V.unop) u
      ((Opens.toTopCat Y).map i.unop) ((Opens.toTopCat X).map ((Opens.map f).map i.unop)) rfl
    exact congrArg (fun t ↦ (A).map (HomologicalComplex.Hom.f t n)) he

private def cocycleMap (u : M ⟶ N) (n : ℕ) :
    cocycles Y M n ⟶ (Opens.map f).op ⋙ cocycles X N n where
  app U := (A).map (cyclesMap (changeMap (overOpen f U.unop) u) n)
  naturality U V i := by
    have he := change_square (overOpen f U.unop) (overOpen f V.unop) u
      ((Opens.toTopCat Y).map i.unop) ((Opens.toTopCat X).map ((Opens.map f).map i.unop)) rfl
    have e := congrArg (fun t ↦ cyclesMap t n) he
    rw [cyclesMap_comp, cyclesMap_comp] at e
    exact congrArg (A).map e

private def coeff (u : M ⟶ N) :
    (CategoryTheory.Functor.const (Opens Y)ᵒᵖ).obj ((A).obj M) ⟶
      (Opens.map f).op ⋙ (CategoryTheory.Functor.const _).obj ((A).obj N) where
  app _ := (A).map u
  naturality _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

private lemma comm_incl (u : M ⟶ N) (n : ℕ) :
    extend f (cocycleMap f u n) ≫ (directImage f).map (sequence X N n).f =
      (sequence Y M n).f ≫ extend f (cochainMap f u n) := by
  apply extend_square f _ _ (incl Y M n) (incl X N n)
  apply NatTrans.ext
  funext U
  exact congrArg (A).map (cyclesMap_i (changeMap (overOpen f U.unop) u) n)

private lemma comm_d (u : M ⟶ N) (n : ℕ) :
    extend f (cochainMap f u n) ≫ (directImage f).map (sequence X N n).g =
      (sequence Y M n).g ≫ extend f (cocycleMap f u (n+1)) := by
  apply extend_square f _ _ (coboundary Y M n) (coboundary X N n)
  apply NatTrans.ext
  funext U
  let t := changeMap (overOpen f U.unop) u
  let K := C((Opens.toTopCat Y).obj U.unop,M)
  let L := C((Opens.toTopCat X).obj ((Opens.map f).obj U.unop),N)
  have he : t.f n ≫ L.toCycles n (n+1) = K.toCycles n (n+1) ≫ cyclesMap t (n+1) := by
    apply (cancel_mono (L.iCycles (n+1))).mp
    rw [Category.assoc, toCycles_i, Category.assoc, cyclesMap_i, toCycles_i_assoc, t.comm]
  exact congrArg (A).map he

private lemma value_change (u : M ⟶ N) (a : M) :
    (generator M).symm a ≫ u = (generator N).symm (u a) := by
  apply (generator N).injective
  rw [AddEquiv.apply_symm_apply]
  exact congrArg (fun x ↦ u x) ((generator M).apply_symm_apply a)

private lemma constant_change (u : M ⟶ N) (a : M) :
    cyclesMap (changeMap f u) 0 (Y.constSingularCocycle ℤ ((generator M).symm a)) =
      X.constSingularCocycle ℤ ((generator N).symm (u a)) := by
  apply C(X,N).moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, TopCat.iCycles_constSingularCocycle,
    TopCat.iCycles_constSingularCocycle]
  rw [changeMap, comp_f, ConcreteCategory.comp_apply,
    TopCat.singularCochainComplexMap_f_apply, ChainComplex.linearYonedaObjMap_f_hom_apply]
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [Category.assoc, SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_constCochain_assoc,
    SSet.ιChainComplex_constCochain, value_change]

private lemma comm_aug (u : M ⟶ N) :
    extend f (coeff f u) ≫ (directImage f).map (augmentation X N) =
      augmentation Y M ≫ extend f (cocycleMap f u 0) := by
  apply extend_square f _ _ (aug Y M) (aug X N)
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro a
  exact (constant_change (overOpen f U.unop) u a).symm

private lemma comm_global (u : M ⟶ N) (n : ℕ) (z : C(Y,M).cycles n) :
    (extend f (cocycleMap f u n)).hom.app (op ⊤) (cycleSection Y M n z) =
      cycleSection X N n (cyclesMap (changeMap f u) n z) := by
  let i := (Opens.inclusionTopIso Y).hom
  let j := (Opens.inclusionTopIso X).hom
  have he := change_square f (overOpen f ⊤) u i j rfl
  have h := congrArg (fun t ↦ cyclesMap t n) he
  rw [cyclesMap_comp, cyclesMap_comp] at h
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app (extend_unit f (cocycleMap f u n))
    (op ⊤)) (cyclesMap (TopCat.singularCochainComplexMap (R := Zc) (k := ℤ) (M := M) i) n z)
  exact hs.trans (congrArg (fun b ↦ (toSheafify J(X) (cocycles X N n)).app (op ⊤) b)
    (ConcreteCategory.congr_hom h z))

private lemma iter_natural (u : M ⟶ N) (hX : Good X) (hY : Good Y)
    (j k i : ℕ) (e : i+k = j) (x : H.{0} (cocycleSheaf Y M k) i) :
    siteMap f (extend f (cocycleMap f u 0)) j (iter hY M j k i e x) =
      iter hX N j k i e (siteMap f (extend f (cocycleMap f u k)) i x) := by
  induction k generalizing i with
  | zero => subst j; rfl
  | succ k ih =>
    have he := siteMap_delta f (shortExact hY M k) (shortExact hX N k)
      (extend f (cocycleMap f u k)) (extend f (cochainMap f u k))
      (extend f (cocycleMap f u (k+1))) (comm_incl f u k) (comm_d f u k) i x
    exact (ih (i+1) (by omega) (shift hY M k i x)).trans
      (congrArg (iter hX N j k (i+1) (by omega)) he)

private lemma edge_natural (u : M ⟶ N) (hX : Good X) (hY : Good Y)
    (n : ℕ) (z : C(Y,M).cycles n) :
    siteMap f (extend f (cocycleMap f u 0)) n (edge hY M n z) =
      edge hX N n (cyclesMap (changeMap f u) n z) := by
  refine (iter_natural f u hX hY n n 0 (zero_add n) _).trans ?_
  have he := siteMap_zero f (extend f (cocycleMap f u n)) (cycleSection Y M n z)
  exact congrArg (iter hX N n n 0 (zero_add n)) (he.trans
    (congrArg (H.equiv₀ (cocycleSheaf X N n) isTerminalTop).symm (comm_global f u n z)))

/-- Pull back locally constant coefficients along a continuous map and
apply the given homomorphism of coefficients. -/
public def constantsMap (u : M ⟶ N) : F(Y,M) ⟶ (directImage f).obj F(X,N) :=
  extend f (coeff f u)

/-- On the constant presheaf the map is given by the coefficient morphism. -/
public theorem constantsMap_unit (u : M ⟶ N) :
    let a : (CategoryTheory.Functor.const (Opens Y)ᵒᵖ).obj ((A).obj M) ⟶
        (Opens.map f).op ⋙ (CategoryTheory.Functor.const _).obj ((A).obj N) :=
      { app := fun _ ↦ (A).map u
        naturality := fun _ _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm }
    toSheafify J(Y) _ ≫ (constantsMap f u).hom =
      a ≫ Functor.whiskerLeft _ (toSheafify J(X) _) :=
  extend_unit f (coeff f u)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Simultaneous naturality for
a continuous map and a homomorphism of coefficient groups. -/
public theorem naturality (u : M ⟶ N) (hX : Good X) (hY : Good Y)
    (n : ℕ) (x : Y.singularCohomology Zc ℤ M n) :
    siteMap f (constantsMap f u) n (comparison hY M n x) =
      comparison hX N n (X.singularCohomologyValueMap ℤ u n
        (TopCat.singularCohomologyMap f n x)) := by
  obtain ⟨z, rfl⟩ := C(Y,M).moduleCat_homologyπ_surjective n x
  have hi : Function.Injective (H.map.{0} (augmentation X N) n) :=
    (H_bijective (augIso hX N) n).injective
  apply hi
  refine (siteMap_square f (comm_aug f u) n _).trans ?_
  have e : X.singularCohomologyValueMap ℤ u n (TopCat.singularCohomologyMap f n
        (C(Y,M).homologyπ n z)) = C(X,N).homologyπ n (cyclesMap (changeMap f u) n z) := by
    have he := ConcreteCategory.congr_hom (homologyπ_naturality (changeMap f u) n) z
    rw [changeMap, homologyMap_comp] at he
    exact he
  rw [comparison_apply, e, comparison_apply]
  exact edge_natural f u hX hY n z

/-- Pullback of the constant sheaf on cohomology, using the identity on values. -/
@[expose] public def pullback (f : X ⟶ Y) (M : ModZ) (n : ℕ) : H.{0} F(Y,M) n →+ H.{0} F(X,M) n :=
  siteMap f (constantsMap f (𝟙 M)) n

/-- Compatibility with the ordinary contravariant map on singular cohomology. -/
public theorem naturality_space (hX : Good X) (hY : Good Y) (M : ModZ) (n : ℕ)
    (x : Y.singularCohomology Zc ℤ M n) :
    pullback f M n (comparison hY M n x) =
      comparison hX M n (TopCat.singularCohomologyMap f n x) := by
  have e := naturality f (𝟙 M) hX hY n x
  rw [TopCat.singularCohomologyValueMap_id, ConcreteCategory.id_apply] at e
  exact e

private lemma constants_post (u : M ⟶ N) :
    constantsMap f (𝟙 M) ≫ (directImage f).map ((constantSheaf J(X) Ab).map ((A).map u)) =
      𝟙 F(Y,M) ≫ constantsMap f u := by
  have h := extend_square f (coeff f (𝟙 M)) (coeff f u) (𝟙 _)
    ((CategoryTheory.Functor.const _).map ((A).map u)) (by
      apply NatTrans.ext
      funext U
      exact (Category.id_comp ((A).map u)).trans (Category.id_comp _).symm)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

/-- Compatibility with the map induced by a coefficient homomorphism on
the constant sheaves. This includes the transition and reduction maps. -/
public theorem naturality_coeff (u : M ⟶ N) (hX : Good X) (n : ℕ)
    (x : X.singularCohomology Zc ℤ M n) :
    H.map ((constantSheaf J(X) Ab).map ((A).map u)) n (comparison hX M n x) =
      comparison hX N n (X.singularCohomologyValueMap ℤ u n x) := by
  have h := siteMap_square (𝟙 X) (constants_post (𝟙 X) u) n (comparison hX M n x)
  rw [H.map_id_apply, naturality _ _ hX hX, naturality _ _ hX hX,
    TopCat.singularCohomologyMap_id,
    TopCat.singularCohomologyValueMap_id, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at h
  exact h

end Transport

section Geometry

open AlgebraicGeometry Masullo.ADI.Scholze
open scoped TauCeti.PointTopology

private lemma has_chart {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [Smooth f]
    (x : complexPointSpace f) :
    ∃ (d : ℕ) (e : OpenPartialHomeomorph (complexPointSpace f) (Fin d → ℂ)), x ∈ e.source := by
  obtain ⟨B, j, hj, hj', c, -, hc, a, rfl⟩ := exists_complexPointChart f x
  have h : Smooth (Spec.algebraMap ℂ B) := hj ▸ inferInstanceAs (Smooth (j ≫ f))
  have : Algebra.Smooth ℂ B :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  obtain ⟨d, e, _, _, ha, -⟩ := Algebra.Smooth.exists_openPartialHomeomorph_points a
  exact ⟨d, e.lift_openEmbedding hc, Set.mem_image_of_mem _ ha⟩

private lemma chart_basis {X : TopCat.{0}} {x : X} {d : ℕ}
    (e : OpenPartialHomeomorph X (Fin d → ℂ)) (hx : x ∈ e.source)
    (W : Opens X) (hw : x ∈ W) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ W ∧ ContractibleSpace V := by
  have he : e x ∈ e.target ∩ e.symm ⁻¹' (W : Set X) :=
    ⟨e.map_source hx, by simpa only [Set.mem_preimage, e.left_inv hx] using (show x ∈ (W : Set X) from hw)⟩
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (e.isOpen_inter_preimage_symm W.isOpen) _ he
  have hb := h.trans Set.inter_subset_left
  have := Metric.contractibleSpace_ball (x := e x) hr
  exact ⟨⟨_, e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hb⟩,
    ⟨_, Metric.mem_ball_self hr, e.left_inv hx⟩,
    Set.image_subset_iff.mpr (h.trans Set.inter_subset_right),
    (e.symm.homeomorphOfImageSubsetSource hb rfl).symm.contractibleSpace⟩

private lemma countable_charts (X : TopCat.{0}) [CompactSpace X]
    (h : ∀ x : X, ∃ (d : ℕ) (e : OpenPartialHomeomorph X (Fin d → ℂ)), x ∈ e.source) :
    SecondCountableTopology X := by
  choose d e he using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (e x).source)
    (fun x ↦ (e x).open_source) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, he x⟩)
  have (i : s) : SecondCountableTopology (e i.val).source := (e i.val).secondCountableTopology_source
  apply secondCountableTopology_of_countable_cover (fun i : s ↦ (e i.val).open_source)
  apply Set.iUnion_eq_univ_iff.mpr
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hxy⟩

/-- The classical topology on the complex points of a smooth proper scheme
is metrizable. A finite subcover suffices even for varying chart dimensions. -/
public theorem metrizable_complexPointSpace {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of ℂ)) [Smooth f] [IsProper f] :
    MetrizableSpace (complexPointSpace f) := by
  have := compactSpace_complexPointSpace f
  have := t2Space_complexPointSpace f
  have := countable_charts (complexPointSpace f) (has_chart f)
  infer_instance

/-- The open charts give a basis of contractible neighborhoods at every
complex point, without any properness hypothesis. -/
public theorem locallyContractible_complexPointSpace {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ))
    [Smooth f] : LocallyContractibleSpace (complexPointSpace f) := by
  intro x U hU
  obtain ⟨W, hw, ho, hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨_, e, he⟩ := has_chart f x
  obtain ⟨V, hv, hi, hc⟩ := chart_basis e he (⟨W, ho⟩ : Opens (complexPointSpace f)) hx
  have hsub : (V : Set (complexPointSpace f)) ⊆ U := fun _ h ↦ hw (hi h)
  refine ⟨V, hsub, V.isOpen.mem_nhds hv, ?_⟩
  exact (id_nullhomotopic V).comp_right (ContinuousMap.inclusion hsub)

/-- The comparison hypotheses on the actual classical space. -/
public theorem good_complexPointSpace {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ))
    [Smooth f] [IsProper f] : Good (complexPointSpace f) := by
  have := metrizable_complexPointSpace f
  exact Good.of_metrizable (locallyContractible_complexPointSpace f)

end Geometry

section Betti

open AlgebraicGeometry Masullo.ADI.Scholze Masullo.Complete.BettiLattices
local notation "Chains(" X ")" => SSet.chainComplex (TopCat.toSSet.obj X) Zc

/-- Unbundle the linear maps of singular chains. This is the presentation
used by the inverse limit of finite coefficients. -/
public def cochainsIso (X : TopCat.{0}) (R : Type) [AddCommGroup R] :
    C(X, ModuleCat.of ℤ R) ≅ Coefficients.cochains Chains(X) R := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ModuleCat.homLinearEquiv (M := Chains(X).X i) (N := ModuleCat.of ℤ R)
      (S := ℤ)).toModuleIso) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  dsimp only [Coefficients.cochains, CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

private lemma cochainsIso_coeff (X : TopCat.{0}) {R S : Type} [AddCommGroup R]
    [AddCommGroup S] (u : R →ₗ[ℤ] S) :
    (cochainsIso X R).hom ≫ Coefficients.postcompose Chains(X) u =
      Chains(X).linearYonedaObjMap ℤ (ModuleCat.ofHom u) ≫ (cochainsIso X S).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rw [comp_f, comp_f, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ChainComplex.linearYonedaObjMap_f_hom_apply]
  rfl

/-- The comparison expressed on the cochains of the integral Betti complex.
The coefficients can be any abelian group. -/
public def comparisonCoeffs {X : TopCat.{0}} (hX : Good X) (R : Type) [AddCommGroup R] (n : ℕ) :
    (Coefficients.cochains Chains(X) R).homology n ≃+ H.{0} F(X, ModuleCat.of ℤ R) n :=
  (homologyMapIso (cochainsIso X R) n).symm.toLinearEquiv.toAddEquiv.trans
    (comparison hX (ModuleCat.of ℤ R) n)

private lemma coeffs_apply {X : TopCat.{0}} (hX : Good X) (R : Type) [AddCommGroup R]
    (n : ℕ) (x : X.singularCohomology Zc ℤ (ModuleCat.of ℤ R) n) :
    comparisonCoeffs hX R n (homologyMap (cochainsIso X R).hom n x) =
      comparison hX (ModuleCat.of ℤ R) n x := by
  let e := (homologyMapIso (cochainsIso X R) n).toLinearEquiv.toAddEquiv
  exact congrArg (comparison hX (ModuleCat.of ℤ R) n) (e.symm_apply_apply x)

/-- Postcomposition is the coefficient map on both presentations. -/
public theorem comparisonCoeffs_map {X : TopCat.{0}} (hX : Good X)
    {R S : Type} [AddCommGroup R] [AddCommGroup S] (u : R →ₗ[ℤ] S) (n : ℕ)
    (x : (Coefficients.cochains Chains(X) R).homology n) :
    H.map ((constantSheaf J(X) Ab).map (AddCommGrpCat.ofHom u.toAddMonoidHom)) n
      (comparisonCoeffs hX R n x) =
    comparisonCoeffs hX S n (homologyMap (Coefficients.postcompose Chains(X) u) n x) := by
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyMapIso (cochainsIso X R) n).hom).surjective x
  have he := congrArg (fun g ↦ homologyMap g n) (cochainsIso_coeff X u)
  rw [homologyMap_comp, homologyMap_comp] at he
  have e := ConcreteCategory.congr_hom he a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  erw [coeffs_apply, e, coeffs_apply]
  exact naturality_coeff (ModuleCat.ofHom u) hX n a

/-- Pullback on the unbundled cochains is precomposition on integral chains. -/
@[expose] public def coeffPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (R : Type) [AddCommGroup R] :
    Coefficients.cochains Chains(Y) R ⟶ Coefficients.cochains Chains(X) R :=
  let t := SSet.chainComplexMap (TopCat.toSSet.map f) Zc
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom
    (LinearMap.lcomp ℤ R (t.f n).hom)) (by
      intro n
      dsimp only [Coefficients.cochains, CochainComplex.of]
      rw [CochainComplex.of_d, CochainComplex.of_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun p ↦ LinearMap.ext fun x ↦ ?_)
      exact congrArg p (congrArg (fun m ↦ m.hom x) (t.comm (n + 1) n)))

private lemma cochainsIso_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (R : Type)
    [AddCommGroup R] :
    (cochainsIso Y R).hom ≫ coeffPullback f R =
      TopCat.singularCochainComplexMap f ≫ (cochainsIso X R).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  rfl

/-- Pullback is the map on the classical site for the unbundled cochains. -/
public theorem comparisonCoeffs_pullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hX : Good X) (hY : Good Y) (R : Type) [AddCommGroup R] (n : ℕ)
    (x : (Coefficients.cochains Chains(Y) R).homology n) :
    pullback f (ModuleCat.of ℤ R) n (comparisonCoeffs hY R n x) =
      comparisonCoeffs hX R n (homologyMap (coeffPullback f R) n x) := by
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (homologyMapIso (cochainsIso Y R) n).hom).surjective x
  have he := congrArg (fun g ↦ homologyMap g n) (cochainsIso_pullback f R)
  rw [homologyMap_comp, homologyMap_comp] at he
  have e := ConcreteCategory.congr_hom he a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  erw [coeffs_apply, e, coeffs_apply]
  exact naturality_space f hX hY _ n a

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104. The classical comparison
on the complex points of a smooth proper complex scheme. -/
@[expose] public def complexComparison {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ))
    [Smooth f] [IsProper f] (R : Type) [AddCommGroup R] (n : ℕ) :
    (Coefficients.cochains Chains(complexPointSpace f) R).homology n ≃+
      H.{0} F(complexPointSpace f, ModuleCat.of ℤ R) n :=
  comparisonCoeffs (good_complexPointSpace f) R n

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
variable {N : ℕ+} {X Y : Over Base(N)}

/-- The hypotheses after base change from ℤ[1/N] to ℂ. -/
public theorem good_complexPoints (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom] :
    Good (complexPoints X.hom) :=
  good_complexPointSpace (Limits.pullback.snd X.hom
    (Spec.map (CommRingCat.ofHom (bettiToComplex N))))

variable [Smooth X.hom] [IsProper X.hom] [Smooth Y.hom] [IsProper Y.hom]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Comparison in the integral
Betti presentation used in the statement of the theorem. -/
@[expose] public def integral (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom] (n : ℕ) :
    bettiCoh X.hom n ≃+ H.{0} F(complexPoints X.hom, Zc) n :=
  comparisonCoeffs (good_complexPoints X) ℤ n

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. The integral comparison
commutes with the project's Betti pullback. -/
public theorem integral_naturality (f : X ⟶ Y) (n : ℕ) (x : bettiCoh Y.hom n) :
    pullback (complexPointsMap f) Zc n (integral Y n x) =
      integral X n (bettiPullback n f x) :=
  comparisonCoeffs_pullback (complexPointsMap f) (good_complexPoints X) (good_complexPoints Y) ℤ n x

local notation "M(" p "," k ")" => ZMod (Subtype.val (p : Nat.Primes) ^ k)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The finite-coefficient
comparison in the presentation used by `Coefficients.compare`. -/
@[expose] public def finite (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom] (p : Nat.Primes) (n k : ℕ) :
    (Coefficients.cochains Chains(complexPoints X.hom) M(p,k)).homology n ≃+
      H.{0} F(complexPoints X.hom, ModuleCat.of ℤ M(p,k)) n :=
  comparisonCoeffs (good_complexPoints X) M(p,k) n

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Naturality for the actual
map of complex points and pullback on finite cochains. -/
public theorem finite_naturality (f : X ⟶ Y) (p : Nat.Primes) (n k : ℕ)
    (x : (Coefficients.cochains Chains(complexPoints Y.hom) M(p,k)).homology n) :
    pullback (complexPointsMap f) (ModuleCat.of ℤ M(p,k)) n (finite Y p n k x) =
      finite X p n k (homologyMap (coeffPullback (complexPointsMap f) M(p,k)) n x) :=
  comparisonCoeffs_pullback (complexPointsMap f) (good_complexPoints X) (good_complexPoints Y)
    M(p,k) n x

/-- The comparison commutes with reduction of integral classes. -/
public theorem reduction (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom] (p : Nat.Primes)
    (n k : ℕ) (x : bettiCoh X.hom n) :
    H.map ((constantSheaf J(complexPoints X.hom) Ab).map
      (AddCommGrpCat.ofHom (Int.castRingHom M(p,k)).toAddMonoidHom)) n (integral X n x) =
    finite X p n k (homologyMap (Coefficients.reduction Chains(complexPoints X.hom) p k) n x) :=
  comparisonCoeffs_map (good_complexPoints X)
    (Int.castRingHom M(p,k)).toAddMonoidHom.toIntLinearMap n x

/-- The transition square required before passage to the inverse limit. -/
public theorem transition (X : Over Base(N)) [Smooth X.hom] [IsProper X.hom] (p : Nat.Primes)
    (n k : ℕ) (x : (Coefficients.cochains Chains(complexPoints X.hom) M(p,k+1)).homology n) :
    H.map ((constantSheaf J(complexPoints X.hom) Ab).map
      (AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow p.val k.le_succ) M(p,k)).toAddMonoidHom))
      n (finite X p n (k+1) x) =
    finite X p n k (homologyMap (Coefficients.transition Chains(complexPoints X.hom) p k) n x) :=
  comparisonCoeffs_map (good_complexPoints X)
    (ZMod.castHom (pow_dvd_pow p.val k.le_succ) M(p,k)).toAddMonoidHom.toIntLinearMap n x

end Betti

end Masullo.Complete.SingularSheafComparison
