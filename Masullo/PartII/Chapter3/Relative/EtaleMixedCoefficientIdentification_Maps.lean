module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCoefficientIdentification_Rings
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre
import TauCeti.RingTheory.AdicCompletion.Algebra

/-!
# Substitution on completed rings and finite coefficients

Complete, Part II, Theorem II.3.5.2.2, p. 188. The chart maps act on every
finite coefficient by substitution of the polynomial variables. The augmentation
computed at any finite pair is the same map to the chart functions.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 PerfectTower EffectivityUncompleted

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section Substitution

variable {C D H : Chart g} {a b c : SimplexCategory}

/-- Substitution on the finite coefficients, allowing both orders to decrease. -/
@[expose] def finiteMap (t : C ⟶ D) (θ : a ⟶ b) {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r) :
    truncation N k C a.len m r →+* truncation N k D b.len n s :=
  Ideal.quotientMap _ (Chart.levelMap N k t θ hr).hom.toRingHom (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, AlgHom.toRingHom_eq_coe,
      AlgHom.comp_algebraMap]
    exact Ideal.map_mono (Ideal.pow_le_pow_right hm))

/-- Substitution acts by the specified Adams map on representatives. -/
theorem finiteMap_mk (t : C ⟶ D) (θ : a ⟶ b) {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r)
    (z : ADIV.AllOrders.adams N (C.Variables a.len) k (C.kernel a.len)) :
    finiteMap N k t θ hm hr (truncationMk N k C a.len m r z) =
      truncationMk N k D b.len n s (N.adamsMap k (Chart.substitute t θ)
        (Chart.kernel_substitute t θ) z) := by rfl

/-- The order maps are the special case of identity substitution. -/
theorem finiteMap_transition (C : Chart g) (a : SimplexCategory) {m n r s : ℕ+}
    (hm : n ≤ m) (hr : s ≤ r) :
    finiteMap N k (𝟙 C) (𝟙 a) hm hr = (truncationMap N k C a.len hm hr).hom.toRingHom := by rfl

/-- The finite maps preserve identities. -/
theorem finiteMap_id (C : Chart g) (a : SimplexCategory) (m r : ℕ+) :
    finiteMap N k (𝟙 C) (𝟙 a) (le_refl m) (le_refl r) = RingHom.id _ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := truncationMk_surjective N k C a.len m r x
  rw [finiteMap_transition]
  exact truncationMap_mk N k C a.len le_rfl le_rfl z

/-- Changing orders and substituting variables respects composition. -/
theorem finiteMap_comp (t : C ⟶ D) (v : D ⟶ H) (θ : a ⟶ b) (η : b ⟶ c)
    {m n l r s q : ℕ+} (hm : n ≤ m) (hn : l ≤ n) (hr : s ≤ r) (hs : q ≤ s) :
    (finiteMap N k v η hn hs).comp (finiteMap N k t θ hm hr) =
      finiteMap N k (t ≫ v) (θ ≫ η) (hn.trans hm) (hs.trans hr) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := truncationMk_surjective N k C a.len m r x
  rw [RingHom.comp_apply, finiteMap_mk, finiteMap_mk, finiteMap_mk]
  exact congrArg (truncationMk N k H c.len l q) (Subtype.ext (RingHom.congr_fun
    (N.renameLocalization_comp (Chart.substitute t θ) (Chart.substitute v η)) z.val).symm)

/-- Finite substitution and change of orders commute with projection from the factorial limit. -/
theorem baseFinite_map (t : C ⟶ D) (θ : a ⟶ b) {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r)
    (x : baseRing N k C a) :
    baseFinite N k D b n s ((baseMap N k t θ).hom x) =
      finiteMap N k t θ hm hr (baseFinite N k C a m r x) := by
  rw [← baseFinite_transition N k D b hm hr]
  have e : baseFinite N k D b m r ((baseMap N k t θ).hom x) =
      finiteMap N k t θ (le_refl m) (le_refl r) (baseFinite N k C a m r x) :=
    by
      rw [baseFinite_apply, baseFinite_apply]
      exact congrArg (Ideal.Quotient.mk ((G.I ^ m.val).map (algebraMap A (D.Level N k b.len r))))
        (ConcreteCategory.congr_hom (baseMap_projection N k t θ r) x)
  rw [e]
  obtain ⟨z, hz⟩ := truncationMk_surjective N k C a.len m r (baseFinite N k C a m r x)
  rw [← hz, finiteMap_mk, truncationMap_mk, finiteMap_mk]

variable [Smooth g]

private theorem dense {S : Type u} [CommRing S] (C : Chart g) (a : SimplexCategory)
    (m : ℕ+) (u v : completedBaseRing N k C a →+* S)
    (eq : ∀ x, u (toCompleted N k C a x) = v (toCompleted N k C a x))
    (zero : ∀ x ∈ baseIdeal N k C a ^ m.val, u (toCompleted N k C a x) = 0) :
    u = v := by
  let e := adicModel N k C a
  let j := algebraMap (baseRing N k C a) (AdicCompletion (baseIdeal N k C a) (baseRing N k C a))
  have h (w : completedBaseRing N k C a →+* S)
      (hw : ∀ x, w (toCompleted N k C a x) = u (toCompleted N k C a x)) :
      (baseIdeal N k C a ^ m.val).map j ≤ RingHom.ker (w.comp e.toRingHom) := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun x hx => (congrArg w (adicModel_of N k C a x)).trans ((hw x).trans (zero x hx))
  refine RingHom.ext fun y => ?_
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨x, hx⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow (baseIdeal_fg N k C a) m.val z
  have hu := (RingHom.sub_mem_ker_iff _).mp (h u (fun _ => rfl) hx)
  have hv := (RingHom.sub_mem_ker_iff _).mp (h v (fun i => (eq i).symm) hx)
  exact hu.trans (((congrArg u (adicModel_of N k C a x)).trans (eq x)).trans
    (((congrArg v (adicModel_of N k C a x)).symm).trans hv.symm))

/-- The perfect tower substitution induces the given finite substitutions at every pair. -/
theorem finiteProjection_map (t : C ⟶ D) (θ : a ⟶ b) {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r) :
    (finiteMap N k t θ hm hr).comp (finiteProjection N k C a m r) =
      (finiteProjection N k D b n s).comp (completedBaseMap N k t θ) := by
  apply dense N k C a m
  · intro x
    have e := RingHom.congr_fun (completedBaseMap_toCompleted N k t θ) x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at e ⊢
    rw [e, finiteProjection_unit, finiteProjection_unit, baseFinite_map N k t θ hm hr]
  · intro x hx
    have h : baseFinite N k C a m r x = 0 := by
      rw [baseFinite_apply]
      let l := (baseProjectionLevel N k C a r).hom
      have e : (baseIdeal N k C a ^ m.val).map l.toRingHom =
          (G.I ^ m.val).map (algebraMap A (C.Level N k a.len r)) := by
        rw [baseIdeal, ← Ideal.map_pow, Ideal.map_map, AlgHom.toRingHom_eq_coe, l.comp_algebraMap]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (e.le (Ideal.mem_map_of_mem _ hx))
    rw [RingHom.comp_apply, finiteProjection_unit, h, map_zero]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The substitution on the
two-index coefficient limit. Its projections are computed below. -/
def coefficientMap (t : C ⟶ D) (θ : a ⟶ b) :
    completedRing N k C a.len →+* completedRing N k D b.len :=
  (coefficientEquiv N k D b).toRingHom.comp ((completedBaseMap N k t θ).comp
    (coefficientEquiv N k C a).symm.toRingHom)

/-- Naturality in the forward direction. -/
theorem coefficientEquiv_map (t : C ⟶ D) (θ : a ⟶ b) (x : completedBaseRing N k C a) :
    coefficientMap N k t θ (coefficientEquiv N k C a x) =
      coefficientEquiv N k D b (completedBaseMap N k t θ x) :=
  congrArg (fun z => coefficientEquiv N k D b (completedBaseMap N k t θ z))
    ((coefficientEquiv N k C a).symm_apply_apply x)

/-- Naturality in the inverse direction. -/
theorem coefficientEquiv_symm_map (t : C ⟶ D) (θ : a ⟶ b) (x : completedRing N k C a.len) :
    (coefficientEquiv N k D b).symm (coefficientMap N k t θ x) =
      completedBaseMap N k t θ ((coefficientEquiv N k C a).symm x) :=
  (coefficientEquiv N k D b).symm_apply_apply _

/-- At each finite pair this is precisely substitution, followed by reduction. -/
theorem coefficientMap_projection (t : C ⟶ D) (θ : a ⟶ b) {m n r s : ℕ+}
    (hm : n ≤ m) (hr : s ≤ r) (x : completedRing N k C a.len) :
    completedProjection N k D b.len n s (coefficientMap N k t θ x) =
      finiteMap N k t θ hm hr (completedProjection N k C a.len m r x) := by
  obtain ⟨z, rfl⟩ := (coefficientEquiv N k C a).surjective x
  rw [coefficientEquiv_map, coefficientEquiv_projection, coefficientEquiv_projection]
  exact (RingHom.congr_fun (finiteProjection_map N k t θ hm hr) z).symm

/-- Substitution respects the actual completion units. -/
theorem coefficientMap_unit (t : C ⟶ D) (θ : a ⟶ b) (x : baseRing N k C a) :
    coefficientMap N k t θ (coefficientUnit N k C a x) =
      coefficientUnit N k D b ((baseMap N k t θ).hom x) := by
  rw [coefficientUnit_apply, coefficientUnit_apply, coefficientEquiv_map]
  exact congrArg (coefficientEquiv N k D b) (RingHom.congr_fun
    (completedBaseMap_toCompleted N k t θ) x)

/-- Identity substitution acts trivially. -/
theorem coefficientMap_id (C : Chart g) (a : SimplexCategory) :
    coefficientMap N k (𝟙 C) (𝟙 a) = RingHom.id _ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := (coefficientEquiv N k C a).surjective x
  rw [coefficientEquiv_map, completedBaseMap_id]
  rfl

/-- Substitutions compose on the coefficient limits. -/
theorem coefficientMap_comp (t : C ⟶ D) (v : D ⟶ H) (θ : a ⟶ b) (η : b ⟶ c) :
    (coefficientMap N k v η).comp (coefficientMap N k t θ) =
      coefficientMap N k (t ≫ v) (θ ≫ η) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := (coefficientEquiv N k C a).surjective x
  rw [RingHom.comp_apply, coefficientEquiv_map, coefficientEquiv_map, coefficientEquiv_map]
  exact congrArg (coefficientEquiv N k H c) (RingHom.congr_fun
    (completedBaseMap_comp N k t v θ η) z)

end Substitution

section Augmentation

open ADIV.AllOrders

variable [Smooth g] (C : Chart g) (a : SimplexCategory)

private theorem level_one_poly (x : C.Level N k a.len 1) :
    ∃ z : MvPolynomial (C.Variables a.len) A,
      Ideal.Quotient.mk _ (algebraMap _ (adams N (C.Variables a.len) k (C.kernel a.len)) z) = x := by
  obtain ⟨e, he⟩ := level_one N k C a.len
  obtain ⟨z, hz⟩ := (chartPresentation C a.len).eval_surjective (e x)
  exact ⟨z, e.injective ((he z).trans hz)⟩

private theorem polynomial_one (x : truncation N k C a.len 1 1) :
    ∃ z : MvPolynomial (C.Variables a.len) A,
      truncationMk N k C a.len 1 1 (algebraMap _ _ z) = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I :=
    (G.I ^ (1 : ℕ+).val).map (algebraMap A (C.Level N k a.len 1))) x
  obtain ⟨z, hz⟩ := level_one_poly N k C a y
  exact ⟨z, congrArg (Ideal.Quotient.mk _) hz⟩

/-- At the first pair of orders the finite augmentation is an isomorphism. -/
theorem augmentation_one_bijective : Function.Bijective (augmentation N k C a.len 1 1) := by
  refine ⟨?_, augmentation_surjective N k C a.len 1 1⟩
  intro x y h
  obtain ⟨u, rfl⟩ := polynomial_one N k C a x
  obtain ⟨v, rfl⟩ := polynomial_one N k C a y
  rw [augmentation_polynomial, augmentation_polynomial] at h
  obtain ⟨e, he⟩ := level_one N k C a.len
  exact congrArg (Ideal.Quotient.mk _) (e.injective ((he u).trans (h.trans (he v).symm)))

/-- Paper: Complete (II.3.5.2.6), p. 188. The augmentation on the tower ring. -/
def towerAugmentation : completedBaseRing N k C a →+* C.U.left.unop :=
  (augmentation N k C a.len 1 1).comp (finiteProjection N k C a 1 1)

/-- All pairs of finite orders give this augmentation. -/
theorem towerAugmentation_eq (m r : ℕ+) :
    (augmentation N k C a.len m r).comp (finiteProjection N k C a m r) =
      towerAugmentation N k C a := by
  refine RingHom.ext fun x => ?_
  have h := augmentation_truncationMap N k C a.len (show 1 ≤ m from one_le) (show 1 ≤ r from one_le)
    (finiteProjection N k C a m r x)
  rw [finiteProjection_transition] at h
  exact h.symm

/-- The same augmentation from the two-index limit, evaluated at any pair. -/
theorem coefficientEquiv_augmentation (m r : ℕ+) (x : completedBaseRing N k C a) :
    augmentation N k C a.len m r
      (completedProjection N k C a.len m r (coefficientEquiv N k C a x)) =
        towerAugmentation N k C a x := by
  rw [coefficientEquiv_projection]
  exact RingHom.congr_fun (towerAugmentation_eq N k C a m r) x

variable {C a} {D : Chart g} {b : SimplexCategory}

/-- Naturality of the augmentation at the first pair of orders. -/
theorem augmentation_one_map (t : C ⟶ D) (θ : a ⟶ b) (x : truncation N k C a.len 1 1) :
    augmentation N k D b.len 1 1 (finiteMap N k t θ (le_refl 1) (le_refl 1) x) =
      t.base.left.unop.hom (augmentation N k C a.len 1 1 x) := by
  obtain ⟨z, rfl⟩ := polynomial_one N k C a x
  have h : N.adamsMap k (Chart.substitute t θ) (Chart.kernel_substitute t θ)
      (algebraMap _ _ z) = algebraMap _ (adams N (D.Variables b.len) k (D.kernel b.len))
        (MvPolynomial.rename (Chart.substitute t θ) z) := by
    apply Subtype.ext
    rw [Normalized.adamsMap_val, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
      Normalized.renameLocalization_algebraMap]
  rw [finiteMap_mk, h, augmentation_polynomial, augmentation_polynomial]
  exact Chart.evaluation_substitute t θ z

/-- Every finite substitution respects the augmentation to chart functions. -/
theorem augmentation_map (t : C ⟶ D) (θ : a ⟶ b) {m n r s : ℕ+}
    (hm : n ≤ m) (hr : s ≤ r) :
    t.base.left.unop.hom.comp (augmentation N k C a.len m r) =
      (augmentation N k D b.len n s).comp (finiteMap N k t θ hm hr) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := truncationMk_surjective N k C a.len m r x
  have h (H : Chart g) (c : ℕ) (i j : ℕ+) (w : adams N (H.Variables c) k (H.kernel c)) :
      augmentation N k H c i j (truncationMk N k H c i j w) =
        augmentation N k H c 1 1 (truncationMk N k H c 1 1 w) := by
    rw [← augmentation_truncationMap N k H c (show 1 ≤ i from one_le) (show 1 ≤ j from one_le), truncationMap_mk]
  rw [RingHom.comp_apply, RingHom.comp_apply, finiteMap_mk, h C, h D,
    ← finiteMap_mk N k t θ (le_refl 1) (le_refl 1), augmentation_one_map]

/-- Substitution commutes with the map to chart functions. -/
theorem towerAugmentation_map (t : C ⟶ D) (θ : a ⟶ b) :
    t.base.left.unop.hom.comp (towerAugmentation N k C a) =
      (towerAugmentation N k D b).comp (completedBaseMap N k t θ) := by
  refine RingHom.ext fun x => ?_
  have h := RingHom.congr_fun (finiteProjection_map N k t θ (le_refl 1) (le_refl 1)) x
  exact (augmentation_one_map N k t θ _).symm.trans (congrArg (augmentation N k D b.len 1 1) h)

end Augmentation

section Special

variable [Smooth g] (C : Chart g) (a : SimplexCategory)

private theorem special_one (x : C.Level N k a.len 1) :
    chartTruncationOne a.len C
      (((frameReduction N k).app ((baseSmooth g).obj (C, a), OrderDual.toDual 1)).hom x) =
        augmentation N k C a.len 1 1
          (Ideal.Quotient.mk ((G.I ^ (1 : ℕ+).val).map (algebraMap A (C.Level N k a.len 1))) x) := by
  obtain ⟨z, rfl⟩ := level_one_poly N k C a x
  let E := (baseSmooth g).obj (C, a)
  let Q := Ideal.Quotient.mk (SpecialDiagonal.order (baseEnvelope C a.len) 1)
  refine (congrArg (chartTruncationOne a.len C)
    (congrArg Q ((presentationReduction N k E).base z))).trans ?_
  exact (chartTruncationOne_mk a.len C _).trans
    (((basePresentation C a.len).baseEval_map z).trans
      (augmentation_polynomial N k C a.len 1 1 z).symm)

variable (f : X ⟶ Y) [Smooth f]

/-- Paper: Complete (II.3.5.2.3), p. 188. The augmentation through the
finite coefficients agrees with reduction to the special fibre, projection
to the first divided power order, and the specified isomorphism to Γ(U). -/
theorem towerAugmentation_special :
    ((chartTruncationOne a.len C).toRingHom.comp (ringProjection f C a 1).hom.toRingHom).comp
      (completedReduction N k f C a) = towerAugmentation N k C a := by
  apply dense N k C a 1
  · intro x
    have h : completedReduction N k f C a (toCompleted N k C a x) =
        (specialRingMap f N k C a).hom x :=
      RingHom.congr_fun (completedReduction_toCompleted N k f C a) x
    have e : (ringProjection f C a 1).hom ((specialRingMap f N k C a).hom x) =
        ((frameReduction N k).app ((baseSmooth g).obj (C, a), OrderDual.toDual 1)).hom
          ((baseProjectionLevel N k C a 1).hom x) :=
      ConcreteCategory.congr_hom ((specialReduction g f N k).ring_proj C a (OrderDual.toDual 1)) x
    rw [RingHom.comp_apply, h]
    change chartTruncationOne a.len C ((ringProjection f C a 1).hom
        ((specialRingMap f N k C a).hom x)) =
      augmentation N k C a.len 1 1 (finiteProjection N k C a 1 1 (toCompleted N k C a x))
    rw [finiteProjection_unit, baseFinite_apply]
    exact (congrArg (chartTruncationOne a.len C) e).trans (special_one N k C a _)
  · intro x hx
    rw [show (1 : ℕ+).val = 1 from rfl, pow_one] at hx
    have h := (RingHom.congr_fun (completedReduction_toCompleted N k f C a) x).trans
      (RingHom.mem_ker.mp (baseIdeal_le_ker N k f C a hx))
    rw [RingHom.comp_apply] at h
    rw [RingHom.comp_apply, h, map_zero]

end Special

end Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification
