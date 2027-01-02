module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Charts
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Witnesses

/-!
# The derived double limit of the mixed special fibre

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15633–15698). Fix `c = (U, V, a)`. Everything is
formed in the derived category of diagrams of `D_c`-modules on the category of all `((W, Q), b)`. So the
maps are natural in `(W, Q)` and in `b` before any totalization, any limit over `(W, Q)` and any
cohomology.

* `mixedTerms`: the modules `D^{a,b}_{U,V;W,Q}` are the cosimplicial modules from which
  `relativeTotalization` is formed;
* `chartDoubleLimit_isIso`: `L̂ = Rlim_{n,k} L/(n! J^{[n]} L + k! H^{[k]})`, where the quotients are
  `chartTwoOrders`;
* `reductionToDoubleLimit`: the map `D^{a,b} → Rlim_{n,k} L/(n! J^{[n]} L + k! H^{[k]})` given by
  `mixedReduction`. `reductionToDoubleLimit_projection` is its value at each pair of orders, and
  `reductionToDoubleLimit_diagonal`, `reductionToDoubleLimit_successive` are its images in the
  limit over the diagonal and in the successive limits;
* `firstOrder_coordinate`, `firstOrder_test_int`: the order `n = 1` of the base.

The comparison with crystalline cohomology is not part of this file.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open Crystalline DividedPowers SpecialDiagonal
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- The indices `((W, Q), b)` form an essentially small category. -/
theorem essentiallySmall_fibreCharts (f : X ⟶ Y) (C : Chart g) :
    EssentiallySmall.{u} (Chart (fibreStructure f C) × SimplexCategory) :=
  essentiallySmall_orders (Chart (fibreStructure f C)) SimplexCategory

attribute [local instance] essentiallySmall_fibreCharts essentiallySmall_orders

/-! ### The modules of the mixed totalization -/

section Terms

variable (f : X ⟶ Y) (C : Chart g) (a : SimplexCategory)
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The projections `D^{a,b}_{U,V;W,Q} → F^{a,b}/G_r` as
maps of `D_c`-modules. -/
@[expose] def mixedLevelMaps : (constantOrders (baseRing N k C a) _ ℕ+ᵒᵈ).obj (mixedModules f C a N k) ⟶
    levelModules (algebraOver (relativeBase f N k C a)) where
  app i := ModuleCat.ofHom (X := (mixedModules f C a N k).obj i.1)
    (Y := (levelModules (algebraOver (relativeBase f N k C a))).obj i)
    { toFun := (mixedProjection N k ⟨C, i.1.1⟩ a i.1.2 (OrderDual.ofDual i.2)).hom
      map_add' := map_add _
      map_smul' := fun c x => map_mul (mixedProjection N k ⟨C, i.1.1⟩ a i.1.2
        (OrderDual.ofDual i.2)).hom ((structureMap N k ⟨C, i.1.1⟩ a i.1.2).hom c) x }
  naturality _ _ s := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (ConcreteCategory.congr_hom (curry_projection (mixedLevels g f N k)
      ((fibreDegrees f C a).map s.1) s.2) x).symm)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The modules `D^{a,b}_{U,V;W,Q}` map to the cosimplicial
modules from which `relativeTotalization` is formed, naturally in `(W, Q)` and `b`. -/
@[expose] def mixedTerms : Functor.curry.obj (mixedModules f C a N k) ⟶
    completedLevels (algebraOver (relativeBase f N k C a)) :=
  Functor.curry.map (toOrderLimit (mixedLevelMaps f C a N k))

/-- In the degree `b` the map `mixedTerms` is `relativeTerm`. -/
theorem mixedTerms_app (W : Chart (fibreStructure f C)) (b : SimplexCategory)
    (x : mixedRing N k (⟨C, W⟩ : MixedChart g f) a b) :
    (((mixedTerms f C a N k).app W).app b).hom x = (relativeTerm f N k a W b).hom x := by
  let F := (Functor.curry.obj (levelModules (algebraOver (relativeBase f N k C a)))).obj (W, b)
  refine Concrete.limit_ext F _ _ fun r => ?_
  have h₁ := ConcreteCategory.congr_hom
    (limit.lift_π (orderCone (mixedLevelMaps f C a N k) (W, b)) r) x
  have h₂ : limitModuleMap (termBase f N k a W b) (structureMap N k ⟨C, W⟩ a b) (fun _ => rfl) ≫
      limit.π (baseModules (termBase f N k a W b)) r =
        (limitModuleCone (termBase f N k a W b) (structureMap N k ⟨C, W⟩ a b) fun _ => rfl).π.app r :=
    limit.lift_π _ r
  have h₃ : relativeTerm f N k a W b ≫ limit.π F r =
      (limitModuleCone (termBase f N k a W b) (structureMap N k ⟨C, W⟩ a b) fun _ => rfl).π.app r ≫
        (termIso f N k a W b).app r :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limMap_π (termIso f N k a W b) r)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (termIso f N k a W b).app r) h₂)))
  exact h₁.trans (ConcreteCategory.congr_hom h₃ x).symm

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map `mixedTerms` is an isomorphism. -/
theorem mixedTerms_isIso : IsIso (mixedTerms f C a N k) := by
  have (W : Chart (fibreStructure f C)) : IsIso ((mixedTerms f C a N k).app W) := by
    have (b : SimplexCategory) : IsIso (((mixedTerms f C a N k).app W).app b) := by
      refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
      have h := relativeTerm_bijective f N k a W b
      have e : ⇑(ConcreteCategory.hom (((mixedTerms f C a N k).app W).app b)) =
          ⇑(relativeTerm f N k a W b).hom := funext (mixedTerms_app f C a N k W b)
      exact (congrArg Function.Bijective e).mpr h
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end Terms

/-! ### The derived double limit -/

section Limit

variable (f : X ⟶ Y) [Smooth g] [Smooth f] (C : Chart g) (a : SimplexCategory)
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The quotients `L/(n! J^{[n]} L + k! H^{[k]})` of
`chartTwoOrders` on the charts `(W, Q)` and in the degrees `b`, as modules over `D_c`. -/
@[expose] def chartOrderModules : (Chart (fibreStructure f C) × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ ⥤
    ModuleCat.{u} (baseRing N k C a) :=
  twoOrderModules (fibreFamily f C a) (reductionCoefficients f C a N k)

/-- The abelian groups underlying `chartOrderModules` are those of `chartTwoOrders`, with the same
maps. -/
theorem chartOrderModules_map {i j : (Chart (fibreStructure f C) × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ}
    (s : i ⟶ j) (x : (chartTwoOrders g f).obj ((fibreDegrees f C a).obj i.1, i.2)) :
    ((chartOrderModules f C a N k).map s).hom x =
      ((chartTwoOrders g f).map (X := ((fibreDegrees f C a).obj i.1, i.2))
        (Y := ((fibreDegrees f C a).obj j.1, j.2)) ((fibreDegrees f C a).map s.1, s.2)).hom x := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from `L̂` to the derived limit of
`chartTwoOrders` over the two independent orders. -/
@[expose] def chartDoubleLimit : Plus.Q.obj (inDegreeZero (specialModules f C a N k)) ⟶
    (derivedOrders (baseRing N k C a) _ (ℕ+ × ℕ+)ᵒᵈ).obj
      (Plus.Q.obj (inDegreeZero (chartOrderModules f C a N k))) :=
  toDoubleLimit (fibreFamily f C a) (reductionCoefficients f C a N k)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completion `L̂` along the diagonal is the
derived limit of `L/(n! J^{[n]} L + k! H^{[k]})` over the two independent orders, naturally in `(W, Q)`
and `b`. -/
theorem chartDoubleLimit_isIso : IsIso (chartDoubleLimit f C a N k) :=
  toDoubleLimit_isIso (fibreFamily f C a) (reductionCoefficients f C a N k)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from `D^{a,b}_{U,V;W,Q}` to the derived
limit of `chartTwoOrders` over the two independent orders, given by `mixedReduction`. It is a map in the
derived category of diagrams of `D_c`-modules on the indices `((W, Q), b)`. -/
@[expose] def reductionToDoubleLimit : Plus.Q.obj (inDegreeZero (mixedModules f C a N k)) ⟶
    (derivedOrders (baseRing N k C a) _ (ℕ+ × ℕ+)ᵒᵈ).obj
      (Plus.Q.obj (inDegreeZero (chartOrderModules f C a N k))) :=
  Plus.Q.map (zeroMap (reductionMaps f C a N k)) ≫ chartDoubleLimit f C a N k

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps
`D^{a,b}_{U,V;W,Q} → L/(n! J^{[n]} L + k! H^{[k]})` at the pair of orders `(n, k)`. -/
@[expose] def reductionCoordinate (n m : ℕ+) : mixedModules f C a N k ⟶
    (atOrder (baseRing N k C a) _ (OrderDual.toDual (n, m))).obj (chartOrderModules f C a N k) :=
  reductionMaps f C a N k ≫
    coordinateMap (fibreFamily f C a) (reductionCoefficients f C a N k) n m

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On elements the map at the pair of orders `(n, m)`
is `mixedReduction`, followed by the coordinate of `L̂`. This holds for every choice of the
reduction. -/
theorem reductionCoordinate_app (n m : ℕ+) (W : Chart (fibreStructure f C)) (b : SimplexCategory)
    (ρ : ((⟨C, W⟩ : MixedChart g f).presentation a.len b.len).Reduction N k)
    (x : mixedRing N k (⟨C, W⟩ : MixedChart g f) a b) :
    ((reductionCoordinate f C a N k n m).app (W, b)).hom x =
      twoOrderCoordinate (baseToMixedEnvelope (⟨C, W⟩ : MixedChart g f) a.len b.len) n m
        (mixedReduction ρ x) :=
  congrArg (twoOrderCoordinate (baseToMixedEnvelope (⟨C, W⟩ : MixedChart g f) a.len b.len) n m)
    (reductionMaps_app f C a N k W b ρ x)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection of
`D^{a,b} → Rlim_{n,m} L/(n! J^{[n]} L + m! H^{[m]})` to the pair of orders `(n, m)` is the map
`reductionCoordinate`. -/
theorem reductionToDoubleLimit_projection (n m : ℕ+) :
    reductionToDoubleLimit f C a N k ≫
      zeroProjection (chartOrderModules f C a N k) (OrderDual.toDual (n, m)) =
        Plus.Q.map (zeroMap (reductionCoordinate f C a N k n m)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (Plus.Q.map (zeroMap (reductionMaps f C a N k)) ≫ ·)
    (toDoubleLimit_projection (fibreFamily f C a) (reductionCoefficients f C a N k) n m)).trans ?_)
  exact (Plus.Q.map_comp _ _).symm.trans (congrArg Plus.Q.map (zeroMap_comp _ _))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The restriction of `reductionToDoubleLimit` to the
diagonal is the reduction followed by the map from `L̂` to the derived limit of `L/(k! H^{[k]})`. -/
theorem reductionToDoubleLimit_diagonal :
    reductionToDoubleLimit f C a N k ≫
      (derivedDiagonal (baseRing N k C a) _).app (inDegreeZero (chartOrderModules f C a N k)) ≫
        (derivedOrders (baseRing N k C a) _ ℕ+ᵒᵈ).map (Plus.Q.map (singleMap _
          (diagonalComparison (fibreFamily f C a) (reductionCoefficients f C a N k)))) =
      Plus.Q.map (zeroMap (reductionMaps f C a N k)) ≫
        toDiagonalLimit (fibreFamily f C a) (reductionCoefficients f C a N k) :=
  (Category.assoc _ _ _).trans (congrArg (Plus.Q.map (zeroMap (reductionMaps f C a N k)) ≫ ·)
    (toDoubleLimit_diagonal (fibreFamily f C a) (reductionCoefficients f C a N k)))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The image of `reductionToDoubleLimit` in the
successive limits is the reduction followed by `L̂ → Rlim_n L̂_n` and by `Rlim_n` of the maps
`L̂_n → Rlim_k L_n/(k! H_n^{[k]})`. -/
theorem reductionToDoubleLimit_successive :
    reductionToDoubleLimit f C a N k ≫
      (derivedSuccessive (baseRing N k C a) _).app (inDegreeZero (chartOrderModules f C a N k)) =
      Plus.Q.map (zeroMap (reductionMaps f C a N k)) ≫
        toRowLimit (fibreFamily f C a) (reductionCoefficients f C a N k) ≫
          (derivedOrders (baseRing N k C a) _ ℕ+ᵒᵈ).map
            (rowToFactorialLimit (fibreFamily f C a) (reductionCoefficients f C a N k)) :=
  (Category.assoc _ _ _).trans (congrArg (Plus.Q.map (zeroMap (reductionMaps f C a N k)) ≫ ·)
    (toDoubleLimit_successive (fibreFamily f C a) (reductionCoefficients f C a N k)))

end Limit

/-! ### The order `n = 1` of the base -/

section First

variable {f : X ⟶ Y} [Smooth g] [Smooth f]
variable {N : ADIV.AllOrders.Normalized G} {k : ADIV.AllOrders.Choice}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189, for `n = 1`. The ring `L_1` is the divided power
envelope of `Γ(U)[Z_{j,w}] → Γ(W)` over `Γ(U)` (`chartFirstEnvelope`). The coordinate of the orders
`(1, m)` of `mixedReduction ρ x`, read in `L_1/(m! H_1^{[m]})`, is the coordinate `m` of its image in
`L̂_1`. -/
theorem firstOrder_coordinate {M : MixedChart g f} {a b : SimplexCategory}
    (ρ : (M.presentation a.len b.len).Reduction N k) (m : ℕ+) (x : mixedRing N k M a b) :
    (chartFirstQuotient M a.len b.len m).symm
      (twoOrderCoordinate (baseToMixedEnvelope M a.len b.len) 1 m (mixedReduction ρ x)) =
        (rowMap (baseToMixedEnvelope M a.len b.len) 1 (mixedReduction ρ x)).val m :=
  (chartFirstQuotient M a.len b.len m).symm_apply_eq.mpr
    (rowMap_coordinate (baseToMixedEnvelope M a.len b.len) 1 m (mixedReduction ρ x)).symm

/-- A test for `n = 1`, not stated in the paper. Over an `I`-crystalline prism let `Γ(W) ⊗ ℚ ≠ 0` and
`b ≥ 1`. Then for every `m` there is an element of `D^{a,b}_{U,V;W,Q}` which vanishes at the orders
`(1, m)` and does not vanish at the orders `(1, m + 1)`. So for `n = 1` the limit over `m` is not
reached at a finite order. -/
theorem firstOrder_test (hG : G.IsICrystalline) {M : MixedChart g f} {a b : SimplexCategory}
    (ρ : (M.presentation a.len b.len).Reduction N k) {i j : Fin (b.len + 1)} (w : M.fibre.V)
    (h : ∀ (m : ℕ+) (r : ℕ), r < m →
      Ideal.Quotient.mk (mixedOrderIdeal (baseToMixedEnvelope M a.len b.len) 1 m)
        (vertexClass M a.len b.len i j w ^ r) ≠ 0) (m : ℕ+) :
    ∃ x : mixedRing N k M a b,
      twoOrderCoordinate (baseToMixedEnvelope M a.len b.len) 1 m (mixedReduction ρ x) = 0 ∧
      twoOrderCoordinate (baseToMixedEnvelope M a.len b.len) 1 (m + 1) (mixedReduction ρ x) ≠ 0 := by
  let L := mixedEnvelope M a.len b.len
  let y : L := vertexClass M a.len b.len i j w ^ (m : ℕ)
  obtain ⟨x, hx⟩ := mixedReduction_surjective ρ hG ((pdSystem L.dividedPowers).of y)
  have hc (r : ℕ+) : twoOrderCoordinate (baseToMixedEnvelope M a.len b.len) 1 r (mixedReduction ρ x) =
      Ideal.Quotient.mk (mixedOrderIdeal (baseToMixedEnvelope M a.len b.len) 1 r) y :=
    (congrArg _ hx).trans (twoOrderCoordinate_mk _ one_le le_rfl _ y rfl)
  refine ⟨x, (hc m).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right ?_)),
    fun e => h (m + 1) m (PNat.coe_lt_coe _ _ |>.mpr (PNat.lt_add_right m 1)) ((hc _).symm.trans e)⟩
  have hv := vertexClass_mem M a.len b.len i j w
  have e : y = (m : ℕ).factorial * L.dividedPowers.dpow m (vertexClass M a.len b.len i j w) :=
    (L.dividedPowers.factorial_mul_dpow_eq_pow hv).symm
  exact mem_order.mpr ⟨_, L.dividedPowers.dpow_mem_pdFiltration hv, e.symm⟩

/-- A test for `n = 1`, not stated in the paper: over `ℤ` there are charts `(U, V)`, `(W, Q)` such that in
the degrees `a = b = 1` the following holds for every `m`. The projection of `reductionToDoubleLimit`
to the orders `(1, m)` kills an element of `D^{1,1}_{U,V;W,Q}` which the projection to the orders
`(1, m + 1)` does not kill. -/
theorem firstOrder_test_int :
    ∃ (C : Chart (𝟙 (Spec (CommRingCat.of (ℤ ⧸ ADIV.AllOrders.intPrism.I)))))
      (W : Chart (fibreStructure (𝟙 (Spec (CommRingCat.of (ℤ ⧸ ADIV.AllOrders.intPrism.I)))) C)),
      ∀ (N : ADIV.AllOrders.Normalized ADIV.AllOrders.intPrism) (k : ADIV.AllOrders.Choice) (m : ℕ+),
        ∃ x : mixedRing N k ⟨C, W⟩ (.mk 1) (.mk 1),
          ((reductionCoordinate (𝟙 _) C (.mk 1) N k 1 m).app (W, .mk 1)).hom x = 0 ∧
          ((reductionCoordinate (𝟙 _) C (.mk 1) N k 1 (m + 1)).app (W, .mk 1)).hom x ≠ 0 := by
  obtain ⟨⟨C, W⟩, w, h⟩ := special_independent_orders_int
  refine ⟨C, W, fun N k m => ?_⟩
  obtain ⟨ρ⟩ := exists_mixedReduction N k ⟨C, W⟩ 1 1
  obtain ⟨x, h₁, h₂⟩ := firstOrder_test (a := .mk 1) (b := .mk 1)
    ADIV.AllOrders.intPrism_isICrystalline ρ w (h 1) m
  exact ⟨x, (reductionCoordinate_app (𝟙 _) C (.mk 1) N k 1 m W (.mk 1) ρ x).trans h₁,
    fun e => h₂ ((reductionCoordinate_app (𝟙 _) C (.mk 1) N k 1 (m + 1) W (.mk 1) ρ x).symm.trans e)⟩

end First

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
