module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Degree
public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Family

/-!
# The completion as a derived limit over the two orders

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15655–15670). Let `Φ` be a functorial family of
maps of divided power rings `D_i → L_i` and let `β` be a compatible family of maps from one ring `B` to
the completions `L̂_i`. All diagrams of rings below are regarded as diagrams of `B`-modules in degree
zero. We prove in the derived category of diagrams of `B`-modules on the index category:

* `toDoubleLimit_isIso`: `L̂ = Rlim_{n,k} L/(n! J^{[n]} L + k! H^{[k]})`;
* `toDiagonalLimit_isIso`, `toDoubleLimit_diagonal`: `L̂ = Rlim_k L/(k! H^{[k]})`, compatibly with the
  restriction to the diagonal;
* `toRowLimit_isIso`, `rowToFactorialLimit_isIso`, `toDoubleLimit_successive`:
  `L̂ = Rlim_n L̂_n` and `L̂_n = Rlim_k L_n/(k! H_n^{[k]})`, compatibly with the successive limits;
* `toDoubleLimit_projection`: the projections to the quotients by `(n, k)` are the coordinates.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit

open CategoryTheory CategoryTheory.Limits DerivedCategory Crystalline DividedPowers SpecialDiagonal
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance] essentiallySmall_orders

/-! ### Families of ring maps as families of module maps -/

section Cones

variable {B : Type u} [CommRing B] {K : Type (u + 1)} [Category.{u} K] {P : Type} [SmallCategory P]
variable {D : K ⥤ CommRingCat.{u}} {E : K × P ⥤ CommRingCat.{u}}

/-- The maps from `B` to a diagram with orders, through a family of ring maps. -/
@[expose] def orderCoefficients (β : (Functor.const K).obj (CommRingCat.of B) ⟶ D)
    (v : CategoryTheory.Prod.fst K P ⋙ D ⟶ E) :
    (Functor.const (K × P)).obj (CommRingCat.of B) ⟶ E where
  app i := β.app i.1 ≫ v.app i
  naturality _ _ s := (Functor.whiskerLeft (CategoryTheory.Prod.fst K P) β ≫ v).naturality s

/-- A family of ring maps `D → E(-, p)` as a family of maps of `B`-modules. -/
@[expose] def orderModules (β : (Functor.const K).obj (CommRingCat.of B) ⟶ D)
    (v : CategoryTheory.Prod.fst K P ⋙ D ⟶ E) :
    (constantOrders B K P).obj (modulesOver β) ⟶ modulesOver (orderCoefficients β v) :=
  modulesMap (D := CategoryTheory.Prod.fst K P ⋙ D)
    (β := Functor.whiskerLeft (CategoryTheory.Prod.fst K P) β) v rfl

/-- The values of `orderModules` are those of the ring maps. -/
theorem orderModules_app (β : (Functor.const K).obj (CommRingCat.of B) ⟶ D)
    (v : CategoryTheory.Prod.fst K P ⋙ D ⟶ E) (c : K) (p : P) (x : D.obj c) :
    ((orderModules β v).app (c, p)).hom x = (v.app (c, p)).hom x := by rfl

end Cones

/-! ### The statement over the diagrams of modules -/

section Strict

variable {B : Type u} [CommRing B] {𝒞 : Type (u + 1)} [Category.{u} 𝒞] (Φ : OrderFamily.{u} 𝒞)
  (β : (Functor.const 𝒞).obj (CommRingCat.of B) ⟶ Φ.completed)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completions `L̂` as modules over `B`. -/
@[expose] def completedModules : 𝒞 ⥤ ModuleCat.{u} B := modulesOver β

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The quotients by both orders as modules. -/
@[expose] def twoOrderModules : 𝒞 × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} B :=
  modulesOver (orderCoefficients β Φ.coordinates)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completed rows `L̂_n` as modules. -/
@[expose] def rowModules : 𝒞 × ℕ+ᵒᵈ ⥤ ModuleCat.{u} B :=
  modulesOver (orderCoefficients β Φ.rowCoordinates)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The quotients `L/(k! H^{[k]})` as modules. -/
@[expose] def diagonalModules : 𝒞 × ℕ+ᵒᵈ ⥤ ModuleCat.{u} B :=
  modulesOver (orderCoefficients β Φ.diagonalCoordinates)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `L̂ → L/(n! J^{[n]} L + k! H^{[k]})` as
maps of modules. -/
@[expose] def twoOrderMaps :
    (constantOrders B 𝒞 (ℕ+ × ℕ+)ᵒᵈ).obj (completedModules Φ β) ⟶ twoOrderModules Φ β :=
  orderModules β Φ.coordinates

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `L̂ → L̂_n` as maps of modules. -/
@[expose] def rowMaps : (constantOrders B 𝒞 ℕ+ᵒᵈ).obj (completedModules Φ β) ⟶ rowModules Φ β :=
  orderModules β Φ.rowCoordinates

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps `L̂ → L/(k! H^{[k]})` as maps of
modules. -/
@[expose] def diagonalMaps :
    (constantOrders B 𝒞 ℕ+ᵒᵈ).obj (completedModules Φ β) ⟶ diagonalModules Φ β :=
  orderModules β Φ.diagonalCoordinates

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The maps
`L̂_n → L_n/(k! H_n^{[k]}) = L/(n! J^{[n]} L + k! H^{[k]})` as maps of modules. -/
@[expose] def rowToOrderMaps : (constantOrders B (𝒞 × ℕ+ᵒᵈ) ℕ+ᵒᵈ).obj (rowModules Φ β) ⟶
    (rowDiagram B 𝒞).obj (twoOrderModules Φ β) :=
  modulesMap (D := CategoryTheory.Prod.fst (𝒞 × ℕ+ᵒᵈ) ℕ+ᵒᵈ ⋙ Φ.rows)
    (E := splitOrders 𝒞 ⋙ Φ.twoOrders)
    (β := Functor.whiskerLeft (CategoryTheory.Prod.fst (𝒞 × ℕ+ᵒᵈ) ℕ+ᵒᵈ)
      (orderCoefficients β Φ.rowCoordinates))
    (γ := Functor.whiskerLeft (splitOrders 𝒞) (orderCoefficients β Φ.coordinates)) Φ.rowProjections
    (NatTrans.ext (funext fun i => (Category.assoc _ _ _).trans
      (congrArg (β.app i.1.1 ≫ ·) (Φ.rowProjections_rowCoordinates i).symm)))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On the diagonal the modules of the two orders are
the modules `L/(k! H^{[k]})`. -/
@[expose] def diagonalComparison :
    (restrictOrders B 𝒞 diagonal).obj (twoOrderModules Φ β) ⟶ diagonalModules Φ β :=
  modulesMap (D := Functor.prod (𝟭 𝒞) diagonal ⋙ Φ.twoOrders)
    (β := Functor.whiskerLeft (Functor.prod (𝟭 𝒞) diagonal) (orderCoefficients β Φ.coordinates))
    Φ.diagonalRestriction.hom
    (NatTrans.ext (funext fun i => (Category.assoc _ _ _).trans
      (congrArg (β.app i.1 ≫ ·) (Φ.coordinates_diagonal i))))

/-- On the diagonal the maps of `L̂` to the two orders are the maps to `L/(k! H^{[k]})`. -/
theorem twoOrderMaps_diagonal :
    (restrictOrders B 𝒞 diagonal).map (twoOrderMaps Φ β) ≫ diagonalComparison Φ β =
      diagonalMaps Φ β :=
  NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (Φ.coordinates_diagonal i) x)

/-- The comparison on the diagonal is an isomorphism. -/
theorem diagonalComparison_isIso : IsIso (diagonalComparison Φ β) :=
  modulesMap_isIso Φ.diagonalRestriction _

/-- The completion `L̂` is the limit over both orders. -/
theorem twoOrderMaps_presents : PresentsLimit (twoOrderMaps Φ β) := by
  intro c
  have hb := toTwoOrderLimit_bijective (Φ.hom c)
  refine ⟨fun x y h => hb.1 (Subtype.ext (funext fun p => h (OrderDual.toDual p))), fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := hb.2 ⟨fun p => z (OrderDual.toDual p), fun p q h => by
    have h₁ := hz (p := OrderDual.toDual q) (q := OrderDual.toDual p) (homOfLE h)
    refine Eq.trans ?_ h₁
    exact congrArg (fun f : (Φ.total c ⧸ mixedOrderIdeal (Φ.hom c) q.1 q.2) →+*
        Φ.total c ⧸ mixedOrderIdeal (Φ.hom c) p.1 p.2 => f (z (OrderDual.toDual q)))
      ((congrArg (fun d : Change _ _ => d.twoOrderMap h.1 h.2) (Φ.change_id c)).trans
        (Change.twoOrderMap_refl h.1 h.2)).symm⟩
  exact ⟨x, fun p => congrArg (fun w : twoOrderLimit (Φ.hom c) => w.val (OrderDual.ofDual p)) hx⟩

/-- The completion `L̂` is the limit of the completed rows. -/
theorem rowMaps_presents : PresentsLimit (rowMaps Φ β) := by
  intro c
  have hb := toIteratedLimit_bijective (Φ.hom c)
  refine ⟨fun x y h => hb.1 (Subtype.ext (funext fun n => h (OrderDual.toDual n))), fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := hb.2 ⟨fun n => z (OrderDual.toDual n), fun n n' h => by
    have h₁ := hz (p := OrderDual.toDual n') (q := OrderDual.toDual n) (homOfLE h)
    refine Eq.trans ?_ h₁
    exact congrArg (fun f : completion (relativeQuotient (Φ.hom c) n') →+*
        completion (relativeQuotient (Φ.hom c) n) => f (z (OrderDual.toDual n')))
      (congrArg (fun d : Change _ _ => completionMap (d.relativeMap h)) (Φ.change_id c)).symm⟩
  exact ⟨x, fun n => congrArg (fun w : iteratedLimit (Φ.hom c) => w.val (OrderDual.ofDual n)) hx⟩

/-- The completion `L̂` is the limit of the quotients `L/(k! H^{[k]})`. -/
theorem diagonalMaps_presents : PresentsLimit (diagonalMaps Φ β) := by
  intro c
  refine ⟨fun x y h => completion_ext fun k => h (OrderDual.toDual k), fun z hz => ?_⟩
  choose y hy using fun k : ℕ+ => Ideal.Quotient.mk_surjective (I := order (Φ.total c) k)
    (z (OrderDual.toDual k))
  have hc (k m : ℕ+) (h : k ≤ m) : y m - y k ∈ order (Φ.total c) k := by
    have h₁ := hz (p := OrderDual.toDual m) (q := OrderDual.toDual k) (homOfLE h)
    rw [← hy m, ← hy k] at h₁
    refine Ideal.Quotient.eq.mp (Eq.trans ?_ h₁)
    exact (congrArg (fun d : Change _ _ => Ideal.Quotient.mk (order (Φ.total c) k)
      (d.total.toRingHom (y m))) (Φ.change_id c)).symm
  obtain ⟨x, hx⟩ := exists_completion y hc
  exact ⟨x, fun k => (hx (OrderDual.ofDual k)).trans (hy _)⟩

/-- For a fixed order `n` the completion `L̂_n` is the limit of the quotients `L_n/(k! H_n^{[k]})`. -/
theorem rowToOrderMaps_presents : PresentsLimit (rowToOrderMaps Φ β) := by
  intro c
  let n : ℕ+ := OrderDual.ofDual c.2
  let φ := Φ.hom c.1
  refine ⟨fun x y h => completion_ext fun k =>
    (doubleQuotient φ n k).injective (h (OrderDual.toDual k)), fun z hz => ?_⟩
  choose y hy using fun k : ℕ+ => Ideal.Quotient.mk_surjective (I := mixedOrderIdeal φ n k)
    (z (OrderDual.toDual k))
  have hc (k m : ℕ+) (h : k ≤ m) :
      (Ideal.Quotient.mk (baseIdeal φ n) (y m) - Ideal.Quotient.mk (baseIdeal φ n) (y k) :
        relativeQuotient φ n) ∈ order (relativeQuotient φ n) k := by
    have h₁ := hz (p := OrderDual.toDual m) (q := OrderDual.toDual k) (homOfLE h)
    rw [← hy m, ← hy k] at h₁
    have h₂ : Ideal.Quotient.mk (mixedOrderIdeal φ n k) (y m) =
        Ideal.Quotient.mk (mixedOrderIdeal φ n k) (y k) := by
      refine Eq.trans ?_ h₁
      exact (congrArg (fun d : Change _ _ => Ideal.Quotient.mk (mixedOrderIdeal φ n k)
        (d.total.toRingHom (y m))) (Φ.change_id c.1)).symm
    exact (Ideal.Quotient.eq (I := order (relativeQuotient φ n) k)).mp
      ((doubleQuotient φ n k).injective h₂)
  obtain ⟨x, hx⟩ := exists_completion (L := relativeQuotient φ n)
    (fun k => Ideal.Quotient.mk (baseIdeal φ n) (y k)) hc
  exact ⟨x, fun k => (congrArg (doubleQuotient φ n (OrderDual.ofDual k)) (hx _)).trans (hy _)⟩

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "These quotients, and each tower with `n` fixed,
have surjective transition maps in the factorial order." -/
theorem twoOrderModules_surjective : SurjectiveOrders (twoOrderModules Φ β) := by
  intro c p q s y
  obtain ⟨x, hx⟩ := twoOrderTransition_surjective (Φ.hom c) (leOfHom s).1 (leOfHom s).2 y
  refine ⟨x, Eq.trans ?_ hx⟩
  exact congrArg (fun f : _ →+* _ => f x) ((congrArg (fun d : Change _ _ =>
    d.twoOrderMap (leOfHom s).1 (leOfHom s).2) (Φ.change_id c)).trans (Change.twoOrderMap_refl _ _))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completed rows have surjective transition
maps in the order `n`. -/
theorem rowModules_surjective : SurjectiveOrders (rowModules Φ β) := by
  intro c p q s y
  obtain ⟨x, hx⟩ := rowTransition_surjective (Φ.hom c) (leOfHom s) y
  refine ⟨x, Eq.trans ?_ hx⟩
  exact congrArg (fun f : _ →+* _ => f x) (congrArg (fun d : Change _ _ =>
    completionMap (d.relativeMap (leOfHom s))) (Φ.change_id c))

/-- The quotients `L/(k! H^{[k]})` have surjective transition maps. -/
theorem diagonalModules_surjective : SurjectiveOrders (diagonalModules Φ β) := by
  intro c p q s y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ x, congrArg (fun d : Change _ _ =>
    Ideal.Quotient.mk (order (Φ.total c) (OrderDual.ofDual q : ℕ+)) (d.total.toRingHom x))
      (Φ.change_id c)⟩

end Strict

/-! ### The derived limits -/

section Derived

variable {B : Type u} [CommRing B] {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [EssentiallySmall.{u} 𝒞]
  (Φ : OrderFamily.{u} 𝒞) (β : (Functor.const 𝒞).obj (CommRingCat.of B) ⟶ Φ.completed)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from `L̂` to the derived limit of the
quotients `L/(n! J^{[n]} L + k! H^{[k]})` over the two independent orders. It is a map in the derived
category of diagrams of `B`-modules on the index category. -/
@[expose] def toDoubleLimit : Plus.Q.obj (inDegreeZero (completedModules Φ β)) ⟶
    (derivedOrders B 𝒞 (ℕ+ × ℕ+)ᵒᵈ).obj (Plus.Q.obj (inDegreeZero (twoOrderModules Φ β))) :=
  derivedToOrders (singleMap _ (twoOrderMaps Φ β))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completion `L̂` is the derived limit of the
quotients `L/(n! J^{[n]} L + k! H^{[k]})` over the two independent orders. -/
theorem toDoubleLimit_isIso : IsIso (toDoubleLimit Φ β) :=
  derivedToOrders_isIso_of_surjective_double _ (presentsLimit_single (twoOrderMaps_presents Φ β))
    (surjectiveOrders_zero (twoOrderModules_surjective Φ β))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from `L̂` to the derived limit of the
quotients `L/(k! H^{[k]})`. -/
@[expose] def toDiagonalLimit : Plus.Q.obj (inDegreeZero (completedModules Φ β)) ⟶
    (derivedOrders B 𝒞 ℕ+ᵒᵈ).obj (Plus.Q.obj (inDegreeZero (diagonalModules Φ β))) :=
  derivedToOrders (singleMap _ (diagonalMaps Φ β))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completion `L̂` is the derived limit of the
quotients `L/(k! H^{[k]})`. -/
theorem toDiagonalLimit_isIso : IsIso (toDiagonalLimit Φ β) :=
  derivedToOrders_isIso_of_surjective _ (presentsLimit_single (diagonalMaps_presents Φ β))
    (surjectiveOrders_zero (diagonalModules_surjective Φ β))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from `L̂` to the derived limit of the
completed rows `L̂_n`. -/
@[expose] def toRowLimit : Plus.Q.obj (inDegreeZero (completedModules Φ β)) ⟶
    (derivedOrders B 𝒞 ℕ+ᵒᵈ).obj (Plus.Q.obj (inDegreeZero (rowModules Φ β))) :=
  derivedToOrders (singleMap _ (rowMaps Φ β))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The completion `L̂` is the derived limit over `n`
of the completions `L̂_n`. -/
theorem toRowLimit_isIso : IsIso (toRowLimit Φ β) :=
  derivedToOrders_isIso_of_surjective _ (presentsLimit_single (rowMaps_presents Φ β))
    (surjectiveOrders_zero (rowModules_surjective Φ β))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from the completed rows `L̂_n` to the
derived limits over `k` of the quotients `L_n/(k! H_n^{[k]})`, for all orders `n` at once. -/
@[expose] def rowToFactorialLimit : Plus.Q.obj (inDegreeZero (rowModules Φ β)) ⟶
    (derivedOrders B (𝒞 × ℕ+ᵒᵈ) ℕ+ᵒᵈ).obj
      (Plus.Q.obj ((rowDiagram B 𝒞).mapCochainComplexPlus.obj (inDegreeZero (twoOrderModules Φ β)))) :=
  derivedToOrders (zeroChange _ (rowDiagram B 𝒞) (rowToOrderMaps Φ β))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Each tower with `n` fixed": the completion `L̂_n`
is the derived limit of the quotients `L_n/(k! H_n^{[k]})`. -/
theorem rowToFactorialLimit_isIso : IsIso (rowToFactorialLimit Φ β) :=
  derivedToOrders_isIso_of_surjective _ (presentsLimit_zero _ (rowToOrderMaps_presents Φ β))
    fun q => (surjectiveOrders_zero (twoOrderModules_surjective Φ β) q).rowDiagram

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The restriction to the diagonal carries the map to
the derived double limit to the map to the derived limit of the quotients `L/(k! H^{[k]})`. -/
theorem toDoubleLimit_diagonal :
    toDoubleLimit Φ β ≫ (derivedDiagonal B 𝒞).app (inDegreeZero (twoOrderModules Φ β)) ≫
      (derivedOrders B 𝒞 ℕ+ᵒᵈ).map (Plus.Q.map (singleMap _ (diagonalComparison Φ β))) =
        toDiagonalLimit Φ β := by
  have h₁ : restrictFamily diagonal (singleMap (constantOrders B 𝒞 (ℕ+ × ℕ+)ᵒᵈ) (twoOrderMaps Φ β)) ≫
      singleMap (restrictOrders B 𝒞 diagonal) (diagonalComparison Φ β) =
        (constantOrders B 𝒞 ℕ+ᵒᵈ).mapCochainComplexPlus.map (𝟙 _) ≫
          singleMap (constantOrders B 𝒞 ℕ+ᵒᵈ) (diagonalMaps Φ β) := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    have : PreservesFiniteLimits (constantOrders B 𝒞 (ℕ+ × ℕ+)ᵒᵈ) := by
      unfold constantOrders
      infer_instance
    have : PreservesFiniteColimits (constantOrders B 𝒞 (ℕ+ × ℕ+)ᵒᵈ) := by
      unfold constantOrders
      infer_instance
    exact (singleMap_comp (constantOrders B 𝒞 (ℕ+ × ℕ+)ᵒᵈ) (restrictOrders B 𝒞 diagonal)
      (twoOrderMaps Φ β) (diagonalComparison Φ β)).symm.trans
        (congrArg (singleMap (constantOrders B 𝒞 ℕ+ᵒᵈ)) (twoOrderMaps_diagonal Φ β))
  have h₂ := derivedToOrders_naturality _ _ _ _ h₁
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (derivedToOrders_diagonal _)).trans h₂)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Taking the two derived limits successively": the
map to the derived double limit becomes the map to `Rlim_n L̂_n`, followed by `Rlim_n` of the maps
`L̂_n → Rlim_k L_n/(k! H_n^{[k]})`. -/
theorem toDoubleLimit_successive :
    toDoubleLimit Φ β ≫ (derivedSuccessive B 𝒞).app (inDegreeZero (twoOrderModules Φ β)) =
      toRowLimit Φ β ≫ (derivedOrders B 𝒞 ℕ+ᵒᵈ).map (rowToFactorialLimit Φ β) :=
  derivedToOrders_successive _ _ _ (factor_zero _ _ _ fun i => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (Φ.rowProjections_rowCoordinates i) x)

end Derived

/-! ### The projections -/

section Projections

variable {R : Type u} [CommRing R] {K : Type (u + 1)} [Category.{u} K] [EssentiallySmall.{u} K]
variable {P : Type} [SmallCategory P]

/-- The projection from the derived limit of a diagram in degree zero to its value at one order. -/
@[expose] def zeroProjection (E : K × P ⥤ ModuleCat.{u} R) (p : P) :
    (derivedOrders R K P).obj (Plus.Q.obj (inDegreeZero E)) ⟶
      Plus.Q.obj (inDegreeZero ((atOrder R K p).obj E)) :=
  (derivedProjection R K p).app (Plus.Q.obj (inDegreeZero E)) ≫
    (plusFactors (atOrder R K p)).hom.app (inDegreeZero E) ≫
      Plus.Q.map (singleMap (atOrder R K p) (𝟙 _))

/-- The component at the order `p` of a family of maps in degree zero. -/
theorem orderComponentPlus_single {M : K ⥤ ModuleCat.{u} R} {E : K × P ⥤ ModuleCat.{u} R}
    (v : (constantOrders R K P).obj M ⟶ E) (p : P) :
    orderComponentPlus (singleMap (constantOrders R K P) v) p ≫ singleMap (atOrder R K p) (𝟙 _) =
      zeroMap (orderComponent v p) :=
  eq_zeroMap _ _ (singleMap_degree_comp (atOrder R K p) (orderComponentPlus (singleMap _ v) p) _
    (orderComponent v p) (NatTrans.ext (funext fun c =>
      NatTrans.congr_app (singleMap_degree (constantOrders R K P) v) (c, p))))

/-- For a family of maps in degree zero the projection of `derivedToOrders` at the order `p` is the map
of the family at `p`. -/
theorem derivedToOrders_zeroProjection {M : K ⥤ ModuleCat.{u} R} {E : K × P ⥤ ModuleCat.{u} R}
    (v : (constantOrders R K P).obj M ⟶ E) (p : P) :
    derivedToOrders (singleMap _ v) ≫ zeroProjection E p = Plus.Q.map (zeroMap (orderComponent v p)) := by
  have h₁ := derivedToOrders_projection (singleMap (constantOrders R K P) v) p
  refine ((congrArg (derivedToOrders (singleMap _ v) ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Plus.Q.map_comp _ _).symm.trans (congrArg Plus.Q.map (orderComponentPlus_single v p))

end Projections

section Coordinates

variable {B : Type u} [CommRing B] {𝒞 : Type (u + 1)} [Category.{u} 𝒞] [EssentiallySmall.{u} 𝒞]
  (Φ : OrderFamily.{u} 𝒞) (β : (Functor.const 𝒞).obj (CommRingCat.of B) ⟶ Φ.completed)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map
`L̂ → L/(n! J^{[n]} L + k! H^{[k]})` as a map of diagrams of modules on the index category. -/
@[expose] def coordinateMap (n k : ℕ+) : completedModules Φ β ⟶
    (atOrder B 𝒞 (OrderDual.toDual (n, k))).obj (twoOrderModules Φ β) :=
  orderComponent (twoOrderMaps Φ β) (OrderDual.toDual (n, k))

/-- The map `coordinateMap` is the coordinate of the orders `(n, k)`. -/
theorem coordinateMap_app (n k : ℕ+) (c : 𝒞) (x : completion (Φ.total c)) :
    ((coordinateMap Φ β n k).app c).hom x = twoOrderCoordinate (Φ.hom c) n k x := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection of `L̂ → Rlim_{n,k}` to the quotient
`L/(n! J^{[n]} L + k! H^{[k]})` is the coordinate map. -/
theorem toDoubleLimit_projection (n k : ℕ+) :
    toDoubleLimit Φ β ≫ zeroProjection (twoOrderModules Φ β) (OrderDual.toDual (n, k)) =
      Plus.Q.map (zeroMap (coordinateMap Φ β n k)) :=
  derivedToOrders_zeroProjection _ _

end Coordinates

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
