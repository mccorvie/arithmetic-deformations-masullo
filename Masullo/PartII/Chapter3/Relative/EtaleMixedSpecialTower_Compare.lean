module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Exchange
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# The complex of a diagram of algebras and its tower

Complete, Part II, Definition II.3.5.2.1, p. 187, and Theorem II.3.5.2.2, proof, p. 189. For a diagram of
algebras over the charts and the orders, `towerCompare` is the map from the derived limit over the
charts of the Čech diagram to the derived limit over the orders of the derived tower. It is an
isomorphism if the transition maps are surjective (`towerCompare_isIso`).

The main result `CechChange.derived_towerCompare` says that this map commutes with every change of Čech
data. A change of Čech data can change the base ring, the charts and the algebras. Hence the result
gives at the same time the compatibility with the maps for `c → c'` and with the maps of systems.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.PartII.Chapter2 (limitRestriction)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open SpecialTower

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule
attribute [local instance] orders_enoughInjectives

namespace SpecialTower

section Coordinates

variable {D : Type*} [Category* D]

private theorem inverse_square {a b c d : D} {x : a ⟶ b} {y : b ⟶ a} {p : a ⟶ c} {q : b ⟶ d}
    {x' : c ⟶ d} {y' : d ⟶ c} (h : p ≫ x' = x ≫ q) (hy : y ≫ x = 𝟙 b) (hx' : x' ≫ y' = 𝟙 c) :
    q ≫ y' = y ≫ p := by
  have h₁ : y ≫ p ≫ x' = q := by rw [h, ← Category.assoc, hy, Category.id_comp]
  rw [← h₁, Category.assoc, Category.assoc, hx', Category.comp_id]

private theorem coordinates_left {a b c d x y z : D} {i : a ⟶ b} {x' : b ⟶ c} {πk : c ⟶ d}
    {πr : d ⟶ x} {pr : b ⟶ y} {pk : y ⟶ x} {pr₀ : a ⟶ z} {br : z ⟶ y} {pk₀ : z ⟶ x}
    (h₁ : x' ≫ πk ≫ πr = pr ≫ pk) (h₂ : i ≫ pr = pr₀ ≫ br) (h₃ : br ≫ pk = pk₀) :
    ((i ≫ x') ≫ πk) ≫ πr = pr₀ ≫ pk₀ := by
  rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, h₂, Category.assoc, h₃]

private theorem coordinates_right {a b c d f x y z : D} {x₀ : a ⟶ b} {g : b ⟶ c} {A : c ⟶ d}
    {πk : d ⟶ f} {πr : f ⟶ x} {πk₁ : c ⟶ y} {ak : y ⟶ f} {πr₁ : y ⟶ x} {πk₀ : b ⟶ y}
    {pr₀ : a ⟶ z} {pk₀ : z ⟶ x} (h₁ : A ≫ πk = πk₁ ≫ ak) (h₂ : ak ≫ πr = πr₁)
    (h₃ : g ≫ πk₁ = πk₀) (h₄ : x₀ ≫ πk₀ ≫ πr₁ = pr₀ ≫ pk₀) :
    ((x₀ ≫ g ≫ A) ≫ πk) ≫ πr = pr₀ ≫ pk₀ := by
  have e : ((x₀ ≫ g ≫ A) ≫ πk) ≫ πr = x₀ ≫ g ≫ (A ≫ πk) ≫ πr := by simp only [Category.assoc]
  have e' : x₀ ≫ g ≫ (πk₁ ≫ ak) ≫ πr = x₀ ≫ (g ≫ πk₁) ≫ ak ≫ πr := by simp only [Category.assoc]
  rw [e, h₁, e', h₂, h₃, h₄]

private theorem restrict_row {a b c d x : D} {h : a ⟶ b} {i : b ⟶ c} {π : c ⟶ d} {π' : b ⟶ x}
    {br : x ⟶ d} {pr₀ : a ⟶ x} (h₁ : i ≫ π = π' ≫ br) (h₂ : h ≫ π' = pr₀) :
    (h ≫ i) ≫ π = pr₀ ≫ br := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂]

private theorem map_exchange {D' : Type*} [Category* D'] (V : D ⥤ D') {a b c d x : D} {i : a ⟶ b}
    {j : b ⟶ c} {k : c ⟶ d} {p : a ⟶ x} {q : x ⟶ d} (h : i ≫ j ≫ k = p ≫ q) :
    V.map i ≫ V.map j ≫ V.map k = V.map p ≫ V.map q := by
  rw [← V.map_comp, ← V.map_comp, ← V.map_comp, h]

variable {K K' : Type v} [Category.{u} K] [Category.{u} K']
  [EssentiallySmall.{u} K] [EssentiallySmall.{u} K'] {R S : Type u} [CommRing R] [CommRing S]

private theorem exchangeLimits_π (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) (k : K) (r : ℕ+ᵒᵈ) :
    (exchangeLimits R K).hom.app M ≫ limit.π ((orderLimit K R).obj M) k ≫
        limit.π ((Functor.curry.obj M).obj k) r =
      limit.π ((chartLimit K R).obj M) r ≫ limit.π (((towerRows K R).obj M).obj r) k :=
  limitFlipCompLimIsoLimitCompLim_hom_π_π (Functor.curry.obj M) k r

private theorem exchange_pull (w : K' ⥤ K) (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) :
    lim.map ((chartRestriction R w).app M) ≫
        (exchangeLimits R K').hom.app (Functor.prod w (𝟭 ℕ+ᵒᵈ) ⋙ M) =
      (exchangeLimits R K).hom.app M ≫ limit.pre ((orderLimit K R).obj M) w ≫
        lim.map ((orderPull w R).app M) := by
  refine limit.hom_ext fun k => limit.hom_ext fun r => ?_
  refine (coordinates_left (exchangeLimits_π (Functor.prod w (𝟭 ℕ+ᵒᵈ) ⋙ M) k r)
    (limMap_π ((chartRestriction R w).app M) r)
    (limit.pre_π (((towerRows K R).obj M).obj r) w k)).trans ?_
  exact (coordinates_right (limMap_π ((orderPull w R).app M) k) (orderPull_π w R M k r)
    (limit.pre_π ((orderLimit K R).obj M) w k) (exchangeLimits_π M (w.obj k) r)).symm

private theorem restrictLim_π (σ : R →+* S) (F : K ⥤ ModuleCat.{u} S) (k : K) :
    (restrictLim σ K).hom.app F ≫ limit.π (F ⋙ ModuleCat.restrictScalars.{u} σ) k =
      (ModuleCat.restrictScalars.{u} σ).map (limit.π F k) := by
  have := restrict_preservesLimits σ K
  exact preservesLimitIso_hom_π (ModuleCat.restrictScalars.{u} σ) F k

private theorem exchange_restrict (σ : R →+* S) (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S) :
    ((restrictOrders σ).hom.app ((chartLimit K S).obj M) ≫
        lim.map ((restrictChartLimit σ K).hom.app M)) ≫
        (exchangeLimits R K).hom.app ((restrictDiagram σ (K × ℕ+ᵒᵈ)).obj M) =
      (ModuleCat.restrictScalars.{u} σ).map ((exchangeLimits S K).hom.app M) ≫
        (restrictLim σ K).hom.app ((orderLimit K S).obj M) ≫
          lim.map ((orderRestrict K σ).app M) := by
  refine limit.hom_ext fun k => limit.hom_ext fun r => ?_
  refine (coordinates_left (exchangeLimits_π ((restrictDiagram σ (K × ℕ+ᵒᵈ)).obj M) k r)
    (restrict_row (limMap_π ((restrictChartLimit σ K).hom.app M) r)
      (restrictOrders_π σ ((chartLimit K S).obj M) r))
    (restrictLim_π σ (((towerRows K S).obj M).obj r) k)).trans ?_
  exact (coordinates_right (limMap_π ((orderRestrict K σ).app M) k) (orderRestrict_π σ M k r)
    (restrictLim_π σ ((orderLimit K S).obj M) k)
    (map_exchange (ModuleCat.restrictScalars.{u} σ) (exchangeLimits_π M k r))).symm

end Coordinates

section Exchange

variable {K K' : Type v} [Category.{u} K] [Category.{u} K']
  [EssentiallySmall.{u} K] [EssentiallySmall.{u} K'] {R S : Type u} [CommRing R] [CommRing S]

private theorem order_acyclic (M : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) (hM : Injective M) :
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic ((orderLimit K R).obj M) := by
  have := orderLimit_injective K R M hM
  exact Functor.rightAcyclic_of_injective lim _

/-- The map `exchangeTower` commutes with the restriction along a functor of index categories. -/
theorem exchangeTower_pull (w : K' ⥤ K) (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) :
    derivedPull w ((orderLimit K R).mapCochainComplexPlus.obj L) ≫
        (derivedLimit R K').map (Plus.Q.map ((orderPull w R).mapCochainComplexPlus.app L)) ≫
          (exchangeTower K' R).app
            ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L) =
      (exchangeTower K R).app L ≫ (derivedOrders R).map (towerPull w L) :=
  exchangeUnit_transfer (orderLimit K R) lim (chartLimit K R) lim (exchangeLimits R K).symm
    (orderLimit K' R) lim (chartLimit K' R) (exchangeLimits R K').symm
    (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R) (pullDiagram w R) order_acyclic order_acyclic
    (limitRestriction w) (orderPull w R) (chartRestriction R w)
    (fun M => (Category.assoc _ _ _).symm.trans ((inverse_square (exchange_pull w M)
      ((exchangeLimits R K).inv_hom_id_app M) ((exchangeLimits R K').hom_inv_id_app _)))) L

/-- The map `exchangeTower` commutes with restriction of scalars. -/
theorem exchangeTower_restrict (σ : R →+* S)
    (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    derivedRestrict σ ((orderLimit K S).mapCochainComplexPlus.obj L) ≫
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map ((exchangeTower K S).app L) =
      (derivedLimit R K).map (Plus.Q.map ((orderRestrict K σ).mapCochainComplexPlus.app L)) ≫
        (exchangeTower K R).app ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L) ≫
          (derivedOrders R).map (derivedTowerRestrict σ L) ≫
            (ordersRestrict σ).app ((derivedTower K S).obj (Plus.Q.obj L)) :=
  exchangeUnit_restrict (orderLimit K S) lim (chartLimit K S) lim (exchangeLimits S K).symm
    (orderLimit K R) lim (chartLimit K R) lim (exchangeLimits R K).symm
    (restrictDiagram σ (K × ℕ+ᵒᵈ)) (restrictDiagram σ K) (restrictTower σ)
    (ModuleCat.restrictScalars.{u} σ) (restrictLim σ K) (restrictChartLimit σ K) (restrictOrders σ)
    (orderLimit_injective K S) order_acyclic order_acyclic (limit_restrict_acyclic R S σ K)
    (chartLimit_restrict_acyclic σ) (restrictTower_acyclic σ) (orderRestrict K σ)
    (fun M => (Category.assoc _ _ _).symm.trans ((inverse_square (exchange_restrict σ M)
      (((ModuleCat.restrictScalars.{u} σ).map_comp _ _).symm.trans
        ((congrArg (ModuleCat.restrictScalars.{u} σ).map ((exchangeLimits S K).inv_hom_id_app M)).trans
          ((ModuleCat.restrictScalars.{u} σ).map_id _)))
      ((exchangeLimits R K).hom_inv_id_app _)))) L

end Exchange

/-- The map from the derived limit over the charts of the Čech diagram of `D` to the derived limit over
the orders of the derived tower of `D`. -/
@[expose] def towerCompare {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K] {R : Type u}
    [CommRing R] (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R) :
    (derivedLimit R K).obj (Plus.Q.obj (cechDiagram D)) ⟶
      (derivedOrders R).obj ((derivedTower K R).obj (Plus.Q.obj (levelDiagram D))) :=
  (derivedLimit R K).map (Plus.Q.map (cechOrders D)) ≫ (exchangeTower K R).app (levelDiagram D)

/-- If the transition maps in the orders are surjective, the map `towerCompare` is an isomorphism. -/
theorem towerCompare_isIso {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K] {R : Type u}
    [CommRing R] (D : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} R)
    (h : SurjectiveOrders (levelDiagram D)) : IsIso (towerCompare D) := by
  have h₁ := cechOrders_isIso D
  have h₂ : IsIso ((Plus.Q ⋙ derivedLimit R K).map (cechOrders D)) := inferInstance
  exact IsIso.comp_isIso' h₂ (exchangeTower_isIso K R (levelDiagram D) h)

end SpecialTower

section Change

variable {A : Type u} [CommRing A]
variable {K K' : Type v} [Category.{u} K] [Category.{u} K']
variable {B B' : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {c : BaseCone B F} {c' : BaseCone B' F'} (s : CechChange c c')

namespace CechChange

section Paste

variable {D : Type*} [Category* D]

private theorem left_paste {a b c d e f x : D} {t : a ⟶ b} {E : b ⟶ c} {r : c ⟶ d} {π : d ⟶ e}
    {l : e ⟶ f} {π' : c ⟶ e} {p : b ⟶ f} {q : a ⟶ x} {m : x ⟶ f} (h₁ : r ≫ π = π')
    (h₂ : E ≫ π' ≫ l = p) (h₃ : t ≫ p = q ≫ m) : ((t ≫ E ≫ r) ≫ π) ≫ l = q ≫ m := by
  have e₁ : ((t ≫ E ≫ r) ≫ π) ≫ l = t ≫ E ≫ (r ≫ π) ≫ l := by simp only [Category.assoc]
  rw [e₁, h₁, h₂, h₃]

private theorem right_paste {a b c d e f x y : D} {E : a ⟶ b} {o : b ⟶ c} {n : c ⟶ d} {π : d ⟶ e}
    {l : e ⟶ f} {ρ : c ⟶ x} {k : x ⟶ e} {ρ' : b ⟶ x} {j : x ⟶ y} {m : y ⟶ f} {q : a ⟶ y}
    (h₁ : n ≫ π = ρ ≫ k) (h₂ : o ≫ ρ = ρ') (h₃ : k ≫ l = j ≫ m) (h₄ : E ≫ ρ' ≫ j = q) :
    ((E ≫ o ≫ n) ≫ π) ≫ l = q ≫ m := by
  have e₁ : ((E ≫ o ≫ n) ≫ π) ≫ l = E ≫ o ≫ (n ≫ π) ≫ l := by simp only [Category.assoc]
  have e₂ : E ≫ o ≫ (ρ ≫ k) ≫ l = E ≫ (o ≫ ρ) ≫ k ≫ l := by simp only [Category.assoc]
  rw [e₁, h₁, e₂, h₂, h₃, ← h₄]
  simp only [Category.assoc]

private theorem map_exchange {D' : Type*} [Category* D'] (V : D ⥤ D') {a b c d : D} {i : a ⟶ b}
    {j : b ⟶ c} {k : c ⟶ d} {p : a ⟶ d} (h : i ≫ j ≫ k = p) :
    V.map i ≫ V.map j ≫ V.map k = V.map p := by
  rw [← V.map_comp, ← V.map_comp, h]

private theorem map_three_three {D' : Type*} [Category* D'] (V : D ⥤ D') {a b c d x y : D}
    {i : a ⟶ b} {j : b ⟶ c} {k : c ⟶ d} {p : a ⟶ x} {q : x ⟶ y} {r : y ⟶ d}
    (h : i ≫ j ≫ k = p ≫ q ≫ r) :
    V.map i ≫ V.map j ≫ V.map k = V.map p ≫ V.map q ≫ V.map r := by
  rw [← V.map_comp, ← V.map_comp, ← V.map_comp, ← V.map_comp, h]

private theorem map_expand {D' : Type*} [Category* D'] (V : D ⥤ D') {a b c d : D} (i : a ⟶ b)
    (j : b ⟶ c) (k : c ⟶ d) : V.map (i ≫ j ≫ k) = V.map i ≫ V.map j ≫ V.map k := by
  rw [V.map_comp, V.map_comp]

private theorem compare_paste {x₀ x₁ x₂ x₃ x₄ x₅ y₂ y₃ y₄ y₅ z₁ z₂ z₃ : D}
    {t : x₀ ⟶ x₁} {m : x₁ ⟶ x₂} {r : x₂ ⟶ x₃} {E' : x₃ ⟶ x₄} {κ' : x₄ ⟶ x₅}
    {e' : x₂ ⟶ y₂} {r' : y₂ ⟶ x₄} {a' : y₂ ⟶ y₃} {κ'' : y₃ ⟶ y₄} {R : y₄ ⟶ y₅} {ρ : y₅ ⟶ x₅}
    {E : x₀ ⟶ z₁} {κ : z₁ ⟶ z₂} {T : z₂ ⟶ z₃} {M : z₃ ⟶ y₄}
    {w₁ w₂ : D} {t' : z₁ ⟶ w₁} {a : w₁ ⟶ w₂} {κ₀ : w₂ ⟶ z₃} {A : w₂ ⟶ y₃} {e : x₁ ⟶ w₁}
    (h₁ : e' ≫ r' = r ≫ E') (h₂ : r' ≫ κ' = a' ≫ κ'' ≫ R ≫ ρ) (h₃ : t' ≫ a ≫ κ₀ = κ ≫ T)
    (h₄ : A ≫ κ'' = κ₀ ≫ M) (h₅ : E ≫ t' = t ≫ e) (h₆ : m ≫ e' ≫ a' = e ≫ a ≫ A) :
    (t ≫ m ≫ r) ≫ E' ≫ κ' = (E ≫ κ) ≫ (T ≫ M ≫ R) ≫ ρ := by
  have e₁ : (t ≫ m ≫ r) ≫ E' ≫ κ' = t ≫ m ≫ (r ≫ E') ≫ κ' := by simp only [Category.assoc]
  have e₂ : t ≫ m ≫ (e' ≫ r') ≫ κ' = t ≫ m ≫ e' ≫ r' ≫ κ' := by simp only [Category.assoc]
  have e₃ : t ≫ m ≫ e' ≫ a' ≫ κ'' ≫ R ≫ ρ = t ≫ (m ≫ e' ≫ a') ≫ κ'' ≫ R ≫ ρ := by
    simp only [Category.assoc]
  have e₄ : (E ≫ κ) ≫ (T ≫ M ≫ R) ≫ ρ = E ≫ (κ ≫ T) ≫ M ≫ R ≫ ρ := by
    simp only [Category.assoc]
  have e₅ : E ≫ (t' ≫ a ≫ κ₀) ≫ M ≫ R ≫ ρ = (E ≫ t') ≫ a ≫ (κ₀ ≫ M) ≫ R ≫ ρ := by
    simp only [Category.assoc]
  rw [e₁, ← h₁, e₂, h₂, e₃, h₆, e₄, ← h₃, e₅, h₅, ← h₄]
  simp only [Category.assoc]

end Paste

/-- The map `cechOrders` commutes with a change of Čech data. -/
theorem cochains_cechOrders :
    s.cochains ≫ (restrictDiagram s.ringHom K').mapCochainComplexPlus.map
        (cechOrders (algebraOver c')) ≫
          (orderRestrict K' s.ringHom).mapCochainComplexPlus.app (levelDiagram (algebraOver c')) =
      (pullDiagram s.index B).mapCochainComplexPlus.map (cechOrders (algebraOver c)) ≫
        (orderPull s.index B).mapCochainComplexPlus.app (levelDiagram (algebraOver c)) ≫
          (orderLimit K' B).mapCochainComplexPlus.map s.levelCochains := by
  let U := ModuleCat.restrictScalars.{u} s.ringHom
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn | hn
  · exact ((pullDiagram s.index B).map_isZero (cechDiagram_isZero c n hn)).eq_of_src _ _
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine NatTrans.ext (funext fun k => limit.hom_ext fun r => ?_)
  have hm : Mono (U.map (projectLevel (algebraOver c') (k, r) b)) := by
    rw [ModuleCat.mono_iff_injective]
    exact projectLevel_injective (algebraOver c') (k, r) b
  refine (cancel_mono (U.map (projectLevel (algebraOver c') (k, r) b))).mp ?_
  let M' := (levelDiagram (algebraOver c')).obj.X (b : ℤ)
  let M := (levelDiagram (algebraOver c)).obj.X (b : ℤ)
  have l₁ := orderRestrict_π s.ringHom M' k r
  have l₂ := (map_exchange U (cechOrders_project (algebraOver c') k b r))
  have l₃ := s.cochains_project k b r
  have r₁ := limMap_π ((Functor.curry.map (s.levelCochains.hom.f (b : ℤ))).app k) r
  have r₂ := orderPull_π s.index B M k r
  have r₃ := s.levelCochains_project (k, r) b
  have r₄ := cechOrders_project (algebraOver c) (s.index.obj k) b r
  exact (left_paste l₁ l₂ l₃).trans (right_paste r₁ r₂ r₃ r₄).symm

variable [EssentiallySmall.{u} K] [EssentiallySmall.{u} K']

/-- The map from the derived limit over the charts to the derived limit over the orders of the tower
commutes with every change of Čech data `c → c'`. Restriction of scalars along the map of base rings
occurs on both sides. -/
theorem derived_towerCompare :
    s.derived ≫ (ModuleCat.restrictScalars.{u} s.ringHom).mapDerivedCategoryPlus.map
        (towerCompare (algebraOver c')) =
      towerCompare (algebraOver c) ≫ (derivedOrders B).map s.towerChange ≫
        (ordersRestrict s.ringHom).app
          ((derivedTower K' B').obj (Plus.Q.obj (levelDiagram (algebraOver c')))) := by
  let U := (ModuleCat.restrictScalars.{u} s.ringHom).mapDerivedCategoryPlus
  let H := derivedOrders B
  let P := Plus.Q ⋙ derivedLimit B K'
  refine (congrArg (s.derived ≫ ·) (U.map_comp _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => towerCompare (algebraOver c) ≫ z ≫ _)
    (map_expand H (towerPull s.index (levelDiagram (algebraOver c))) _ _)).symm
  exact compare_paste (derivedRestrict_naturality (cechOrders (algebraOver c')))
    (exchangeTower_restrict s.ringHom (levelDiagram (algebraOver c')))
    (exchangeTower_pull s.index (levelDiagram (algebraOver c)))
    ((exchangeTower K' B).naturality s.levelCochains)
    (derivedPull_naturality s.index (cechOrders (algebraOver c)))
    (map_three_three P s.cochains_cechOrders)

end CechChange

end Change

end Masullo.PartII.Chapter3.EtaleMixed
