module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Composition
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Tower

/-!
# Composites of maps of towers over changing rings

Complete, Part II, Definition II.3.5.2.1, p. 187, and the proof of Theorem II.3.5.2.2, p. 189. This is
the version for towers of `derivedChange_exchange`. A commutative square of maps of complexes of
diagrams at all orders, over a commutative square of rings and with a change of the index category in
one direction, gives a commutative square of derived towers (`derivedTowerChange_exchange`).

At every order the limit over the charts is the limit of a diagram of modules, and the statements
about limits are those for this diagram.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open Masullo.PartII.Chapter2 (limitRestriction injectiveModel toInjectiveModel
  injectiveModel_injective isIso_Q_toInjectiveModel isIso_unit_injectiveModel)

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

section Paste

variable {D : Type*} [Category* D]

private theorem ext_paste {a z z' j e : D} {f g : a ⟶ z} (m : a ⟶ j) (f' g' : j ⟶ z') (n : z ⟶ z')
    (u : e ⟶ j) (hn : IsIso n) (hu : IsIso u) (hf : m ≫ f' = f ≫ n) (hg : m ≫ g' = g ≫ n)
    (h : u ≫ f' = u ≫ g') : f = g := by
  rw [← cancel_mono n, ← hf, ← hg, (cancel_epi u).mp h]

private theorem square_paste {a b c a' b' c' : D} (i : a ⟶ b) (j : b ⟶ c) (i' : a' ⟶ b')
    (j' : b' ⟶ c') (x : a ⟶ a') (y : b ⟶ b') (z : c ⟶ c') (h₁ : x ≫ i' = i ≫ y)
    (h₂ : y ≫ j' = j ≫ z) : x ≫ i' ≫ j' = (i ≫ j) ≫ z := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

private theorem unit_paste {a b c a' b' c' : D} (u : a ⟶ a') (v : b ⟶ b') (x : c ⟶ c')
    (i : a ⟶ b) (j : b ⟶ c) (i' : a' ⟶ b') (j' : b' ⟶ c') (h₁ : u ≫ i' = i ≫ v)
    (h₂ : v ≫ j' = j ≫ x) : u ≫ i' ≫ j' = (i ≫ j) ≫ x := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

private theorem square_paste₃ {a b c d a' b' c' d' : D} {i : a ⟶ b} {j : b ⟶ c} {k : c ⟶ d}
    {i' : a' ⟶ b'} {j' : b' ⟶ c'} {k' : c' ⟶ d'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {t : d ⟶ d'} (h₁ : x ≫ i' = i ≫ y) (h₂ : y ≫ j' = j ≫ z) (h₃ : z ≫ k' = k ≫ t) :
    x ≫ i' ≫ j' ≫ k' = (i ≫ j ≫ k) ≫ t := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc y, h₂, Category.assoc, h₃]
  simp only [Category.assoc]

private theorem map_square {E : Type*} [Category* E] (F : D ⥤ E) {a b c d : D} {x : a ⟶ b}
    {y : b ⟶ c} {x' : a ⟶ d} {y' : d ⟶ c} (h : x ≫ y = x' ≫ y') :
    F.map x ≫ F.map y = F.map x' ≫ F.map y' :=
  (F.map_comp x y).symm.trans ((congrArg F.map h).trans (F.map_comp x' y'))

end Paste

section Pull

variable {R : Type u} [CommRing R]
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {K' : Type v} [Category.{u} K'] [EssentiallySmall.{u} K']

/-- The restriction of derived limits along a functor of index categories. -/
@[expose] def towerPull (w : K' ⥤ K) (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) :
    (derivedTower K R).obj (Plus.Q.obj L) ⟶
      (derivedTower K' R).obj (Plus.Q.obj ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L)) :=
  (transfer (chartLimit K R) (chartLimit K' R) (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R) (chartRestriction R w)).app L

/-- The restriction of derived limits is natural in the complex of diagrams. -/
theorem towerPull_naturality (w : K' ⥤ K) {L M : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)}
    (i : L ⟶ M) : (derivedTower K R).map (Plus.Q.map i) ≫ towerPull w M =
      towerPull w L ≫ (derivedTower K' R).map
        (Plus.Q.map ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.map i)) :=
  (transfer (chartLimit K R) (chartLimit K' R) (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R) (chartRestriction R w)).naturality i

private theorem towerPull_unit (w : K' ⥤ K) (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) :
    (chartLimit K R).rightDerivedFunctorPlusUnit.app L ≫ towerPull w L =
      Plus.Q.map ((chartRestriction R w).mapCochainComplexPlus.app L) ≫
        (chartLimit K' R).rightDerivedFunctorPlusUnit.app
          ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L) :=
  transfer_unit (chartLimit K R) (chartLimit K' R) (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R) (chartRestriction R w) L

private theorem isIso_limit_map {L M : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)} (i : L ⟶ M)
    (h : IsIso (Plus.Q.map i)) : IsIso ((derivedTower K R).map (Plus.Q.map i)) :=
  Functor.map_isIso _ _

private theorem isIso_exact {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {L M : CochainComplex.Plus C} (i : L ⟶ M) (h : IsIso (Plus.Q.map i)) :
    IsIso (Plus.Q.map (F.mapCochainComplexPlus.map i)) := by
  have hq : QuasiIso i.hom := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact (ObjectProperty.isIso_hom_iff _).mpr h
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (inferInstanceAs (QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map i.hom)))

/-- The restriction along a functor commutes with the restriction along the identity functors. -/
theorem towerPull_exchange (w : K' ⥤ K) (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)) :
    towerPull w L ≫ towerPull (𝟭 K') ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L) =
      towerPull (𝟭 K) L ≫ towerPull w ((pullDiagram (Functor.prod (𝟭 K) (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L) := by
  let j := toInjectiveModel L
  have hj := isIso_Q_toInjectiveModel L
  refine ext_paste ((derivedTower K R).map (Plus.Q.map j)) _ _ _
    ((chartLimit K R).rightDerivedFunctorPlusUnit.app (injectiveModel L))
    (isIso_limit_map _ (isIso_exact (pullDiagram (Functor.prod (𝟭 K') (𝟭 ℕ+ᵒᵈ)) R) _ (isIso_exact (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R) j hj)))
    (isIso_unit_injectiveModel (chartLimit K R) L)
    (square_paste _ _ _ _ _ _ _ (towerPull_naturality w j) (towerPull_naturality (𝟭 K') _))
    (square_paste _ _ _ _ _ _ _ (towerPull_naturality (𝟭 K) j) (towerPull_naturality w _)) ?_
  let J := injectiveModel L
  have c : (chartRestriction R w).mapCochainComplexPlus.app J ≫
      (chartRestriction R (𝟭 K')).mapCochainComplexPlus.app
        ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj J) =
      (chartRestriction R (𝟭 K)).mapCochainComplexPlus.app J ≫
        (chartRestriction R w).mapCochainComplexPlus.app
          ((pullDiagram (Functor.prod (𝟭 K) (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj J) := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    refine NatTrans.ext (funext fun r => limit.hom_ext fun k => ?_)
    let F := ((towerRows K R).obj (J.obj.X n)).obj r
    have h₁ : (limit.pre F w ≫ limit.pre (w ⋙ F) (𝟭 K')) ≫
        limit.π (𝟭 K' ⋙ w ⋙ F) k = limit.π F (w.obj k) := by
      rw [Category.assoc, limit.pre_π]
      exact limit.pre_π _ _ _
    have h₂ : (limit.pre F (𝟭 K) ≫ limit.pre (𝟭 K ⋙ F) w) ≫
        limit.π (w ⋙ 𝟭 K ⋙ F) k = limit.π F (w.obj k) := by
      rw [Category.assoc, limit.pre_π]
      exact limit.pre_π _ _ _
    exact h₁.trans h₂.symm
  have c' := map_square Plus.Q c
  refine (unit_paste _ _ _ _ _ _ _ (towerPull_unit w J)
    (towerPull_unit (𝟭 K') ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj J))).trans ?_
  refine Eq.trans ?_ (unit_paste _ _ _ _ _ _ _ (towerPull_unit (𝟭 K) J)
    (towerPull_unit w ((pullDiagram (Functor.prod (𝟭 K) (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj J))).symm
  exact congrArg (· ≫ (chartLimit K' R).rightDerivedFunctorPlusUnit.app
    ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj J)) c'

end Pull

section Restrict

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {K' : Type v} [Category.{u} K'] [EssentiallySmall.{u} K']

private theorem cancel_iso {D : Type*} [Category* D] {a b c d e : D} (p : a ⟶ b) (q : b ⟶ c)
    (i : d ⟶ c) [IsIso i] (r : d ⟶ e) (x : a ⟶ d) (h : x ≫ i = p ≫ q) :
    p ≫ q ≫ inv i ≫ r = x ≫ r := by
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id_assoc]

private theorem inverse_paste {D : Type*} [Category* D] {a b c d e f : D} (u : a ⟶ b) (v : c ⟶ d)
    [IsIso u] [IsIso v] (m : a ⟶ c) (n : b ⟶ d) (x : a ⟶ e) (y : c ⟶ f) (z : e ⟶ f)
    (h₁ : m ≫ v = u ≫ n) (h₂ : m ≫ y = x ≫ z) : n ≫ inv v ≫ y = (inv u ≫ x) ≫ z := by
  rw [Category.assoc, IsIso.eq_inv_comp, ← h₂, ← Category.assoc, ← h₁, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- On complexes of limits the map `derivedTowerRestrict` is the isomorphism `restrictChartLimit`. -/
theorem derivedTowerRestrict_unit (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    Plus.Q.map ((restrictChartLimit σ K).hom.mapCochainComplexPlus.app L) ≫
        (chartLimit K R).rightDerivedFunctorPlusUnit.app
          ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L) ≫ derivedTowerRestrict σ L =
      (plusFactors (restrictTower σ)).inv.app ((chartLimit K S).mapCochainComplexPlus.obj L) ≫
        (restrictTower σ).mapDerivedCategoryPlus.map
          ((chartLimit K S).rightDerivedFunctorPlusUnit.app L) := by
  refine Eq.trans ?_ (postDerived_unit (chartLimit K S) (restrictTower σ) L)
  exact @cancel_iso _ _ _ _ _ _ _ _ _ _ (towerTransfer_isIso σ L) _ _
    (transfer_unit _ _ (restrictDiagram σ (K × ℕ+ᵒᵈ)) (restrictChartLimit σ K).hom L)

/-- The comparison `derivedTowerRestrict` is natural in the complex of diagrams. -/
theorem derivedTowerRestrict_naturality {ρ : R →+* S}
    {L J : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)} (j : L ⟶ J) :
    (derivedTower K' R).map (Plus.Q.map
        ((restrictDiagram ρ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map j)) ≫ derivedTowerRestrict ρ J =
      derivedTowerRestrict ρ L ≫ (restrictTower ρ).mapDerivedCategoryPlus.map
        ((derivedTower K' S).map (Plus.Q.map j)) := by
  have h₁ := towerTransfer_isIso ρ L
  have h₂ := towerTransfer_isIso ρ J
  have n₁ := (transfer _ _ (restrictDiagram ρ (K' × ℕ+ᵒᵈ)) (restrictChartLimit ρ K').hom).naturality j
  have n₂ := (postDerived (chartLimit K' S) (restrictTower ρ)).naturality (Plus.Q.map j)
  exact inverse_paste (towerTransfer ρ L) (towerTransfer ρ J) _ _ _ _ _ n₁ n₂

private theorem restrictLim_isIso (J : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    IsIso (Plus.Q.map ((restrictChartLimit σ K).hom.mapCochainComplexPlus.app J)) := by
  have h : IsIso ((restrictChartLimit σ K).hom.mapCochainComplexPlus.app J).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
      (NatIso.isIso_app_of_isIso (restrictChartLimit σ K).hom (J.obj.X n))
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h _ _ :
      QuasiIso ((restrictChartLimit σ K).hom.mapCochainComplexPlus.app J).hom)

private theorem restrict_unit_isIso (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    IsIso ((chartLimit K R).rightDerivedFunctorPlusUnit.app
      ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj (injectiveModel L))) :=
  acyclicUnit (chartLimit K R) _ fun n =>
    chartLimit_restrict_acyclic σ _ (injectiveModel_injective L n)

private theorem pull_restrict_paste {D : Type*} [Category* D] {a b c d e f g h i j : D}
    (r : a ⟶ b) (u : b ⟶ c) (ρ : c ⟶ d) (t : d ⟶ e) (p : a ⟶ f) (u' : f ⟶ d) (l : f ⟶ g)
    (v : g ⟶ e) (l' : a ⟶ h) (p' : h ⟶ g) (r' : h ⟶ i) (v' : i ⟶ j) (ρ' : j ⟶ e)
    (l'' : b ⟶ i) (t' : c ⟶ j) (h₁ : r ≫ u ≫ ρ = p ≫ u') (h₂ : u' ≫ t = l ≫ v)
    (h₃ : p ≫ l = l' ≫ p') (h₄ : r' ≫ v' ≫ ρ' = p' ≫ v) (h₅ : r ≫ l'' = l' ≫ r')
    (h₆ : u ≫ t' = l'' ≫ v') : (r ≫ u) ≫ ρ ≫ t = (r ≫ u) ≫ t' ≫ ρ' := by
  have e₁ : (r ≫ u) ≫ ρ ≫ t = l' ≫ p' ≫ v := by
    rw [← Category.assoc _ ρ, Category.assoc r, h₁, Category.assoc, h₂, ← Category.assoc, h₃,
      Category.assoc]
  have e₂ : (r ≫ u) ≫ t' ≫ ρ' = l' ≫ p' ≫ v := by
    rw [Category.assoc, ← Category.assoc u, h₆, Category.assoc, ← Category.assoc r, h₅,
      Category.assoc, h₄]
  exact e₁.trans e₂.symm

/-- Restriction of scalars of derived limits commutes with the restriction along a functor of index
categories. -/
theorem derivedTowerRestrict_pull (w : K' ⥤ K) (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)) :
    derivedTowerRestrict σ L ≫ (restrictTower σ).mapDerivedCategoryPlus.map
        (towerPull w L) =
      towerPull w ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj L) ≫
        derivedTowerRestrict σ ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) S).mapCochainComplexPlus.obj L) := by
  let U := (restrictTower σ).mapDerivedCategoryPlus
  let j := toInjectiveModel L
  let J := injectiveModel L
  have hj := isIso_Q_toInjectiveModel L
  have hw := isIso_exact (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) S) j hj
  refine ext_paste ((derivedTower K R).map (Plus.Q.map
      ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.map j))) _ _
    (U.map ((derivedTower K' S).map (Plus.Q.map ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) S).mapCochainComplexPlus.map j))))
    (Plus.Q.map ((restrictChartLimit σ K).hom.mapCochainComplexPlus.app J) ≫
      (chartLimit K R).rightDerivedFunctorPlusUnit.app
        ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J))
    (@Functor.map_isIso _ _ _ _ _ _ U _ (isIso_limit_map _ hw))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (restrictLim_isIso σ J) (restrict_unit_isIso σ L))
    (square_paste _ _ _ _ _ _ _ (derivedTowerRestrict_naturality j)
      ((U.map_comp _ _).symm.trans
        ((congrArg U.map (towerPull_naturality w j)).trans (U.map_comp _ _))))
    (square_paste _ _ _ _ _ _ _ (towerPull_naturality w _)
      (derivedTowerRestrict_naturality ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) S).mapCochainComplexPlus.map j))) ?_
  have c : (restrictChartLimit σ K).hom.mapCochainComplexPlus.app J ≫
      (chartRestriction R w).mapCochainComplexPlus.app
        ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J) =
      (restrictTower σ).mapCochainComplexPlus.map
        ((chartRestriction S w).mapCochainComplexPlus.app J) ≫
          (restrictChartLimit σ K').hom.mapCochainComplexPlus.app
            ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) S).mapCochainComplexPlus.obj J) :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      NatTrans.ext (funext fun r =>
        restrictLim_pre σ w (((towerRows K S).obj (J.obj.X n)).obj r)))
  have c' := map_square Plus.Q c
  exact pull_restrict_paste _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (derivedTowerRestrict_unit σ J)
    ((U.map_comp _ _).symm.trans ((congrArg U.map (towerPull_unit w J)).trans (U.map_comp _ _)))
    ((plusFactors (restrictTower σ)).inv.naturality
      ((chartRestriction S w).mapCochainComplexPlus.app J)).symm
    (derivedTowerRestrict_unit σ ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) S).mapCochainComplexPlus.obj J)) c'
    (towerPull_unit w ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J))

end Restrict

section Square

variable {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
variable (σ : R →+* R') (φ : R →+* S) (ψ : R' →+* S') (τ : S →+* S')

/-- The comparison of the two composites of restriction of scalars of towers along a commutative
square of rings. -/
@[expose] def towerSquare (e : ψ.comp σ = τ.comp φ) :
    restrictTower ψ ⋙ restrictTower σ ⟶ restrictTower τ ⋙ restrictTower φ :=
  (Functor.whiskeringRight ℕ+ᵒᵈ _ _).map (restrictSquare σ φ ψ τ e)

/-- The comparison of the two composites of restriction of scalars along a commutative square of
rings, for towers on bounded below derived categories. -/
@[expose] def squareTower (e : ψ.comp σ = τ.comp φ) (Z : DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')) :
    (restrictTower σ).mapDerivedCategoryPlus.obj
        ((restrictTower ψ).mapDerivedCategoryPlus.obj Z) ⟶
      (restrictTower φ).mapDerivedCategoryPlus.obj
        ((restrictTower τ).mapDerivedCategoryPlus.obj Z) :=
  ObjectProperty.homMk ((exactSquare _ _ _ _ (towerSquare σ φ ψ τ e)).app Z.obj)

private theorem squareTower_naturality (e : ψ.comp σ = τ.comp φ)
    {Z Z' : DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')} (z : Z ⟶ Z') :
    (restrictTower σ).mapDerivedCategoryPlus.map
        ((restrictTower ψ).mapDerivedCategoryPlus.map z) ≫ squareTower σ φ ψ τ e Z' =
      squareTower σ φ ψ τ e Z ≫ (restrictTower φ).mapDerivedCategoryPlus.map
        ((restrictTower τ).mapDerivedCategoryPlus.map z) :=
  ObjectProperty.hom_ext _ ((exactSquare _ _ _ _ (towerSquare σ φ ψ τ e)).naturality z.hom)

private theorem inverse_five {D : Type*} [Category* D] {a b c d x y : D} {s : a ⟶ x} (p : a ⟶ b)
    (q : b ⟶ c) (m : c ⟶ d) (r : d ⟶ y) (t : y ⟶ x) (q' : c ⟶ b) (p' : b ⟶ a)
    (h : s = p ≫ q ≫ m ≫ r ≫ t) (h₁ : q' ≫ q = 𝟙 c) (h₂ : p' ≫ p = 𝟙 b) :
    q' ≫ p' ≫ s = m ≫ r ≫ t := by
  rw [h, ← Category.assoc p', h₂, Category.id_comp, ← Category.assoc, h₁, Category.id_comp]

private theorem squareTower_Q (e : ψ.comp σ = τ.comp φ) (Z : CochainComplex.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')) :
    (plusFactors (restrictTower σ)).inv.app
        ((restrictTower ψ).mapCochainComplexPlus.obj Z) ≫
      (restrictTower σ).mapDerivedCategoryPlus.map
        ((plusFactors (restrictTower ψ)).inv.app Z) ≫
          squareTower σ φ ψ τ e (Plus.Q.obj Z) =
      Plus.Q.map ((towerSquare σ φ ψ τ e).mapCochainComplexPlus.app Z) ≫
        (plusFactors (restrictTower φ)).inv.app
          ((restrictTower τ).mapCochainComplexPlus.obj Z) ≫
        (restrictTower φ).mapDerivedCategoryPlus.map
          ((plusFactors (restrictTower τ)).inv.app Z) := by
  apply ObjectProperty.hom_ext
  let Uσ := (restrictTower σ)
  let Uψ := (restrictTower ψ)
  exact inverse_five _ _ _ _ _ _ _ (exactSquare_Q _ _ _ _ (towerSquare σ φ ψ τ e) Z.obj)
    (Uσ.mapDerivedCategoryFactors.inv_hom_id_app _)
    ((Uσ.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg Uσ.mapDerivedCategory.map
      (Uψ.mapDerivedCategoryFactors.inv_hom_id_app Z.obj)).trans (Uσ.mapDerivedCategory.map_id _)))

variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]

private theorem double_paste {D : Type*} [Category* D] {a b c d e f x y z : D} (r : a ⟶ b)
    (r' : b ⟶ c) (u : c ⟶ d) (ρ : d ⟶ e) (ρ' : e ⟶ f) (p : b ⟶ x) (v : x ⟶ e) (p' : a ⟶ y)
    (k : y ⟶ x) (i : y ⟶ z) (j : z ⟶ f) (h₁ : r' ≫ u ≫ ρ = p ≫ v) (h₂ : r ≫ p = p' ≫ k)
    (h₃ : k ≫ v ≫ ρ' = i ≫ j) : (r ≫ r' ≫ u) ≫ ρ ≫ ρ' = p' ≫ i ≫ j := by
  have h : (r ≫ r' ≫ u) ≫ ρ ≫ ρ' = (r ≫ r' ≫ u ≫ ρ) ≫ ρ' := by simp only [Category.assoc]
  rw [h, h₁, ← Category.assoc, h₂, Category.assoc, Category.assoc, h₃]

private theorem double_unit (J : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')) :
    (Plus.Q.map ((restrictTower σ).mapCochainComplexPlus.map
        ((restrictChartLimit ψ K).hom.mapCochainComplexPlus.app J)) ≫
      Plus.Q.map ((restrictChartLimit σ K).hom.mapCochainComplexPlus.app
        ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J)) ≫
      (chartLimit K R).rightDerivedFunctorPlusUnit.app
        ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj
          ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J))) ≫
      derivedTowerRestrict σ ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J) ≫
        (restrictTower σ).mapDerivedCategoryPlus.map (derivedTowerRestrict ψ J) =
      (plusFactors (restrictTower σ)).inv.app
          ((restrictTower ψ).mapCochainComplexPlus.obj
            ((chartLimit K S').mapCochainComplexPlus.obj J)) ≫
        (restrictTower σ).mapDerivedCategoryPlus.map
          ((plusFactors (restrictTower ψ)).inv.app
            ((chartLimit K S').mapCochainComplexPlus.obj J)) ≫
        (restrictTower σ).mapDerivedCategoryPlus.map
          ((restrictTower ψ).mapDerivedCategoryPlus.map
            ((chartLimit K S').rightDerivedFunctorPlusUnit.app J)) := by
  let U := (restrictTower σ).mapDerivedCategoryPlus
  refine double_paste _ _ _ _ _ _ _ _ _ _ _
    (derivedTowerRestrict_unit σ ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J))
    ((plusFactors (restrictTower σ)).inv.naturality
      ((restrictChartLimit ψ K).hom.mapCochainComplexPlus.app J)) ?_
  refine (congrArg (U.map _ ≫ ·) (U.map_comp _ _).symm).trans ?_
  exact (U.map_comp _ _).symm.trans ((congrArg U.map (derivedTowerRestrict_unit ψ J)).trans
    (U.map_comp _ _))

private theorem diagramSquare_naturality (e : ψ.comp σ = τ.comp φ)
    {P P' : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')} (p : P ⟶ P') :
    (restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.map
        ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.map p) ≫ diagramSquare σ φ ψ τ e P' =
      diagramSquare σ φ ψ τ e P ≫ (restrictDiagram φ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.map
        ((restrictDiagram τ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.map p) :=
  (NatTrans.mapCochainComplexPlus (F₁ := restrictDiagram ψ (K × ℕ+ᵒᵈ) ⋙ restrictDiagram σ (K × ℕ+ᵒᵈ))
    (F₂ := restrictDiagram τ (K × ℕ+ᵒᵈ) ⋙ restrictDiagram φ (K × ℕ+ᵒᵈ))
    ((Functor.whiskeringRight (K × ℕ+ᵒᵈ) _ _).map (restrictSquare σ φ ψ τ e))).naturality p

omit [EssentiallySmall.{u} K] in
private theorem diagramSquare_isIso (e : ψ.comp σ = τ.comp φ)
    (P : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')) :
    IsIso (Plus.Q.map (diagramSquare σ φ ψ τ e P)) := by
  have h : IsIso (diagramSquare σ φ ψ τ e P).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun k =>
        restrictSquare_isIso σ φ ψ τ e ((P.obj.X n).obj k)
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h _ _ : QuasiIso (diagramSquare σ φ ψ τ e P).hom)

private theorem chartLimit_square (e : ψ.comp σ = τ.comp φ) (F : K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S') :
    (restrictTower σ).map ((restrictChartLimit ψ K).hom.app F) ≫
      (restrictChartLimit σ K).hom.app (F ⋙ ModuleCat.restrictScalars.{u} ψ) ≫
        (chartLimit K R).map (Functor.whiskerLeft F (restrictSquare σ φ ψ τ e)) =
      (towerSquare σ φ ψ τ e).app ((chartLimit K S').obj F) ≫
        (restrictTower φ).map ((restrictChartLimit τ K).hom.app F) ≫
          (restrictChartLimit φ K).hom.app (F ⋙ ModuleCat.restrictScalars.{u} τ) :=
  NatTrans.ext (funext fun r => limit_square σ φ ψ τ e (((towerRows K S').obj F).obj r))

private theorem double_acyclic (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')) :
    IsIso ((chartLimit K R).rightDerivedFunctorPlusUnit.app
      ((restrictDiagram σ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj
        ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj (injectiveModel L)))) :=
  acyclicUnit (chartLimit K R) _ fun n =>
    (chartLimit K R).rightAcyclic.prop_of_iso
      (Functor.isoWhiskerLeft ((injectiveModel L).obj.X n) (ModuleCat.restrictScalarsComp σ ψ))
      (chartLimit_restrict_acyclic (ψ.comp σ) _ (injectiveModel_injective L n))

private theorem left_paste {D : Type*} [Category* D] {a b c d e x y z t : D} (U : a ⟶ b) (ρ : b ⟶ c)
    (ρ' : c ⟶ d) (s : d ⟶ e) (p : a ⟶ x) (p' : x ⟶ y) (v : y ⟶ d) (s' : y ⟶ z) (v' : z ⟶ e)
    (q : a ⟶ t) (q' : t ⟶ z) (h₁ : U ≫ ρ ≫ ρ' = p ≫ p' ≫ v) (h₂ : v ≫ s = s' ≫ v')
    (h₃ : p ≫ p' ≫ s' = q ≫ q') : U ≫ ρ ≫ ρ' ≫ s = q ≫ q' ≫ v' := by
  have h : U ≫ ρ ≫ ρ' ≫ s = (U ≫ ρ ≫ ρ') ≫ s := by simp only [Category.assoc]
  rw [h, h₁, Category.assoc, Category.assoc, h₂, ← Category.assoc p', ← Category.assoc p, h₃,
    Category.assoc]

private theorem right_paste {D : Type*} [Category* D] {a b c d e f x y z t : D} (r : a ⟶ b)
    (r' : b ⟶ c) (u : c ⟶ d) (m : d ⟶ e) (ρ : e ⟶ f) (m' : c ⟶ x) (u' : x ⟶ e) (q : a ⟶ y)
    (i : y ⟶ z) (i' : z ⟶ x) (k : y ⟶ t) (k' : t ⟶ f) (h₁ : u ≫ m = m' ≫ u')
    (h₂ : r ≫ r' ≫ m' = q ≫ i ≫ i') (h₃ : (i ≫ i' ≫ u') ≫ ρ = k ≫ k') :
    (r ≫ r' ≫ u) ≫ m ≫ ρ = q ≫ k ≫ k' := by
  have h : (r ≫ r' ≫ u) ≫ m ≫ ρ = (r ≫ r' ≫ u ≫ m) ≫ ρ := by simp only [Category.assoc]
  rw [h, h₁, ← h₃]
  have h' : (r ≫ r' ≫ m' ≫ u') ≫ ρ = (r ≫ r' ≫ m') ≫ u' ≫ ρ := by simp only [Category.assoc]
  rw [h', h₂]
  simp only [Category.assoc]

private theorem map_three {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E) {a b c d x y : D}
    {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {p' : a ⟶ x} {q' : x ⟶ y} {r' : y ⟶ d}
    (h : p ≫ q ≫ r = p' ≫ q' ≫ r') :
    F.map p ≫ F.map q ≫ F.map r = F.map p' ≫ F.map q' ≫ F.map r' := by
  simp only [← Functor.map_comp, h]

/-- Restriction of scalars of derived limits is compatible with a commutative square of rings. -/
theorem derivedTowerRestrict_square (e : ψ.comp σ = τ.comp φ)
    (P : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')) :
    derivedTowerRestrict σ ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj P) ≫
      (restrictTower σ).mapDerivedCategoryPlus.map (derivedTowerRestrict ψ P) ≫
        squareTower σ φ ψ τ e ((derivedTower K S').obj (Plus.Q.obj P)) =
      (derivedTower K R).map (Plus.Q.map (diagramSquare σ φ ψ τ e P)) ≫
        derivedTowerRestrict φ ((restrictDiagram τ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj P) ≫
          (restrictTower φ).mapDerivedCategoryPlus.map (derivedTowerRestrict τ P) := by
  let Uσ := (restrictTower σ).mapDerivedCategoryPlus
  let Uψ := (restrictTower ψ).mapDerivedCategoryPlus
  let Uφ := (restrictTower φ).mapDerivedCategoryPlus
  let Uτ := (restrictTower τ).mapDerivedCategoryPlus
  let j := toInjectiveModel P
  let J := injectiveModel P
  have hj := isIso_Q_toInjectiveModel P
  let z := (derivedTower K S').map (Plus.Q.map j)
  have hz : IsIso z := isIso_limit_map _ hj
  have i₁ : IsIso (Plus.Q.map ((restrictTower σ).mapCochainComplexPlus.map
        ((restrictChartLimit ψ K).hom.mapCochainComplexPlus.app J))) :=
    isIso_exact (restrictTower σ) _ (restrictLim_isIso ψ J)
  have i₂ := restrictLim_isIso σ ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J)
  have i₃ := double_acyclic σ ψ P
  have c := ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      chartLimit_square σ φ ψ τ e (J.obj.X n)) |> (fun h :
    (restrictTower σ).mapCochainComplexPlus.map
        ((restrictChartLimit ψ K).hom.mapCochainComplexPlus.app J) ≫
      (restrictChartLimit σ K).hom.mapCochainComplexPlus.app
        ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J) ≫
      (chartLimit K R).mapCochainComplexPlus.map (diagramSquare σ φ ψ τ e J) =
    (towerSquare σ φ ψ τ e).mapCochainComplexPlus.app
        ((chartLimit K S').mapCochainComplexPlus.obj J) ≫
      (restrictTower φ).mapCochainComplexPlus.map
        ((restrictChartLimit τ K).hom.mapCochainComplexPlus.app J) ≫
      (restrictChartLimit φ K).hom.mapCochainComplexPlus.app
        ((restrictDiagram τ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj J) => h)
  have hf := square_paste₃ (derivedTowerRestrict_naturality (ρ := σ)
    ((restrictDiagram ψ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.map j))
      (map_square Uσ (derivedTowerRestrict_naturality (ρ := ψ) j)) (squareTower_naturality σ φ ψ τ e z)
  have hg := square_paste₃ (map_square (derivedTower K R) (map_square Plus.Q
    (diagramSquare_naturality σ φ ψ τ e j))) (derivedTowerRestrict_naturality (ρ := φ)
      ((restrictDiagram τ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.map j))
        (map_square Uφ (derivedTowerRestrict_naturality (ρ := τ) j))
  refine ext_paste _ _ _ _ _ (Functor.map_isIso Uφ (Uτ.map z)) (@IsIso.comp_isIso _ _ _ _ _ _ _ i₁
    (@IsIso.comp_isIso _ _ _ _ _ _ _ i₂ i₃)) hf hg ?_
  refine (left_paste _ _ _ _ _ _ _ _ _ _ _ (double_unit σ ψ J)
    (squareTower_naturality σ φ ψ τ e _) (squareTower_Q σ φ ψ τ e _)).trans (Eq.trans ?_
      (right_paste _ _ _ _ _ _ _ _ _ _ _ _
        ((chartLimit K R).rightDerivedFunctorPlusUnit.naturality
          (diagramSquare σ φ ψ τ e J)).symm (map_three Plus.Q c) (double_unit φ τ J)).symm)
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

end Square

section Exchange

variable {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
variable (σ : R →+* R') (φ : R →+* S) (ψ : R' →+* S') (τ : S →+* S')
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {K' : Type v} [Category.{u} K'] [EssentiallySmall.{u} K']

private theorem map_comp₂ {D E F : Type*} [Category* D] [Category* E] [Category* F] (U : D ⥤ E)
    (V : E ⥤ F) {a b c : D} (x : a ⟶ b) (y : b ⟶ c) :
    V.map (U.map x) ≫ V.map (U.map y) = V.map (U.map (x ≫ y)) := by
  simp only [Functor.map_comp]

private theorem slide {D : Type*} [Category* D] {a b c d e f x y : D} (i : a ⟶ b) (s : b ⟶ c)
    (ρ : c ⟶ d) (t : d ⟶ e) (p : e ⟶ f) (t' : c ⟶ x) (ρ' : x ⟶ e) (i' : b ⟶ y) (s' : y ⟶ x)
    {z : D} (p' : x ⟶ z) (ρ'' : z ⟶ f) (h₁ : ρ ≫ t = t' ≫ ρ') (h₂ : s ≫ t' = i' ≫ s')
    (h₃ : p' ≫ ρ'' = ρ' ≫ p) :
    (i ≫ s ≫ ρ) ≫ t ≫ p = (i ≫ i') ≫ (s' ≫ p') ≫ ρ'' := by
  have h : (i ≫ s ≫ ρ) ≫ t ≫ p = i ≫ s ≫ (ρ ≫ t) ≫ p := by simp only [Category.assoc]
  have h' : (i ≫ i') ≫ (s' ≫ p') ≫ ρ'' = i ≫ (i' ≫ s') ≫ p' ≫ ρ'' := by
    simp only [Category.assoc]
  rw [h, h', h₁, ← h₂, h₃]
  simp only [Category.assoc]

private theorem close_paste {D D' E : Type*} [Category* D] [Category* D'] [Category* E]
    (U : D ⥤ E) (V : D' ⥤ E) {a c y z : E}
    {k l m n : D} {k' l' m' n' : D'} {g : a ⟶ U.obj k} {g' : a ⟶ V.obj k'} {t : k ⟶ l} {p : l ⟶ m}
    {r : m ⟶ n} {t' : k' ⟶ l'} {p' : l' ⟶ m'} {r' : m' ⟶ n'} {q : U.obj n ⟶ V.obj n'}
    {x x' : a ⟶ c} {s₁ : c ⟶ y} {s₂ : c ⟶ z} {d : y ⟶ z} {ρ : y ⟶ U.obj m}
    {ρ' : z ⟶ V.obj m'} (h₁ : g ≫ U.map t ≫ U.map p = x ≫ s₁ ≫ ρ)
    (h₂ : g' ≫ V.map t' ≫ V.map p' = x' ≫ s₂ ≫ ρ') (hx : x = x') (hs : s₁ ≫ d = s₂)
    (hd : ρ ≫ U.map r ≫ q = d ≫ ρ' ≫ V.map r') :
    g ≫ U.map (t ≫ p ≫ r) ≫ q = g' ≫ V.map (t' ≫ p' ≫ r') := by
  have e₁ : g ≫ U.map (t ≫ p ≫ r) ≫ q = (g ≫ U.map t ≫ U.map p) ≫ U.map r ≫ q := by
    simp only [Functor.map_comp, Category.assoc]
  have e₂ : g' ≫ V.map (t' ≫ p' ≫ r')  = (g' ≫ V.map t' ≫ V.map p') ≫ V.map r' := by
    simp only [Functor.map_comp, Category.assoc]
  rw [e₁, e₂, h₁, h₂, ← hx, ← hs, Category.assoc, Category.assoc, hd]
  simp only [Category.assoc]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. A commutative square of maps of complexes of diagrams
over a commutative square of rings gives a commutative square of derived limits. The maps `s` and
`s'` also change the index category. -/
theorem derivedTowerChange_exchange (e : ψ.comp σ = τ.comp φ) (w : K' ⥤ K)
    {L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)} {M : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R')}
    {N : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S)} {P : CochainComplex.Plus (K' × ℕ+ᵒᵈ ⥤ ModuleCat.{u} S')}
    (s : (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj M)
    (p : (pullDiagram (Functor.prod (𝟭 K') (𝟭 ℕ+ᵒᵈ)) R').mapCochainComplexPlus.obj M ⟶
      (restrictDiagram ψ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj P)
    (q : (pullDiagram (Functor.prod (𝟭 K) (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram φ (K × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj N)
    (s' : (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) S).mapCochainComplexPlus.obj N ⟶
      (restrictDiagram τ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.obj P)
    (h : ((pullDiagram (Functor.prod (𝟭 K') (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.map s ≫
        (restrictDiagram σ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map p) ≫ diagramSquare σ φ ψ τ e P =
      (pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.map q ≫
        (restrictDiagram φ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map s') :
    derivedTowerChange s ≫ (restrictTower σ).mapDerivedCategoryPlus.map (derivedTowerChange p) ≫
        squareTower σ φ ψ τ e ((derivedTower K' S').obj (Plus.Q.obj P)) =
      derivedTowerChange q ≫
        (restrictTower φ).mapDerivedCategoryPlus.map (derivedTowerChange s') := by
  let Uσ := (restrictTower σ).mapDerivedCategoryPlus
  let Uφ := (restrictTower φ).mapDerivedCategoryPlus
  have l := slide (towerPull w L) ((derivedTower K' R).map (Plus.Q.map s)) (derivedTowerRestrict σ M)
    (Uσ.map (towerPull (𝟭 K') M)) (Uσ.map ((derivedTower K' R').map (Plus.Q.map p))) _ _ _ _ _ _
    (derivedTowerRestrict_pull σ (𝟭 K') M) (towerPull_naturality (𝟭 K') s)
    (derivedTowerRestrict_naturality (ρ := σ) p)
  have r := slide (towerPull (𝟭 K) L) ((derivedTower K R).map (Plus.Q.map q)) (derivedTowerRestrict φ N)
    (Uφ.map (towerPull w N)) (Uφ.map ((derivedTower K' S).map (Plus.Q.map s'))) _ _ _ _ _ _
    (derivedTowerRestrict_pull φ w N) (towerPull_naturality w q)
    (derivedTowerRestrict_naturality (ρ := φ) s')
  have c := congrArg (fun z => (derivedTower K' R).map (Plus.Q.map z)) h
  have c' : ((derivedTower K' R).map (Plus.Q.map ((pullDiagram (Functor.prod (𝟭 K') (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.map s)) ≫
      (derivedTower K' R).map (Plus.Q.map ((restrictDiagram σ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map p))) ≫
        (derivedTower K' R).map (Plus.Q.map (diagramSquare σ φ ψ τ e P)) =
      (derivedTower K' R).map (Plus.Q.map ((pullDiagram (Functor.prod w (𝟭 ℕ+ᵒᵈ)) R).mapCochainComplexPlus.map q)) ≫
        (derivedTower K' R).map (Plus.Q.map ((restrictDiagram φ (K' × ℕ+ᵒᵈ)).mapCochainComplexPlus.map s')) :=
    (congrArg (· ≫ _) (map_comp₂ _ _ _ _)).trans ((map_comp₂ _ _ _ _).trans
      (c.trans (map_comp₂ _ _ _ _).symm))
  exact close_paste Uσ Uφ l r (towerPull_exchange w L) c' (derivedTowerRestrict_square σ φ ψ τ e P)

end Exchange

end Masullo.PartII.Chapter3.EtaleMixed
