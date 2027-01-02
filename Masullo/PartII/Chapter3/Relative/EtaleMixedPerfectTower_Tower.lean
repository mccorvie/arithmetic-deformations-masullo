module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Change
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Milnor
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.Limits.Perfect

/-!
# Derived limits over the charts of towers over changing rings

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189. Let `R` be the limit of a tower of rings `S_n`, let
`L` be a complex of diagrams of `R`-modules and let `L_n` be complexes of diagrams of `S_n`-modules on the
same category of charts, with compatible maps `L → L_n` and `L_{n+1} → L_n` over the maps of rings.

* `derivedTriangle_eq`, `isIso_scalarTranspose_iff`: the canonical maps of this project are those of the
  theorem of the Stacks project on towers of perfect complexes.
* `exists_tower_triangle`: if in every degree and at every chart `L` is the limit of the `L_n` and the
  transition maps are surjective, then `Rlim L` is the derived limit over `n` of the `Rlim L_n`.
* `isPerfect_of_tower`: if in addition the kernels of `S_{n+1} → S_n` are locally nilpotent, all
  `Rlim L_n` are perfect, and `Rlim L_{n+1} ⊗ᴸ S_n → Rlim L_n` is an isomorphism for every `n`, then
  `Rlim L` is perfect and `Rlim L ⊗ᴸ S_n → Rlim L_n` is an isomorphism for every `n`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory Opposite
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2 (limitRestriction)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule

section Comparison

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

private theorem factor_paste {D : Type*} [Category* D] {a b c d e : D} {i : b ⟶ a} {j : a ⟶ b}
    {k : c ⟶ b} {l : b ⟶ c} {x : a ⟶ d} {q : c ⟶ e} {m : e ⟶ d} (h : k ≫ i ≫ x = q ≫ m)
    (h₁ : j ≫ i = 𝟙 a) (h₂ : l ≫ k = 𝟙 b) : x = j ≫ l ≫ q ≫ m := by
  rw [← h, ← Category.assoc l, h₂, Category.id_comp, ← Category.assoc, h₁, Category.id_comp]

/-- The map `derivedTriangle` is the comparison of the two restrictions of scalars in the theorem on
towers of perfect complexes. -/
theorem derivedTriangle_eq (σ : R →+* S) (τ : S →+* T) (ρ : R →+* T) (h : τ.comp σ = ρ)
    (E : DerivedCategory (ModuleCat.{u} T)) : (derivedTriangle σ τ ρ h).app E =
      (StacksDraft.DerivedInverseLimit.derivedRestrictScalarsComp.{u, u} σ τ ρ h.symm).hom.app E := by
  refine NatTrans.congr_app (Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ)) fun M => ?_) E
  refine (derivedTriangle_Q σ τ ρ h M).trans (Eq.symm ?_)
  let U := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory
  let β := (ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryFactors
  have e : U.map (β.hom.app M) ≫ U.map (β.inv.app M) = 𝟙 _ :=
    (U.map_comp _ _).symm.trans ((congrArg U.map (β.hom_inv_id_app M)).trans (U.map_id _))
  exact factor_paste (StacksDraft.DerivedInverseLimit.derivedRestrictScalarsComp_factors.{u, u}
    σ τ ρ h.symm M) e (Iso.hom_inv_id_app _ _)

private theorem isIso_homEquiv {C D : Type*} [Category* C] [Category* D] {L L' : C ⥤ D} {F : D ⥤ C}
    (a : L ⊣ F) (a' : L' ⊣ F) {X : C} {Y : D} (φ : X ⟶ F.obj Y)
    (h : IsIso ((a.homEquiv X Y).symm φ)) : IsIso ((a'.homEquiv X Y).symm φ) := by
  have e : (a'.homEquiv X Y).symm φ = (a'.leftAdjointUniq a).hom.app X ≫ (a.homEquiv X Y).symm φ := by
    rw [Equiv.symm_apply_eq]
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
    rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  exact e ▸ IsIso.comp_isIso

/-- The map `scalarTranspose` is an isomorphism if and only if the base change comparison in the theorem
on towers of perfect complexes is one. -/
theorem isIso_scalarTranspose_iff (σ : R →+* S) {M : DerivedCategory (ModuleCat.{u} R)}
    {N : DerivedCategory (ModuleCat.{u} S)}
    (φ : M ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.obj N) :
    IsIso (scalarTranspose σ φ) ↔
      IsIso (StacksDraft.DerivedInverseLimit.derivedBaseChangeComparison.{u, u, u} σ φ) :=
  ⟨fun h => isIso_homEquiv _ _ φ h, fun h => isIso_homEquiv _ _ φ h⟩

end Comparison

section Restrict

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [EnoughInjectives C]

private theorem isIso_square {T : Type*} [Category* T] {a b c d : T} {i : a ⟶ b} {j : b ⟶ d}
    {k : a ⟶ c} {l : c ⟶ d} (h : i ≫ j = k ≫ l) (hi : IsIso i) (hk : IsIso k) (hl : IsIso l) :
    IsIso j :=
  (isIso_comp_left_iff i j).mp (h ▸ IsIso.comp_isIso' hk hl)

private theorem isIso_square_left {T : Type*} [Category* T] {a b c d : T} {i : a ⟶ b} {j : b ⟶ d}
    {k : a ⟶ c} {l : c ⟶ d} (h : i ≫ j = k ≫ l) (hi : IsIso i) (hj : IsIso j) (hl : IsIso l) :
    IsIso k :=
  (isIso_comp_right_iff k l).mp (h ▸ IsIso.comp_isIso' hi hj)

/-- The right derived functor of a functor followed by an exact functor is the right derived functor
followed by the exact functor. -/
theorem postDerived_isIso (F : C ⥤ D) (U : D ⥤ E) [F.Additive] [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] (L : CochainComplex.Plus C) :
    IsIso ((postDerived F U).app (Plus.Q.obj L)) := by
  obtain ⟨n, hn⟩ := L.property
  have hn : L.obj.IsStrictlyGE n := hn
  obtain ⟨J, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective L n
  let J' := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  have hJ (m : ℤ) : Injective (J'.obj.X m) := (J.obj.X m).property
  have hQ : IsIso (Plus.Q.map i) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) _ hi
  have h₁ : IsIso ((postDerived F U).app (Plus.Q.obj J')) := by
    have h := unit_isIso_of_injective F J' hJ
    exact isIso_square (postDerived_unit F U J') (unit_isIso_of_injective (F ⋙ U) J' hJ)
      inferInstance inferInstance
  exact isIso_square_left ((postDerived F U).naturality (Plus.Q.map i)) inferInstance h₁ inferInstance

/-- Derived limits commute with restriction of scalars by an isomorphism. -/
theorem derivedRestrict_isIso {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
    (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) : IsIso (derivedRestrict σ L) := by
  have h₁ := restrictTransfer_isIso σ L
  have h₂ := postDerived_isIso (lim : (K ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S)
    (ModuleCat.restrictScalars.{u} σ) L
  exact IsIso.comp_isIso' (inferInstanceAs (IsIso (inv (restrictTransfer σ L)))) h₂

end Restrict

section Triangle

variable {R : Type u} [CommRing R] {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]

variable (R K) in
/-- A diagram mapped to its restriction along the identity functor. -/
@[expose] def pullUnitDiagram : 𝟭 (K ⥤ ModuleCat.{u} R) ⟶ pullDiagram (𝟭 K) R where
  app F := { app := fun k => 𝟙 (F.obj k)
             naturality := fun _ _ s => (Category.comp_id (F.map s)).trans
              (Category.id_comp (F.map s)).symm }
  naturality _ _ t := NatTrans.ext (funext fun k => (Category.comp_id (t.app k)).trans
    (Category.id_comp (t.app k)).symm)

/-- A complex of diagrams mapped to its restriction along the identity functor. -/
@[expose] def pullUnit (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    L ⟶ (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L :=
  (pullUnitDiagram R K).mapCochainComplexPlus.app L

/-- The restriction of derived limits along the identity functor is the map given by `pullUnit`. -/
theorem derivedPull_id (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    derivedPull (𝟭 K) L = (derivedLimit R K).map (Plus.Q.map (pullUnit L)) := by
  have h : 𝟙 (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) ≫
      Functor.whiskerRight (pullUnitDiagram R K) lim = limitRestriction (𝟭 K) :=
    NatTrans.ext (funext fun F => limit.hom_ext fun k =>
      ((congrArg (· ≫ limit.π (𝟭 K ⋙ F) k) (Category.id_comp _)).trans ((limMap_π _ k).trans
        (Category.comp_id _))).trans (limit.pre_π F (𝟭 K) k).symm)
  refine (congrArg (fun t => (transfer lim lim (pullDiagram (𝟭 K) R) t).app L) h.symm).trans ?_
  refine (transfer_whisker lim lim (𝟭 _) (pullDiagram (𝟭 K) R) (𝟙 _)
    (pullUnitDiagram R K) L).symm.trans ?_
  exact (congrArg (· ≫ _) (transfer_refl lim L)).trans (Category.id_comp _)

variable {S T : Type u} [CommRing S] [CommRing T] {σ : R →+* S}
variable {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} {M : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)}

/-- A change of derived limits over a fixed index category is the derived limit of a map of complexes of
diagrams over the first ring, followed by the comparison of restriction of scalars. -/
theorem derivedChange_eq (s : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ K).mapCochainComplexPlus.obj M) :
    derivedChange s = (derivedLimit R K).map (Plus.Q.map (pullUnit L ≫ s)) ≫ derivedRestrict σ M := by
  refine (congrArg (· ≫ _) (derivedPull_id L)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg (· ≫ derivedRestrict σ M) ?_
  exact ((Plus.Q ⋙ derivedLimit R K).map_comp _ _).symm

end Triangle

section Tower

variable {R : Type u} [CommRing R] {S : ℕ → Type u} [∀ n, CommRing (S n)]
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {σ : ∀ n, R →+* S n} {τ : ∀ n, S (n + 1) →+* S n}
variable {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {M : ∀ n, CochainComplex.Plus (K ⥤ ModuleCat.{u} (S n))}

/-- A complex of diagrams of `R`-modules is, in every degree and at every chart, the limit of a tower of
complexes of diagrams of `S_n`-modules with surjective transition maps. -/
structure IsTowerLimit
    (s : ∀ n, (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram (σ n) K).mapCochainComplexPlus.obj (M n))
    (t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)) : Prop where
  /-- The complexes of the tower are zero in negative degrees. -/
  bound : ∀ n, (M n).obj.IsStrictlyGE 0
  /-- The maps are compatible. -/
  compat : ∀ n m k (x : (L.obj.X m).obj k), (((t n).hom.f m).app k).hom
    (show ((M (n + 1)).obj.X m).obj k from (((s (n + 1)).hom.f m).app k).hom x) =
      (((s n).hom.f m).app k).hom x
  /-- Compatible families lift uniquely. -/
  lift : ∀ m k (y : ∀ n, ((M n).obj.X m).obj k), (∀ n, (((t n).hom.f m).app k).hom (y (n + 1)) = y n) →
    ∃! x : (L.obj.X m).obj k, ∀ n, (((s n).hom.f m).app k).hom x = y n
  /-- The transition maps are surjective. -/
  surjective : ∀ n m k (y : ((M n).obj.X m).obj k), ∃ x : ((M (n + 1)).obj.X m).obj k,
    (((t n).hom.f m).app k).hom x = y

/-- The transition map `Rlim M_{n+1} → Rlim M_n`, over the first ring. -/
@[expose] def towerTransition (h : ∀ n, (τ n).comp (σ (n + 1)) = σ n)
    (t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)) (n : ℕ) :
    (ModuleCat.restrictScalars.{u} (σ (n + 1))).mapDerivedCategoryPlus.obj
        ((derivedLimit (S (n + 1)) K).obj (Plus.Q.obj (M (n + 1)))) ⟶
      (ModuleCat.restrictScalars.{u} (σ n)).mapDerivedCategoryPlus.obj
        ((derivedLimit (S n) K).obj (Plus.Q.obj (M n))) :=
  (ModuleCat.restrictScalars.{u} (σ (n + 1))).mapDerivedCategoryPlus.map (derivedChange (t n)) ≫
    (scalarTriangle (σ (n + 1)) (τ n) (σ n) (h n)).app _

/-- The transition maps of the tower as maps of complexes of diagrams over the first ring. -/
private def diagramTransition (h : ∀ n, (τ n).comp (σ (n + 1)) = σ n)
    (t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)) (n : ℕ) :
    (restrictDiagram (σ (n + 1)) K).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (σ n) K).mapCochainComplexPlus.obj (M n) :=
  (restrictDiagram (σ (n + 1)) K).mapCochainComplexPlus.map (pullUnit (M (n + 1)) ≫ t n) ≫
    (diagramTriangle (σ (n + 1)) (τ n) (σ n) K (h n)).mapCochainComplexPlus.app (M n)

private theorem transition_paste {D : Type*} [Category* D] {a b c x y z w : D} {i : a ⟶ b} {j : b ⟶ c}
    {r : c ⟶ w} {e : a ⟶ x} {k : x ⟶ y} {l : y ⟶ z} {m : z ⟶ w} {n : b ⟶ y}
    (h₁ : i ≫ n = e ≫ k) (h₂ : n ≫ l ≫ m = j ≫ r) : (i ≫ j) ≫ r = e ≫ (k ≫ l) ≫ m := by
  rw [Category.assoc, ← h₂, ← Category.assoc, h₁, Category.assoc, Category.assoc]

/-- The transition maps over the first ring are the derived limits of maps of diagrams. -/
private theorem transition_eq (h : ∀ n, (τ n).comp (σ (n + 1)) = σ n)
    (t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)) (n : ℕ) :
    (derivedLimit R K).map (Plus.Q.map (diagramTransition h t n)) ≫ derivedRestrict (σ n) (M n) =
      derivedRestrict (σ (n + 1)) (M (n + 1)) ≫ towerTransition h t n := by
  let F := Plus.Q ⋙ derivedLimit R K
  let U := (ModuleCat.restrictScalars.{u} (σ (n + 1))).mapDerivedCategoryPlus
  refine (congrArg (· ≫ _) (F.map_comp _ _)).trans ?_
  refine (transition_paste (derivedRestrict_naturality (ρ := σ (n + 1)) (pullUnit (M (n + 1)) ≫ t n))
    (derivedRestrict_triangle (h n) (M n))).trans ?_
  refine congrArg (fun z => derivedRestrict (σ (n + 1)) (M (n + 1)) ≫ z ≫ _) ?_
  exact (U.map_comp _ _).symm.trans (congrArg U.map (derivedChange_eq (t n)).symm)

variable (σ M) in
/-- The restrictions to the first ring of the derived limits of the tower. -/
@[expose] def towerTerm (n : ℕ) : DerivedCategory (ModuleCat.{u} R) :=
  ((ModuleCat.restrictScalars.{u} (σ n)).mapDerivedCategoryPlus.obj
    ((derivedLimit (S n) K).obj (Plus.Q.obj (M n)))).obj

/-- The transition maps `towerTransition` in the unbounded derived category. -/
@[expose] def towerStep (h : ∀ n, (τ n).comp (σ (n + 1)) = σ n)
    (t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)) (n : ℕ) :
    towerTerm σ M (n + 1) ⟶ towerTerm σ M n :=
  (towerTransition h t n).hom

private theorem restrict_bounded {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (M : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) (h : M.obj.IsStrictlyGE 0) :
    ((restrictDiagram σ K).mapCochainComplexPlus.obj M).obj.IsStrictlyGE 0 :=
  inferInstanceAs (CochainComplex.IsStrictlyGE
    (((restrictDiagram σ K).mapHomologicalComplex (.up ℤ)).obj M.obj) 0)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189: "Derived limits commute [...] with the derived
limit over `(W, Q)`". If `L` is the limit of the tower `M_n` in the sense of `IsTowerLimit`, then
`Rlim L` is the derived limit over `n` of the `Rlim M_n`. The maps of the triangle are the canonical maps
`Rlim L → Rlim M_n` and the difference of the identity and the canonical transition maps. -/
theorem exists_tower_triangle (h : ∀ n, (τ n).comp (σ (n + 1)) = σ n)
    {s : ∀ n, (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram (σ n) K).mapCochainComplexPlus.obj (M n)}
    {t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)} (hL : IsTowerLimit s t)
    [HasProduct (towerTerm σ M)] :
    ∃ δ, Triangle.mk (Pi.lift fun n => ((derivedChange (s n)).hom :
        ((derivedLimit R K).obj (Plus.Q.obj L)).obj ⟶ towerTerm σ M n))
      (Pi.lift fun n => Pi.π (towerTerm σ M) n -
        Pi.π (towerTerm σ M) (n + 1) ≫ towerStep h t n) δ ∈
          distTriang (DerivedCategory (ModuleCat.{u} R)) := by
  have hr (n : ℕ) : IsIso (derivedRestrict (σ n) (M n)) :=
    derivedRestrict_isIso (σ n) (M n)
  have hr' (n : ℕ) : IsIso (derivedRestrict (σ n) (M n)).hom :=
    (ObjectProperty.isIso_hom_iff _).mpr (hr n)
  have H := exists_milnor_triangle (L := L)
    (fun n => (restrictDiagram (σ n) K).mapCochainComplexPlus.obj (M n)) 0
    (fun n => restrict_bounded (σ n) (M n) (hL.bound n)) (fun n => pullUnit L ≫ s n)
    (diagramTransition h t) (fun n => ?_) ?_ ?_ (towerTerm σ M)
    (towerStep h t) (fun n => @asIso _ _ _ _ _ (hr' n))
    fun n => congrArg (·.hom) (transition_eq h t n)
  · obtain ⟨δ, hT⟩ := H
    refine ⟨δ, ?_⟩
    have e : (fun n => ((derivedLimit R K).map (Plus.Q.map (pullUnit L ≫ s n))).hom ≫
        (@asIso _ _ _ _ _ (hr' n)).hom) = fun n => (derivedChange (s n)).hom :=
      funext fun n => congrArg (·.hom) (derivedChange_eq (s n)).symm
    exact e ▸ hT
  · exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun m => NatTrans.ext
      (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x => hL.compat n m k x)))
  · exact fun m k y hy => hL.lift m k y hy
  · exact fun n m k y => hL.surjective n m k y

end Tower

section Perfect

variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable (B : ℕᵒᵖ ⥤ CommRingCat.{u}) (c : Cone B)

/-- The transition map `B_{n+1} → B_n` of a tower of rings. -/
@[expose] def towerMap (n : ℕ) : B.obj (op (n + 1)) →+* B.obj (op n) :=
  (B.map (homOfLE (Nat.le_succ n)).op).hom

variable {B} in
/-- The projection from the vertex of a cone over a tower of rings. -/
@[expose] def coneMap (n : ℕ) : c.pt →+* B.obj (op n) := (c.π.app (op n)).hom

variable {B} in
/-- The projections of a cone are compatible with the transition maps. -/
theorem towerMap_comp (n : ℕ) : (towerMap B n).comp (coneMap c (n + 1)) = coneMap c n :=
  congrArg CommRingCat.Hom.hom (c.w (homOfLE (Nat.le_succ n)).op)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189, the use of Stacks, Tag 0CQG. Let `B_n` be a tower
of rings with surjective transition maps whose kernels are locally nilpotent, and let `c` be its limit.
Let `L` be a complex of diagrams over `c` which is the limit of a tower of complexes of diagrams `M_n`
over the `B_n` in the sense of `IsTowerLimit`. Suppose that every `Rlim M_n` is perfect and that
`Rlim M_{n+1} ⊗ᴸ B_n → Rlim M_n` is an isomorphism for every `n`. Then `Rlim L` is perfect and the
canonical maps `Rlim L ⊗ᴸ B_n → Rlim M_n` are isomorphisms. No nilpotence of the kernels as ideals is
assumed. -/
theorem isPerfect_of_tower (hc : IsLimit c) (hs : ∀ n, Function.Surjective (towerMap B n))
    (hn : ∀ n, (RingHom.ker (towerMap B n)).IsLocallyNilpotent)
    {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} c.pt)}
    {M : ∀ n, CochainComplex.Plus (K ⥤ ModuleCat.{u} (B.obj (op n)))}
    {s : ∀ n, (pullDiagram (𝟭 K) c.pt).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram (coneMap c n) K).mapCochainComplexPlus.obj (M n)}
    {t : ∀ n, (pullDiagram (𝟭 K) (B.obj (op (n + 1)))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (towerMap B n) K).mapCochainComplexPlus.obj (M n)} (hL : IsTowerLimit s t)
    (hp : ∀ n, StacksDraft.Perfect.IsPerfect
      ((derivedLimit (B.obj (op n)) K).obj (Plus.Q.obj (M n))).obj)
    (hb : ∀ n, IsIso (scalarTranspose (towerMap B n) (derivedChange (t n)).hom)) :
    StacksDraft.Perfect.IsPerfect ((derivedLimit c.pt K).obj (Plus.Q.obj L)).obj ∧
      ∀ n, IsIso (scalarTranspose (coneMap c n) (derivedChange (s n)).hom) := by
  have : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} c.pt)) :=
    have := moduleCat_hasExactLimitsOfShape_discrete.{u} c.pt ℕ
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  obtain ⟨δ, hT⟩ := exists_tower_triangle (towerMap_comp c) hL
  let Kₙ : ∀ n, DerivedCategory (ModuleCat.{u} (B.obj (op n))) := fun n =>
    ((derivedLimit (B.obj (op n)) K).obj (Plus.Q.obj (M n))).obj
  have e : towerStep (towerMap_comp c) t = fun n =>
      (ModuleCat.restrictScalars.{u} (coneMap c (n + 1))).mapDerivedCategory.map
          (derivedChange (t n)).hom ≫
        (StacksDraft.DerivedInverseLimit.derivedRestrictScalarsComp.{u, u} (coneMap c (n + 1))
          (towerMap B n) (coneMap c n) (towerMap_comp c n).symm).hom.app (Kₙ n) :=
    funext fun n => congrArg (_ ≫ ·) ((scalarTriangle_hom _ _ _ _ _).trans (derivedTriangle_eq _ _ _ _ _))
  have H := @StacksDraft.DerivedInverseLimit.derivedLimit_isPerfect_and_baseChange_iso.{u, u} B c hc
    Kₙ (fun n => (derivedChange (t n)).hom) hs hn (Or.inl hp)
    (fun n => (isIso_scalarTranspose_iff _ _).mp (hb n))
    (inferInstanceAs (HasProduct (towerTerm (coneMap c) M)))
    ((derivedLimit c.pt K).obj (Plus.Q.obj L)).obj
    (Pi.lift fun n => ((derivedChange (s n)).hom :
      ((derivedLimit c.pt K).obj (Plus.Q.obj L)).obj ⟶ towerTerm (coneMap c) M n)) δ (e ▸ hT)
  refine ⟨H.1, fun n => (isIso_scalarTranspose_iff _ _).mpr ?_⟩
  have h := H.2 n
  have e' := Pi.lift_comp_π (fun n => ((derivedChange (s n)).hom :
      ((derivedLimit c.pt K).obj (Plus.Q.obj L)).obj ⟶ towerTerm (coneMap c) M n)) n
  exact e' ▸ h

end Perfect

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
