module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Limit

/-!
# Composites of maps of derived limits over changing rings

Complete, Part II, Definition II.3.5.2.1, p. 187. The map `derivedChange` of derived limits depends on
a map of rings, a functor of index categories and a map of complexes of diagrams. Consider a
commutative square of rings and a commutative square of maps of complexes of diagrams over it, with
a change of the index category in one direction. Then the square of derived limits commutes
(`derivedChange_exchange`). We use this for the change of the base chart and the reduction modulo `I`.

The proof compares the maps on complexes of injective diagrams, where the derived limit is the
complex of limits.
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
@[expose] def derivedPull (w : K' ⥤ K) (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    (derivedLimit R K).obj (Plus.Q.obj L) ⟶
      (derivedLimit R K').obj (Plus.Q.obj ((pullDiagram w R).mapCochainComplexPlus.obj L)) :=
  (transfer lim lim (pullDiagram w R) (limitRestriction w)).app L

/-- The restriction of derived limits is natural in the complex of diagrams. -/
theorem derivedPull_naturality (w : K' ⥤ K) {L M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    (i : L ⟶ M) : (derivedLimit R K).map (Plus.Q.map i) ≫ derivedPull w M =
      derivedPull w L ≫ (derivedLimit R K').map
        (Plus.Q.map ((pullDiagram w R).mapCochainComplexPlus.map i)) :=
  (transfer lim lim (pullDiagram w R) (limitRestriction w)).naturality i

private theorem derivedPull_unit (w : K' ⥤ K) (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app L ≫ derivedPull w L =
      Plus.Q.map ((limitRestriction w).mapCochainComplexPlus.app L) ≫
        (lim : (K' ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
          ((pullDiagram w R).mapCochainComplexPlus.obj L) :=
  transfer_unit lim lim (pullDiagram w R) (limitRestriction w) L

private theorem isIso_limit_map {L M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} (i : L ⟶ M)
    (h : IsIso (Plus.Q.map i)) : IsIso ((derivedLimit R K).map (Plus.Q.map i)) :=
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
theorem derivedPull_exchange (w : K' ⥤ K) (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)) :
    derivedPull w L ≫ derivedPull (𝟭 K') ((pullDiagram w R).mapCochainComplexPlus.obj L) =
      derivedPull (𝟭 K) L ≫ derivedPull w ((pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L) := by
  let j := toInjectiveModel L
  have hj := isIso_Q_toInjectiveModel L
  refine ext_paste ((derivedLimit R K).map (Plus.Q.map j)) _ _ _
    ((lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app (injectiveModel L))
    (isIso_limit_map _ (isIso_exact (pullDiagram (𝟭 K') R) _ (isIso_exact (pullDiagram w R) j hj)))
    (isIso_unit_injectiveModel lim L)
    (square_paste _ _ _ _ _ _ _ (derivedPull_naturality w j) (derivedPull_naturality (𝟭 K') _))
    (square_paste _ _ _ _ _ _ _ (derivedPull_naturality (𝟭 K) j) (derivedPull_naturality w _)) ?_
  let J := injectiveModel L
  have c : (limitRestriction w).mapCochainComplexPlus.app J ≫
      (limitRestriction (𝟭 K')).mapCochainComplexPlus.app
        ((pullDiagram w R).mapCochainComplexPlus.obj J) =
      (limitRestriction (𝟭 K)).mapCochainComplexPlus.app J ≫
        (limitRestriction w).mapCochainComplexPlus.app
          ((pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj J) := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    refine limit.hom_ext fun k => ?_
    have h₁ : (limit.pre (J.obj.X n) w ≫ limit.pre (w ⋙ J.obj.X n) (𝟭 K')) ≫
        limit.π (𝟭 K' ⋙ w ⋙ J.obj.X n) k = limit.π (J.obj.X n) (w.obj k) := by
      rw [Category.assoc, limit.pre_π]
      exact limit.pre_π _ _ _
    have h₂ : (limit.pre (J.obj.X n) (𝟭 K) ≫ limit.pre (𝟭 K ⋙ J.obj.X n) w) ≫
        limit.π (w ⋙ 𝟭 K ⋙ J.obj.X n) k = limit.π (J.obj.X n) (w.obj k) := by
      rw [Category.assoc, limit.pre_π]
      exact limit.pre_π _ _ _
    exact h₁.trans h₂.symm
  have c' := map_square Plus.Q c
  refine (unit_paste _ _ _ _ _ _ _ (derivedPull_unit w J)
    (derivedPull_unit (𝟭 K') ((pullDiagram w R).mapCochainComplexPlus.obj J))).trans ?_
  refine Eq.trans ?_ (unit_paste _ _ _ _ _ _ _ (derivedPull_unit (𝟭 K) J)
    (derivedPull_unit w ((pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj J))).symm
  exact congrArg (· ≫ (lim : (K' ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
    ((pullDiagram w R).mapCochainComplexPlus.obj J)) c'

end Pull

section Restrict

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]
variable {K' : Type v} [Category.{u} K'] [EssentiallySmall.{u} K']

private theorem restrictLim_π (F : K ⥤ ModuleCat.{u} S) (k : K) :
    (restrictLim σ K).hom.app F ≫ limit.π (F ⋙ ModuleCat.restrictScalars.{u} σ) k =
      (ModuleCat.restrictScalars.{u} σ).map (limit.π F k) := by
  have := restrict_preservesLimits σ K
  exact preservesLimitIso_hom_π (ModuleCat.restrictScalars.{u} σ) F k

/-- Restriction of scalars of limits commutes with the restriction along a functor. -/
theorem restrictLim_pre (w : K' ⥤ K) (F : K ⥤ ModuleCat.{u} S) :
    (restrictLim σ K).hom.app F ≫ limit.pre (F ⋙ ModuleCat.restrictScalars.{u} σ) w =
      (ModuleCat.restrictScalars.{u} σ).map (limit.pre F w) ≫ (restrictLim σ K').hom.app (w ⋙ F) := by
  refine limit.hom_ext fun k => ?_
  have h₁ := congrArg ((restrictLim σ K).hom.app F ≫ ·)
    (limit.pre_π (F ⋙ ModuleCat.restrictScalars.{u} σ) w k)
  have h₂ := congrArg ((ModuleCat.restrictScalars.{u} σ).map (limit.pre F w) ≫ ·)
    (restrictLim_π σ (w ⋙ F) k)
  refine (Category.assoc _ _ _).trans (h₁.trans ((restrictLim_π σ F (w.obj k)).trans ?_))
  refine Eq.symm ((Category.assoc _ _ _).trans (h₂.trans ?_))
  exact ((ModuleCat.restrictScalars.{u} σ).map_comp _ _).symm.trans
    (congrArg (ModuleCat.restrictScalars.{u} σ).map (limit.pre_π F w k))

private theorem restrictLim_isIso (J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    IsIso (Plus.Q.map ((restrictLim σ K).hom.mapCochainComplexPlus.app J)) := by
  have h : IsIso ((restrictLim σ K).hom.mapCochainComplexPlus.app J).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
      (NatIso.isIso_app_of_isIso (restrictLim σ K).hom (J.obj.X n))
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h _ _ :
      QuasiIso ((restrictLim σ K).hom.mapCochainComplexPlus.app J).hom)

private theorem restrict_unit_isIso (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    IsIso ((lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
      ((restrictDiagram σ K).mapCochainComplexPlus.obj (injectiveModel L))) :=
  acyclicUnit lim _ fun n =>
    limit_restrict_acyclic R S σ K _ (injectiveModel_injective L n)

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
theorem derivedRestrict_pull (w : K' ⥤ K) (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)) :
    derivedRestrict σ L ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
        (derivedPull w L) =
      derivedPull w ((restrictDiagram σ K).mapCochainComplexPlus.obj L) ≫
        derivedRestrict σ ((pullDiagram w S).mapCochainComplexPlus.obj L) := by
  let U := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus
  let j := toInjectiveModel L
  let J := injectiveModel L
  have hj := isIso_Q_toInjectiveModel L
  have hw := isIso_exact (pullDiagram w S) j hj
  refine ext_paste ((derivedLimit R K).map (Plus.Q.map
      ((restrictDiagram σ K).mapCochainComplexPlus.map j))) _ _
    (U.map ((derivedLimit S K').map (Plus.Q.map ((pullDiagram w S).mapCochainComplexPlus.map j))))
    (Plus.Q.map ((restrictLim σ K).hom.mapCochainComplexPlus.app J) ≫
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
        ((restrictDiagram σ K).mapCochainComplexPlus.obj J))
    (@Functor.map_isIso _ _ _ _ _ _ U _ (isIso_limit_map _ hw))
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (restrictLim_isIso σ J) (restrict_unit_isIso σ L))
    (square_paste _ _ _ _ _ _ _ (derivedRestrict_naturality j)
      ((U.map_comp _ _).symm.trans
        ((congrArg U.map (derivedPull_naturality w j)).trans (U.map_comp _ _))))
    (square_paste _ _ _ _ _ _ _ (derivedPull_naturality w _)
      (derivedRestrict_naturality ((pullDiagram w S).mapCochainComplexPlus.map j))) ?_
  have c : (restrictLim σ K).hom.mapCochainComplexPlus.app J ≫
      (limitRestriction w).mapCochainComplexPlus.app
        ((restrictDiagram σ K).mapCochainComplexPlus.obj J) =
      (ModuleCat.restrictScalars.{u} σ).mapCochainComplexPlus.map
        ((limitRestriction w).mapCochainComplexPlus.app J) ≫
          (restrictLim σ K').hom.mapCochainComplexPlus.app
            ((pullDiagram w S).mapCochainComplexPlus.obj J) :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      restrictLim_pre σ w (J.obj.X n))
  have c' := map_square Plus.Q c
  exact pull_restrict_paste _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (derivedRestrict_unit σ J)
    ((U.map_comp _ _).symm.trans ((congrArg U.map (derivedPull_unit w J)).trans (U.map_comp _ _)))
    ((plusFactors (ModuleCat.restrictScalars.{u} σ)).inv.naturality
      ((limitRestriction w).mapCochainComplexPlus.app J)).symm
    (derivedRestrict_unit σ ((pullDiagram w S).mapCochainComplexPlus.obj J)) c'
    (derivedPull_unit w ((restrictDiagram σ K).mapCochainComplexPlus.obj J))

end Restrict

section Square

variable {R R' S S' : Type u} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
variable (σ : R →+* R') (φ : R →+* S) (ψ : R' →+* S') (τ : S →+* S')

/-- The comparison of the two composites of restriction of scalars along a commutative square of
rings, on bounded below derived categories. -/
@[expose] def squarePlus (e : ψ.comp σ = τ.comp φ) (Z : DerivedCategory.Plus (ModuleCat.{u} S')) :
    (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj
        ((ModuleCat.restrictScalars.{u} ψ).mapDerivedCategoryPlus.obj Z) ⟶
      (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryPlus.obj
        ((ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryPlus.obj Z) :=
  ObjectProperty.homMk ((exactSquare _ _ _ _ (restrictSquare σ φ ψ τ e)).app Z.obj)

private theorem squarePlus_naturality (e : ψ.comp σ = τ.comp φ)
    {Z Z' : DerivedCategory.Plus (ModuleCat.{u} S')} (z : Z ⟶ Z') :
    (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
        ((ModuleCat.restrictScalars.{u} ψ).mapDerivedCategoryPlus.map z) ≫ squarePlus σ φ ψ τ e Z' =
      squarePlus σ φ ψ τ e Z ≫ (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryPlus.map
        ((ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryPlus.map z) :=
  ObjectProperty.hom_ext _ ((exactSquare _ _ _ _ (restrictSquare σ φ ψ τ e)).naturality z.hom)

private theorem inverse_five {D : Type*} [Category* D] {a b c d x y : D} {s : a ⟶ x} (p : a ⟶ b)
    (q : b ⟶ c) (m : c ⟶ d) (r : d ⟶ y) (t : y ⟶ x) (q' : c ⟶ b) (p' : b ⟶ a)
    (h : s = p ≫ q ≫ m ≫ r ≫ t) (h₁ : q' ≫ q = 𝟙 c) (h₂ : p' ≫ p = 𝟙 b) :
    q' ≫ p' ≫ s = m ≫ r ≫ t := by
  rw [h, ← Category.assoc p', h₂, Category.id_comp, ← Category.assoc, h₁, Category.id_comp]

private theorem squarePlus_Q (e : ψ.comp σ = τ.comp φ) (Z : CochainComplex.Plus (ModuleCat.{u} S')) :
    (plusFactors (ModuleCat.restrictScalars.{u} σ)).inv.app
        ((ModuleCat.restrictScalars.{u} ψ).mapCochainComplexPlus.obj Z) ≫
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
        ((plusFactors (ModuleCat.restrictScalars.{u} ψ)).inv.app Z) ≫
          squarePlus σ φ ψ τ e (Plus.Q.obj Z) =
      Plus.Q.map ((restrictSquare σ φ ψ τ e).mapCochainComplexPlus.app Z) ≫
        (plusFactors (ModuleCat.restrictScalars.{u} φ)).inv.app
          ((ModuleCat.restrictScalars.{u} τ).mapCochainComplexPlus.obj Z) ≫
        (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryPlus.map
          ((plusFactors (ModuleCat.restrictScalars.{u} τ)).inv.app Z) := by
  apply ObjectProperty.hom_ext
  let Uσ := (ModuleCat.restrictScalars.{u} σ)
  let Uψ := (ModuleCat.restrictScalars.{u} ψ)
  exact inverse_five _ _ _ _ _ _ _ (exactSquare_Q _ _ _ _ (restrictSquare σ φ ψ τ e) Z.obj)
    (Uσ.mapDerivedCategoryFactors.inv_hom_id_app _)
    ((Uσ.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg Uσ.mapDerivedCategory.map
      (Uψ.mapDerivedCategoryFactors.inv_hom_id_app Z.obj)).trans (Uσ.mapDerivedCategory.map_id _)))

variable {K : Type v} [Category.{u} K] [EssentiallySmall.{u} K]

/-- The comparison of the two restrictions of scalars of a complex of diagrams. -/
@[expose] def diagramSquare (e : ψ.comp σ = τ.comp φ)
    (P : CochainComplex.Plus (K ⥤ ModuleCat.{u} S')) :
    (restrictDiagram σ K).mapCochainComplexPlus.obj
        ((restrictDiagram ψ K).mapCochainComplexPlus.obj P) ⟶
      (restrictDiagram φ K).mapCochainComplexPlus.obj
        ((restrictDiagram τ K).mapCochainComplexPlus.obj P) :=
  NatTrans.mapCochainComplexPlus (F₁ := restrictDiagram ψ K ⋙ restrictDiagram σ K)
    (F₂ := restrictDiagram τ K ⋙ restrictDiagram φ K)
    ((Functor.whiskeringRight K _ _).map (restrictSquare σ φ ψ τ e)) |>.app P

private theorem double_paste {D : Type*} [Category* D] {a b c d e f x y z : D} (r : a ⟶ b)
    (r' : b ⟶ c) (u : c ⟶ d) (ρ : d ⟶ e) (ρ' : e ⟶ f) (p : b ⟶ x) (v : x ⟶ e) (p' : a ⟶ y)
    (k : y ⟶ x) (i : y ⟶ z) (j : z ⟶ f) (h₁ : r' ≫ u ≫ ρ = p ≫ v) (h₂ : r ≫ p = p' ≫ k)
    (h₃ : k ≫ v ≫ ρ' = i ≫ j) : (r ≫ r' ≫ u) ≫ ρ ≫ ρ' = p' ≫ i ≫ j := by
  have h : (r ≫ r' ≫ u) ≫ ρ ≫ ρ' = (r ≫ r' ≫ u ≫ ρ) ≫ ρ' := by simp only [Category.assoc]
  rw [h, h₁, ← Category.assoc, h₂, Category.assoc, Category.assoc, h₃]

private theorem double_unit (J : CochainComplex.Plus (K ⥤ ModuleCat.{u} S')) :
    (Plus.Q.map ((ModuleCat.restrictScalars.{u} σ).mapCochainComplexPlus.map
        ((restrictLim ψ K).hom.mapCochainComplexPlus.app J)) ≫
      Plus.Q.map ((restrictLim σ K).hom.mapCochainComplexPlus.app
        ((restrictDiagram ψ K).mapCochainComplexPlus.obj J)) ≫
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
        ((restrictDiagram σ K).mapCochainComplexPlus.obj
          ((restrictDiagram ψ K).mapCochainComplexPlus.obj J))) ≫
      derivedRestrict σ ((restrictDiagram ψ K).mapCochainComplexPlus.obj J) ≫
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (derivedRestrict ψ J) =
      (plusFactors (ModuleCat.restrictScalars.{u} σ)).inv.app
          ((ModuleCat.restrictScalars.{u} ψ).mapCochainComplexPlus.obj
            ((lim : (K ⥤ ModuleCat.{u} S') ⥤ _).mapCochainComplexPlus.obj J)) ≫
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
          ((plusFactors (ModuleCat.restrictScalars.{u} ψ)).inv.app
            ((lim : (K ⥤ ModuleCat.{u} S') ⥤ _).mapCochainComplexPlus.obj J)) ≫
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
          ((ModuleCat.restrictScalars.{u} ψ).mapDerivedCategoryPlus.map
            ((lim : (K ⥤ ModuleCat.{u} S') ⥤ _).rightDerivedFunctorPlusUnit.app J)) := by
  let U := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus
  refine double_paste _ _ _ _ _ _ _ _ _ _ _
    (derivedRestrict_unit σ ((restrictDiagram ψ K).mapCochainComplexPlus.obj J))
    ((plusFactors (ModuleCat.restrictScalars.{u} σ)).inv.naturality
      ((restrictLim ψ K).hom.mapCochainComplexPlus.app J)) ?_
  refine (congrArg (U.map _ ≫ ·) (U.map_comp _ _).symm).trans ?_
  exact (U.map_comp _ _).symm.trans ((congrArg U.map (derivedRestrict_unit ψ J)).trans
    (U.map_comp _ _))

private theorem diagramSquare_naturality (e : ψ.comp σ = τ.comp φ)
    {P P' : CochainComplex.Plus (K ⥤ ModuleCat.{u} S')} (p : P ⟶ P') :
    (restrictDiagram σ K).mapCochainComplexPlus.map
        ((restrictDiagram ψ K).mapCochainComplexPlus.map p) ≫ diagramSquare σ φ ψ τ e P' =
      diagramSquare σ φ ψ τ e P ≫ (restrictDiagram φ K).mapCochainComplexPlus.map
        ((restrictDiagram τ K).mapCochainComplexPlus.map p) :=
  (NatTrans.mapCochainComplexPlus (F₁ := restrictDiagram ψ K ⋙ restrictDiagram σ K)
    (F₂ := restrictDiagram τ K ⋙ restrictDiagram φ K)
    ((Functor.whiskeringRight K _ _).map (restrictSquare σ φ ψ τ e))).naturality p

omit [EssentiallySmall.{u} K] in
private theorem diagramSquare_isIso (e : ψ.comp σ = τ.comp φ)
    (P : CochainComplex.Plus (K ⥤ ModuleCat.{u} S')) :
    IsIso (Plus.Q.map (diagramSquare σ φ ψ τ e P)) := by
  have h : IsIso (diagramSquare σ φ ψ τ e P).hom :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun k =>
        restrictSquare_isIso σ φ ψ τ e ((P.obj.X n).obj k)
  exact Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
    (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h _ _ : QuasiIso (diagramSquare σ φ ψ τ e P).hom)

private theorem limit_square_paste {D : Type*} [Category* D] {a b c d x y m n : D} (r : a ⟶ b)
    (r' : b ⟶ c) (s : c ⟶ d) (π : d ⟶ n) (t : a ⟶ x) (l : x ⟶ y) (l' : y ⟶ d) (π' : c ⟶ m)
    (s' : m ⟶ n) (p : b ⟶ m) (q : a ⟶ m) (p' : y ⟶ n) (q' : x ⟶ n) (h₁ : s ≫ π = π' ≫ s')
    (h₂ : r' ≫ π' = p) (h₃ : r ≫ p = q) (h₄ : l' ≫ π = p') (h₅ : l ≫ p' = q')
    (h₆ : q ≫ s' = t ≫ q') : (r ≫ r' ≫ s) ≫ π = (t ≫ l ≫ l') ≫ π := by
  simp only [Category.assoc, h₁, h₄, h₅]
  rw [← Category.assoc r', h₂, ← Category.assoc, h₃, h₆]

/-- Restriction of scalars of limits is compatible with a commutative square of rings. -/
theorem limit_square (e : ψ.comp σ = τ.comp φ) (F : K ⥤ ModuleCat.{u} S') :
    (ModuleCat.restrictScalars.{u} σ).map ((restrictLim ψ K).hom.app F) ≫
      (restrictLim σ K).hom.app (F ⋙ ModuleCat.restrictScalars.{u} ψ) ≫
        lim.map (Functor.whiskerLeft F (restrictSquare σ φ ψ τ e)) =
      (restrictSquare σ φ ψ τ e).app (limit F) ≫
        (ModuleCat.restrictScalars.{u} φ).map ((restrictLim τ K).hom.app F) ≫
          (restrictLim φ K).hom.app (F ⋙ ModuleCat.restrictScalars.{u} τ) := by
  refine limit.hom_ext fun k => ?_
  exact limit_square_paste _ _ _ _ _ _ _ _ _ _ _ _ _
    (limMap_π (Functor.whiskerLeft F (restrictSquare σ φ ψ τ e)) k)
    (restrictLim_π σ (F ⋙ ModuleCat.restrictScalars.{u} ψ) k)
    (((ModuleCat.restrictScalars.{u} σ).map_comp _ _).symm.trans
      (congrArg (ModuleCat.restrictScalars.{u} σ).map (restrictLim_π ψ F k)))
    (restrictLim_π φ (F ⋙ ModuleCat.restrictScalars.{u} τ) k)
    (((ModuleCat.restrictScalars.{u} φ).map_comp _ _).symm.trans
      (congrArg (ModuleCat.restrictScalars.{u} φ).map (restrictLim_π τ F k)))
    ((restrictSquare σ φ ψ τ e).naturality (limit.π F k))

private theorem double_acyclic (L : CochainComplex.Plus (K ⥤ ModuleCat.{u} S')) :
    IsIso ((lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
      ((restrictDiagram σ K).mapCochainComplexPlus.obj
        ((restrictDiagram ψ K).mapCochainComplexPlus.obj (injectiveModel L)))) :=
  acyclicUnit lim _ fun n =>
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic.prop_of_iso
      (Functor.isoWhiskerLeft ((injectiveModel L).obj.X n) (ModuleCat.restrictScalarsComp σ ψ))
      (limit_restrict_acyclic R S' (ψ.comp σ) K _ (injectiveModel_injective L n))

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
theorem derivedRestrict_square (e : ψ.comp σ = τ.comp φ)
    (P : CochainComplex.Plus (K ⥤ ModuleCat.{u} S')) :
    derivedRestrict σ ((restrictDiagram ψ K).mapCochainComplexPlus.obj P) ≫
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (derivedRestrict ψ P) ≫
        squarePlus σ φ ψ τ e ((derivedLimit S' K).obj (Plus.Q.obj P)) =
      (derivedLimit R K).map (Plus.Q.map (diagramSquare σ φ ψ τ e P)) ≫
        derivedRestrict φ ((restrictDiagram τ K).mapCochainComplexPlus.obj P) ≫
          (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryPlus.map (derivedRestrict τ P) := by
  let Uσ := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus
  let Uψ := (ModuleCat.restrictScalars.{u} ψ).mapDerivedCategoryPlus
  let Uφ := (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryPlus
  let Uτ := (ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryPlus
  let j := toInjectiveModel P
  let J := injectiveModel P
  have hj := isIso_Q_toInjectiveModel P
  let z := (derivedLimit S' K).map (Plus.Q.map j)
  have hz : IsIso z := isIso_limit_map _ hj
  have i₁ : IsIso (Plus.Q.map ((ModuleCat.restrictScalars.{u} σ).mapCochainComplexPlus.map
        ((restrictLim ψ K).hom.mapCochainComplexPlus.app J))) :=
    isIso_exact (ModuleCat.restrictScalars.{u} σ) _ (restrictLim_isIso ψ J)
  have i₂ := restrictLim_isIso σ ((restrictDiagram ψ K).mapCochainComplexPlus.obj J)
  have i₃ := double_acyclic σ ψ P
  have c := ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n =>
      limit_square σ φ ψ τ e (J.obj.X n)) |> (fun h :
    (ModuleCat.restrictScalars.{u} σ).mapCochainComplexPlus.map
        ((restrictLim ψ K).hom.mapCochainComplexPlus.app J) ≫
      (restrictLim σ K).hom.mapCochainComplexPlus.app
        ((restrictDiagram ψ K).mapCochainComplexPlus.obj J) ≫
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ _).mapCochainComplexPlus.map (diagramSquare σ φ ψ τ e J) =
    (restrictSquare σ φ ψ τ e).mapCochainComplexPlus.app
        ((lim : (K ⥤ ModuleCat.{u} S') ⥤ _).mapCochainComplexPlus.obj J) ≫
      (ModuleCat.restrictScalars.{u} φ).mapCochainComplexPlus.map
        ((restrictLim τ K).hom.mapCochainComplexPlus.app J) ≫
      (restrictLim φ K).hom.mapCochainComplexPlus.app
        ((restrictDiagram τ K).mapCochainComplexPlus.obj J) => h)
  have hf := square_paste₃ (derivedRestrict_naturality (ρ := σ)
    ((restrictDiagram ψ K).mapCochainComplexPlus.map j))
      (map_square Uσ (derivedRestrict_naturality (ρ := ψ) j)) (squarePlus_naturality σ φ ψ τ e z)
  have hg := square_paste₃ (map_square (derivedLimit R K) (map_square Plus.Q
    (diagramSquare_naturality σ φ ψ τ e j))) (derivedRestrict_naturality (ρ := φ)
      ((restrictDiagram τ K).mapCochainComplexPlus.map j))
        (map_square Uφ (derivedRestrict_naturality (ρ := τ) j))
  refine ext_paste _ _ _ _ _ (Functor.map_isIso Uφ (Uτ.map z)) (@IsIso.comp_isIso _ _ _ _ _ _ _ i₁
    (@IsIso.comp_isIso _ _ _ _ _ _ _ i₂ i₃)) hf hg ?_
  refine (left_paste _ _ _ _ _ _ _ _ _ _ _ (double_unit σ ψ J)
    (squarePlus_naturality σ φ ψ τ e _) (squarePlus_Q σ φ ψ τ e _)).trans (Eq.trans ?_
      (right_paste _ _ _ _ _ _ _ _ _ _ _ _
        ((lim : (K ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.naturality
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
theorem derivedChange_exchange (e : ψ.comp σ = τ.comp φ) (w : K' ⥤ K)
    {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)} {M : CochainComplex.Plus (K' ⥤ ModuleCat.{u} R')}
    {N : CochainComplex.Plus (K ⥤ ModuleCat.{u} S)} {P : CochainComplex.Plus (K' ⥤ ModuleCat.{u} S')}
    (s : (pullDiagram w R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ K').mapCochainComplexPlus.obj M)
    (p : (pullDiagram (𝟭 K') R').mapCochainComplexPlus.obj M ⟶
      (restrictDiagram ψ K').mapCochainComplexPlus.obj P)
    (q : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram φ K).mapCochainComplexPlus.obj N)
    (s' : (pullDiagram w S).mapCochainComplexPlus.obj N ⟶
      (restrictDiagram τ K').mapCochainComplexPlus.obj P)
    (h : ((pullDiagram (𝟭 K') R).mapCochainComplexPlus.map s ≫
        (restrictDiagram σ K').mapCochainComplexPlus.map p) ≫ diagramSquare σ φ ψ τ e P =
      (pullDiagram w R).mapCochainComplexPlus.map q ≫
        (restrictDiagram φ K').mapCochainComplexPlus.map s') :
    derivedChange s ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map (derivedChange p) ≫
        squarePlus σ φ ψ τ e ((derivedLimit S' K').obj (Plus.Q.obj P)) =
      derivedChange q ≫
        (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryPlus.map (derivedChange s') := by
  let Uσ := (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus
  let Uφ := (ModuleCat.restrictScalars.{u} φ).mapDerivedCategoryPlus
  have l := slide (derivedPull w L) ((derivedLimit R K').map (Plus.Q.map s)) (derivedRestrict σ M)
    (Uσ.map (derivedPull (𝟭 K') M)) (Uσ.map ((derivedLimit R' K').map (Plus.Q.map p))) _ _ _ _ _ _
    (derivedRestrict_pull σ (𝟭 K') M) (derivedPull_naturality (𝟭 K') s)
    (derivedRestrict_naturality (ρ := σ) p)
  have r := slide (derivedPull (𝟭 K) L) ((derivedLimit R K).map (Plus.Q.map q)) (derivedRestrict φ N)
    (Uφ.map (derivedPull w N)) (Uφ.map ((derivedLimit S K').map (Plus.Q.map s'))) _ _ _ _ _ _
    (derivedRestrict_pull φ w N) (derivedPull_naturality w q)
    (derivedRestrict_naturality (ρ := φ) s')
  have c := congrArg (fun z => (derivedLimit R K').map (Plus.Q.map z)) h
  have c' : ((derivedLimit R K').map (Plus.Q.map ((pullDiagram (𝟭 K') R).mapCochainComplexPlus.map s)) ≫
      (derivedLimit R K').map (Plus.Q.map ((restrictDiagram σ K').mapCochainComplexPlus.map p))) ≫
        (derivedLimit R K').map (Plus.Q.map (diagramSquare σ φ ψ τ e P)) =
      (derivedLimit R K').map (Plus.Q.map ((pullDiagram w R).mapCochainComplexPlus.map q)) ≫
        (derivedLimit R K').map (Plus.Q.map ((restrictDiagram φ K').mapCochainComplexPlus.map s')) :=
    (congrArg (· ≫ _) (map_comp₂ _ _ _ _)).trans ((map_comp₂ _ _ _ _).trans
      (c.trans (map_comp₂ _ _ _ _).symm))
  exact close_paste Uσ Uφ l r (derivedPull_exchange w L) c' (derivedRestrict_square σ φ ψ τ e P)

end Exchange

end Masullo.PartII.Chapter3.EtaleMixed
