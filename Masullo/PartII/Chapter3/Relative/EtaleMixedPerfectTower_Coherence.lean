module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_BaseChange
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Systems
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsRingIso
import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Tower

/-!
# Coherence of restriction of scalars on derived categories

Complete, Part II, Theorem II.3.5.2.2, p. 188. The identity and composition laws for the base change maps
of the complexes `K_c` compare maps over different composites of maps of rings. On modules all
comparisons are the identity on elements. This file proves the same relations on derived categories.

* `restrictComp_assoc`: the comparisons for three successive maps of rings.
* `exactSquare_restrictComp`: the comparison for a commutative square of rings.
* `restrictId`, `restrictComp_id_right`, `restrictComp_id_left`: restriction along the identity.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open CategoryTheory

universe u

attribute [local instance] HasDerivedCategory.standard

local notation:max "res" σ:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)
local notation:max "resc" σ:max => Functor.mapHomologicalComplex (ModuleCat.restrictScalars σ)
  (ComplexShape.up ℤ)
local notation:max "fac" σ:max => Functor.mapDerivedCategoryFactors (ModuleCat.restrictScalars σ)

section Paste

variable {D E : Type*} [Category* D] [Category* E]

private theorem assoc_paste (U : D ⥤ E) {a b c d e : D} {x y z w v t p : E} {i : a ⟶ b} {j : b ⟶ c}
    {k : c ⟶ d} {l : d ⟶ e} {l' : e ⟶ d} {m : U.obj d ⟶ x} {m' : U.obj c ⟶ y} {k' : y ⟶ x}
    {n : x ⟶ z} {o : z ⟶ w} {T : U.obj a ⟶ v} {i' : v ⟶ t} {T' : U.obj b ⟶ t} {o' : y ⟶ p}
    {s : p ⟶ t} {s' : t ⟶ p} {n' : p ⟶ z}
    (h₁ : l ≫ l' = 𝟙 _) (h₂ : U.map k ≫ m = m' ≫ k') (h₃ : T ≫ i' = U.map i ≫ T')
    (h₄ : T' = U.map j ≫ m' ≫ o' ≫ s) (h₅ : s ≫ s' = 𝟙 _) (h₆ : k' ≫ n = o' ≫ n') :
    U.map (i ≫ j ≫ k ≫ l) ≫ U.map l' ≫ m ≫ n ≫ o = T ≫ i' ≫ s' ≫ n' ≫ o := by
  have e₁ : U.map (i ≫ j ≫ k ≫ l) ≫ U.map l' = U.map i ≫ U.map j ≫ U.map k := by
    rw [← U.map_comp, Category.assoc, Category.assoc, Category.assoc, h₁, Category.comp_id, U.map_comp,
      U.map_comp]
  rw [← Category.assoc (U.map _), e₁, ← Category.assoc T, h₃, h₄]
  simp only [Category.assoc]
  rw [← Category.assoc s, h₅, Category.id_comp, ← Category.assoc (U.map k), h₂, Category.assoc,
    ← Category.assoc k', h₆, Category.assoc]

private theorem square_paste (V : D ⥤ E) {a b c d z w : E} {y x : D} {i : a ⟶ b} {j : b ⟶ c}
    {k : c ⟶ d} {l : d ⟶ V.obj y} {m : y ⟶ x} {m' : x ⟶ y} {l' : V.obj y ⟶ d} {n : d ⟶ z} {o : z ⟶ w}
    {n' : c ⟶ z} (h₁ : m ≫ m' = 𝟙 _) (h₂ : l ≫ l' = 𝟙 _) (h₃ : k ≫ n = n') :
    (i ≫ j ≫ k ≫ l ≫ V.map m) ≫ V.map m' ≫ l' ≫ n ≫ o = i ≫ j ≫ n' ≫ o := by
  have e₁ : V.map m ≫ V.map m' = 𝟙 _ := by rw [← V.map_comp, h₁, V.map_id]
  simp only [Category.assoc]
  rw [← Category.assoc (V.map m), e₁, Category.id_comp, ← Category.assoc l, h₂, Category.id_comp,
    ← Category.assoc k, h₃]

end Paste

section Comp

variable {R S T W : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing W]

/-- On complexes the map `restrictComp` is the identity in every degree. -/
theorem restrictComp_Q (σ : R →+* S) (τ : S →+* T) (ρ : R →+* T) (h : τ.comp σ = ρ)
    (K : CochainComplex (ModuleCat.{u} T) ℤ) :
    (restrictComp σ τ ρ h).hom.app (DerivedCategory.Q.obj K) =
      (res σ).map ((fac τ).hom.app K) ≫ (fac σ).hom.app ((resc τ).obj K) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (restrictTriangle σ τ ρ h) (.up ℤ)).app K) ≫
        (fac ρ).inv.app K :=
  (derivedTriangle_eq σ τ ρ h _).symm.trans (derivedTriangle_Q σ τ ρ h K)

/-- The comparisons of restrictions of scalars for three successive maps of rings `σ`, `τ`, `υ` agree. -/
theorem restrictComp_assoc (σ : R →+* S) (τ : S →+* T) (υ : T →+* W) (ρ : R →+* T) (π : S →+* W)
    (ω : R →+* W) (h₁ : τ.comp σ = ρ) (h₂ : υ.comp τ = π) (h₃ : π.comp σ = ω) (h₄ : υ.comp ρ = ω)
    (Z : DerivedCategory (ModuleCat.{u} W)) :
    (res σ).map ((restrictComp τ υ π h₂).hom.app Z) ≫ (restrictComp σ π ω h₃).hom.app Z =
      (restrictComp σ τ ρ h₁).hom.app ((res υ).obj Z) ≫ (restrictComp ρ υ ω h₄).hom.app Z := by
  let L := Functor.whiskerRight (restrictComp τ υ π h₂).hom (res σ) ≫ (restrictComp σ π ω h₃).hom
  let M := Functor.whiskerLeft (res υ) (restrictComp σ τ ρ h₁).hom ≫ (restrictComp ρ υ ω h₄).hom
  suffices e : L = M from NatTrans.congr_app e Z
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} W) (.up ℤ)) fun K => ?_
  refine (congrArg₂ (· ≫ ·) (congrArg (res σ).map (restrictComp_Q τ υ π h₂ K))
    (restrictComp_Q σ π ω h₃ K)).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (restrictComp_Q ρ υ ω h₄ K)).symm)
  refine assoc_paste (res σ) ((fac π).inv_hom_id_app K) ((fac σ).hom.naturality _)
    ((restrictComp σ τ ρ h₁).hom.naturality ((fac υ).hom.app K)).symm
    (restrictComp_Q σ τ ρ h₁ ((resc υ).obj K)) ((fac ρ).inv_hom_id_app _) ?_
  refine (DerivedCategory.Q.map_comp _ _).symm.trans (Eq.trans ?_ (DerivedCategory.Q.map_comp _ _))
  exact congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun n => rfl)

/-- For a commutative square of rings with diagonal `ρ`, the comparison of the two composites of
restrictions of scalars is the one through the restriction along `ρ`. -/
theorem exactSquare_restrictComp (σ : R →+* S) (φ : R →+* T) (ψ : S →+* W) (τ : T →+* W) (ρ : R →+* W)
    (e : ψ.comp σ = τ.comp φ) (h : ψ.comp σ = ρ) (h' : τ.comp φ = ρ)
    (Z : DerivedCategory (ModuleCat.{u} W)) :
    (exactSquare _ _ _ _ (restrictSquare σ φ ψ τ e)).app Z ≫ (restrictComp φ τ ρ h').hom.app Z =
      (restrictComp σ ψ ρ h).hom.app Z := by
  refine NatTrans.congr_app (α := exactSquare _ _ _ _ (restrictSquare σ φ ψ τ e) ≫
    (restrictComp φ τ ρ h').hom) (Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} W) (.up ℤ)) fun K => ?_) Z
  refine (congrArg₂ (· ≫ ·) (exactSquare_Q _ _ _ _ (restrictSquare σ φ ψ τ e) K)
    (restrictComp_Q φ τ ρ h' K)).trans (Eq.trans ?_ (restrictComp_Q σ ψ ρ h K).symm)
  refine square_paste (res φ) ((fac τ).inv_hom_id_app K) ((fac φ).inv_hom_id_app _) ?_
  exact (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map
    (HomologicalComplex.hom_ext _ _ fun n => rfl))

end Comp

section Id

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Restriction of scalars along the identity is the identity. -/
@[expose] def restrictId (ε : R →+* R) (h : ε = RingHom.id R) :
    (ModuleCat.restrictScalars.{u} ε).mapDerivedCategory ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  StacksDraft.DerivedRingIso.restrictScalarsIdDerivedIso ε h

private theorem id_Q (ε : R →+* R) (h : ε = RingHom.id R) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (restrictId ε h).hom.app (DerivedCategory.Q.obj K) = (fac ε).hom.app K ≫
      DerivedCategory.Q.map (StacksDraft.DerivedRingIso.restrictScalarsIdComplexApp.{u} ε h K) :=
  StacksDraft.DerivedRingIso.restrictScalarsIdDerivedIso_hom_app_Q ε h K

private theorem right_paste {D E : Type*} [Category* D] [Category* E] (U : D ⥤ E) {a b c : D} {x y : E}
    {i : a ⟶ b} {j : b ⟶ c} {m : U.obj b ⟶ x} {m' : U.obj c ⟶ y} {k : x ⟶ y} {m'' : y ⟶ U.obj c}
    (h₁ : U.map j ≫ m' = m ≫ k) (h₂ : m' ≫ m'' = 𝟙 _) :
    U.map i ≫ m ≫ k ≫ m'' = U.map (i ≫ j) := by
  rw [← Category.assoc m, ← h₁, Category.assoc, h₂, Category.comp_id, U.map_comp]

private theorem left_paste {D : Type*} [Category* D] {a b c d e : D} {i : a ⟶ b} {j : b ⟶ c} {k : c ⟶ d}
    {l : d ⟶ e} {T : a ⟶ e} {T' : b ⟶ d} {l' : e ⟶ d} (h₁ : i ≫ T' = T ≫ l') (h₂ : T' = j ≫ k)
    (h₃ : l' ≫ l = 𝟙 _) : i ≫ j ≫ k ≫ l = T := by
  rw [← Category.assoc j, ← h₂, ← Category.assoc, h₁, Category.assoc, h₃, Category.comp_id]

/-- The comparison for `σ` and the identity of the target. -/
theorem restrictComp_id_right (σ : R →+* S) {ε : S →+* S} (h : ε = RingHom.id S) (h' : ε.comp σ = σ)
    (Z : DerivedCategory (ModuleCat.{u} S)) : (restrictComp σ ε σ h').hom.app Z =
      (res σ).map ((restrictId ε h).hom.app Z) := by
  refine NatTrans.congr_app (β := Functor.whiskerRight (restrictId ε h).hom (res σ))
    (Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (.up ℤ)) fun K => ?_) Z
  refine (restrictComp_Q σ ε σ h' K).trans (Eq.trans ?_ (congrArg (res σ).map (id_Q ε h K)).symm)
  refine right_paste (res σ) (((fac σ).hom.naturality _).trans (congrArg (_ ≫ ·)
    (congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun n => rfl))))
      ((fac σ).hom_inv_id_app K)

/-- The comparison for the identity of the source and `σ`. -/
theorem restrictComp_id_left (σ : R →+* S) {ε : R →+* R} (h : ε = RingHom.id R) (h' : σ.comp ε = σ)
    (Z : DerivedCategory (ModuleCat.{u} S)) : (restrictComp ε σ σ h').hom.app Z =
      (restrictId ε h).hom.app ((res σ).obj Z) := by
  refine NatTrans.congr_app (β := Functor.whiskerLeft (res σ) (restrictId ε h).hom)
    (Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (.up ℤ)) fun K => ?_) Z
  refine (restrictComp_Q ε σ σ h' K).trans ?_
  exact left_paste ((restrictId ε h).hom.naturality ((fac σ).hom.app K))
    ((id_Q ε h ((resc σ).obj K)).trans (congrArg (_ ≫ ·) (congrArg DerivedCategory.Q.map
      (HomologicalComplex.hom_ext _ _ fun n => rfl)))) ((fac σ).hom_inv_id_app K)

/-- Restriction along the identity on bounded below and on all derived categories. -/
theorem scalarCounit_eq (ε : R →+* R) (h : ε = RingHom.id R) (Z : DerivedCategory.Plus (ModuleCat.{u} R)) :
    ((scalarCounit ε h).app Z).hom = (restrictId ε h).hom.app Z.obj := by
  have h' : ε.comp ε = ε := by rw [h, RingHom.id_comp]
  have e₁ := congrArg (fun z => z.hom) (scalarTriangle_counit_right ε h h' Z)
  have e₂ := (scalarTriangle_hom ε ε ε h' Z).trans ((derivedTriangle_eq ε ε ε h' Z.obj).trans
    (restrictComp_id_right ε h h' Z.obj))
  have : (res ε).Faithful := Functor.Faithful.of_iso (restrictId ε h).symm
  exact (res ε).map_injective (e₁.symm.trans e₂)

end Id

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
