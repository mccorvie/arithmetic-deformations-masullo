module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_BaseChange
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Lifting
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Rows
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Systems

/-!
# Perfectness of the special fibre over `D̂`

Complete, Part II, Theorem II.3.5.2.2, proof, pp. 188–189. Let `c = (U, V, a)` be a base chart.

* `rowComplex`: the complex `C_n = Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})` over `D_{c,n}`.
* `rowReduction`, `rowTransition`, `rowBaseChange`: the maps from the special fibre to `C_n`, the maps
  `C_q → C_r` for `r ≤ q`, and the maps for `c → c'`.
* `specialComplex_isPerfect`: if all `C_n` are perfect over `D_{c,n}` and `C_{n+1} ⊗ᴸ D_{c,n} → C_n` is an
  isomorphism for all `n`, then the special fibre is perfect over `D̂`, and its base change to `D_{c,n}`
  is `C_n`.
* `specialBaseChange_isIso`: under the same conditions for `c` and `c'`, and if
  `C_{c,1} ⊗ᴸ D_{c',1} → C_{c',1}` is an isomorphism, the base change map of the special fibres is an
  isomorphism.

The conditions on the complexes `C_n` are hypotheses. In the paper they come from the smooth and proper
schemes `Z_n` over `D_{c,n}`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 (Chart)
open scoped CategoryTheory.Prod

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The comparison of restrictions of scalars on bounded below derived categories is the one on all
complexes. -/
theorem scalarTriangle_eq {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (σ : R →+* S)
    (τ : S →+* T) (ρ : R →+* T) (h : τ.comp σ = ρ) (Z : DerivedCategory.Plus (ModuleCat.{u} T)) :
    ((scalarTriangle σ τ ρ h).app Z).hom = (restrictComp σ τ ρ h).hom.app Z.obj :=
  (scalarTriangle_hom σ τ ρ h Z).trans (derivedTriangle_eq σ τ ρ h Z.obj)

/-- Composites over two successive maps of rings, on bounded below and on all derived categories. -/
theorem isBaseChange_composite_iff {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T} (h : τ.comp σ = ρ)
    {X : DerivedCategory.Plus (ModuleCat.{u} R)} {Y : DerivedCategory.Plus (ModuleCat.{u} S)}
    {Z : DerivedCategory.Plus (ModuleCat.{u} T)}
    (φ : X ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj Y)
    (b : Y ⟶ (ModuleCat.restrictScalars.{u} τ).mapDerivedCategoryPlus.obj Z) :
    IsBaseChange ρ (φ ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map b ≫
        (scalarTriangle σ τ ρ h).app Z).hom ↔
      IsBaseChange ρ (φ.hom ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.map b.hom ≫
        (restrictComp σ τ ρ h).hom.app Z.obj) :=
  Iff.of_eq (congrArg (fun z => IsBaseChange ρ (φ.hom ≫
    (ModuleCat.restrictScalars.{u} σ).mapDerivedCategory.map b.hom ≫ z)) (scalarTriangle_eq σ τ ρ h Z))

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]

section Complexes

variable (C : Chart g) (a : SimplexCategory) (n : ℕ+)

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The complex
`C_n = Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})` in the derived category of
`D_{c,n}`-modules. -/
@[expose] def rowComplex : DerivedCategory.Plus (ModuleCat.{u} (levelRing C a n)) :=
  (Foundations.ChartSite.derivedLimit (levelRing C a n) (Chart (fibreStructure f C))).obj
    (DerivedCategory.Plus.Q.obj (rowTotalization f C a n))

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The map from the complex of the special fibre to `C_n`,
over `D̂ → D_{c,n}`. -/
@[expose] def rowReduction : specialComplex f C a ⟶
    (ModuleCat.restrictScalars.{u} (ringProjection f C a n).hom.toRingHom).mapDerivedCategoryPlus.obj
      (rowComplex f C a n) :=
  (toRow f C a n).derived

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The transition map `C_q → C_r` for `r ≤ q`, over
`D_{c,q} → D_{c,r}`. -/
@[expose] def rowTransition {q r : ℕ+} (h : r ≤ q) : rowComplex f C a q ⟶
    (ModuleCat.restrictScalars.{u} (levelMap C a h).hom.toRingHom).mapDerivedCategoryPlus.obj
      (rowComplex f C a r) :=
  (rowDown f C a h).derived

end Complexes

section Perfect

variable (C : Chart g) (a : SimplexCategory)

private theorem special_tower
    (h₁ : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f C a n).obj)
    (h₂ : ∀ n : ℕ, IsIso (scalarTranspose (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f C a (succ_le (Nat.le_succ n))).hom)) :
    StacksDraft.Perfect.IsPerfect (specialComplex f C a).obj ∧
      ∀ n : ℕ, IsIso (scalarTranspose (ringProjection f C a n.succPNat).hom.toRingHom
        (rowReduction f C a n.succPNat).hom) := by
  obtain ⟨hc⟩ := ringCone_isLimit f C a
  exact isPerfect_of_tower (K := Chart (fibreStructure f C)) (ringTower C a) (ringCone f C a) hc
    (ringTower_surjective C a) (ringTower_ker_isLocallyNilpotent C a)
    (L := specialTotalization f C a) (M := fun n => rowTotalization f C a n.succPNat)
    (rows_isTowerLimit C a) (fun n => h₁ n.succPNat) h₂

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "We apply Tag 0CQG". Suppose that every complex
`C_n` is perfect over `D_{c,n}` and that the maps `C_{n+1} ⊗ᴸ D_{c,n} → C_n` are isomorphisms. Then the
complex of the special fibre is perfect over `D̂`. The index `n ≥ 0` in the second condition stands for
the order `n + 1`. -/
theorem specialComplex_isPerfect
    (h₁ : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f C a n).obj)
    (h₂ : ∀ n : ℕ, IsIso (scalarTranspose (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f C a (succ_le (Nat.le_succ n))).hom)) :
    StacksDraft.Perfect.IsPerfect (specialComplex f C a).obj :=
  (special_tower f C a h₁ h₂).1

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Under the conditions of `specialComplex_isPerfect`
the map from the special fibre to `C_n` is a base change along `D̂ → D_{c,n}`, for every `n`. -/
theorem rowReduction_isIso
    (h₁ : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f C a n).obj)
    (h₂ : ∀ n : ℕ, IsIso (scalarTranspose (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f C a (succ_le (Nat.le_succ n))).hom)) (n : ℕ+) :
    IsIso (scalarTranspose (ringProjection f C a n).hom.toRingHom (rowReduction f C a n).hom) := by
  have h := (special_tower f C a h₁ h₂).2 n.natPred
  rwa [PNat.succPNat_natPred] at h

/-- The projections `D̂ → D_{c,n}` are surjective. -/
theorem ringProjection_surjective (n : ℕ+) :
    Function.Surjective (ringProjection f C a n).hom.toRingHom := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx, _⟩ := specialRing_elements f C a (fun _ => Ideal.Quotient.mk _ y)
    fun h => levelMap_mk C a h y
  exact ⟨x, hx n⟩

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The kernel of `D̂ → D_{c,n}` lies in the Jacobson
radical. At every order the elements of the kernel are nilpotent. -/
theorem ringProjection_ker_le (n : ℕ+) : RingHom.ker (ringProjection f C a n).hom.toRingHom ≤
    (⊥ : Ideal (specialRing f C a)).jacobson := by
  intro x hx
  have hx : (ringProjection f C a n).hom x = 0 := hx
  obtain ⟨hc⟩ := ringCone_isLimit f C a
  rw [Ideal.jacobson_bot]
  refine Ring.mem_jacobson_iff.mpr fun y => ?_
  refine (CommRingCat.Limits.isUnit_iff_forall_isUnit (ringTower C a) hc _).mpr fun j => ?_
  let m := j.unop.succPNat
  have hm : IsNilpotent ((ringProjection f C a m).hom x) := by
    rcases le_total n m with h | h
    · exact ⟨m, levelMap_ker_pow_eq_zero C a h ((ConcreteCategory.congr_hom
        (ringProjection_map f C a h) x).trans hx)⟩
    · have e : (ringProjection f C a m).hom x = 0 :=
        (ConcreteCategory.congr_hom (ringProjection_map f C a h) x).symm.trans
          ((congrArg (levelMap C a h).hom hx).trans (map_zero _))
      exact e.symm ▸ IsNilpotent.zero
  have h₁ : (ringProjection f C a m).hom (x * y + 1) =
      (ringProjection f C a m).hom x * (ringProjection f C a m).hom y + 1 := by
    rw [map_add, map_mul, map_one]
  have h₂ : IsUnit ((ringProjection f C a m).hom (x * y + 1)) :=
    h₁ ▸ ((Commute.all _ _).isNilpotent_mul_right hm).isUnit_add_one
  exact h₂

end Perfect

section Change

variable {C D : Chart g} {a a' : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ a') (n : ℕ+)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the complexes `C_n` for `c → c'`, over
`D_{c,n} → D_{c',n}`. -/
@[expose] def rowBaseChange : rowComplex f C a n ⟶
    (ModuleCat.restrictScalars.{u} (levelChange t θ n).hom.toRingHom).mapDerivedCategoryPlus.obj
      (rowComplex f D a' n) :=
  (rowChange f t θ n).derived

/-- The map `D̂_c → D_{c',n}`. -/
@[expose] def projectionChange : specialRing f C a →+* levelRing D a' n :=
  (specialBaseMap f t θ ≫ ringProjection f D a' n).hom.toRingHom

/-- The map `D̂_c → D_{c',n}` through `D̂_{c'}`. -/
theorem projectionChange_right : (ringProjection f D a' n).hom.toRingHom.comp
    (specialBaseMap f t θ).hom.toRingHom = projectionChange f t θ n := by rfl

/-- The map `D̂_c → D_{c',n}` through `D_{c,n}`. -/
theorem projectionChange_left : (levelChange t θ n).hom.toRingHom.comp
    (ringProjection f C a n).hom.toRingHom = projectionChange f t θ n :=
  congrArg (fun z : specialRing f C a ⟶ levelRing D a' n => z.hom.toRingHom)
    (ringProjection_change f t θ n).symm

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The maps from the special fibre to the complexes `C_n` are
natural in `c`. -/
theorem rowReduction_change :
    specialBaseChange f t θ ≫
        (ModuleCat.restrictScalars.{u} (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (rowReduction f D a' n) ≫
        (scalarTriangle _ _ _ (projectionChange_right f t θ n)).app (rowComplex f D a' n) =
      rowReduction f C a n ≫
        (ModuleCat.restrictScalars.{u} (ringProjection f C a n).hom.toRingHom
          ).mapDerivedCategoryPlus.map (rowBaseChange f t θ n) ≫
        (scalarTriangle _ _ _ (projectionChange_left f t θ n)).app (rowComplex f D a' n) := by
  have h₁ := derived_comp ((specialSystem g f).baseChangeData t θ) (toRow f D a' n)
    (toRowChange f t θ n) (Functor.leftUnitor (transport f t)).hom rfl fun i =>
      ((congrArg (· ≫ (toRowChange f t θ n).map.app i)
        (((specialSystem g f).levels C a).map_id _)).trans (Category.id_comp _)).symm
  have h₂ := derived_comp (toRow f C a n) (rowChange f t θ n) (toRowChange f t θ n)
    (Functor.rightUnitor (transport f t)).hom (ringProjection_change f t θ n).symm fun i =>
      (toRow_change f t θ n i).trans ((congrArg (· ≫ (toRowChange f t θ n).map.app i)
        (((specialSystem g f).levels C a).map_id _)).trans (Category.id_comp _)).symm
  exact h₁.trans h₂.symm

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Suppose that for `c` and for `c'` all complexes `C_n`
are perfect and the maps `C_{n+1} ⊗ᴸ D_n → C_n` are isomorphisms. If the base change map
`C_{c,1} ⊗ᴸ D_{c',1} → C_{c',1}` is an isomorphism at the order one, where `D_{c',1} = R'`, then the base
change map of the special fibres over `D̂_c → D̂_{c'}` is an isomorphism. -/
theorem specialBaseChange_isIso
    (h₁ : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f C a n).obj)
    (h₂ : ∀ n : ℕ, IsIso (scalarTranspose (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f C a (succ_le (Nat.le_succ n))).hom))
    (h₁' : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f D a' n).obj)
    (h₂' : ∀ n : ℕ, IsIso (scalarTranspose (levelMap D a' (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f D a' (succ_le (Nat.le_succ n))).hom))
    (h₃ : IsIso (scalarTranspose (levelChange t θ 1).hom.toRingHom (rowBaseChange f t θ 1).hom)) :
    IsIso (scalarTranspose (specialBaseMap f t θ).hom.toRingHom (specialBaseChange f t θ).hom) := by
  have hC := (isBaseChange_iff _).mpr (rowReduction_isIso f C a h₁ h₂ 1)
  have hD := (isBaseChange_iff _).mpr (rowReduction_isIso f D a' h₁' h₂' 1)
  have hB := (isBaseChange_iff _).mpr h₃
  have e := congrArg (fun z => IsBaseChange (projectionChange f t θ 1) z.hom)
    (rowReduction_change f t θ 1)
  refine (isBaseChange_iff _).mp (isBaseChange_of_composite (ringProjection_surjective f D a' 1)
    (ringProjection_ker_le f D a' 1) (projectionChange_right f t θ 1)
    (specialComplex_isPerfect f C a h₁ h₂) (specialComplex_isPerfect f D a' h₁' h₂') _ hD ?_)
  refine (isBaseChange_composite_iff _ _ _).mp (e.mpr ((isBaseChange_composite_iff _ _ _).mpr ?_))
  exact (hC.comp_iff (projectionChange_left f t θ 1) _).mp hB

end Change

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
