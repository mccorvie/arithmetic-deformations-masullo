module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Naturality
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Project
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Rows

/-!
# The special fibre as a derived limit over the order of the base

Complete, Part II, proof of Theorem II.3.5.2.2, p. 189 (TeX 15640–15665). Let `(D, J)` and `(L, H)` be the
divided power envelopes of the special fibre of a base chart and of a mixed chart. The map
`reductionComparison` has the target `Rlim_{(W,Q)} Tot_b lim_r L/(r! H^{[r]})`. This file writes that target
by the two independent orders and applies the derived limit over the order `n` of the base last:

`C_{H_A,c}(X/Y) ⊗ᴸ_A A₀ ≃ Rlim_n (Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]}))`.

* `rowSystem`: the system with the rings `D/(n! J^{[n]})` and `lim_k L/(n! J^{[n]} L + k! H^{[k]})`.
* `rowProjection`: the projection to `specialSystem` at `k = n`. It is not an isomorphism at a fixed order.
  It induces an isomorphism of complexes (`rowProjection_isIso`), since the diagonal is cofinal for all
  charts `(W, Q)` and all degrees `b`.
* `rowTower`: the tower `n ↦ Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})`.
* `specialOrders`, `specialOrders_isIso`, `specialOrders_baseChange`: the isomorphism of `specialComplex`
  with the derived limit over `n` of `rowTower`, natural in `c = (U, V, a)`.
* `orderComparison`, `orderComparison_isIso`, `orderComparison_baseChange`: the composite with
  `reductionComparison`. No statement is made about the reduction at a fixed order of `C_{H_A,c}(X/Y)`.

The identification of the terms of `rowTower` with crystalline cohomology is not part of this file.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal SpecialTower
open scoped CategoryTheory.Prod

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}

/-! ### The system of rows -/

section System

variable (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : X ⟶ Y) [Smooth g] [Smooth f]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The system of levels with the rings `D/(n! J^{[n]})`
of the base charts and `lim_k L/(n! J^{[n]} L + k! H^{[k]})` of the mixed charts. -/
@[expose] def rowSystem : LevelSystem g f where
  base := (specialSystem g f).base
  total := rows (pairLevels g f)
  str := rowsLift (B := Functor.prod (baseIndex g f) (𝟭 _) ⋙ (specialSystem g f).base)
    (pairStructure g f)

/-- At every pair of orders the structure map of `rowSystem` is the map
`D/(n! J^{[n]}) → L/(n! J^{[n]} L + k! H^{[k]})`. -/
theorem rowSystem_str (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (n k : ℕ+ᵒᵈ) :
    (rowSystem g f).str.app (i, n) ≫ rowsProj (pairLevels g f) i n k =
      (pairStructure g f).app ((pairing _).obj ((i, n), k)) :=
  rowsLift_proj (B := Functor.prod (baseIndex g f) (𝟭 _) ⋙ (specialSystem g f).base)
    (pairStructure g f) (i, n) k

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The transition maps of `rowSystem` in the order `n`
are surjective. -/
theorem rowSystem_surjective : (rowSystem g f).SurjectiveLevels :=
  fun i r => rows_surjective i (homOfLE (PNat.lt_add_right r 1).le)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The transition maps of `specialSystem` are
surjective. -/
theorem specialSystem_surjective : (specialSystem g f).SurjectiveLevels :=
  fun i _ => specialLevels_surjective (mixedSmooth g f) i _

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection of the rows to the diagonal `n = k`, as
a map of systems. It is the identity on the rings of the base charts. -/
@[expose] def rowProjection : LevelSystem.Hom (rowSystem g f) (specialSystem g f) where
  base := 𝟙 _
  total := rowsDiagonal (pairLevels g f) ≫ (pairDiagonal g f).hom
  w i := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (pairDiagonal g f).hom.app i)
    (rowSystem_str g f i.1 i.2 i.2)).trans ((pairDiagonal_structure i).trans (Category.id_comp _).symm))

private theorem ReducesFamilies.iso {P P' P'' : ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A} {t : P ⟶ P'}
    (h : ReducesFamilies 0 t) (e : P' ≅ P'') : ReducesFamilies 0 (t ≫ e.hom) where
  lift y hy := by
    obtain ⟨x, hx, hxy⟩ := h.lift (fun r => (e.inv.app r).hom (y r)) fun r r' s =>
      (ConcreteCategory.congr_hom (e.inv.naturality s) (y r)).symm.trans
        (congrArg (e.inv.app r').hom (hy s))
    exact ⟨x, hx, fun r => (congrArg (e.hom.app r).hom (hxy r)).trans
      (ConcreteCategory.congr_hom (e.inv_hom_id_app r) (y r))⟩
  zero _ := map_zero _
  kernel x hx h₀ := h.kernel x hx fun r =>
    (ConcreteCategory.congr_hom (e.hom_inv_id_app r) ((t.app r).hom (x r))).symm.trans
      ((congrArg (e.inv.app r).hom (h₀ r)).trans (map_zero _))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The diagonal `n = k` is cofinal": on families which
are compatible in the order the projection of the rows to the diagonal is bijective, for every mixed
chart and all simplicial degrees. -/
theorem rowProjection_families (i : (MixedChart g f × SimplexCategory) × SimplexCategory) :
    ReducesFamilies 0 ((Functor.curry.map (rowProjection g f).total).app i) :=
  ReducesFamilies.iso (rowsDiagonal_families (pairLevels g f) i)
    ((Functor.curry.mapIso (pairDiagonal g f)).app i)

variable {g} (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection of the rows to the diagonal induces an
isomorphism `Rlim_{(W,Q)} Tot_b lim_n lim_k → Rlim_{(W,Q)} Tot_b lim_r`. -/
theorem rowProjection_isIso : IsIso ((rowProjection g f).derived C a) :=
  (rowProjection g f).derived_isIso C a (rowProjection_families g f)

/-- The projection of the rows is the identity on the ring `D̂` of the base chart. -/
theorem rowProjection_ring : (rowProjection g f).ring C a = 𝟙 (specialRing f C a) := by
  refine limit.hom_ext fun r => ?_
  exact ((rowProjection g f).ring_proj C a r).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The ring homomorphism of the projection of the rows is the identity of `D̂`. -/
theorem rowProjection_ringHom : ((rowProjection g f).ring C a).hom.toRingHom =
    RingHom.id (specialRing f C a) :=
  congrArg (fun z : specialRing f C a ⟶ specialRing f C a => z.hom.toRingHom)
    (rowProjection_ring f C a)

end System

/-! ### The special complex as a derived limit over the order of the base -/

section Complex

variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
variable (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The complex
`Rlim_{(W,Q)} Tot_b lim_n lim_k L/(n! J^{[n]} L + k! H^{[k]})` over `D̂`. -/
@[expose] def rowComplex : DerivedCategory.Plus (ModuleCat.{u} (specialRing f C a)) :=
  (rowSystem g f).complex C a

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The tower
`n ↦ Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})` over `D̂`. -/
@[expose] def rowTower : DerivedCategory.Plus (ℕ+ᵒᵈ ⥤ ModuleCat.{u} (specialRing f C a)) :=
  (rowSystem g f).tower C a

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from the iterated limit over `k` and `n` to the
limit over the diagonal, on complexes over `D̂`. -/
@[expose] def rowCompare : rowComplex f C a ⟶ specialComplex f C a :=
  (rowProjection g f).derived C a ≫
    (scalarCounit _ (rowProjection_ringHom f C a)).app (specialComplex f C a)

/-- The map `rowCompare` is an isomorphism. -/
theorem rowCompare_isIso : IsIso (rowCompare f C a) :=
  IsIso.comp_isIso' (rowProjection_isIso f C a) (scalarCounit_isIso _ _)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from the iterated limit to the
derived limit over `n` of the rows. -/
@[expose] def rowOrders : rowComplex f C a ⟶
    (derivedOrders (specialRing f C a)).obj (rowTower f C a) :=
  (rowSystem g f).complexCompare C a

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "So the limits in that order are also derived
limits." -/
theorem rowOrders_isIso : IsIso (rowOrders f C a) :=
  (rowSystem g f).complexCompare_isIso (rowSystem_surjective g f) C a

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map
`Rlim_{(W,Q)} Tot_b lim_r L/(r! H^{[r]}) → Rlim_n Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})`. -/
@[expose] def specialOrders : specialComplex f C a ⟶
    (derivedOrders (specialRing f C a)).obj (rowTower f C a) :=
  haveI := rowCompare_isIso f C a
  inv (rowCompare f C a) ≫ rowOrders f C a

/-- The map `specialOrders` is determined by the projection to the diagonal and the map to the derived
limit. -/
theorem rowCompare_specialOrders : rowCompare f C a ≫ specialOrders f C a = rowOrders f C a :=
  haveI := rowCompare_isIso f C a
  IsIso.hom_inv_id_assoc _ _

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The complex of the special fibre is the derived limit
over the order `n` of the base of the complexes with the completed rings
`lim_k L/(n! J^{[n]} L + k! H^{[k]})`. -/
theorem specialOrders_isIso : IsIso (specialOrders f C a) :=
  haveI := rowCompare_isIso f C a
  IsIso.comp_isIso' inferInstance (rowOrders_isIso f C a)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The projection of the towers to the diagonal
becomes an isomorphism after the derived limit over the order. -/
theorem rowProjection_towerMap_isIso : IsIso
    ((derivedOrders (specialRing f C a)).map ((rowProjection g f).towerMap C a) ≫
      (ordersRestrict ((rowProjection g f).ring C a).hom.toRingHom).app
        ((specialSystem g f).tower C a)) := by
  have h := (rowProjection g f).derived_complexCompare C a
  have h₁ := (specialSystem g f).complexCompare_isIso (specialSystem_surjective g f) C a
  have h₂ := rowOrders_isIso f C a
  have h₃ : IsIso ((rowProjection g f).derived C a ≫ (ModuleCat.restrictScalars.{u}
      ((rowProjection g f).ring C a).hom.toRingHom).mapDerivedCategoryPlus.map
        ((specialSystem g f).complexCompare C a)) :=
    IsIso.comp_isIso' (rowProjection_isIso f C a) (Functor.map_isIso _ _)
  have h₄ := (congrArg (fun z => IsIso z) h).mp h₃
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₂ h₄

end Complex

/-! ### Naturality in the base chart -/

section Square

variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {S S' : LevelSystem g f}
variable {C D : Chart g} {a a' : SimplexCategory}

private theorem change_source (φ : LevelSystem.Hom S S') (t : C ⟶ D) (θ : a ⟶ a')
    (i : (Chart (fibreStructure f D) × SimplexCategory) × ℕ+ᵒᵈ) :
    (φ.change C a).map.app (((transport f t).obj i.1.1, i.1.2), i.2) ≫
        (S'.baseChangeData t θ).map.app i =
      (S.levels C a).map ((NatTrans.app (𝟙 (transport f t)) i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫
        ((S.baseChangeData t θ).map ≫ (φ.change D a').map).app i := by
  have h₁ := φ.total.naturality ((((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)
  have h₂ := (S.levels C a).map_id (((transport f t).obj i.1.1, i.1.2), i.2)
  exact h₁.symm.trans ((Category.id_comp _).symm.trans
    (congrArg (· ≫ ((S.baseChangeData t θ).map ≫ (φ.change D a').map).app i) h₂.symm))

private theorem change_target (φ : LevelSystem.Hom S S') (t : C ⟶ D) (θ : a ⟶ a')
    (i : (Chart (fibreStructure f D) × SimplexCategory) × ℕ+ᵒᵈ) :
    (S.baseChangeData t θ).map.app i ≫ (φ.change D a').map.app i =
      (S.levels C a).map ((NatTrans.app (𝟙 (transport f t)) i.1.1 ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2) ≫
        ((S.baseChangeData t θ).map ≫ (φ.change D a').map).app i := by
  have h₂ := (S.levels C a).map_id (((transport f t).obj i.1.1, i.1.2), i.2)
  exact (Category.id_comp _).symm.trans
    (congrArg (· ≫ ((S.baseChangeData t θ).map ≫ (φ.change D a').map).app i) h₂.symm)

/-- The change of Čech data for `c → c'` followed by a map of systems. -/
private def mixedChange (φ : LevelSystem.Hom S S') (t : C ⟶ D) (θ : a ⟶ a')
    (r : S.ring C a ⟶ S'.ring D a') (hr : S.ringMap t θ ≫ φ.ring D a' = r) :
    CechChange (S.cone C a) (S'.cone D a') where
  scalars := r
  index := transport f t
  map := (S.baseChangeData t θ).map ≫ (φ.change D a').map
  structure_map i := by
    have h₁ := (S.baseChangeData t θ).structure_map i
    have h₂ := (φ.change D a').structure_map i
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hr)

/-- Both composites of a map of systems with the maps for `c → c'` agree, if both are regarded as maps
over the same ring homomorphism `r`. -/
private theorem derived_square (φ : LevelSystem.Hom S S') (t : C ⟶ D) (θ : a ⟶ a')
    (r : S.ring C a ⟶ S'.ring D a') (hr : S.ringMap t θ ≫ φ.ring D a' = r)
    (hr' : φ.ring C a ≫ S'.ringMap t θ = r)
    (h : (φ.ring D a').hom.toRingHom.comp (S.ringMap t θ).hom.toRingHom = r.hom.toRingHom)
    (h' : (S'.ringMap t θ).hom.toRingHom.comp (φ.ring C a).hom.toRingHom = r.hom.toRingHom) :
    S.baseChange t θ ≫
        (ModuleCat.restrictScalars.{u} (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (φ.derived D a') ≫ (scalarTriangle _ _ _ h).app (S'.complex D a') =
      φ.derived C a ≫
        (ModuleCat.restrictScalars.{u} (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.map
          (S'.baseChange t θ) ≫ (scalarTriangle _ _ _ h').app (S'.complex D a') :=
  ((S.baseChangeData t θ).derived_comp (φ.change D a') (mixedChange φ t θ r hr)
      (𝟙 (transport f t)) hr (change_target φ t θ)).trans
    ((φ.change C a).derived_comp (S'.baseChangeData t θ) (mixedChange φ t θ r hr)
      (𝟙 (transport f t)) hr' (change_source φ t θ)).symm

private theorem square_paste {T T' : Type*} [Category* T] [Category* T'] (V : T' ⥤ T)
    {x y y' z' : T} {p q r : T'} {s : x ⟶ V.obj p} {u : p ⟶ q} {v : q ⟶ r}
    {k k₁ : V.obj q ⟶ V.obj r} {e : x ⟶ y'} {b : y' ⟶ z'} {l l₁ : z' ⟶ V.obj r} {m : y' ⟶ y}
    {b' : y ⟶ V.obj r} (h₁ : s ≫ V.map u ≫ k = e ≫ b ≫ l) (h₂ : k = k₁) (h₃ : k₁ = V.map v)
    (h₄ : l = l₁) (h₅ : b ≫ l₁ = m ≫ b') : s ≫ V.map (u ≫ v) = (e ≫ m) ≫ b' := by
  rw [V.map_comp, ← h₃, ← h₂, h₁, h₄, h₅, Category.assoc]

/-- The square `derived_square` for a map of systems which is the identity on the ring of the base
charts. Here `ε` and `ε'` are the two identity maps. -/
private theorem derived_square_id {R R' : CommAlgCat.{u} A} (σ : R →+* R') {ε : R →+* R} {ε' : R' →+* R'}
    (hε : ε = RingHom.id R) (hε' : ε' = RingHom.id R')
    {M M' : DerivedCategory.Plus (ModuleCat.{u} R)} {N N' : DerivedCategory.Plus (ModuleCat.{u} R')}
    (b : M ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj N)
    (b' : M' ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj N')
    (e : M ⟶ (ModuleCat.restrictScalars.{u} ε).mapDerivedCategoryPlus.obj M')
    (e' : N ⟶ (ModuleCat.restrictScalars.{u} ε').mapDerivedCategoryPlus.obj N')
    (h : ε'.comp σ = σ) (h' : σ.comp ε = σ)
    (w : b ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map e' ≫
        (scalarTriangle _ _ _ h).app N' =
      e ≫ (ModuleCat.restrictScalars.{u} ε).mapDerivedCategoryPlus.map b' ≫
        (scalarTriangle _ _ _ h').app N') :
    b ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
        (e' ≫ (scalarCounit ε' hε').app N') = (e ≫ (scalarCounit ε hε).app M') ≫ b' :=
  square_paste _ w rfl (scalarTriangle_counit_right σ hε' h N')
    (scalarTriangle_counit_left σ hε h' N') ((scalarCounit ε hε).naturality b')

end Square

section Natural

variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
variable {C D : Chart g} {a a' : SimplexCategory}

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the complexes of the rows for `c → c'`. -/
@[expose] def rowBaseChange (t : C ⟶ D) (θ : a ⟶ a') : rowComplex f C a ⟶
    (ModuleCat.restrictScalars.{u} (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.obj
      (rowComplex f D a') :=
  (rowSystem g f).baseChange t θ

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the towers of the rows for `c → c'`. -/
@[expose] def rowTowerBaseChange (t : C ⟶ D) (θ : a ⟶ a') : rowTower f C a ⟶
    (restrictTower (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.obj
      (rowTower f D a') :=
  (rowSystem g f).towerBaseChange t θ

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The comparison of the iterated limit with the diagonal
commutes with the maps for `c → c'`. -/
theorem rowCompare_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    rowBaseChange f t θ ≫ (ModuleCat.restrictScalars.{u}
        (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.map (rowCompare f D a') =
      rowCompare f C a ≫ specialBaseChange f t θ :=
  derived_square_id (specialBaseMap f t θ).hom.toRingHom (rowProjection_ringHom f C a)
    (rowProjection_ringHom f D a') _ _ _ _
    ((congrArg (RingHom.comp · _) (rowProjection_ringHom f D a')).trans (RingHom.id_comp _))
    ((congrArg (RingHom.comp _) (rowProjection_ringHom f C a)).trans (RingHom.comp_id _))
    (derived_square (rowProjection g f) t θ (specialBaseMap f t θ)
      ((congrArg (specialBaseMap f t θ ≫ ·) (rowProjection_ring f D a')).trans (Category.comp_id _))
      ((congrArg (· ≫ specialBaseMap f t θ) (rowProjection_ring f C a)).trans (Category.id_comp _))
      _ _)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map to the derived limit over `n` of the rows commutes
with the maps for `c → c'`. -/
theorem rowOrders_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    rowBaseChange f t θ ≫ (ModuleCat.restrictScalars.{u}
        (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.map (rowOrders f D a') =
      rowOrders f C a ≫ (derivedOrders (specialRing f C a)).map (rowTowerBaseChange f t θ) ≫
        (ordersRestrict (specialBaseMap f t θ).hom.toRingHom).app (rowTower f D a') :=
  (rowSystem g f).baseChange_complexCompare t θ

private theorem orders_paste {T T' : Type*} [Category* T] [Category* T'] (V : T' ⥤ T)
    {x y z w : T} {p q r : T'} {c : x ⟶ y} {s : y ⟶ z} {o : x ⟶ z} {b : x ⟶ V.obj p}
    {b' : y ⟶ V.obj q} {c' : p ⟶ q} {s' : q ⟶ r} {o' : p ⟶ r} {m : z ⟶ w} {k : w ⟶ V.obj r}
    (hc : IsIso c) (h₁ : c ≫ s = o) (h₂ : c' ≫ s' = o') (h₃ : b ≫ V.map c' = c ≫ b')
    (h₄ : b ≫ V.map o' = o ≫ m ≫ k) : b' ≫ V.map s' = s ≫ m ≫ k := by
  rw [← cancel_epi c, ← Category.assoc, ← h₃, Category.assoc, ← V.map_comp, h₂, h₄, ← h₁,
    Category.assoc]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The isomorphism of the complex of the special fibre with the
derived limit over the order `n` of the base commutes with the maps for `c → c'`, for all arrows of base
charts and all maps of the simplicial degrees `a`. -/
theorem specialOrders_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    specialBaseChange f t θ ≫ (ModuleCat.restrictScalars.{u}
        (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.map (specialOrders f D a') =
      specialOrders f C a ≫ (derivedOrders (specialRing f C a)).map (rowTowerBaseChange f t θ) ≫
        (ordersRestrict (specialBaseMap f t θ).hom.toRingHom).app (rowTower f D a') :=
  orders_paste _ (rowCompare_isIso f C a) (rowCompare_specialOrders f C a)
    (rowCompare_specialOrders f D a') (rowCompare_baseChange f t θ) (rowOrders_baseChange f t θ)

end Natural

/-! ### The reduction of the relative complex -/

section Reduction

variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable {C D : Chart g} {a a' : SimplexCategory}

variable (C a) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The derived limit over `n` of the rows over `D̂`. -/
@[expose] def rowLimit : DerivedCategory.Plus (ModuleCat.{u} (specialRing f C a)) :=
  (derivedOrders (specialRing f C a)).obj (rowTower f C a)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the derived limits over `n` of the rows for
`c → c'`, over `D̂_c → D̂_{c'}`. -/
@[expose] def orderBaseChange (t : C ⟶ D) (θ : a ⟶ a') : rowLimit f C a ⟶
    (ModuleCat.restrictScalars.{u} (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.obj
      (rowLimit f D a') :=
  (derivedOrders (specialRing f C a)).map (rowTowerBaseChange f t θ) ≫
    (ordersRestrict (specialBaseMap f t θ).hom.toRingHom).app (rowTower f D a')

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map `orderBaseChange` on the underlying complexes of
`A₀`-modules. -/
@[expose] def orderScalarBaseChange (t : C ⟶ D) (θ : a ⟶ a') :
    (ModuleCat.restrictScalars.{u} (specialScalars f C a)).mapDerivedCategory.obj
        (rowLimit f C a).obj ⟶
      (ModuleCat.restrictScalars.{u} (specialScalars f D a')).mapDerivedCategory.obj
        (rowLimit f D a').obj :=
  (ModuleCat.restrictScalars.{u} (specialScalars f C a)).mapDerivedCategory.map
      (orderBaseChange f t θ).hom ≫
    (derivedTriangle _ (specialBaseMap f t θ).hom.toRingHom _ (specialScalars_baseMap f t θ)).app
      (rowLimit f D a').obj

variable (C a) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The natural map
`C_{H_A,c}(X/Y) ⊗ᴸ_A A₀ → Rlim_n Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})` in the derived
category of `A₀`-modules. It is `reductionComparison` followed by the isomorphism of its target with the
derived limit over the order of the base. -/
@[expose] def orderComparison :
    (totalDerivedExtensionScalars.{u, u, 0} (Ideal.Quotient.mk G.I)).functor.obj
        ((ModuleCat.restrictScalars.{u} (algebraMap A (baseRing N k C a))).mapDerivedCategory.obj
          (relativeComplex f N k C a).obj) ⟶
      (ModuleCat.restrictScalars.{u} (specialScalars f C a)).mapDerivedCategory.obj
        (rowLimit f C a).obj :=
  reductionComparison f N k C a ≫
    (ModuleCat.restrictScalars.{u} (specialScalars f C a)).mapDerivedCategory.map
      (specialOrders f C a).hom

variable (C a) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Over an `I`-crystalline prism the map
`C_{H_A,c}(X/Y) ⊗ᴸ_A A₀ → Rlim_n Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})` is an
isomorphism. -/
theorem orderComparison_isIso (hG : G.IsICrystalline) : IsIso (orderComparison f N k C a) :=
  IsIso.comp_isIso' (reductionComparison_isIso f N k C a hG)
    (@Functor.map_isIso _ _ _ _ _ _ _ _
      ((ObjectProperty.isIso_hom_iff _).mpr (specialOrders_isIso f C a)))

private theorem reduction_paste {T T' T'' : Type*} [Category* T] [Category* T'] [Category* T'']
    (V : T' ⥤ T) (W : T'' ⥤ T) (F : T'' ⥤ T') (τ : F ⋙ V ⟶ W) {x y : T} {p q : T'} {r s : T''}
    {e : x ⟶ y} {c : x ⟶ V.obj p} {c' : y ⟶ W.obj r} {b : p ⟶ F.obj r} {o : p ⟶ q} {o' : r ⟶ s}
    {b' : q ⟶ F.obj s} (h₁ : e ≫ c' = c ≫ V.map b ≫ τ.app r) (h₂ : b ≫ F.map o' = o ≫ b') :
    e ≫ c' ≫ W.map o' = (c ≫ V.map o) ≫ V.map b' ≫ τ.app s := by
  have n : V.map (F.map o') ≫ τ.app s = τ.app r ≫ W.map o' := τ.naturality o'
  rw [← Category.assoc, h₁, Category.assoc, Category.assoc, ← n, ← Category.assoc (V.map b),
    ← V.map_comp, h₂, V.map_comp, Category.assoc, Category.assoc]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188, and Definition II.3.5.2.1, p. 187. The comparison
`orderComparison` commutes with the maps for `c → c'`, for all arrows of base charts and all maps of the
simplicial degrees `a`. -/
theorem orderComparison_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    (totalDerivedExtensionScalars.{u, u, 0} (Ideal.Quotient.mk G.I)).functor.map
        (scalarBaseChange f N k t θ) ≫ orderComparison f N k D a' =
      orderComparison f N k C a ≫ orderScalarBaseChange f t θ :=
  reduction_paste _ _
    (ModuleCat.restrictScalars.{u} (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategory
    (derivedTriangle _ (specialBaseMap f t θ).hom.toRingHom _ (specialScalars_baseMap f t θ))
    (reductionComparison_baseChange f N k t θ)
    (congrArg (fun z => z.hom) (specialOrders_baseChange f t θ))

end Reduction

end Masullo.PartII.Chapter3.EtaleMixed
