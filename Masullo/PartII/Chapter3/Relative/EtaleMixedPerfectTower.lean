module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Completed
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Special

/-!
# Perfectness and base change for the relative complexes `K_c`

Complete, Part II, Theorem II.3.5.2.2, pp. 187–189. Let `f : X → Y` be smooth over an `I`-crystalline
prism, and let `c = (U, V, a)` run through the base charts. The complexes `K_c` over the rings `B_c`
satisfy:

* `completedComplex_isPerfect`: `K_c` is perfect over `B_c`;
* `completedComparison_isIso`: the map `K_c ⊗ᴸ_{B_c} B_{c'} → K_{c'}` is an isomorphism;
* `completedComparison_id`, `completedComparison_comp`: these maps respect identities and composition.

The first two results use the finite levels of the special fibre. For every order `n` let `C_n` be the
complex `Rlim_{(W,Q)} Tot_b lim_k L/(n! J^{[n]} L + k! H^{[k]})` over `D_{c,n} = D/(n! J^{[n]})`. The
conditions are collected in `FiniteLevels`: `C_n` is perfect, the maps `C_{n+1} ⊗ᴸ D_{c,n} → C_n` are
isomorphisms, and the base change for `c → c'` holds at the order one. In the paper they follow from the
smooth and proper schemes `Z_n` over `D_{c,n}`. They are hypotheses here. The identity and composition laws
do not depend on them.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open AlgebraicGeometry CategoryTheory
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2 (Chart)

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y)
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section Comparison

variable {C D E : Chart g} {a a' a'' : SimplexCategory}

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The natural map `K_c ⊗ᴸ_{B_c} B_{c'} → K_{c'}` for
`c → c'`. It is the transpose of `completedBaseChange`. -/
@[expose] def completedComparison (t : C ⟶ D) (θ : a ⟶ a') :
    (totalDerivedExtensionScalars.{u, u, 0} (completedBaseMap N k t θ)).functor.obj
      (completedComplex f N k C a) ⟶ completedComplex f N k D a' :=
  scalarTranspose (completedBaseMap N k t θ) (completedBaseChange f N k t θ)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. For the identity of `c` the map
`K_c ⊗ᴸ_{B_c} B_c → K_c` is the canonical isomorphism. -/
theorem completedComparison_id (C : Chart g) (a : SimplexCategory) :
    completedComparison f N k (𝟙 C) (𝟙 a) =
      extendId _ (completedBaseMap_id N k C a) (completedComplex f N k C a) :=
  congrArg (scalarTranspose _) (completedBaseChange_id f N k C a)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. For `c → c' → c''` the map
`K_c ⊗ᴸ_{B_c} B_{c''} → K_{c''}` is the composite
`K_c ⊗ᴸ_{B_c} B_{c''} ≅ (K_c ⊗ᴸ_{B_c} B_{c'}) ⊗ᴸ_{B_{c'}} B_{c''} → K_{c'} ⊗ᴸ_{B_{c'}} B_{c''} → K_{c''}`. -/
theorem completedComparison_comp (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a') (θ' : a' ⟶ a'') :
    extendComp (completedBaseMap_comp N k t t' θ θ') (completedComplex f N k C a) ≫
        (totalDerivedExtensionScalars.{u, u, 0} (completedBaseMap N k t' θ')).functor.map
          (completedComparison f N k t θ) ≫ completedComparison f N k t' θ' =
      completedComparison f N k (t ≫ t') (θ ≫ θ') :=
  (extendComp_transpose _ _ _).trans
    (congrArg (scalarTranspose _) (completedBaseChange_comp f N k t t' θ θ'))

end Comparison

variable [Smooth g] [Smooth f]

section Chart

variable (C : Chart g) (a : SimplexCategory)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Over an `I`-crystalline prism the map
`K_c ⊗ᴸ_{B_c} D̂ → Rlim_{(W,Q)} Tot_b lim_r L/(r! H^{[r]})` is an isomorphism. -/
theorem completedSpecial_isIso (hG : G.IsICrystalline) :
    IsIso (scalarTranspose (completedReduction N k f C a) (completedSpecial f N k C a)) :=
  (isBaseChange_iff _).mp (completedSpecial_isBaseChange f N k C a hG)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188: "`K_c` is perfect over `B_c`". The condition `h₁` says that
the complexes `C_n` of the special fibre are perfect over `D_{c,n}`, and `h₂` says that
`C_{n+1} ⊗ᴸ D_{c,n} → C_n` is an isomorphism. The index `n ≥ 0` in `h₂` stands for the order `n + 1`. -/
theorem completedComplex_isPerfect (hG : G.IsICrystalline)
    (h₁ : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f C a n).obj)
    (h₂ : ∀ n : ℕ, IsIso (scalarTranspose (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f C a (succ_le (Nat.le_succ n))).hom)) :
    StacksDraft.Perfect.IsPerfect (completedComplex f N k C a) := by
  obtain ⟨s, hs, hr⟩ := exists_completed_generator N k C a
  exact isPerfect_of_surjective _ (completedBaseRing_isAdicComplete N k C a) hs hr
    (completedReduction_surjective N k f C a hG) (completedReduction_ker N k f C a hG)
    (completedUnit_isCompletedBaseChange f N k C a).complete (specialComplex_isPerfect f C a h₁ h₂) _
    (completedSpecial_isBaseChange f N k C a hG)

end Chart

/-- Paper: Complete Theorem II.3.5.2.2, p. 188: "for every base chart map `c → c'` the natural map
`K_c ⊗ᴸ_{B_c} B_{c'} → K_{c'}` is an equivalence". The conditions `h₁`, `h₂` and `h₁'`, `h₂'` are those of
`completedComplex_isPerfect` for `c` and for `c'`. The condition `h₃` is the base change for the complexes
`C_1` at the order one. -/
theorem completedComparison_isIso {C D : Chart g} {a a' : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ a')
    (hG : G.IsICrystalline)
    (h₁ : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f C a n).obj)
    (h₂ : ∀ n : ℕ, IsIso (scalarTranspose (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f C a (succ_le (Nat.le_succ n))).hom))
    (h₁' : ∀ n : ℕ+, StacksDraft.Perfect.IsPerfect (rowComplex f D a' n).obj)
    (h₂' : ∀ n : ℕ, IsIso (scalarTranspose (levelMap D a' (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f D a' (succ_le (Nat.le_succ n))).hom))
    (h₃ : IsIso (scalarTranspose (levelChange t θ 1).hom.toRingHom (rowBaseChange f t θ 1).hom)) :
    IsIso (completedComparison f N k t θ) := by
  have hC := completedSpecial_isBaseChange f N k C a hG
  have hS := (isBaseChange_iff _).mpr (specialBaseChange_isIso f t θ h₁ h₂ h₁' h₂' h₃)
  have hc : IsBaseChange _ (scalarComp (completedReduction_baseMap N k f t θ)
      (completedBaseChange f N k t θ) (completedSpecial f N k D a')) :=
    (completedSpecial_baseChange f N k t θ).symm ▸ (hC.comp_iff rfl _).mp hS
  exact (isBaseChange_iff _).mp (isBaseChange_of_composite (completedReduction_surjective N k f D a' hG)
    (completedReduction_ker_le N k f D a' hG) (completedReduction_baseMap N k f t θ)
    (completedComplex_isPerfect f N k C a hG h₁ h₂) (completedComplex_isPerfect f N k D a' hG h₁' h₂') _
    (completedSpecial_isBaseChange f N k D a' hG) hc)

/-- Paper: Complete Theorem II.3.5.2.2, proof, pp. 188–189. The properties of the complexes `C_n` of the
special fibre which are used for the completed complexes. In the paper they follow from
`C_n ≃ RΓ(Z_n, Ω^•_{Z_n/D_n})` for a smooth and proper scheme `Z_n` over `D_n`. -/
structure FiniteLevels : Prop where
  /-- The complexes `C_n` are perfect over `D_{c,n}`. -/
  isPerfect : ∀ (C : Chart g) (a : SimplexCategory) (n : ℕ+),
    StacksDraft.Perfect.IsPerfect (rowComplex f C a n).obj
  /-- The maps `C_{n+1} ⊗ᴸ D_{c,n} → C_n` are isomorphisms. -/
  transition : ∀ (C : Chart g) (a : SimplexCategory) (n : ℕ),
    IsIso (scalarTranspose (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom
      (rowTransition f C a (succ_le (Nat.le_succ n))).hom)
  /-- The maps `C_{c,1} ⊗ᴸ D_{c',1} → C_{c',1}` are isomorphisms. -/
  baseChange : ∀ {C D : Chart g} {a a' : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ a'),
    IsIso (scalarTranspose (levelChange t θ 1).hom.toRingHom (rowBaseChange f t θ 1).hom)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Let the prism be `I`-crystalline, and suppose that the
complexes `C_n` of the special fibre have the properties `FiniteLevels`. Then `K_c` is perfect over `B_c`
for every base chart `c`, and the natural map `K_c ⊗ᴸ_{B_c} B_{c'} → K_{c'}` is an isomorphism for every map
`c → c'`. These maps are the canonical isomorphisms for the identities and respect composition. -/
theorem relative_crystal_perfect (hG : G.IsICrystalline) (h : FiniteLevels (g := g) f) :
    (∀ (C : Chart g) (a : SimplexCategory),
      StacksDraft.Perfect.IsPerfect (completedComplex f N k C a)) ∧
    (∀ {C D : Chart g} {a a' : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ a'),
      IsIso (completedComparison f N k t θ)) ∧
    (∀ (C : Chart g) (a : SimplexCategory), completedComparison f N k (𝟙 C) (𝟙 a) =
      extendId _ (completedBaseMap_id N k C a) (completedComplex f N k C a)) ∧
    ∀ {C D E : Chart g} {a a' a'' : SimplexCategory} (t : C ⟶ D) (t' : D ⟶ E) (θ : a ⟶ a')
      (θ' : a' ⟶ a''), extendComp (completedBaseMap_comp N k t t' θ θ') (completedComplex f N k C a) ≫
          (totalDerivedExtensionScalars.{u, u, 0} (completedBaseMap N k t' θ')).functor.map
            (completedComparison f N k t θ) ≫ completedComparison f N k t' θ' =
        completedComparison f N k (t ≫ t') (θ ≫ θ') :=
  ⟨fun C a => completedComplex_isPerfect f N k C a hG (h.isPerfect C a) (h.transition C a),
    fun {C D a a'} t θ => completedComparison_isIso f N k t θ hG (h.isPerfect C a) (h.transition C a)
      (h.isPerfect D a') (h.transition D a') (h.baseChange t θ),
    completedComparison_id f N k, completedComparison_comp f N k⟩

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
