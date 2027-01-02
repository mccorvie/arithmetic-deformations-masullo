module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Limit
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Systems

/-!
# Maps of systems which are bijective on compatible families

Complete, Part II, proof of Theorem II.3.5.2.2, p. 189. Let `φ : S → S'` be a map of systems of levels.
If `φ` is bijective on compatible families in the order, for all fibre charts and all degrees `b`, then
the map of complexes `Rlim_{(W,Q)} Tot_b lim` which it induces is an isomorphism
(`LevelSystem.Hom.derived_isIso`). It is not necessary that `φ` is an isomorphism at any fixed order.

The file also contains the unit laws for restriction of scalars on derived categories:
`scalarCounit_isIso`, `scalarTriangle_counit_right` and `scalarTriangle_counit_left`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

attribute [local instance] HasDerivedCategory.standard

/-! ### The unit laws for restriction of scalars -/

namespace SpecialTower

section Paste

variable {T : Type*} [Category* T]

private theorem isIso_last {a b c : T} {i : a ⟶ b} {j : b ⟶ c} {k : a ⟶ c} (h : i ≫ j = k)
    (hi : IsIso i) (hk : IsIso k) : IsIso j := by
  subst h
  exact IsIso.of_isIso_comp_left i j

private theorem isIso_transport {a b c d : T} {i : a ⟶ b} {j : b ⟶ d} {k : a ⟶ c} {l : c ⟶ d}
    (h : i ≫ j = k ≫ l) (hi : IsIso i) (hk : IsIso k) (hl : IsIso l) : IsIso j :=
  isIso_last h hi (IsIso.comp_isIso' hk hl)

private theorem cancel_two {a b c d : T} {i : a ⟶ b} {j : b ⟶ c} {s r : c ⟶ d} (hi : IsIso i)
    (hj : IsIso j) (h : i ≫ j ≫ s = i ≫ j ≫ r) : s = r :=
  (cancel_epi j).mp ((cancel_epi i).mp h)

end Paste

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Restriction of scalars along the identity is isomorphic to the identity on derived categories. -/
theorem scalarCounit_isIso {ε : R →+* R} (h : ε = RingHom.id R)
    (Z : DerivedCategory.Plus (ModuleCat.{u} R)) : IsIso ((scalarCounit ε h).app Z) := by
  have hQ (K : CochainComplex.Plus (ModuleCat.{u} R)) :
      IsIso ((scalarCounit ε h).app (Plus.Q.obj K)) := by
    have h₁ : IsIso (((restrictCounit ε h).mapCochainComplexPlus.app K).hom) :=
      @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n =>
        (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
    have h₂ : IsIso (Plus.Q.map ((restrictCounit ε h).mapCochainComplexPlus.app K)) :=
      Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _
        (@quasiIso_of_isIso _ _ _ _ _ _ _ _ h₁ _ _ :
          QuasiIso ((restrictCounit ε h).mapCochainComplexPlus.app K).hom)
    exact isIso_last (derivedCounit_Q _ (restrictCounit ε h) K) (NatIso.inv_app_isIso _ K) h₂
  have : Plus.Q.EssSurj (C := CochainComplex.Plus (ModuleCat.{u} R)) :=
    Localization.essSurj Plus.Q (CochainComplex.Plus.quasiIso _)
  let e := Plus.Q.objObjPreimageIso Z
  exact isIso_transport ((scalarCounit ε h).naturality e.hom) (Functor.map_isIso _ _)
    (hQ _) (e.isIso_hom)

/-- The composite of restriction of scalars along `σ` with the one along the identity of the target. -/
theorem scalarTriangle_counit_right (σ : R →+* S) {ε : S →+* S} (h : ε = RingHom.id S)
    (h' : ε.comp σ = σ) (Z : DerivedCategory.Plus (ModuleCat.{u} S)) :
    (scalarTriangle σ ε σ h').app Z =
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map ((scalarCounit ε h).app Z) := by
  let U := ModuleCat.restrictScalars.{u} σ
  let V := ModuleCat.restrictScalars.{u} ε
  refine congrArg (fun a => a.app Z) (ext_onComplexes (s := scalarTriangle σ ε σ h')
    (r := Functor.whiskerRight (scalarCounit ε h) U.mapDerivedCategoryPlus) fun K => ?_)
  refine cancel_two (NatIso.inv_app_isIso (plusFactors U) (V.mapCochainComplexPlus.obj K))
    (@Functor.map_isIso _ _ _ _ _ _ U.mapDerivedCategoryPlus _ (NatIso.inv_app_isIso (plusFactors V) K))
      ((derivedComposite_Q V U U (restrictTriangle σ ε σ h') K).trans (Eq.symm ?_))
  refine (congrArg ((plusFactors U).inv.app (V.mapCochainComplexPlus.obj K) ≫ ·)
    ((U.mapDerivedCategoryPlus.map_comp _ _).symm.trans (congrArg U.mapDerivedCategoryPlus.map
      (derivedCounit_Q V (restrictCounit ε h) K)))).trans ?_
  exact ((plusFactors U).inv.naturality ((restrictCounit ε h).mapCochainComplexPlus.app K)).symm

/-- The composite of restriction of scalars along `σ` with the one along the identity of the source. -/
theorem scalarTriangle_counit_left (σ : R →+* S) {ε : R →+* R} (h : ε = RingHom.id R)
    (h' : σ.comp ε = σ) (Z : DerivedCategory.Plus (ModuleCat.{u} S)) :
    (scalarTriangle ε σ σ h').app Z =
      (scalarCounit ε h).app ((ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj Z) := by
  let U := ModuleCat.restrictScalars.{u} σ
  let V := ModuleCat.restrictScalars.{u} ε
  refine congrArg (fun a => a.app Z) (ext_onComplexes (s := scalarTriangle ε σ σ h')
    (r := Functor.whiskerLeft U.mapDerivedCategoryPlus (scalarCounit ε h)) fun K => ?_)
  refine cancel_two (NatIso.inv_app_isIso (plusFactors V) (U.mapCochainComplexPlus.obj K))
    (@Functor.map_isIso _ _ _ _ _ _ V.mapDerivedCategoryPlus _ (NatIso.inv_app_isIso (plusFactors U) K))
      ((derivedComposite_Q U V U (restrictTriangle ε σ σ h') K).trans (Eq.symm ?_))
  refine (congrArg ((plusFactors V).inv.app (U.mapCochainComplexPlus.obj K) ≫ ·)
    ((scalarCounit ε h).naturality ((plusFactors U).inv.app K))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (plusFactors U).inv.app K)
    (derivedCounit_Q V (restrictCounit ε h) (U.mapCochainComplexPlus.obj K)))

end SpecialTower

/-! ### The criterion -/

section Criterion

private theorem quasiIso_of_reducesModulo {C : Type*} [Category* C] [Abelian C] {A R : Type*}
    [CommRing A] [CommRing R] [Linear R C] {α : A →+* R} {K L : CochainComplex C ℤ} {c : K ⟶ L}
    (h : ReducesModulo α ⊥ c) : QuasiIso c := by
  rcases h with ⟨-, h⟩ | ⟨d, hd, hI, -⟩
  · exact h
  · have h₀ : d = 0 := Ideal.span_singleton_eq_bot.mp hI.symm
    have h₁ : (1 : A) = 0 := hd.left (show d * 1 = d * 0 by rw [h₀, zero_mul, zero_mul])
    have h₂ : (1 : R) = 0 := (map_one α).symm.trans ((congrArg α h₁).trans (map_zero α))
    have hz (M : CochainComplex C ℤ) : IsZero M := (IsZero.iff_id_eq_zero M).mpr
      ((one_smul R (𝟙 M)).symm.trans ((congrArg (· • 𝟙 M) h₂).trans (zero_smul R (𝟙 M))))
    have : IsIso c := ⟨0, (hz K).eq_of_src _ _, (hz L).eq_of_src _ _⟩
    infer_instance

private theorem isIso_of_square {T : Type*} [Category* T] {a b c d : T} {i : a ⟶ b} {j : b ⟶ c}
    {k : a ⟶ d} {l : d ⟶ c} (h : i ≫ j = k ≫ l) (hi : IsIso i) (hj : IsIso j) (hl : IsIso l) :
    IsIso k := by
  have : IsIso (k ≫ l) := h ▸ IsIso.comp_isIso' hi hj
  exact IsIso.of_isIso_comp_right k l

/-- A derived reduction modulo the zero ideal is an isomorphism. -/
theorem IsDerivedReduction.isIso_of_bot {A R S : Type u} [CommRing A] [CommRing R] [CommRing S]
    {α : A →+* R} {ρ : R →+* S} {X : DerivedCategory (ModuleCat.{u} R)}
    {Y : DerivedCategory (ModuleCat.{u} S)}
    {φ : X ⟶ (ModuleCat.restrictScalars.{u} ρ).mapDerivedCategory.obj Y}
    (h : IsDerivedReduction α ⊥ ρ φ) : IsIso φ := by
  obtain ⟨K, L, c, a, b, w, hc⟩ := h
  have hc := quasiIso_of_reducesModulo hc
  have h₁ : IsIso (DerivedCategory.Q.map c) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hc
  have h₂ : IsIso (scalarQ ρ c) := IsIso.comp_isIso' h₁ (NatIso.inv_app_isIso _ L)
  exact isIso_of_square w a.isIso_hom h₂ (@Functor.map_isIso _ _ _ _ _ _ _ _ b.isIso_hom)

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. If a map of systems is bijective on compatible
families in the order, for all fibre charts `(W, Q)` and all degrees `b`, then the map of complexes
`Rlim_{(W,Q)} Tot_b lim` is an isomorphism. -/
theorem LevelSystem.Hom.derived_isIso {S S' : LevelSystem g f} (φ : Hom S S') (C : Chart g)
    (a : SimplexCategory)
    (h : ∀ i : (MixedChart g f × SimplexCategory) × SimplexCategory,
      ReducesFamilies 0 ((Functor.curry.map φ.total).app i)) :
    IsIso (φ.derived C a) := by
  have hs := CechChange.cochains_reducesModulo_of_bot (φ.change C a) ⊥ rfl
    fun i => h ((fibreIndex f C a).obj i.1, i.2)
  have h' := derivedChange_isDerivedReduction (algebraMap A (S.ring C a)) ⊥
    (fun d hd => by
      obtain rfl : d = 0 := hd
      rw [map_zero, map_zero]) (φ.change C a).cochains hs
  exact (ObjectProperty.isIso_hom_iff _).mp (IsDerivedReduction.isIso_of_bot h')

end Criterion

end Masullo.PartII.Chapter3.EtaleMixed
