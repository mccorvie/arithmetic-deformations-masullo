module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalCone
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericResolve
public import StacksFrontier.Homology.DerivedIndexing.Extend

/-!
# Change of coefficients on the resolved shifted cone

Complete II.3.8.4.1, p. 211. Commuting the operations of extension by zero,
taking sections and forming the shifted cone gives a square of cochain
maps. This uses the actual natural transformation on sections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison
open Masullo.ADIV.Interpolation.NearbyCycles Masullo.ADIV.Interpolation.NearbyCycles.Descent
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough

universe u

local notation "Z" => ComplexShape.up ℤ

open FixedNatural Stacks.DerivedIndexing
attribute [local implicit_reducible] mappingCocone

local notation "E" => ComplexShape.embeddingUpNat
local notation "N" => ComplexShape.up ℕ

section Cochains

variable {C B V : Type*} [Category* C] [Category* B] [Category* V]
    [Abelian C] [Abelian B] [Abelian V]
    (L : C ⥤ B) (G : C ⥤ V) (H : B ⥤ V) [L.Additive] [G.Additive] [H.Additive]
    (τ : G ⟶ L ⋙ H)

local notation:max "z" F:arg => Functor.mapHomologicalComplex F Z
local notation:max "n₀" F:arg => Functor.mapHomologicalComplex F N
local notation "ρ" => NatTrans.mapHomologicalComplex τ Z
local notation "σ" => NatTrans.mapHomologicalComplex τ N

private theorem move_cone {K : CochainComplex C ℤ} (d : K ⟶ K)
    (h : (z G).map d ≫ (ρ).app K = (ρ).app K ≫ (z H).map ((z L).map d)) :
    (mappingCone.map _ _ _ _ h)⟦(-1 : ℤ)⟧' ≫ (mapCone H ((z L).map d)).inv ≫
        (z H).map (mapCone L d).inv =
      (mapCone G d).inv ≫ (ρ).app (mappingCocone d) := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [comp_f, shiftFunctor_map_f']
  apply mappingCone.ext_from ((z G).map d) i (i + -1) (by lia)
  · erw [mappingCone.map, mappingCone.inl_v_desc_f_assoc,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v, assoc,
      comp_f, Functor.mapHomologicalComplex_map_f,
      reassoc_of% (cone_inv_left H ((z L).map d) i), ← H.map_comp, cone_inv_left L d i,
      reassoc_of% (cone_inv_left G d i)]
    exact (τ.naturality _).symm
  · erw [mappingCone.map, mappingCone.inr_f_desc_f_assoc, comp_f, assoc,
      comp_f, Functor.mapHomologicalComplex_map_f,
      reassoc_of% (cone_inv_right H ((z L).map d) i), ← H.map_comp, cone_inv_right L d i,
      reassoc_of% (cone_inv_right G d i)]
    exact (τ.naturality _).symm

private theorem move_extension (K : CochainComplex C ℕ) :
    extendMap ((σ).app K) E ≫ (mapExtendIso H E ((n₀ L).obj K)).hom =
      (mapExtendIso G E K).hom ≫ (ρ).app (K.extend E) ≫
        (z H).map (mapExtendIso L E K).inv := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hj : (E).f j = j := rfl
    erw [comp_f, comp_f, comp_f, Functor.mapHomologicalComplex_map_f,
      mapExtendIso_inv_f_eq L E K hj, mapExtendIso_hom_f_eq G E K hj,
      mapExtendIso_hom_f_eq H E _ hj, extendMap_f _ E hj, assoc, assoc,
      Iso.inv_hom_id_assoc]
    have q := τ.naturality (K.extendXIso E hj).inv
    erw [assoc _ (G.map _), ← assoc (G.map _), q, assoc, ← H.map_comp, ← L.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, id_comp]
    rfl
  · exact (((n₀ G).obj K).isZero_extend_X E i (fun j => by
      rw [ComplexShape.embeddingUpNat_f]
      omega)).eq_of_src _ _

private theorem move_change {K : CochainComplex C ℤ} {M : CochainComplex B ℤ}
    (d : K ⟶ K) (b : M ⟶ M) (x : (z L).obj K ⟶ M)
    (hx : (z L).map d ≫ x = x ≫ b)
    (h : (z G).map d ≫ ((ρ).app K ≫ (z H).map x) = ((ρ).app K ≫ (z H).map x) ≫ (z H).map b) :
    (mapCone G d).inv ≫ (ρ).app (mappingCocone d) ≫ (z H).map (coneChange L d b x hx) =
      (mappingCone.map _ _ _ _ h)⟦(-1 : ℤ)⟧' ≫ (mapCone H b).inv := by
  have hτ : (z G).map d ≫ (ρ).app K = (ρ).app K ≫ (z H).map ((z L).map d) :=
    (ρ).naturality d
  have hH := congrArg (z H).map hx
  rw [Functor.map_comp, Functor.map_comp] at hH
  have q := move_cone L G H τ d hτ
  rw [Iso.eq_comp_inv, coneChange, Functor.map_comp, assoc, assoc, assoc,
    mapCone_natural H _ _ _ hx hH, ← assoc, ← q, assoc, assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    id_comp, Iso.inv_hom_id_assoc, ← Functor.map_comp, ← mappingCone.map_comp]

local notation:max "extIso" G:arg K:arg => Iso.hom (mapExtendIso G E K)
local notation:max "extInv" L:arg K:arg => Iso.inv (mapExtendIso L E K)

/-- The shifted cone on the restriction of families agrees, under the
two extension isomorphisms, with the cochain map on the resolved cone. -/
theorem exchange_square (K : CochainComplex C ℕ)
    (d : K.extend E ⟶ K.extend E)
    (b : ((n₀ L).obj K).extend E ⟶ ((n₀ L).obj K).extend E)
    (a : ((n₀ G).obj K).extend E ⟶ ((n₀ G).obj K).extend E)
    (c : ((n₀ H).obj ((n₀ L).obj K)).extend E ⟶ ((n₀ H).obj ((n₀ L).obj K)).extend E)
    (hx : (z L).map d ≫ extInv L K = extInv L K ≫ b)
    (hi : a ≫ extIso G K = extIso G K ≫ (z G).map d)
    (hj : c ≫ extIso H ((n₀ L).obj K) = extIso H ((n₀ L).obj K) ≫ (z H).map b)
    (hk : a ≫ extendMap ((σ).app K) E = extendMap ((σ).app K) E ≫ c) :
    ((mappingCone.map _ _ _ _ hi)⟦(-1 : ℤ)⟧' ≫ (mapCone G d).inv) ≫
        (ρ).app (mappingCocone d) ≫ (z H).map (coneChange L d b (extInv L K) hx) =
      (mappingCone.map _ _ _ _ hk)⟦(-1 : ℤ)⟧' ≫
        (mappingCone.map _ _ _ _ hj)⟦(-1 : ℤ)⟧' ≫ (mapCone H b).inv := by
  have hτ : (z G).map d ≫ (ρ).app (K.extend E) =
      (ρ).app (K.extend E) ≫ (z H).map ((z L).map d) := (ρ).naturality d
  have h : (z G).map d ≫ ((ρ).app (K.extend E) ≫ (z H).map (extInv L K)) =
      ((ρ).app (K.extend E) ≫ (z H).map (extInv L K)) ≫ (z H).map b := by
    rw [← assoc, hτ, assoc, ← Functor.map_comp, hx, Functor.map_comp, assoc]
  rw [assoc, move_change L G H τ d b _ hx h, ← assoc, ← assoc]
  apply congrArg (· ≫ (mapCone H b).inv)
  rw [← Functor.map_comp, ← Functor.map_comp, ← mappingCone.map_comp, ← mappingCone.map_comp]
  simp only [move_extension L G H τ K]

/-- Compatibility of the two columns with an augmentation gives
compatibility of the maps of shifted cones. -/
theorem coneChange_square {K M : CochainComplex C ℤ} {X Y : CochainComplex B ℤ}
    (a : K ⟶ K) (b : M ⟶ M) (c : X ⟶ X) (d : Y ⟶ Y)
    (x : (z L).obj K ⟶ X) (y : (z L).obj M ⟶ Y) (i : K ⟶ M) (j : X ⟶ Y)
    (hx : (z L).map a ≫ x = x ≫ c) (hy : (z L).map b ≫ y = y ≫ d)
    (hi : a ≫ i = i ≫ b) (hj : c ≫ j = j ≫ d)
    (h : x ≫ j = (z L).map i ≫ y) :
    coneChange L a c x hx ≫ (mappingCone.map _ _ _ _ hj)⟦(-1 : ℤ)⟧' =
      (z L).map ((mappingCone.map _ _ _ _ hi)⟦(-1 : ℤ)⟧') ≫ coneChange L b d y hy := by
  have k := congrArg (z L).map hi
  rw [Functor.map_comp, Functor.map_comp] at k
  rw [coneChange, coneChange, ← assoc ((z L).map _), mapCone_natural L a b i hi k,
    assoc, assoc, ← Functor.map_comp, ← Functor.map_comp, ← mappingCone.map_comp,
    ← mappingCone.map_comp]
  simp only [h]

end Cochains

section Resolution

variable {C B : Type*} [Category* C] [Category* B] [Abelian C] [Abelian B]
    {M K : C} {g d : M ⟶ M} {I : InjectiveResolution M}
    (v : InjectiveResolution.Hom I I g)
    (a : K ⟶ M)

local notation "s" => CochainComplex.singleFunctor C 0
local notation "δ" => 𝟙 I.cochainComplex - v.hom'

theorem augmentation_comm (hd : d = 𝟙 M - g) :
    (s).map d ≫ I.ι' = I.ι' ≫ (δ) := by
  rw [hd, Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp,
    Preadditive.comp_sub, id_comp, comp_id, v.ι'_comp_hom']

/-- Augment both copies of the coefficient by the given resolution. -/
@[expose] def augmentation (ha : a ≫ d = 0) (hd : d = 𝟙 M - g) :
    ResidueFibre.fibre (ShortComplex.mk a d ha) ⟶ resolved v :=
  ObjectProperty.homMk ((mappingCone.map _ _ _ _ (augmentation_comm v hd))⟦(-1 : ℤ)⟧')

theorem resolved_injective (n : ℤ) : Injective ((resolved v).obj.X n) :=
  Injective.of_iso (homotopyCofiber.XIsoBiprod (δ) (n + -1) (n + -1 + 1) rfl).symm
    inferInstance

theorem extended_comm (G : C ⥤ B) [G.Additive] (K : CochainComplex C ℕ) (w : K ⟶ K) :
    (𝟙 _ - extendMap ((G.mapHomologicalComplex N).map w) E) ≫ (mapExtendIso G E K).hom =
      (mapExtendIso G E K).hom ≫
        (G.mapHomologicalComplex Z).map (𝟙 _ - extendMap w E) := by
  rw [Functor.map_sub, CategoryTheory.Functor.map_id]
  exact FiniteFixed.sub_comm _ _ _ ((mapExtendNatIso G E).hom.naturality w)

variable (G : C ⥤ B) [G.Additive]
local notation "H" => G.mapHomologicalComplex Z
local notation "W" => extendMap (CategoryTheory.Functor.map (G.mapHomologicalComplex N) v.hom) E

/-- Compare the cone on extended sections with sections of the resolved cone. -/
@[expose] def exchange :
    mappingCocone (𝟙 _ - (W)) ⟶ (H).obj (resolved v).obj :=
  (mappingCone.map _ _ _ _ (extended_comm G I.cocomplex v.hom))⟦(-1 : ℤ)⟧' ≫
    (mapCone G (δ)).inv

variable [EnoughInjectives C]

local notation "RG" => DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

theorem derived_iso {A L : CochainComplex.Plus C} (t : A ⟶ L) (ht : QuasiIso t.hom) :
    IsIso ((RG).map t) := by
  have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map t)) :=
    (isIso_Q_map_iff_quasiIso C _).mpr ht
  have : IsIso (DerivedCategory.Plus.Q.map t) :=
    isIso_of_fully_faithful DerivedCategory.Plus.ι _
  exact inferInstanceAs (IsIso
    ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map (DerivedCategory.Plus.Q.map t)))

theorem augmentation_iso (ha : a ≫ d = 0) (hd : d = 𝟙 M - g) :
    IsIso ((RG).map (augmentation v a ha hd)) :=
  derived_iso G _ (BaseOpen.quasiIso_cocone _ _ I.ι' (augmentation_comm v hd) inferInstance)

theorem computation (ha : a ≫ d = 0) (hd : d = 𝟙 M - g) :
    (compute G v a ha hd).hom ≫ (RG).map (augmentation v a ha hd) =
      Q.map (exchange v G) ≫ GenericUnit.derive G (resolved v) :=
  compute_cone G v a ha hd (augmentation_comm v hd) (extended_comm G I.cocomplex v.hom)

end Resolution

end Masullo.Foundations.PrismaticSite.NearbyAssembly.FormalSections
