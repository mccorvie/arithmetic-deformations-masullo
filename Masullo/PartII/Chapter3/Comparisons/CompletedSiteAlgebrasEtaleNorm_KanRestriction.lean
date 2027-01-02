module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Affine
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_EtaleRings
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Reindex
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Change

/-!
# Étale restriction of the Kan extension map

Paper: Complete Equation (II.2.3.1.1), p. 164 (functoriality in `X`). Let `π : Y ⟶ X` be étale. The
affine complex of `Y` is the restriction of the one of `X` by `affineRestriction`. On normalized
cochains of the étale rings this is the restriction of the étale rings
(`affineToNormalized_restrict`), and the same holds after restriction to the presentations
(`restrictKan_restrict`).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison Masullo.PartII.Chapter3.CompletedFunctoriality
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct

universe u

section General
variable {D : Type*} [Category* D]

private theorem paste_lan {X₀ X₁ X₂ X₃ X₄ X₅ Y₁ : D} {u : X₀ ⟶ X₁} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    {c : X₃ ⟶ X₄} {d : X₄ ⟶ X₅} {m : X₀ ⟶ Y₁} {u' : Y₁ ⟶ X₂} {w : Y₁ ⟶ X₃} {q : Y₁ ⟶ X₄}
    (h₁ : u ≫ a = m ≫ u') (h₂ : u' ≫ b = w) (h₃ : w ≫ c = q) :
    u ≫ (a ≫ b) ≫ c ≫ d = m ≫ q ≫ d := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]

private theorem paste_plus {X₀ X₁ X₂ X₃ X₄ X₅ : D} {a : X₀ ⟶ X₁} (e : X₂ ≅ X₁) {b : X₂ ⟶ X₃}
    {i : X₃ ⟶ X₄} {b' : X₁ ⟶ X₄} {d : X₄ ⟶ X₅} {r : X₀ ⟶ X₅} (h : b ≫ i = e.hom ≫ b')
    (h' : a ≫ b' ≫ d = r) : (a ≫ e.inv) ≫ b ≫ i ≫ d = r := by
  rw [reassoc_of% h, Category.assoc, Iso.inv_hom_id_assoc, h']

private theorem paste_presentations {X₀ X₁ X₂ X₃ Z₂ Z₃ : D} {a : X₀ ⟶ X₁} {k : X₁ ⟶ X₂}
    {n : X₂ ⟶ Z₂} {e : Z₂ ⟶ Z₃} {b : X₀ ⟶ Z₂} {s : X₂ ⟶ X₃} {l : X₃ ⟶ Z₃} {z : X₁ ⟶ X₃}
    (h₁ : a ≫ k ≫ n = b) (h₂ : n ≫ e = s ≫ l) (h₃ : z = k ≫ s) : a ≫ z ≫ l = b ≫ e := by
  rw [← h₁, h₃]
  simp only [Category.assoc, h₂]

private theorem paste_unit {O O' R R' E E' : D} {η : O' ⟶ O} (a : R ≅ O) (a' : R' ≅ O')
    {r : R ⟶ R'} {o : O ⟶ O'} {e : R ⟶ E} {e' : R' ⟶ E'} {t : E ⟶ E'}
    (h₁ : r ≫ a'.hom = a.hom ≫ o) (h₂ : e ≫ t = r ≫ e') (h₃ : η ≫ o = 𝟙 O') :
    η ≫ (a.inv ≫ e) ≫ t = a'.inv ≫ e' := by
  have h₄ : a.inv ≫ r = o ≫ a'.inv :=
    (Iso.inv_comp_eq a).mpr (((Iso.eq_comp_inv a').mpr h₁).trans (Category.assoc _ _ _))
  rw [Category.assoc, h₂, reassoc_of% h₄, reassoc_of% h₃]

end General

section Kan
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X)
  [Etale π] {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {F : Masullo.PartII.Chapter2.Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)}
  {F' : Masullo.PartII.Chapter2.Chart (π ≫ f) ⥤ CosimplicialObject (ModuleCat.{u} A)}
  {M : X.AffineEtaleᵒᵖ ⥤ CosimplicialObject (ModuleCat.{u} A)}
  {M' : Y.AffineEtaleᵒᵖ ⥤ CosimplicialObject (ModuleCat.{u} A)}
  (η : F' ⟶ restrictChart π f ⋙ F) (t : F ⟶ Chart.toAffineEtale f ⋙ M)
  (t' : F' ⟶ Chart.toAffineEtale (π ≫ f) ⋙ M') (r : (etaleComp π).op ⋙ M ⟶ M')

local notation "P" => Chart.toAffineEtale f
local notation "PY" => Chart.toAffineEtale (π ≫ f)
local notation "v" => restrictChart π f
local notation "w" => Functor.op (etaleComp π)
local notation "Nm" => Masullo.PartII.Chapter2.normalizedCochains
local notation "Res" => restrictToPresentations f
local notation "ResY" => restrictToPresentations (π ≫ f)

/-- The compatibility of the maps `t` and `t'` with the restriction maps `η` and `r`. -/
@[expose] def RestrictSquare : Prop :=
  ∀ (c : Masullo.PartII.Chapter2.Chart (π ≫ f)) (a : SimplexCategory) (x : (F'.obj c).obj a),
    ((r.app (op c.U)).app a).hom (((t.app ((v).obj c)).app a).hom (((η.app c).app a).hom x)) =
      ((t'.app c).app a).hom x

/-- The map `affineRestriction` in nonnegative degrees. -/
@[expose] def kanRestriction : kanCochains F' ⟶
    ((reindex A w).mapHomologicalComplex (.up ℕ)).obj (kanCochains F) :=
  (((PY).lan : (_ ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex (.up ℕ)).map (cochainsMap v η) ≫
    (NatTrans.mapHomologicalComplex (lanRestriction π f) (.up ℕ)).app (Nm F)

theorem affineRestriction_eq : affineRestriction η =
    natPlus.map (kanRestriction π η) ≫ (natPlusIso (reindex A w) (kanCochains F)).inv := by rfl

variable {η t t' r}

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The Kan extension maps commute with the
restriction of the affine complexes. -/
theorem kanMap_restrict (h : RestrictSquare π η t t' r) :
    kanRestriction π η ≫ ((reindex A w).mapHomologicalComplex (.up ℕ)).map (kanMap t) ≫
      normalizedPull w r = kanMap t' := by
  refine kanMap_unique t' _ fun n => ?_
  have h₁ := ((PY).lanAdjunction (ModuleCat.{u} A)).unit.naturality ((cochainsMap v η).f n)
  have h₂ := unit_lanRestriction π f ((Nm F).X n)
  rw [← Functor.lanAdjunction_unit, ← Functor.lanAdjunction_unit] at h₂
  have h₃ : Functor.whiskerLeft v (((P).lanAdjunction (ModuleCat.{u} A)).unit.app ((Nm F).X n)) ≫
      Functor.whiskerLeft v (Functor.whiskerLeft P ((kanMap t).f n)) =
        Functor.whiskerLeft v (normalizedUnit t n) :=
    congrArg (Functor.whiskerLeft v) (kanMap_unit t n)
  refine Eq.trans ?_ ((paste_lan (d := Functor.whiskerLeft PY ((normalizedMap r).f n))
    h₁.symm h₂ h₃).trans ?_)
  · rfl
  · exact NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      Subtype.ext (h c (.mk n) x.val)))

/-- The bounded below form of `kanMap_restrict`, for the map `affineRestriction`. -/
theorem kanMapPlus_restrict (h : RestrictSquare π η t t' r) :
    affineRestriction η ≫ (reindex A w).mapCochainComplexPlus.map (natPlus.map (kanMap t)) ≫
      normalizedPullPlus w r = natPlus.map (kanMap t') := by
  refine paste_plus (natPlusIso (reindex A w) (kanCochains F))
    (natPlusIso_natural (reindex A w) (kanMap t)) ?_
  exact ((congrArg (_ ≫ ·) (natPlus.map_comp _ _).symm).trans (natPlus.map_comp _ _).symm).trans
    (congrArg natPlus.map (kanMap_restrict π h))

private theorem presentations_square :
    ((restrictToPresentations (π ≫ f)).mapHomologicalComplex (.up ℕ)).map (normalizedPull w r) ≫
        restrictNormalized M' =
      ((reindex A v).mapHomologicalComplex (.up ℕ)).map (restrictNormalized M) ≫
        normalizedPull (F := P ⋙ M) (F' := PY ⋙ M') v (Functor.whiskerLeft PY r) :=
  HomologicalComplex.hom_ext _ _ fun _ => NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private theorem presentationsPlus_square :
    (ResY).mapCochainComplexPlus.map (normalizedPullPlus w r) ≫
        (natPlusIso ResY (Nm M')).hom ≫ natPlus.map (restrictNormalized M') =
      (reindex A v).mapCochainComplexPlus.map
          ((natPlusIso Res (Nm M)).hom ≫ natPlus.map (restrictNormalized M)) ≫
        normalizedPullPlus (F := P ⋙ M) (F' := PY ⋙ M') v (Functor.whiskerLeft PY r) := by
  have h₁ := natPlusIso_comp_map (reindex A w) ResY (Nm M) (normalizedPull w r)
  have h₂ := natPlusIso_comp_map Res (reindex A v) (Nm M) (restrictNormalized M)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h₂).symm.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (natPlus.map_comp _ _).symm.trans ((congrArg natPlus.map (presentations_square π)).trans
    (natPlus.map_comp _ _))

private theorem swap_map {K K' : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A)}
    (g : K ⟶ K') : (reindex A v).mapCochainComplexPlus.map ((Res).mapCochainComplexPlus.map g) =
      (ResY).mapCochainComplexPlus.map ((reindex A w).mapCochainComplexPlus.map g) := by rfl

private theorem split_kan : (reindex A v).mapCochainComplexPlus.map (restrictKan t) =
    (ResY).mapCochainComplexPlus.map ((reindex A w).mapCochainComplexPlus.map
        (natPlus.map (kanMap t))) ≫
      (reindex A v).mapCochainComplexPlus.map
        ((natPlusIso Res (Nm M)).hom ≫ natPlus.map (restrictNormalized M)) :=
  ((reindex A v).mapCochainComplexPlus.map_comp _ _).trans
    (congrArg (· ≫ _) (swap_map π (natPlus.map (kanMap t))))

private theorem presentations_kan (h : RestrictSquare π η t t' r) :
    (ResY).mapCochainComplexPlus.map (affineRestriction η) ≫
      (ResY).mapCochainComplexPlus.map ((reindex A w).mapCochainComplexPlus.map
        (natPlus.map (kanMap t))) ≫ (ResY).mapCochainComplexPlus.map (normalizedPullPlus w r) =
          (ResY).mapCochainComplexPlus.map (natPlus.map (kanMap t')) :=
  ((congrArg (_ ≫ ·) ((ResY).mapCochainComplexPlus.map_comp _ _).symm).trans
    ((ResY).mapCochainComplexPlus.map_comp _ _).symm).trans
      (congrArg (ResY).mapCochainComplexPlus.map (kanMapPlus_restrict π h))

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. On the diagrams of presentations the restriction
of the affine complexes is the restriction of normalized cochains. -/
theorem restrictKan_restrict (h : RestrictSquare π η t t' r) :
    (ResY).mapCochainComplexPlus.map (affineRestriction η) ≫
        (reindex A v).mapCochainComplexPlus.map (restrictKan t) ≫
      normalizedPullPlus (F := P ⋙ M) (F' := PY ⋙ M') v (Functor.whiskerLeft PY r) =
        restrictKan t' :=
  paste_presentations (presentations_kan π h) (presentationsPlus_square π) (split_kan π)

end Kan

/-! ### The étale rings -/

section Rings
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X)
  [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) [Smooth f]

/-- Restriction of the cosimplicial modules underlying the étale rings. -/
@[expose] def etaleCosimplicialRestriction :
    (etaleComp π).op ⋙ etaleCosimplicial f N k ⟶ etaleCosimplicial (π ≫ f) N k :=
  Functor.whiskerRight (etalePresheafRestriction π f N k)
    ((Functor.whiskeringRight _ _ _).obj (algebraModule A))

/-- The maps from the factorial limits to the étale rings commute with étale restriction. -/
theorem levelsUnit_restrict : RestrictSquare π (completedLevelsIso π f N k).hom
    (levelsUnit f N k) (levelsUnit (π ≫ f) N k) (etaleCosimplicialRestriction π f N k) := by
  intro c a x
  have h₂ : (algebraModule A).map ((etaleUnit f N k).app ((restrictChart π f).obj c, a)) ≫
      (algebraModule A).map (((etalePresheafRestriction π f N k).app (op c.U)).app a) =
        (algebraModule A).map ((ringsRestriction π f N k).hom.app (c, a)) ≫
          (algebraModule A).map ((etaleUnit (π ≫ f) N k).app (c, a)) :=
    ((algebraModule A).map_comp _ _).symm.trans ((congrArg (algebraModule A).map
      (etalePresheafRestriction_unit π f N k c a)).trans ((algebraModule A).map_comp _ _))
  have h₃ : ((completedLevelsIso π f N k).hom.app c).app a ≫
      limMap ((Functor.curry.map (levelModulesIso π f N k).inv).app (c, a)) = 𝟙 _ :=
    NatTrans.congr_app (NatTrans.congr_app (completedLevelsIso π f N k).hom_inv_id c) a
  exact ConcreteCategory.congr_hom (paste_unit
    ((underlying f N k).app ((restrictChart π f).obj c, a)) ((underlying (π ≫ f) N k).app (c, a))
    (underlying_restrict π f N k (c, a)) h₂ h₃) x

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The identification of the affine complex with the
normalized cochains of the étale rings commutes with étale restriction. -/
theorem affineToNormalized_restrict :
    affineRestriction (completedLevelsIso π f N k).hom ≫
        (reindex A (etaleComp π).op).mapCochainComplexPlus.map (affineToNormalized f N k) ≫
      normalizedPullPlus (etaleComp π).op (etaleCosimplicialRestriction π f N k) =
        affineToNormalized (π ≫ f) N k :=
  kanMapPlus_restrict π (levelsUnit_restrict π f N k)

end Rings

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
