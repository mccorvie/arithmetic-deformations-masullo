module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedCurried
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedReindex

/-!
# Extension and change of index on the coefficient edge
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory Limits HomologicalComplex DerivedCategory
open Masullo.Foundations.PrismaticSite.SectionModels
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite SimplexEdges Reindex
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
attribute [local instance] HasDerivedCategory.standard openLimits chartAdd chartEnough AffineCris.cochainSigns

universe u
local notation "E" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation:max "ex" H:arg K:arg => mapHomologicalComplexExtendIso H K E

section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] (F : A ⥤ B) (G : B ⥤ C)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

private theorem exchange_comp (V : CochainComplex A ℕ) :
    (ex (F ⋙ G) V).inv =
      (mz G).map (ex F V).inv ≫ (ex G ((mc F).obj V)).inv := by
  rw [← cancel_epi (ex (F ⋙ G) V).hom, Iso.hom_inv_id, ← Category.assoc, Iso.eq_comp_inv,
    Category.id_comp]
  ext k : 1
  cases h : (E).r k with
  | none => exact (((mc (F ⋙ G)).obj V).isZero_extend_X' E k h).eq_of_src _ _
  | some n =>
    have e := (E).f_eq_of_r_eq_some h
    rw [comp_f, Functor.mapHomologicalComplex_map_f,
      mapHomologicalComplexExtendIso_hom_f _ _ _ e,
      mapHomologicalComplexExtendIso_hom_f _ _ _ e, Functor.comp_map,
      Category.assoc, ← G.map_comp]
    have he : F.map (V.extendXIso E e).inv ≫ (ex F V).inv.f k =
        (((mc F).obj V).extendXIso E e).inv := by
      erw [← cancel_mono ((ex F V).hom.f k), Category.assoc, ← comp_f,
        Iso.inv_hom_id, id_f, Category.comp_id, mapHomologicalComplexExtendIso_hom_f _ _ _ e,
        Iso.inv_hom_id_assoc]
    rw [he]
    rfl

end

section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] (F : A ⥤ B) (G : B ⥤ C)
  [F.Additive] [G.Additive]
  {K L : CochainComplex A ℕ} {X : CochainComplex B ℕ}
  (k : K ⟶ L) (a : X ⟶ (mc F).obj K)

private theorem combine :
    extendMap ((mc G).map (a ≫ (mc F).map k)) E ≫ (ex (F ⋙ G) L).hom =
      (ex G X).hom ≫ (mz G).map (extendMap a E ≫ (ex F K).hom ≫ (mz F).map (extendMap k E)) := by
  rw [← cancel_mono (ex (F ⋙ G) L).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    exchange_comp, Category.assoc, ← Category.assoc ((mz G).map _), ← Functor.map_comp,
    Category.assoc, Category.assoc, mapHomologicalComplexExtendIso_inv_naturality F,
    Iso.hom_inv_id_assoc, ← extendMap_comp, mapHomologicalComplexExtendIso_inv_naturality G,
    Iso.hom_inv_id_assoc]

private theorem cancel_exchange {Y : CochainComplex B ℤ} {Y₁ : CochainComplex B ℕ} {T W : CochainComplex C ℕ}
    (x : (mc G).obj X ⟶ W) (h : W.extend E ⟶ (mz G).obj Y)
    (u : X.extend E ⟶ Y) (v : Y ⟶ X.extend E)
    (hu : u ≫ v = 𝟙 _) (hh : extendMap x E ≫ h = (ex G X).hom ≫ (mz G).map u)
    (b : X ⟶ Y₁) (d : (mc G).obj Y₁ ⟶ T) :
    extendMap x E ≫ h ≫ (mz G).map (v ≫ extendMap b E) ≫ (ex G Y₁).inv ≫ extendMap d E =
      extendMap ((mc G).map b ≫ d) E := by
  rw [← Category.assoc, hh, Category.assoc, ← Functor.map_comp_assoc,
    ← Category.assoc u, hu, Category.id_comp, ← Category.assoc ((mz G).map _),
    mapHomologicalComplexExtendIso_inv_naturality, Category.assoc (ex G X).inv,
    Iso.hom_inv_id_assoc, extendMap_comp]

end

variable {I : Type u} [SmallCategory I] {J : Type (u + 1)} [SmallCategory J]
  {R : Type u} [CommRing R] (e : J ≌ I)
  (Z : I ⥤ CosimplicialObject (CommAlgCat.{u} R))

local notation "D" => Functor.uncurry.obj Z ⋙ forgetMod R
local notation "H" => Functor.obj (Functor.whiskeringLeft _ _ _) e.functor
local notation "K" => diagramComplex (Z ⋙ affineCochains R)
local notation "vp" => reindexComplex e R

variable {V : CochainComplex (I × SimplexCategory ⥤ ModuleCat.{u+1} R) ℕ}
  (a : (CochainComplex.single₀ _).obj ((Functor.uncurry.obj Z ⋙ forgetMod R)
      ⋙ ModuleCat.uliftFunctor.{u+1,u} R) ⟶ V)
  {Y : CochainComplex (I ⥤ ModuleCat.{u+1} R) ℕ}
  {T : CochainComplex (J ⥤ ModuleCat.{u+1} R) ℕ}

/-- Reindex a complex and then apply the given map on nonnegative cochains. -/
@[expose] def across (d : (mc H).obj Y ⟶ T) : (vp).obj (pos Y) ⟶ pos T :=
  ObjectProperty.homMk ((ex H Y).inv ≫ extendMap d E)

theorem across_quasiIso (d : (mc H).obj Y ⟶ T) (hd : QuasiIso d) :
    QuasiIso (across e d).hom :=
  quasiIso_comp (ex H Y).inv (extendMap d E) (hφ' := (quasiIso_extendMap_iff _ E).mpr hd)

theorem curried_extension :
    extendMap (curried e.functor Z).hom E ≫ (ex (raiseDiagram R e) (K)).hom =
      (ex H (alt.obj ((D) ⋙ ModuleCat.uliftFunctor.{u+1,u} R))).hom ≫
        (mz H).map ((altIsoInt (ModuleCat.uliftFunctor.{u+1,u} R) (D)).hom ≫ (kappa Z).hom.hom) := by
  rw [kappa_hom]
  exact combine ((Functor.whiskeringRight I _ _).obj (ModuleCat.uliftFunctor.{u+1,u} R))
    (H) (assembleMap (cofaceChange Z).hom) ((altIso (ModuleCat.uliftFunctor.{u+1,u} R)).hom.app (D))

theorem reindexed_edge (d : (mc H).obj (L.obj V) ⟶ T) :
    extendMap (curried e.functor Z).hom E ≫ (ex (raiseDiagram R e) (K)).hom ≫
        ((vp).map ((kappa Z).inv ≫ CobarProduct.coefficient a)).hom ≫ (across e d).hom =
      extendMap ((mc H).map (j a) ≫ d) E := by
  let t := altIsoInt (ModuleCat.uliftFunctor.{u+1,u} R) (D)
  have hk : (kappa Z).hom.hom ≫ (kappa Z).inv.hom = 𝟙 _ :=
    congrArg (fun x => x.hom) (kappa Z).hom_inv_id
  have ht : (t.hom ≫ (kappa Z).hom.hom) ≫ (kappa Z).inv.hom ≫ t.inv = 𝟙 _ := by
    erw [Category.assoc, ← Category.assoc (kappa Z).hom.hom, hk, Category.id_comp, Iso.hom_inv_id]
  have ht₁ : ((kappa Z).inv ≫ CobarProduct.coefficient a).hom =
      ((kappa Z).inv.hom ≫ t.inv) ≫ extendMap (j a) E := (Category.assoc _ _ _).symm
  change _ ≫ _ ≫ (mz H).map ((kappa Z).inv ≫ CobarProduct.coefficient a).hom ≫ _ = _
  rw [ht₁]
  exact cancel_exchange (H) (curried e.functor Z).hom _ _ _ ht (curried_extension e Z) (j a) d

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
