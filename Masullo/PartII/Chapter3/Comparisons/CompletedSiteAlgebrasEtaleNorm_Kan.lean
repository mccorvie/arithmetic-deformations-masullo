module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Cochains

/-!
# The affine complex as the normalized cochains of the étale rings

Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. Before any
completion, the affine complex `U ↦ C_{H_A}(Γ(U, O_U))` is the complex of normalized cochains of the
cosimplicial rings `etalePresheaf`. The isomorphism `affineIso` is the Kan extension map of the
unit `etalePresheafUnit`, so on each chart it carries `C_{H_A,V}(R) → C_{H_A}(R)` to the normalized
cochains of the map of rings `etaleUnit`.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct

universe u

section Plus
variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]

/-- A complex in nonnegative degrees as a bounded below complex. -/
@[expose] def natPlus : CochainComplex C ℕ ⥤ CochainComplex.Plus C where
  obj K := ⟨K.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩
  map g := ObjectProperty.homMk (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)
  map_id K := ObjectProperty.hom_ext _ (HomologicalComplex.extendMap_id K _)
  map_comp g h := ObjectProperty.hom_ext _ (HomologicalComplex.extendMap_comp g h _)

/-- An additive functor commutes with the extension by zero. -/
@[expose] def natPlusIso (T : C ⥤ E) [T.Additive] (K : CochainComplex C ℕ) :
    T.mapCochainComplexPlus.obj (natPlus.obj K) ≅
      natPlus.obj ((T.mapHomologicalComplex (.up ℕ)).obj K) :=
  ObjectProperty.isoMk _ (HomologicalComplex.mapHomologicalComplexExtendIso T K
    ComplexShape.embeddingUpNat).symm

theorem natPlusIso_natural (T : C ⥤ E) [T.Additive] {K K' : CochainComplex C ℕ} (g : K ⟶ K') :
    T.mapCochainComplexPlus.map (natPlus.map g) ≫ (natPlusIso T K').hom =
      (natPlusIso T K).hom ≫ natPlus.map ((T.mapHomologicalComplex (.up ℕ)).map g) :=
  ObjectProperty.hom_ext _
    (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality T K g _)

end Plus

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)

local notation "ℭ" => Masullo.PartII.Chapter2.Chart f
local notation "π" => Chart.toAffineEtale f
local notation "R" => rings f N k
local notation "E" => etaleRings f N k
local notation "Md" => algebraModule A
local notation "Fc" => completedLevels f N k

/-- The cosimplicial modules underlying the étale rings, as a presheaf on the affine étale site. -/
@[expose] def etaleCosimplicial : X.AffineEtaleᵒᵖ ⥤ CosimplicialObject (ModuleCat.{u} A) :=
  etalePresheaf f N k ⋙ (Functor.whiskeringRight _ _ _).obj Md

local notation "M" => etaleCosimplicial f N k

/-- The unit of the étale rings on underlying modules, from the factorial limits `D^a_{U,V}`. -/
@[expose] def levelsUnit : Fc ⟶ π ⋙ M where
  app c :=
    { app := fun a => (underlying f N k).inv.app (c, a) ≫
        (Md).map (((etalePresheafUnit f N k).app c).app a)
      naturality := fun a a' θ => by
        have h := (underlying f N k).inv.naturality (show (c, a) ⟶ (c, a') from (𝟙 _, θ))
        have h' := ((etalePresheafUnit f N k).app c).naturality θ
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (_ ≫ ·) ?_
        exact ((Md).map_comp _ _).symm.trans ((congrArg (Md).map h').trans ((Md).map_comp _ _)) }
  naturality c c' g := by
    refine NatTrans.ext (funext fun a => ?_)
    have h := (underlying f N k).inv.naturality (show (c, a) ⟶ (c', a) from (g, 𝟙 _))
    have h' := NatTrans.congr_app ((etalePresheafUnit f N k).naturality g) a
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    exact ((Md).map_comp _ _).symm.trans ((congrArg (Md).map h').trans ((Md).map_comp _ _))

/-- On the factorial limits computed in algebras, the unit on modules is the map of rings
`etaleUnit`. -/
theorem levelsUnit_apply (c : ℭ) (a : SimplexCategory) (x : (R).obj (c, a)) :
    (((levelsUnit f N k).app c).app a).hom (((underlying f N k).hom.app (c, a)).hom x) =
      ((etaleUnit f N k).app (c, a)).hom x :=
  congrArg (fun y : (R).obj (c, a) => ((etaleUnit f N k).app (c, a)).hom y)
    (ConcreteCategory.congr_hom ((underlying f N k).hom_inv_id_app (c, a)) x)

/-- The étale rings are the filtered colimits of the factorial rings, after the algebra structure
is forgotten. -/
theorem levelsUnit_filtered [Smooth f] : FilteredUnit (levelsUnit f N k) where
  lift U a V z := by
    obtain ⟨V', g, y, hy⟩ := etale_lift f N k U a V z
    exact ⟨V', g, ((underlying f N k).hom.app ((GeneratingSet.toChart U).obj V', a)).hom y,
      (levelsUnit_apply f N k _ a y).trans hy⟩
  zero U a V y hy := by
    obtain ⟨x, rfl⟩ := ((underlying f N k).app
      ((GeneratingSet.toChart U).obj V, a)).toLinearEquiv.surjective y
    obtain ⟨V', g, hz⟩ := etale_zero f N k U a V x ((levelsUnit_apply f N k _ a x).symm.trans hy)
    refine ⟨V', g, ?_⟩
    let g' : ((GeneratingSet.toChart U).obj V, a) ⟶ ((GeneratingSet.toChart U).obj V', a) :=
      ((GeneratingSet.toChart U).map g, 𝟙 a)
    have h := ConcreteCategory.congr_hom ((underlying f N k).hom.naturality g') x
    have hz' : ((R).map g').hom x = 0 := hz
    refine h.symm.trans ?_
    exact (congrArg ((underlying f N k).hom.app ((GeneratingSet.toChart U).obj V', a)).hom
      hz').trans (map_zero _)

/-- The normalized cochains of the étale rings, as a complex of presheaves of modules. -/
@[expose] def etaleNormalized : CochainComplex (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) ℕ :=
  normalizedCochains M

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The map from the affine complex to the normalized
cochains of the étale rings: the extension along the unit of the left Kan extension of the
normalized cochains of `etaleUnit`. -/
@[expose] def affineToNormalized :
    affineComplex f N k ⟶ natPlus.obj (etaleNormalized f N k) :=
  natPlus.map (kanMap (levelsUnit f N k))

theorem kanMap_levels_isIso [Smooth f] : IsIso (kanMap (levelsUnit f N k)) :=
  kanMap_isIso (levelsUnit_filtered f N k)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164, and Theorem II.3.7.1.4, pp. 205–206. Before
completion the normalized cochains of the étale rings are the affine complex, by the Kan extension
map. -/
theorem affineToNormalized_isIso [Smooth f] : IsIso (affineToNormalized f N k) :=
  have := kanMap_levels_isIso f N k
  Functor.map_isIso natPlus (kanMap (levelsUnit f N k))

/-- The affine complex is the complex of normalized cochains of the étale rings. -/
@[expose] def affineIso [Smooth f] : affineComplex f N k ≅ natPlus.obj (etaleNormalized f N k) :=
  haveI := affineToNormalized_isIso f N k
  asIso (affineToNormalized f N k)

theorem affineIso_hom [Smooth f] : (affineIso f N k).hom = affineToNormalized f N k := by rfl

/-- On the map `C_{H_A,V}(R) → C_{H_A}(R)` of one presentation, the identification is the map of
rings `etaleUnit`, in each degree. -/
theorem affineToNormalized_chart (c : ℭ) (n : ℕ) (x : ((normalizedCochains Fc).X n).obj c) :
    ((((kanMap (levelsUnit f N k)).f n).app (op c.U)).hom
      (((chartToAffineNat Fc c).f n).hom x)).val =
      (((levelsUnit f N k).app c).app (.mk n)).hom x.val :=
  kanMap_apply (levelsUnit f N k) n c x

/-- Restriction along a map `U' → U` of affine étale schemes over `X` is the map of étale rings. -/
theorem etaleNormalized_restrict {U U' : X.AffineEtaleᵒᵖ} (g : U ⟶ U') (n : ℕ)
    (x : ((etaleNormalized f N k).X n).obj U) :
    ((((etaleNormalized f N k).X n).map g).hom x).val =
      (((etalePresheaf f N k).map g).app (.mk n)).hom x.val := by rfl

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
