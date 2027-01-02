module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartOpenDescent_Sections
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartOpenDescent_Space
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.OpenSubobject
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.ZariskiDirectImage

/-!
# Descent on a diagram of opens of a small crystalline site

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `r` be a diagram of opens of the scheme `X` of a crystalline situation. Each open `W` gives a
subobject of the final sheaf on the small crystalline site. Its sections over a thickening are the
inclusions of the closed fibre in `W`. For an abelian sheaf `I` on the small crystalline site we
consider the diagram `(opensSections r).obj I` of the sections of `I` on these subobjects, with its
augmentation `opensCone r I` from the global sections.

Assume that for every point of `X` the opens of `r` which contain it form a filtered diagram. If `I`
is injective then the diagram of sections is injective and the augmentation is a limit cone. The
proof moves `I` to the space `X` by the direct image to the Zariski site. The inverse image is exact
on abelian sheaves, hence the direct image of an injective sheaf is injective.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Crystalline Crystalline.GlobalCrystallineSituation
open Crystalline.GlobalCrystallineSituation.SmallSite

universe u

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instHasSheafifyOpensAddCommGrpCat

variable {S : GlobalCrystallineSituation.{u}} {C : Type u} [Preorder C]
  (r : C ⥤ (S.X.Opens)ᵒᵖ)

/-- The subobjects of the final sheaf which are cut out by the opens of a diagram. -/
@[expose] def openDiagram : C ⥤ ((CrystallineThickening S)ᵒᵖ ⥤ Type (u+1))ᵒᵖ where
  obj c := op (under (forgetToOpens S) (r.obj c).unop)
  map k := (underMap (forgetToOpens S) (r.map k).unop).op
  map_id _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl))
  map_comp _ _ := Quiver.Hom.unop_inj (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl))

/-- Sections of an abelian sheaf on the subobjects cut out by the opens of a diagram. -/
@[expose] def opensSections :
    Sheaf (smallTopology S) AddCommGrpCat.{u+1} ⥤ C ⥤ AddCommGrpCat.{u+1} :=
  sheafToPresheaf _ _ ⋙ sectionsOn ⋙ (Functor.whiskeringLeft _ _ _).obj (openDiagram r)

instance opensSections_additive : (opensSections r).Additive where
  map_add := rfl

section Image

variable (I : Sheaf (smallTopology S) AddCommGrpCat.{u+1})

-- The direct image as an extension of `I`.
private def imageExtension : (forgetToOpens S).op.RightExtension I.obj :=
  Functor.RightExtension.mk ((zariskiDirectImage S).obj I).obj
    ((forgetToOpens S).op.ranCounit.app I.obj)

private theorem imageSections_isIso (W : S.X.Opens) :
    IsIso (extensionSections (imageExtension I) W) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (extensionSections_bijective _
    ((forgetToOpens S).op.isPointwiseRightKanExtensionRanCounit I.obj) W)

private def imageIso : (onOpens r).obj ((zariskiDirectImage S).obj I) ≅ (opensSections r).obj I :=
  NatIso.ofComponents (fun c => @asIso _ _ _ _ (extensionSections (imageExtension I) (r.obj c).unop)
    (imageSections_isIso I _))
    fun k => extensionSections_naturality (imageExtension I) (r.map k).unop

/-- If the diagram is filtered at every point, then the sections of an injective abelian sheaf form
an injective diagram of abelian groups. -/
theorem opensSections_injective (hr : ∀ x : S.X, IsFiltered {c : C // x ∈ (r.obj c).unop})
    [Injective I] : Injective ((opensSections r).obj I) :=
  Injective.of_iso (imageIso r I) (onOpens_injective r hr ((zariskiDirectImage S).obj I))

/-- The augmentation. A global section is restricted to the thickenings over each open. -/
@[expose] def opensCone : Cone ((opensSections r).obj I) where
  pt := (globalSections S).obj I
  π :=
    { app := fun c => (Sheaf.ΓNatIsoLim (smallTopology S) AddCommGrpCat.{u+1}).hom.app I ≫
        augment I.obj (limit.cone I.obj) (under (forgetToOpens S) (r.obj c).unop)
      naturality := fun _ _ _ => (Category.id_comp _).trans rfl }

/-- The values of the augmentation are the projections of the global sections. -/
theorem opensCone_evalAt (c : C) (V : CrystallineThickening S)
    (x : (under (forgetToOpens S) (r.obj c).unop).obj (op V)) :
    (opensCone r I).π.app c ≫ evalAt I.obj (op V) x =
      (Sheaf.ΓNatIsoLim (smallTopology S) AddCommGrpCat.{u+1}).hom.app I ≫
        limit.π I.obj (op V) := rfl

-- Every thickening lies over the whole space.
private def whole (V : (CrystallineThickening S)ᵒᵖ) : (under (forgetToOpens S) ⊤).obj V :=
  ULift.up (homOfLE le_top)

private theorem augment_whole_bijective :
    Function.Bijective (augment I.obj (limit.cone I.obj) (under (forgetToOpens S) ⊤)) := by
  have h := (Types.isLimit_iff _).mp
    ⟨isLimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{u+1}) (limit.isLimit I.obj)⟩
  have hx (V) (x : (under (forgetToOpens S) ⊤).obj V) : x = whole V :=
    ULift.down_injective (Subsingleton.elim (α := (forgetToOpens S).obj V.unop ⟶ ⊤) _ _)
  constructor
  · intro s t e
    obtain ⟨y, _, hy⟩ := h (fun V => limit.π I.obj V s) (fun {V W} k =>
      ConcreteCategory.congr_hom (limit.w I.obj k) s)
    exact (hy s fun _ => rfl).trans (hy t fun V =>
      (congrArg (fun q => evalAt I.obj V (whole V) q) e).symm).symm
  · intro t
    obtain ⟨y, hy, _⟩ := h (fun V => evalAt I.obj V (whole V) t) (fun {V W} k =>
      ((show sectionsGroup I.obj _ from t).property k (whole V)).trans
        (congrArg ((show sectionsGroup I.obj (under (forgetToOpens S) ⊤) from t).val W) (hx W _)))
    exact ⟨y, sectionsOn_ext I.obj fun V x => (hy V).trans
      (congrArg ((show sectionsGroup I.obj (under (forgetToOpens S) ⊤) from t).val V)
        (hx V x).symm)⟩

private def wholeIso : (globalSections S).obj I ≅
    (sectionsOn.obj I.obj).obj (op (under (forgetToOpens S) ⊤)) :=
  (Sheaf.ΓNatIsoLim (smallTopology S) AddCommGrpCat.{u+1}).app I ≪≫
    @asIso _ _ _ _ (augment I.obj (limit.cone I.obj) (under (forgetToOpens S) ⊤))
      ((ConcreteCategory.isIso_iff_bijective _).mpr (augment_whole_bijective I))

private theorem wholeIso_restrict (c : C) :
    (wholeIso I).hom ≫ (sectionsOn.obj I.obj).map
      (underMap (forgetToOpens S) (homOfLE (le_top : (r.obj c).unop ≤ ⊤))).op =
      (opensCone r I).π.app c := rfl

private def imageWhole : ((zariskiDirectImage S).obj I).obj.obj (op ⊤) ≅
    (globalSections S).obj I :=
  @asIso _ _ _ _ (extensionSections (imageExtension I) ⊤) (imageSections_isIso I ⊤) ≪≫
    (wholeIso I).symm

private theorem imageWhole_restrict (c : C) :
    ((zariskiDirectImage S).obj I).obj.map (homOfLE (le_top : (r.obj c).unop ≤ ⊤)).op ≫
        extensionSections (imageExtension I) (r.obj c).unop =
      (imageWhole I).hom ≫ (opensCone r I).π.app c := by
  refine (extensionSections_naturality (imageExtension I) (homOfLE le_top)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (wholeIso_restrict r I c))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (extensionSections (imageExtension I) ⊤ ≫ ·) ((wholeIso I).inv_hom_id_assoc _).symm

/-- If the diagram is filtered at every point, then the global sections of an injective abelian
sheaf are the limit of its sections on the subobjects cut out by the opens of the diagram. -/
theorem opensCone_isLimit (hr : ∀ x : S.X, IsFiltered {c : C // x ∈ (r.obj c).unop})
    [Injective I] : Nonempty (IsLimit (opensCone r I)) := by
  obtain ⟨h⟩ := openCone_isLimit r hr ((zariskiDirectImage S).obj I)
  exact ⟨((IsLimit.postcomposeHomEquiv (imageIso r I) _).symm h).ofIsoLimit
    (Cone.ext (imageWhole I) (imageWhole_restrict r I))⟩

end Image

section Limit

/-- The augmentation as a natural map from the global sections to the limit of the sections on the
diagram. -/
@[expose] def opensRestriction : globalSections S ⟶ opensSections r ⋙ lim where
  app I := limit.lift _ (opensCone r I)
  naturality I I' g := by
    refine limit.hom_ext fun c => ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (limit.lift_π (opensCone r I') c)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (limit.lift _ (opensCone r I) ≫ ·)
      (limMap_π ((opensSections r).map g) c)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ ((opensSections r).map g).app c)
      (limit.lift_π (opensCone r I) c)).symm
    refine ConcreteCategory.hom_ext _ _ fun s => sectionsOn_ext I'.obj fun V _ => ?_
    have h := (Sheaf.ΓNatIsoLim (smallTopology S) AddCommGrpCat.{u+1}).hom.naturality g
    exact (congrArg (limit.π I'.obj V) (ConcreteCategory.congr_hom h s)).trans
      (ConcreteCategory.congr_hom (limMap_π g.hom V) _)

theorem opensRestriction_π (I : Sheaf (smallTopology S) AddCommGrpCat.{u+1}) (c : C) :
    (opensRestriction r).app I ≫ limit.π ((opensSections r).obj I) c =
      (opensCone r I).π.app c := limit.lift_π _ _

/-- For an injective abelian sheaf the augmentation is an isomorphism to the limit. -/
theorem opensRestriction_isIso (hr : ∀ x : S.X, IsFiltered {c : C // x ∈ (r.obj c).unop})
    (I : Sheaf (smallTopology S) AddCommGrpCat.{u+1}) [Injective I] :
    IsIso ((opensRestriction r).app I) :=
  let ⟨h⟩ := opensCone_isLimit r I hr
  (h.conePointUniqueUpToIso (limit.isLimit _)).isIso_hom

end Limit

section Evaluation

variable {K : Type*} [Category* K] (T : K ⥤ (CrystallineThickening S)ᵒᵖ) (φ : K ⥤ C)

/-- Let `T` be a diagram of thickenings such that `T k` lies over the open of `φ k`. The sections on
the opens restrict to the values on `T`, naturally in `k` and in the sheaf. -/
@[expose] def opensEvaluation
    (h : ∀ k, (forgetToOpens S).obj (T.obj k).unop ≤ (r.obj (φ.obj k)).unop) :
    opensSections r ⋙ (Functor.whiskeringLeft _ _ _).obj φ ⟶
      sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj T where
  app I :=
    { app := fun k => evalAt I.obj (P := under (forgetToOpens S) (r.obj (φ.obj k)).unop) (T.obj k)
        (ULift.up (homOfLE (h k)))
      naturality := fun k _ t => (evalAt_map I.obj
        (P := under (forgetToOpens S) (r.obj (φ.obj k)).unop) (T.map t) _).symm }
  naturality _ _ _ := rfl

/-- The augmentation followed by this restriction is the value of the global section. -/
theorem opensCone_evaluation
    (h : ∀ k, (forgetToOpens S).obj (T.obj k).unop ≤ (r.obj (φ.obj k)).unop)
    (I : Sheaf (smallTopology S) AddCommGrpCat.{u+1}) (k : K) :
    (opensCone r I).π.app (φ.obj k) ≫ ((opensEvaluation r T φ h).app I).app k =
      (Sheaf.ΓNatIsoLim (smallTopology S) AddCommGrpCat.{u+1}).hom.app I ≫
        limit.π I.obj (T.obj k) := rfl

end Evaluation

end Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent
