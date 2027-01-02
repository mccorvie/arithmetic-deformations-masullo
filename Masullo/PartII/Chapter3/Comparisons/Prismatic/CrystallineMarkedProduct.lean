module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedProductEdge

/-!
# The comparison on the product of charts with the simplex category
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct

open CategoryTheory Limits HomologicalComplex DerivedCategory Masullo.Roos
open Masullo.Foundations.PrismaticSite.SectionModels CobarRestriction
open Masullo.ADIV.Interpolation.HodgeTateSpectral CrystallineTower.Finite SimplexEdges
attribute [local instance] HasDerivedCategory.standard diagram_injectives openLimits
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts
  AffineCris.cochainSigns

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section
variable {I : Type u} [SmallCategory I] {R : Type u} [CommRing R]
  {D : I × SimplexCategory ⥤ ModuleCat.{u} R} (J : InjectiveResolution D)
  {V : CochainComplex (I × SimplexCategory ⥤ ModuleCat.{u+1} R) ℕ}
  {Z : CochainComplex (ModuleCat.{u+1} R) ℕ}

local notation "P" => I × SimplexCategory
local notation "Z₀" => complexFunctor.obj D

variable (e : (CochainComplex.single₀ _).obj (D ⋙ ModuleCat.uliftFunctor.{u+1,u} R) ⟶ V)
  (b : V ⟶ (mc ((Functor.whiskeringRight (I × SimplexCategory) (ModuleCat.{u} R)
        (ModuleCat.{u+1} R)).obj (ModuleCat.uliftFunctor.{u+1,u} R))).obj (cobar D))

/-- Coefficient edge with precisely the domain used in the product comparison. -/
@[expose] def coefficient :
    largeDiagram (simplexComplex.obj D) ⟶ pos (L.obj V) :=
  ObjectProperty.homMk ((altIsoInt (ModuleCat.uliftFunctor.{u+1,u} R) D).inv ≫ jInt e)

theorem coefficient_quasiIso (he : QuasiIso e) : QuasiIso (coefficient e).hom :=
  quasiIso_comp (altIsoInt (ModuleCat.uliftFunctor.{u+1,u} R) D).inv (jInt e) (hφ' := jInt_quasiIso e he)

private def transfer : pos (L.obj V) ⟶ largeDiagram (L.obj J.cocomplex) :=
  let U := ModuleCat.uliftFunctor.{u+1,u} R
  ObjectProperty.homMk (extendMap (L.map (b ≫
      (mc ((Functor.whiskeringRight (I × SimplexCategory) _ _).obj U)).map (lift J))) emb ≫
    (raisedTotal J.cocomplex).hom)

private theorem coefficient_transfer (he : e ≫ b = mapAug (ModuleCat.uliftFunctor.{u+1,u} R) (cobarι D)) :
    coefficient e ≫ transfer J b = largeMap (resolutionJ J) := by
  let U := ModuleCat.uliftFunctor.{u+1,u} R
  let t := b ≫ (mc ((Functor.whiskeringRight (I × SimplexCategory) _ _).obj U)).map (lift J)
  have h : e ≫ t = mapAug U J.ι := by
    dsimp only [t]
    rw [← Category.assoc, he, mapAug, Category.assoc, ← Functor.map_comp, lift_fac]
    rfl
  have k := jInt_natural e (mapAug U J.ι) t (𝟙 _) (by rw [Category.id_comp, ← comp_f, h])
  rw [alt.map_id, extendMap_id, Category.id_comp] at k
  apply ObjectProperty.hom_ext
  change ((altIsoInt U D).inv ≫ jInt e) ≫ extendMap (L.map t) emb ≫
    (raisedTotal J.cocomplex).hom = _
  erw [Category.assoc, ← Category.assoc (jInt e), k, raised_j, Iso.inv_hom_id_assoc]
  rfl

local instance productConst : (Functor.const (P) (C := ModuleCat.{u+1} R)).Additive :=
  ⟨by intros; rfl⟩
local instance chartConstLarge : (Functor.const I (C := ModuleCat.{u+1} R)).Additive :=
  ⟨by intros; rfl⟩

private theorem cone_transfer
    (s : constant (I × SimplexCategory) Z ⟶ V)
    (b : V ⟶ (mc ((Functor.whiskeringRight (I × SimplexCategory) (ModuleCat.{u} R)
        (ModuleCat.{u+1} R)).obj (ModuleCat.uliftFunctor.{u+1,u} R))).obj (cobar D))
    (r : Z ⟶ (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj (complexFunctor.obj D))
    (hs : s ≫ b = (mc (Functor.const (I × SimplexCategory))).map r ≫
      (mc ((Functor.whiskeringRight (I × SimplexCategory) _ _).obj
        (ModuleCat.uliftFunctor.{u+1,u} R))).map (evaluationCone D)) :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    let W := (Functor.whiskeringRight I _ _).obj U
    let y := coneEdge (I := I) (Z := Z₀) (evaluationCone D ≫ lift J)
    StrictCone.into (coneEdge s) ≫ (mz lim).map (transfer J b).hom =
      extendMap r emb ≫ StrictCone.into (Z := (mc U).obj Z₀) ((mc W).map y) ≫
        (mz lim).map (mapHomologicalComplexExtendIso W (L.obj J.cocomplex) emb).hom := by
  intro U W y
  let t := b ≫ (mc ((Functor.whiskeringRight (I × SimplexCategory) _ _).obj U)).map (lift J)
  let d : constant (I × SimplexCategory) (complexFunctor.obj D) ⟶ J.cocomplex := evaluationCone D ≫ lift J
  let w : constant (I × SimplexCategory) ((mc U).obj Z₀) ⟶ _ :=
    (mc ((Functor.whiskeringRight (I × SimplexCategory) _ _).obj U)).map d
  let v := L.map t ≫ (totalIso U J.cocomplex).hom
  have h : s ≫ t = (mc (Functor.const (I × SimplexCategory))).map r ≫ w := by
    dsimp only [t, w, d]
    erw [← Category.assoc, hs, Category.assoc]
  have h₁ : coneEdge s ≫ L.map t =
      (mc (Functor.const I)).map r ≫ coneEdge (I := I) (Z := (mc U).obj Z₀) w :=
    a_natural (X := constant I Z) (Y := constant I ((mc U).obj Z₀)) s w t
      ((mc (Functor.const I)).map r) h
  have h₂ : coneEdge (I := I) (Z := (mc U).obj Z₀) w ≫ (totalIso U J.cocomplex).hom =
      (mc W).map y :=
    a_totalIso (X := constant I Z₀) U d
  have h₃ : coneEdge s ≫ v = (mc (Functor.const I)).map r ≫ (mc W).map y := by
    erw [← Category.assoc, h₁, Category.assoc, h₂]
    rfl
  have hv : (transfer J b).hom = extendMap v emb ≫
      (mapHomologicalComplexExtendIso W (L.obj J.cocomplex) emb).hom := by
    dsimp only [v]
    rw [extendMap_comp, Category.assoc]
    rfl
  erw [hv, Functor.map_comp, ← Category.assoc, StrictCone.into_natural _ _ r v h₃, Category.assoc]

/-- The strict product cone computes restriction after the coefficient edge.
Only the coefficient resolutions must be quasi-isomorphic. -/
theorem product
    (s : constant (I × SimplexCategory) Z ⟶ V)
    (b : V ⟶ (mc ((Functor.whiskeringRight (I × SimplexCategory) (ModuleCat.{u} R)
        (ModuleCat.{u+1} R)).obj (ModuleCat.uliftFunctor.{u+1,u} R))).obj (cobar D))
    (r : Z ⟶ (mc (ModuleCat.uliftFunctor.{u+1,u} R)).obj (complexFunctor.obj D))
    (he : QuasiIso e)
    (hb : e ≫ b = mapAug (ModuleCat.uliftFunctor.{u+1,u} R) (cobarι D))
    (hs : s ≫ b = (mc (Functor.const (I × SimplexCategory))).map r ≫
      (mc ((Functor.whiskeringRight (I × SimplexCategory) _ _).obj
        (ModuleCat.uliftFunctor.{u+1,u} R))).map (evaluationCone D)) :
    Q.map (extendMap r emb) ≫ (cofaceRoosIso J).inv ≫ chartLimitMap (coefficient e) =
      Q.map (StrictCone.into (coneEdge s)) ≫ chartUnit (pos (L.obj V)) := by
  have ht := coefficient_transfer J e b hb
  have hq : QuasiIso (transfer J b).hom := by
    refine quasiIso_of_comp_left (coefficient e).hom _ (hφ := coefficient_quasiIso e he)
      (hφφ' := ?_)
    change QuasiIso (coefficient e ≫ transfer J b).hom
    rw [ht]
    exact largeMap_quasiIso _ (j_quasiIso J.ι inferInstance)
  have := chartLimitMap_isIso (transfer J b) hq
  rw [← cancel_mono (chartLimitMap (transfer J b))]
  rw [Category.assoc, Category.assoc, ← chartLimitMap_comp, ht, coface_edge]
  erw [Category.assoc (Q.map (StrictCone.into _)), ← chartUnit_natural (transfer J b),
    ← Q.map_comp_assoc (StrictCone.into (coneEdge s)), cone_transfer J s b r hs,
    Q.map_comp (extendMap r emb), Category.assoc (Q.map (extendMap r emb))]
  rfl

end

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarProduct
