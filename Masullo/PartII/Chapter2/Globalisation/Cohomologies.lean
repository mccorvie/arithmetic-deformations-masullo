module

public import Masullo.PartII.Chapter2.UncompletedSite
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-! # The affine complex `R ↦ C_{H_A}(R)` and its étale and Zariski cohomologies (§II.2.3.1, p. 164)

Complete, Part II, §II.2.3.1 'The complex on the étale site', p. 164.

The affine functor `R ↦ C_{H_A}(R) = colim_V C_{H_A,V}(R)` is the left Kan extension of the
diagram `(U, V) ↦ C_{H_A,V}(Γ(U, O_U))` of `Masullo.PartII.Chapter2.cechDiagram` along the
forgetful functor from the charts to (the opposite of) the small affine étale site of `X`. Its
termwise sheafification is its étale hypersheafification, because the complex is bounded below.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The forgetful functor from the presentations
`(U, V)` to the opposite of the small affine étale site of `X`; the arrows of `Chart f` point in
the direction of the maps on rings, so the target is the opposite category. -/
@[expose] def Chart.toAffineEtale : Chart f ⥤ (X.AffineEtale)ᵒᵖ where
  obj C := op C.U
  map g := g.base.op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Characterizing lemma for `Chart.toAffineEtale` on objects. -/
theorem Chart.toAffineEtale_obj (C : Chart f) : (Chart.toAffineEtale f).obj C = op C.U := by rfl

/-- Characterizing lemma for `Chart.toAffineEtale` on arrows. -/
theorem Chart.toAffineEtale_map {C D : Chart f} (g : C ⟶ D) :
    (Chart.toAffineEtale f).map g = g.base.op := by rfl

/-- Colimits of `A`-modules over the comma categories of `Chart.toAffineEtale`, which are
essentially small. -/
instance instHasColimitsOfShapeCostructuredToAffineEtale (Y : (X.AffineEtale)ᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (Chart.toAffineEtale f) Y) (ModuleCat.{u} A) :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

/-- Left Kan extensions of diagrams of `A`-modules along `Chart.toAffineEtale` exist. -/
instance instHasLeftKanExtensionToAffineEtale (F : Chart f ⥤ ModuleCat.{u} A) :
    (Chart.toAffineEtale f).HasLeftKanExtension F :=
  Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit _ F)

/-- The left Kan extension along `Chart.toAffineEtale` is additive. -/
instance instAdditiveLanToAffineEtale :
    (Functor.lan (Chart.toAffineEtale f) : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).Additive :=
  ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).left_adjoint_additive

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The cosimplicial `A`-modules at level `r` of the
inverse system of envelopes, `[a] ↦ B^a_{U,V,r}`, functorially in the presentation `(U, V)`. The
completed modules `D^a_{U,V} = lim_r B^a_{U,V,r}` of `completedLevels` are the limit over `r`. -/
@[expose] def levelCosimplicial (r : ℕ+) : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A) :=
  Functor.curry.obj (Functor.curry.obj (levelModules f N k) ⋙
    (evaluation ℕ+ᵒᵈ (ModuleCat.{u} A)).obj (OrderDual.toDual r))

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The affine complex of presheaves
`U ↦ colim_V Tot(F_{U,V})` on the small affine étale site of `X` attached to a diagram `F` of
cosimplicial `A`-modules on the presentations: the left Kan extension, along the forgetful functor
from the presentations, of the normalized cochains of `F`. -/
@[expose] def affineComplexOf (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) :=
  ⟨(((Functor.lan (Chart.toAffineEtale f) : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (normalizedCochains F)).extend ComplexShape.embeddingUpNat,
    0, inferInstance⟩

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The affine complex `R ↦ C_{H_A}(R)` of the
global prismatic site, on the small affine étale site of `X`. -/
@[expose] def affineComplex : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) :=
  affineComplexOf f (completedLevels f N k)

/-- Characterizing lemma for `affineComplex`. -/
theorem affineComplex_def :
    affineComplex f N k = affineComplexOf f (completedLevels f N k) := by rfl

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The étale hypersheafification of the affine
complex attached to `F`; since the complex is bounded below it is the termwise sheafification. -/
@[expose] def etaleSheafComplexOf (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex.Plus (Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)) :=
  (presheafToSheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).mapCochainComplexPlus.obj
    (affineComplexOf f F)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The complex `𝒞_{H_A}` of étale sheaves on `X`. -/
@[expose] def etaleSheafComplex : CochainComplex.Plus
    (Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)) :=
  etaleSheafComplexOf f (completedLevels f N k)

/-- Characterizing lemma for `etaleSheafComplex`. -/
theorem etaleSheafComplex_def :
    etaleSheafComplex f N k = etaleSheafComplexOf f (completedLevels f N k) := by rfl

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The étale hypercohomology of the hypersheaf
attached to `F`. -/
@[expose] def etaleCohomologyOf (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    DerivedCategory.Plus (ModuleCat.{u} A) :=
  (derivedGlobalSections A (Scheme.AffineEtale.topology X)).obj
    (DerivedCategory.Plus.Q.obj (etaleSheafComplexOf f F))

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. `C_A^et(X) = RΓ(X_ét, 𝒞_{H_A})`.
Deviation: the small étale site of `X` is replaced by its small affine étale site, which has the
same sheaves (`Scheme.AffineEtale.sheafEquiv`), and `A`-modules are used throughout. -/
@[expose] def etaleCohomology : DerivedCategory.Plus (ModuleCat.{u} A) :=
  etaleCohomologyOf f (completedLevels f N k)

/-- Characterizing lemma for `etaleCohomology`. -/
theorem etaleCohomology_def :
    etaleCohomology f N k = etaleCohomologyOf f (completedLevels f N k) := by rfl

/-! ### The Zariski version -/

section Zariski

open Scheme

variable (X) in
/-- Paper: Complete Equation (II.2.3.1.2), p. 164. The affine opens of `X`, as affine schemes étale
over `X`: an affine open `U` goes to `Spec Γ(X, U) → X`. -/
@[expose] def zariskiToEtale : X.AffineZariskiSite ⥤ X.AffineEtale where
  obj U := haveI := U.2.isOpenImmersion_fromSpec
    Scheme.AffineEtale.mk (R := CommRingCat.of Γ(X, U.toOpens)) U.2.fromSpec
  map {U V} h :=
    haveI := V.2.isOpenImmersion_fromSpec
    haveI := U.2.isOpenImmersion_fromSpec
    MorphismProperty.CostructuredArrow.homMk
      (Opposite.op (X.presheaf.map (homOfLE (AffineZariskiSite.toOpens_mono (leOfHom h))).op))
      trivial (V.2.map_fromSpec U.2 (homOfLE (AffineZariskiSite.toOpens_mono (leOfHom h))).op)
  map_id _ := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Opposite.op (X.presheaf.map_id _)
  map_comp _ _ := by
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact congrArg Opposite.op (X.presheaf.map_comp _ _)

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. The affine complex attached to `F`, restricted
to the affine opens of `X`. -/
@[expose] def zariskiComplexOf (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex.Plus (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} A) :=
  ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
    (zariskiToEtale X).op).mapCochainComplexPlus.obj (affineComplexOf f F)

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. The Zariski hypersheafification
`𝒞_{H_A}^Zar` of the affine complex attached to `F`, a bounded below complex of sheaves on the
small affine Zariski site of `X`, termwise. -/
@[expose] def zariskiSheafComplexOf (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    CochainComplex.Plus (Sheaf (AffineZariskiSite.grothendieckTopology X) (ModuleCat.{u} A)) :=
  (presheafToSheaf (AffineZariskiSite.grothendieckTopology X)
    (ModuleCat.{u} A)).mapCochainComplexPlus.obj (zariskiComplexOf f F)

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. The global sections of a sheaf on the small
affine Zariski site of `X`: the limit of its values over the site. -/
@[expose] def zariskiGlobalSections :
    Sheaf (AffineZariskiSite.grothendieckTopology X) (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  sheafToPresheaf (AffineZariskiSite.grothendieckTopology X) (ModuleCat.{u} A) ⋙ lim

/-- Limits of `A`-modules over the opposite of the small affine Zariski site are additive. -/
instance instAdditiveLimZariski :
    (lim : (X.AffineZariskiSiteᵒᵖ ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A).Additive where
  map_add {F H s t} := by
    refine limit.hom_ext fun j => ?_
    simp only [lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]

/-- Global sections on the Zariski site are additive. -/
instance instAdditiveZariskiGlobalSections :
    (zariskiGlobalSections (A := A) (X := X)).Additive :=
  inferInstanceAs ((sheafToPresheaf (AffineZariskiSite.grothendieckTopology X)
    (ModuleCat.{u} A)) ⋙ lim).Additive

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. `RΓ(X_Zar, 𝒞^Zar)` attached to `F`. -/
@[expose] def zariskiCohomologyOf (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) :
    DerivedCategory.Plus (ModuleCat.{u} A) :=
  (zariskiGlobalSections (A := A) (X := X)).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (zariskiSheafComplexOf f F))

/-- Paper: Complete Equation (II.2.3.1.2), p. 164. `C_A^Zar(X) = RΓ(X_Zar, 𝒞_{H_A}^Zar)`.
Deviation: Zariski sheaves on `X` are taken on the small site of affine opens of `X`, which has the
same sheaves. The map `C_A^Zar(X) → C_A^et(X)` "by the unit of étale sheafification" is `zarToEt`
in `Globalisation.GlobalMaps`. -/
@[expose] def zariskiCohomology : DerivedCategory.Plus (ModuleCat.{u} A) :=
  zariskiCohomologyOf f (completedLevels f N k)

/-- Characterizing lemma for `zariskiCohomology`. -/
theorem zariskiCohomology_def :
    zariskiCohomology f N k = zariskiCohomologyOf f (completedLevels f N k) := by rfl

end Zariski

/-! ### The affine complex is the colimit over generating sets -/

section Colimit

variable {f}

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The finite sets `V` of generators of `Γ(U, O_U)`
over `A₀`, ordered by inclusion: the index category of the colimit
`C_{H_A}(R) = colim_V C_{H_A,V}(R)` for a fixed affine étale `U`. -/
@[expose] def GeneratingSet (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (U : X.AffineEtale) :
    Type u :=
  {V : Finset U.left.unop //
    Function.Surjective (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop))}

/-- Generating sets are ordered by inclusion. -/
instance instPreorderGeneratingSet (U : X.AffineEtale) : Preorder (GeneratingSet f U) :=
  inferInstanceAs (Preorder {V : Finset U.left.unop //
    Function.Surjective (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop))})

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The inclusion of generating sets of a fixed `U`
into the presentations: the arrows `(U, V) → (U, V')` over the identity of `U`. -/
@[expose] def GeneratingSet.toChart (U : X.AffineEtale) : GeneratingSet f U ⥤ Chart f where
  obj V := ⟨U, V.1, V.2⟩
  map h := ⟨𝟙 U, fun _ hv => leOfHom h hv⟩
  map_id _ := Chart.Hom.ext rfl
  map_comp _ _ := Chart.Hom.ext (Category.id_comp _).symm

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The canonical cocone from the terms of
`C_{H_A,V}(R)`, `V` running over the generating sets of `R = Γ(U, O_U)`, to the value at `U` of
the left Kan extension, in a fixed cosimplicial degree `n`. -/
@[expose] def generatingSetCocone (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) (n : ℕ)
    (U : X.AffineEtale) :
    Cocone (GeneratingSet.toChart U ⋙ (normalizedCochains F).X n) where
  pt := ((Functor.lan (Chart.toAffineEtale f)).obj ((normalizedCochains F).X n)).obj (op U)
  ι :=
    { app := fun V => by
        exact (((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit.app
          ((normalizedCochains F).X n)).app ((GeneratingSet.toChart U).obj V)
      naturality := fun V W h => by
        have := (((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit.app
          ((normalizedCochains F).X n)).naturality ((GeneratingSet.toChart U).map h)
        have this' : ((normalizedCochains F).X n).map ((GeneratingSet.toChart U).map h) ≫
            (((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit.app
              ((normalizedCochains F).X n)).app ((GeneratingSet.toChart U).obj W) =
            (((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit.app
              ((normalizedCochains F).X n)).app ((GeneratingSet.toChart U).obj V) ≫
              ((Functor.lan (Chart.toAffineEtale f)).obj ((normalizedCochains F).X n)).map
                (𝟙 (op U)) := this
        erw [CategoryTheory.Functor.map_id, Category.comp_id] at this'
        exact this'.trans (Category.comp_id _).symm }

section

private theorem coh336_finiteType (C : Chart f) : (chartScalars f C.U).FiniteType := by
  let := (chartScalars f C.U).toAlgebra
  exact Algebra.FiniteType.of_surjective (R := A ⧸ G.I)
    (MvPolynomial.aeval (Subtype.val : C.V → C.U.left.unop)) C.generates

-- A comma object supplies finite generation on U even without smoothness of f.
private theorem coh336_pullback_finiteType {U : X.AffineEtale} (C : Chart f) (g : U ⟶ C.U) :
    (chartScalars f U).FiniteType := by
  have : Etale U.hom := U.prop
  have hw : Spec.map g.left.unop ≫ C.U.hom = U.hom := by simpa using g.w
  have : LocallyOfFiniteType (Spec.map g.left.unop ≫ C.U.hom) := by
    rw [hw]
    infer_instance
  have hg : g.left.unop.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1
      (locallyOfFiniteType_of_comp _ C.U.hom)
  rw [← chartScalars_comp f g]
  exact hg.comp (coh336_finiteType C)

private theorem coh336_superset {U : X.AffineEtale} (h : (chartScalars f U).FiniteType)
    (S : Finset U.left.unop) : ∃ V : GeneratingSet f U, S ⊆ V.1 := by
  classical
  let := (chartScalars f U).toAlgebra
  obtain ⟨V, hV⟩ := (show Algebra.FiniteType (A ⧸ G.I) U.left.unop from h).out
  refine ⟨⟨V ∪ S, fun y => ?_⟩, Finset.subset_union_right⟩
  have hy : y ∈ Algebra.adjoin (A ⧸ G.I) (V : Set U.left.unop) := hV ▸ Algebra.mem_top
  have hy' : y ∈ Algebra.adjoin (A ⧸ G.I) (↑(V ∪ S) : Set U.left.unop) :=
    Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left) hy
  rw [Algebra.adjoin_eq_range] at hy'
  exact hy'

-- Include the presentations over the identity of U in the pointwise Kan diagram.
private def coh336_inclusion (U : X.AffineEtale) :
    GeneratingSet f U ⥤ CostructuredArrow (Chart.toAffineEtale f) (op U) where
  obj V := CostructuredArrow.mk (Y := (GeneratingSet.toChart U).obj V) (𝟙 (op U))
  map h := CostructuredArrow.homMk ((GeneratingSet.toChart U).map h) (Category.comp_id _)
  map_id V := CostructuredArrow.hom_ext _ _ ((GeneratingSet.toChart U).map_id V)
  map_comp g h := CostructuredArrow.hom_ext _ _ ((GeneratingSet.toChart U).map_comp g h)

private theorem coh336_final (U : X.AffineEtale) : (coh336_inclusion (f := f) U).Final := by
  classical
  have : IsDirectedOrder (GeneratingSet f U) := by
    constructor
    intro V W
    obtain ⟨T, hT⟩ := coh336_superset (coh336_finiteType ((GeneratingSet.toChart U).obj V))
      (V.1 ∪ W.1)
    exact ⟨T, Finset.subset_union_left.trans hT, Finset.subset_union_right.trans hT⟩
  refine Functor.final_of_exists_of_isFiltered _ (fun d => ?_) (fun {d V} s t => ?_)
  · let g : U ⟶ d.left.U := d.hom.unop
    obtain ⟨V, hV⟩ := coh336_superset (coh336_pullback_finiteType d.left g)
      (d.left.V.image g.left.unop)
    exact ⟨V, ⟨CostructuredArrow.homMk
      ⟨g, fun v hv => hV (Finset.mem_image_of_mem _ hv)⟩ (Category.comp_id d.hom)⟩⟩
  · have he : s = t := by
      refine CostructuredArrow.hom_ext _ _ (Chart.Hom.ext (Quiver.Hom.op_inj ?_))
      exact (Category.comp_id _).symm.trans
        ((CostructuredArrow.w s).trans ((CostructuredArrow.w t).symm.trans (Category.comp_id _)))
    exact ⟨V, 𝟙 V, by rw [he]⟩

end

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. For a fixed affine étale `U`, the value at `U`
of the left Kan extension is the colimit `colim_V C_{H_A,V}(R)` over the finite generating sets
`V` of `R = Γ(U, O_U)` ordered by inclusion, as in `C_{H_A}(R)` (Definition II.1.6.1.1): when `U`
has a finite generating set `V₀`, the generating sets with the identity of `U` are cofinal in the
comma category of the Kan extension, since a chart `(W, V', g : U → W)` maps to
`(U, g^*V' ∪ V₀, 1)`. When `U` has no finite generating set both sides are zero.

Deviation (generality): this is the general Kan construction, an extension of the paper, for an
arbitrary morphism `f` to `Spec A₀`. Nothing is asserted about filteredness, which fails without a
finiteness hypothesis: for `U = X = Spec ℚ` over `A₀ = ℤ` there is no finite generating set and
the index category is empty. The case of the paper, `X` smooth over `A₀`, is
`generatingSetCocone_filtered`. -/
theorem generatingSetCocone_isColimit (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A))
    (n : ℕ) (U : X.AffineEtale) : Nonempty (IsColimit (generatingSetCocone F n U)) := by
  have := coh336_final (f := f) U
  let D := (normalizedCochains F).X n
  let L := Chart.toAffineEtale f
  let E := Functor.LeftExtension.mk (L.lan.obj D) (L.lanUnit.app D)
  have h : IsColimit (E.coconeAt (op U)) :=
    Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ (L.lanUnit.app D) (op U)
  refine ⟨IsColimit.ofIsoColimit
    ((Functor.Final.isColimitWhiskerEquiv (coh336_inclusion U) _).symm h)
    (Cocone.ext (Iso.refl _) (fun V => ?_))⟩
  simp only [Iso.refl_hom, Category.comp_id, generatingSetCocone, Functor.lanAdjunction_unit]
  exact (congrArg (fun g => (L.lanUnit.app D).app ((GeneratingSet.toChart U).obj V) ≫ g)
    ((L.lan.obj D).map_id (op U))).trans (Category.comp_id _)

/-- A finite set containing a generating set generates. -/
private theorem ii23Fix_generates_mono {U : X.AffineEtale} {V W : Finset U.left.unop}
    (h : V ⊆ W) (hV : Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop))) :
    Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : W → U.left.unop)) := by
  intro y
  obtain ⟨x, rfl⟩ := hV y
  refine ⟨MvPolynomial.rename (fun v : V => (⟨v.1, h v.2⟩ : W)) x, ?_⟩
  exact MvPolynomial.eval₂Hom_rename _ _ _ _

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. For `X` smooth over `A₀` the finite generating
sets of `Γ(U, O_U)` over `A₀` are nonempty and directed under inclusion. -/
theorem generatingSet_isFiltered [Smooth f] (U : X.AffineEtale) :
    IsFiltered (GeneratingSet f U) := by
  classical
  have hne : Nonempty (GeneratingSet f U) := by
    obtain ⟨C, rfl⟩ := exists_chart (f := f) U
    exact ⟨⟨C.V, C.generates⟩⟩
  have hdir : IsDirectedOrder (GeneratingSet f U) := ⟨fun V W =>
    ⟨⟨V.1 ∪ W.1, ii23Fix_generates_mono Finset.subset_union_left V.2⟩,
      (Finset.subset_union_left : V.1 ⊆ V.1 ∪ W.1),
      (Finset.subset_union_right : W.1 ⊆ V.1 ∪ W.1)⟩⟩
  infer_instance

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. For `X` smooth over `A₀` and `U` affine étale
over `X`, the finite generating sets `V` of `R = Γ(U, O_U)` form a *filtered* category, and
`C_{H_A}(R)` is in each degree the filtered colimit `colim_V C_{H_A,V}(R)`. A finite generating
set exists because `R` is of finite type over `A₀`; the union of two generating sets is a common
upper bound. -/
theorem generatingSetCocone_filtered [Smooth f]
    (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) (n : ℕ) (U : X.AffineEtale) :
    IsFiltered (GeneratingSet f U) ∧ Nonempty (IsColimit (generatingSetCocone F n U)) :=
  ⟨generatingSet_isFiltered U, generatingSetCocone_isColimit F n U⟩

end Colimit

/-! ### Derived reductions -/

section Reduction

/-- Paper: Complete §II.2.3.1, p. 165. The derived tensor product `K ⊗^L_A M` of a bounded below
complex with an `A`-module `M` placed in degree zero, in `D(A)`. -/
@[expose] def derivedTensorModule (M : ModuleCat.{u} A) :
    DerivedCategory.Plus (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Plus.ι ⋙
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct A).tensor).flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)

/-- Characterizing lemma for `derivedTensorModule` on objects. -/
theorem derivedTensorModule_obj (M : ModuleCat.{u} A)
    (K : DerivedCategory.Plus (ModuleCat.{u} A)) :
    (derivedTensorModule M).obj K =
      (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct A).tensor).obj
        (DerivedCategory.Plus.ι.obj K)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) := by rfl

/-- Paper: Complete §II.2.3.1, p. 165. The derived reduction `K ⊗^L_A A/J` of a bounded below
complex by an ideal `J` of `A`, in `D(A)`. -/
@[expose] def derivedReduceBy (J : Ideal A) :
    DerivedCategory.Plus (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  derivedTensorModule (ModuleCat.of A (A ⧸ J))

/-- Characterizing lemma for `derivedReduceBy`. -/
theorem derivedReduceBy_def (J : Ideal A) :
    derivedReduceBy J = derivedTensorModule (ModuleCat.of A (A ⧸ J)) := by rfl

/-- Paper: Complete §II.2.3.1, p. 165. The `q`th cohomology `A`-module of an object of `D(A)`. -/
@[expose] def cohomologyModule (q : ℤ) : DerivedCategory (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} A) q

end Reduction

/-! ### The first arrow of the crystalline comparison -/

section ChartMap

variable {f}

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The complex `C_{H_A,V}(R)` of the presentation
`C = (U, V)`, `R = Γ(U, O_U)`, attached to `F`, in nonnegative degrees: the normalized cochains of
`[a] ↦ F(C)^a`. Its extension by zero to all degrees is the value at `C` of `cechDiagram`. -/
@[expose] def cechNatAt (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) (C : Chart f) :
    CochainComplex (ModuleCat.{u} A) ℕ :=
  (((evaluation (Chart f) (ModuleCat.{u} A)).obj C).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (normalizedCochains F)

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The complex `C_{H_A}(R)`, `R = Γ(U, O_U)`, attached
to `F`, in nonnegative degrees: the value at `U` of the affine complex. -/
@[expose] def affineNatAt (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A))
    (U : X.AffineEtale) : CochainComplex (ModuleCat.{u} A) ℕ :=
  (((evaluation (X.AffineEtaleᵒᵖ) (ModuleCat.{u} A)).obj (op U)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj
    (((Functor.lan (Chart.toAffineEtale f) : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (normalizedCochains F))

/-- Characterizing lemma: the extension by zero of `affineNatAt` is the value at `U` of
`affineComplexOf`, termwise. -/
theorem affineNatAt_X (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A)) (U : X.AffineEtale)
    (n : ℕ) : (affineNatAt F U).X n =
      ((Functor.lan (Chart.toAffineEtale f)).obj ((normalizedCochains F).X n)).obj (op U) := by rfl

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The map `C_{H_A,V}(R) → C_{H_A}(R)` of complexes
to the filtered colimit of Definition II.1.6.1.1 (the unit of the left Kan extension at the
presentation `(U, V)`), the first arrow of (II.2.3.2.1). It is natural in the presentation. -/
@[expose] def chartToAffineNat (F : Chart f ⥤ CosimplicialObject (ModuleCat.{u} A))
    (C : Chart f) : cechNatAt F C ⟶ affineNatAt F C.U :=
  (((evaluation (Chart f) (ModuleCat.{u} A)).obj C).mapHomologicalComplex
    (ComplexShape.up ℕ)).map
    ((NatTrans.mapHomologicalComplex
      ((Chart.toAffineEtale f).lanAdjunction (ModuleCat.{u} A)).unit (ComplexShape.up ℕ)).app
      (normalizedCochains F))

end ChartMap

end Masullo.PartII.Chapter2
