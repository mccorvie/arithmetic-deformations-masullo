module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleStandardCoverings
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Image
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening
import StacksFrontier.AlgebraicGeometry.Topologies.CechVanishingBaseChangeCoefficientsSmallFamilies
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RestrictScalarsBaseChange
import StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleBaseChangeNaturality
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComparisonAtTheFibreProducts
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComplexAlongASliceFunctor
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComplexOverTheTerminalSlice
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingOnCofinalCoveringsLargeCoefficients
import StacksFrontier.CategoryTheory.Sites.Continuous.CoveringPullbacks
import StacksFrontier.CategoryTheory.Sites.UniverseLiftDerived
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Sites.Adjunction
import StacksFrontier.AlgebraicGeometry.Thickenings.Affine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.SmallEtaleFibreProductComparison

/-! Complete III.4.2.3.4, pp. 318–319. Étale charts on bounded thickenings. -/

public section

noncomputable section

namespace Masullo.ADIII.RamifiedCrisObj

open CategoryTheory Limits Opposite AlgebraicGeometry NumberField

private theorem lift_square {P V W U P' V' W' U' : Scheme.{0}}
    {p : P ⟶ V} {q : P ⟶ W} {g : V ⟶ U} {h : W ⟶ U}
    {p' : P' ⟶ V'} {q' : P' ⟶ W'} {g' : V' ⟶ U'} {h' : W' ⟶ U'}
    {r : P ⟶ P'} {s : V ⟶ V'} {t : W ⟶ W'} {u : U ⟶ U'}
    [UniversalHomeomorphism r] [UniversalHomeomorphism s] [Etale p'] [Etale h']
    (hb : IsPullback p q g h) (hp : r ≫ p' = p ≫ s) (hq : r ≫ q' = q ≫ t)
    (hg : s ≫ g' = g ≫ u) (hh : IsPullback t h h' u) (he : p' ≫ g' = q' ≫ h') :
    IsPullback p' q' g' h' := by
  let a := pullback.lift p' q' he
  have ha : a ≫ pullback.fst g' h' = p' := pullback.lift_fst _ _ _
  have ha' : a ≫ pullback.snd g' h' = q' := pullback.lift_snd _ _ _
  have h₁ : IsPullback ((r ≫ a) ≫ pullback.snd g' h') p h' (s ≫ g') := by
    rw [Category.assoc, ha', hq, hg]
    exact hb.flip.paste_horiz hh
  have h₂ : IsPullback (r ≫ a) p (pullback.fst g' h') s :=
    h₁.of_right (by rw [Category.assoc, ha, hp]) (IsPullback.of_hasPullback _ _).flip
  have h₃ : UniversalHomeomorphism (r ≫ a) := by
    rw [universalHomeomorphism_iff]
    exact MorphismProperty.of_isPullback h₂.flip ((universalHomeomorphism_iff s).mp inferInstance)
  have hthree : MorphismProperty.HasTwoOutOfThreeProperty
      (@UniversalHomeomorphism.{0} : MorphismProperty Scheme.{0}) := inferInstance
  have : MorphismProperty.HasOfPrecompProperty
      (@UniversalHomeomorphism.{0} : MorphismProperty Scheme.{0})
      (@UniversalHomeomorphism.{0} : MorphismProperty Scheme.{0}) :=
    hthree.toHasOfPrecompProperty
  have : UniversalHomeomorphism a := MorphismProperty.of_precomp (W := @UniversalHomeomorphism)
    (W' := @UniversalHomeomorphism) r a inferInstance h₃
  have : Etale (a ≫ pullback.fst g' h') := ha.symm ▸ ‹Etale p'›
  have : Etale a := Etale.of_comp a (pullback.fst g' h')
  have : IsIso a := isIso_of_weaklyEtale_of_universalHomeomorphism a
  exact IsPullback.of_iso_pullback ⟨he⟩ (asIso a) ha ha'

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : Over (specB H)}

private theorem thickening_affine (T : RamifiedCrisObj M X) (h : IsAffine T.U.left) :
    IsAffine T.T.left :=
  Stacks.Thickenings.isAffine_of_isThickening (i := T.i) ⟨T.isClosed, chart_thickening_surjective T⟩

variable (G : X.left.Etale ⥤ RamifiedCrisObj M X)

private def underlyingScheme : X.left.Etale ⥤ Scheme where
  obj U := (G.obj U).T.left
  map f := (G.map f).t.left
  map_id U := by rw [G.map_id]; rfl
  map_comp g h := by rw [G.map_comp]; rfl

private theorem chart_homeo (U : X.left.Etale) : UniversalHomeomorphism (G.obj U).i := by
  have := (G.obj U).isClosed
  exact Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective (G.obj U).i
    (chart_thickening_surjective (G.obj U))

private theorem chart_preserves (e : ∀ U, (G.obj U).U ≅ U)
    (he : ∀ {U V} (f : V ⟶ U), (G.map f).u ≫ (e U).hom = (e V).hom ≫ f)
    (hc : ∀ {U V} (f : V ⟶ U), IsRamifiedCrisEtaleArrow M (G.map f)) :
    PreservesLimitsOfShape WalkingCospan (underlyingScheme G) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro V W U g h hfg
  let p := pullback.fst g h
  let q := pullback.snd g h
  let D := smallEtaleToScheme X.left
  let E := underlyingScheme G
  have hsmall := IsPullback.map D (IsPullback.of_hasPullback g h)
  let w (U : X.left.Etale) := (D.mapIso (e U)).symm
  have hw {U V : X.left.Etale} (f : V ⟶ U) :
      D.map f ≫ (w U).hom = (w V).hom ≫ (G.map f).u.left := by
    have ht : f ≫ (e U).inv = (e V).inv ≫ (G.map f).u := by
      apply (cancel_mono (e U).hom).mp
      rw [Category.assoc, Category.assoc, he, Iso.inv_hom_id, Category.comp_id,
        Iso.inv_hom_id_assoc]
    exact (D.map_comp _ _).symm.trans ((congrArg D.map ht).trans (D.map_comp _ _))
  have hb := hsmall.of_iso (w _) (w _) (w _) (w _) (hw p) (hw q) (hw g) (hw h)
  have hP := chart_homeo G (pullback g h)
  have hV := chart_homeo G V
  have hh := (hc h).1
  have hp := (hc p).1
  refine ⟨_, p, q, IsPullback.of_hasPullback g h, ?_⟩
  refine lift_square (r := (G.obj (pullback g h)).i) (s := (G.obj V).i)
    (p' := (G.map p).t.left) (h' := (G.map h).t.left) hb (G.map p).comm
    (G.map q).comm (G.map g).comm (hc h).2 ?_
  change E.map p ≫ E.map g = E.map q ≫ E.map h
  rw [← E.map_comp, ← E.map_comp, pullback.condition]

private theorem chart_affine (e : ∀ U, (G.obj U).U ≅ U)
    {U : X.left.Etale} (h : IsAffine U.left) : IsAffine ((underlyingScheme G).obj U) := by
  let w : (G.obj U).U.left ≅ U.left := (smallEtaleToScheme X.left).mapIso (e U)
  exact thickening_affine (G.obj U) (IsAffine.of_isIso w.hom)

private theorem chart_standard (e : ∀ U, (G.obj U).U ≅ U)
    (he : ∀ {U V} (f : V ⟶ U), (G.map f).u ≫ (e U).hom = (e V).hom ≫ f)
    (hc : ∀ {U V} (f : V ⟶ U), IsRamifiedCrisEtaleArrow M (G.map f))
    {U : X.left.Etale} (E : PreZeroHypercover.{0} U)
    (h : IsSmallEtaleStandardCovering X.left E) [IsAffine ((underlyingScheme G).obj U)] :
    IsStandardCovering .etale (fun i ↦ (underlyingScheme G).obj (E.X i))
      (fun i ↦ (underlyingScheme G).map (E.f i)) := by
  obtain ⟨_, hs⟩ := h
  refine ⟨hs.finite_index, fun i ↦ chart_affine G e (hs.affine_source i), ?_,
    fun i ↦ (hc (E.f i)).1⟩
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨u, rfl⟩ := chart_thickening_surjective (G.obj U) x
  let w (V : X.left.Etale) := (smallEtaleToScheme X.left).mapIso (e V)
  have hw : (w U).hom u ∈ ⋃ i, Set.range (E.f i).left := by
    rw [hs.jointly_surjective]
    exact Set.mem_univ _
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp hw
  obtain ⟨v, hv⟩ := (w (E.X i)).hom.surjective y
  have hb : (G.map (E.f i)).u.left ≫ (w U).hom = (w (E.X i)).hom ≫ (E.f i).left :=
    congrArg (fun f : (G.obj (E.X i)).U ⟶ U ↦ f.left) (he (E.f i))
  have hh := congrArg (fun f : (G.obj (E.X i)).U.left ⟶ U.left ↦ f v) hb
  change (w U).hom ((G.map (E.f i)).u.left v) = (E.f i).left ((w (E.X i)).hom v) at hh
  have hvu : (G.map (E.f i)).u.left v = u := (w U).hom.injective (hh.trans (hv ▸ hy))
  have ht := congrArg (fun f : (G.obj (E.X i)).U.left ⟶ (G.obj U).T.left ↦ f v) (G.map (E.f i)).comm
  refine Set.mem_iUnion.mpr ⟨i, (G.obj (E.X i)).i v, ?_⟩
  exact ht.trans (congrArg (G.obj U).i.base hvu)

section BaseChange

open scoped TensorProduct

variable (C : RamifiedCrisCrystal M X)

private def restrictTensor {A B : RamifiedCrisObj M X} (f : A ⟶ B) :
    letI : Algebra Γ(B.T.left, ⊤) Γ(A.T.left, ⊤) := f.t.left.appTop.hom.toAlgebra
    letI := C.modStruct B
    TensorProduct Γ(B.T.left, ⊤) Γ(A.T.left, ⊤) (C.sheaf.obj.obj (op B)) →+
      C.sheaf.obj.obj (op A) :=
  letI : Algebra Γ(B.T.left, ⊤) Γ(A.T.left, ⊤) := f.t.left.appTop.hom.toAlgebra
  letI := C.modStruct B
  letI := C.modStruct A
  letI : Module Γ(B.T.left, ⊤) (C.sheaf.obj.obj (op A)) :=
    Module.compHom (C.sheaf.obj.obj (op A)) f.t.left.appTop.hom
  (TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun m ↦ a • C.sheaf.obj.map f.op m
          map_add' := fun m₁ m₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun r m ↦ by
            change a • C.sheaf.obj.map f.op (r • m) =
              (f.t.left.appTop r) • (a • C.sheaf.obj.map f.op m)
            rw [C.map_smul f r m, smul_comm] }
      map_add' := fun a₁ a₂ ↦ by ext m; exact add_smul a₁ a₂ _
      map_smul' := fun r a ↦ by
        ext m
        change (f.t.left.appTop r * a) • C.sheaf.obj.map f.op m =
          (f.t.left.appTop r) • (a • C.sheaf.obj.map f.op m)
        rw [mul_smul] } :
    TensorProduct Γ(B.T.left, ⊤) Γ(A.T.left, ⊤) (C.sheaf.obj.obj (op B)) →ₗ[Γ(B.T.left, ⊤)]
      C.sheaf.obj.obj (op A)).toAddMonoidHom

variable (U : X.left.Etale)

private def compareApp [IsAffine ((underlyingScheme G).obj U)] (Z : (Over U)ᵒᵖ) :
    letI : Module Γ(((underlyingScheme G).obj U), ⊤) (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
    letI : Module Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤)
      (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
    ((Over.post (underlyingScheme G)).op ⋙
      baseChangeAbelianPresheaf ((underlyingScheme G).obj U) (C.sheaf.obj.obj (op (G.obj U)))).obj Z ⟶
      ((Over.forget U).op ⋙ G.op ⋙ C.sheaf.obj ⋙
        forget₂ (ModuleCat.{1} (ULift.{1} (𝓞 H))) AddCommGrpCat.{1}).obj Z := by
  let : Module Γ(((underlyingScheme G).obj U), ⊤) (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
  let : Module Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤)
      (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
  let f := G.map Z.unop.hom
  let e : ULift.{0} Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤) ≃+* Γ((G.obj U).T.left, ⊤) := ULift.ringEquiv
  let S := ((overAffineAlgΓBase (terminalOver ((underlyingScheme G).obj U))).obj
    ((Over.post (underlyingScheme G)).obj Z.unop)).unop
  let i : S ≃+* Γ((G.obj Z.unop.left).T.left, ⊤) := RingEquiv.refl _
  let a := algebraMap (ULift.{0} Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤)) S
  let b := f.t.left.appTop.hom
  let : Algebra Γ((G.obj U).T.left, ⊤) Γ((G.obj Z.unop.left).T.left, ⊤) := b.toAlgebra
  let := C.modStruct (G.obj U)
  have hs : ∀ t, i (a t) = b (e t) := overAffineAlgΓBase_algebraMap (terminalOver ((underlyingScheme G).obj U))
    ((Over.post (underlyingScheme G)).obj Z.unop)
  exact AddCommGrpCat.ofHom ((restrictTensor C f).comp
    (Stacks.RingSquare.tensorMap a b e i hs Algebra.smul_def (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)))

private theorem compare_bijective [hU : IsAffine ((underlyingScheme G).obj U)] (Z : (Over U)ᵒᵖ)
    (h : IsAffine ((underlyingScheme G).obj Z.unop.left)) :
    Function.Bijective (compareApp G C U Z).hom := by
  let : Algebra Γ((G.obj U).T.left, ⊤) Γ((G.obj Z.unop.left).T.left, ⊤) :=
    (G.map Z.unop.hom).t.left.appTop.hom.toAlgebra
  let := C.modStruct (G.obj U)
  let : Module Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤)
      (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
  unfold compareApp
  dsimp only
  exact (C.baseChange_bijective (G.map Z.unop.hom) h hU).comp
    (Stacks.RingSquare.bijective_tensorMap _ _ _ _ _ _ _ _)

private def compareTensor [IsAffine ((underlyingScheme G).obj U)] :
    letI : Module Γ(((underlyingScheme G).obj U), ⊤) (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
    letI : Module Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤)
      (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
    (Over.post (underlyingScheme G)).op ⋙
      baseChangeAbelianPresheaf ((underlyingScheme G).obj U) (C.sheaf.obj.obj (op (G.obj U))) ⟶
      (Over.forget U).op ⋙ G.op ⋙ C.sheaf.obj ⋙
        forget₂ (ModuleCat.{1} (ULift.{1} (𝓞 H))) AddCommGrpCat.{1} := by
  let : Module Γ(((underlyingScheme G).obj U), ⊤) (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
  let : Module Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤)
      (C.sheaf.obj.obj (op (G.obj U))) := C.modStruct (G.obj U)
  refine { app := compareApp G C U, naturality := ?_ }
  intro V W f
  apply AddCommGrpCat.hom_ext
  refine Stacks.Sites.addHom_ext_tmul (Rr := ULift.{0} Γ((terminalOver ((underlyingScheme G).obj U)).left, ⊤)) ?_
  intro a m
  let := C.modStruct (G.obj V.unop.left)
  let := C.modStruct (G.obj W.unop.left)
  let k := G.map f.unop.left
  let g := G.map V.unop.hom
  let h := G.map W.unop.hom
  have hg : k ≫ g = h := (G.map_comp _ _).symm.trans (congrArg G.map (Over.w f.unop))
  let a' : Γ((G.obj V.unop.left).T.left, ⊤) := a
  change k.t.left.appTop a' • C.sheaf.obj.map h.op m =
    C.sheaf.obj.map k.op (a' • C.sheaf.obj.map g.op m)
  have hc : C.sheaf.obj.map h.op = C.sheaf.obj.map g.op ≫ C.sheaf.obj.map k.op := by
    rw [← hg, op_comp, C.sheaf.obj.map_comp]
  rw [C.map_smul k, hc]
  rfl

open Stacks.CechSite

private theorem chart_cech (e : ∀ U, (G.obj U).U ≅ U)
    (he : ∀ {U V} (f : V ⟶ U), (G.map f).u ≫ (e U).hom = (e V).hom ≫ f)
    (hc : ∀ {U V} (f : V ⟶ U), IsRamifiedCrisEtaleArrow M (G.map f))
    (E : PreZeroHypercover.{0} U) (h : IsSmallEtaleStandardCovering X.left E)
    (n : ℕ) (hn : 0 < n) :
    IsZero (cechCohomology E (G.op ⋙ C.sheaf.obj ⋙
      forget₂ (ModuleCat.{1} (ULift.{1} (𝓞 H))) AddCommGrpCat.{1}) n) := by
  let Y := (underlyingScheme G).obj U
  have ha := h.isAffine X.left
  have hY : IsAffine ((underlyingScheme G).obj U) := chart_affine G e ha.1
  let N := C.sheaf.obj.obj (op (G.obj U))
  let : Module Γ(Y, ⊤) N := C.modStruct (G.obj U)
  let : Module Γ((terminalOver Y).left, ⊤) N := C.modStruct (G.obj U)
  let v : Over U ⥤ Over Y := Over.post (underlyingScheme G)
  let B := sliceImageFamily E v
  have : ∀ (m : ℕ) (i : Fin (m + 1) → B.I₀), HasProduct (fun a ↦ Over.mk (B.f (i a))) :=
    fun m i ↦ Stacks.Sites.hasProduct_over_fin m _ (fun _ _ _ ↦ inferInstance)
  have : HasFiniteLimits (Over (Over.mk (𝟙 Y))) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : ∀ (m : ℕ) (i : Fin (m + 1) → (toTerminalSliceFamily B).I₀),
      HasProduct (fun a ↦ Over.mk ((toTerminalSliceFamily B).f (i a))) :=
    fun _ _ ↦ inferInstance
  have := chart_preserves G e he hc
  have hiso : ∀ (m : ℕ) (i : Fin (m+1) → E.I₀),
      IsIso (cechProductMapOfSliceFunctor E v m i) := fun m i ↦ by
    have : PreservesLimit (Discrete.functor (fun a ↦ Over.mk (E.f (i a)))) v :=
      Stacks.Sites.preservesLimit_fibreProducts_overPost (underlyingScheme G) E
        (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance) m i
    exact isIso_cechProductMapOfSliceFunctor E v m i
  have hslice := isZero_sliceCechCohomology_of_isZero_of_sliceFunctor E v
    (baseChangeAbelianPresheaf Y N) hiso n
    (isZero_sliceCechCohomology_of_isZero_cechCohomology_toTerminalSliceFamily
      B (baseChangeAbelianPresheaf Y N) n
      (isZero_cechCohomology_succ_baseChange_of_smallFamily Y N .etale
        (toTerminalSliceFamily B) (chart_standard G e he hc E h) n hn))
  refine isZero_cechCohomology_of_isoAtFibreProducts E (compareTensor G C U) ?_ n hslice
  intro m i
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (compare_bijective G C U _ (chart_affine G e (isAffine_left_piObj X.left ha.1 E ha.2 m i)))

end BaseChange

section ForgetScalars
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (R : Type 1) [CommRing R]
    [HasSheafify J (ModuleCat.{1} R)] [HasSheafify J Ab.{1}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{1} R) Ab.{1})]

/-- Flatness over the integers makes extension of scalars preserve monomorphisms. -/
private theorem extend_mono [Module.Flat ℤ R] :
    (ModuleCat.extendScalars.{0, 1, 1} (Int.castRingHom R)).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    let N := (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R)
    let e : N ≃+ R := AddEquiv.refl R
    have : Module.Flat ℤ N := Module.Flat.of_linearEquiv e.toIntLinearEquiv
    exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap (M := N) f.hom
        ((ModuleCat.mono_iff_injective _).mp hf))

/-- Over a flat base, the left adjoint to the forgetful functor preserves
monomorphisms pointwise. This applies both to presheaves and to diagrams. -/
private theorem forget_leftAdjoint (D : Type 1) [Category.{0} D] [Module.Flat ℤ R] :
    ∃ L : Ab.{1} ⥤ ModuleCat.{1} R,
      Nonempty (L ⊣ forget₂ (ModuleCat.{1} R) Ab.{1}) ∧
      ((Functor.whiskeringRight D _ _).obj L).PreservesMonomorphisms := by
  let E := (forget₂ (ModuleCat.{1} ℤ) Ab.{1}).asEquivalence
  let L := E.symm.functor ⋙ ModuleCat.extendScalars.{0, 1, 1} (Int.castRingHom R)
  have := extend_mono R
  refine ⟨L, ⟨E.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{1} (Int.castRingHom R))⟩, ⟨fun {X Y} f hf => ?_⟩⟩
  have h' (i : D) : Mono ((Functor.whiskerRight f L).app i) := by
    have := (NatTrans.mono_iff_mono_app _).mp hf i
    exact L.map_mono _
  exact NatTrans.mono_of_mono_app (Functor.whiskerRight f L)

/-- Over a flat base, forgetting the module structure preserves injective sheaves. -/
private theorem forget_injective [Module.Flat ℤ R] :
    (sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).PreservesInjectiveObjects := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := forget_leftAdjoint R Cᵒᵖ
  have : (Sheaf.composeAndSheafify J L).PreservesMonomorphisms := by
    have : (sheafToPresheaf J Ab.{1}).PreservesMonomorphisms := inferInstance
    have : (presheafToSheaf J (ModuleCat.{1} R)).PreservesMonomorphisms := inferInstance
    infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J adj)

/-- Forgetting scalars on sheaves preserves addition of morphisms. -/
private theorem forget_additive :
    (sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).Additive := ⟨by intros; rfl⟩

attribute [local instance] forget_additive

/-- The forgetful functor on module sheaves is exact. -/
private theorem forget_exact :
    (sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).IsLeftAdjoint ∧
      (sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).IsRightAdjoint := by
  let U := forget₂ (ModuleCat.{1} R) Ab.{1}
  let adj := (ModuleCat.restrictCoextendScalarsAdj.{1} (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{1} ℤ) Ab.{1}))
  let e : Sheaf.composeAndSheafify J U ≅ sheafCompose J U :=
    Functor.isoWhiskerLeft (sheafCompose J U)
      (asIso (sheafificationAdjunction J Ab.{1}).counit)
  have : (ModuleCat.coextendScalars.{0, 1, 1} (Int.castRingHom R)).IsRightAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{1} (Int.castRingHom R)).isRightAdjoint
  have hL : (sheafCompose J U).IsLeftAdjoint :=
    ((Sheaf.adjunction J adj).ofNatIsoLeft e).isLeftAdjoint
  have hR : (sheafCompose J U).IsRightAdjoint :=
    (Sheaf.adjunction J ((Adjunction.ofIsRightAdjoint (forget₂ (ModuleCat.{1} ℤ) Ab.{1})).comp
      (ModuleCat.extendRestrictScalarsAdj.{1} (Int.castRingHom R)))).isRightAdjoint
  exact ⟨hL, hR⟩

private theorem isZero_of_forget_sections [Module.Flat ℤ R]
    [EnoughInjectives (Sheaf J (ModuleCat.{1} R))] [EnoughInjectives (Sheaf J Ab.{1})]
    (P : Sheaf J (ModuleCat.{1} R)) (U : C) (n : ℕ)
    (h : IsZero ((((sheafSections J Ab.{1}).obj (op U)).rightDerived n).obj
      ((sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})).obj P))) :
    IsZero (((sheafToPresheaf J (ModuleCat.{1} R) ⋙
      (CategoryTheory.evaluation _ _).obj (op U)).rightDerived n).obj P) := by
  let V := forget₂ (ModuleCat.{1} R) Ab.{1}
  let F := sheafCompose J V
  let G := sheafToPresheaf J (ModuleCat.{1} R) ⋙ (CategoryTheory.evaluation _ _).obj (op U)
  let B := (sheafSections J Ab.{1}).obj (op U)
  have : F.Additive := forget_additive J R
  have : F.PreservesInjectiveObjects := forget_injective J R
  obtain ⟨hl, hr⟩ := forget_exact J R
  have hL : F.IsLeftAdjoint := hl
  have hR : F.IsRightAdjoint := hr
  let e := Functor.rightDerivedIsoOfSquare F G B V (Iso.refl _) n
  have hz : IsZero (V.obj ((G.rightDerived n).obj P)) := h.of_iso (e.app P)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply V.map_injective
  rw [V.map_id, V.map_zero]
  exact hz.eq_of_src _ _

end ForgetScalars

private theorem flat_lifted_integers (H : Type) [Field H] [NumberField H] :
    Module.Flat ℤ (ULift.{1} (𝓞 H)) := by
  have h : Module.IsTorsionFree ℤ (ULift.{1} (𝓞 H)) := by
    constructor
    intro r hr x y hxy
    change r • x = r • y at hxy
    rw [zsmul_eq_mul, zsmul_eq_mul] at hxy
    refine mul_left_cancel₀ ?_ hxy
    intro eq
    have h := congrArg (ULift.ringEquiv (R := 𝓞 H)) eq
    rw [map_intCast, map_zero] at h
    exact hr.ne_zero (Int.cast_eq_zero.mp h)
  infer_instance

/-- Paper: Complete III.4.2.3.4, p. 319. The sheaf obtained from one
cartesian family of lifts is acyclic on every affine étale chart. -/
theorem lifted_chart_acyclic
    [HasSheafify X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))]
    [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))]
    (e : ∀ U, (G.obj U).U ≅ U)
    (he : ∀ {U V} (f : V ⟶ U), (G.map f).u ≫ (e U).hom = (e V).hom ≫ f)
    (hc : ∀ {U V} (f : V ⟶ U), IsRamifiedCrisEtaleArrow M (G.map f))
    (C : RamifiedCrisCrystal M X)
    (P : Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (i : P.obj ≅ G.op ⋙ C.sheaf.obj) (U : X.left.Etale) (hU : IsAffine U.left) (p : ℕ) :
    IsZero (((sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (CategoryTheory.evaluation _ _).obj (op U)).rightDerived (p+1)).obj P) := by
  let R := ULift.{1} (𝓞 H)
  let J := X.left.smallEtaleTopology
  let V := forget₂ (ModuleCat.{1} R) Ab.{1}
  have : Module.Flat ℤ R := flat_lifted_integers H
  have hA : HasSheafify J Ab.{1} := inferInstanceAs (HasSheafify X.left.smallEtaleTopology Ab.{1})
  have : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
    let b := equivSmallModel.{1} X.left.Etale
    let K := b.inverse.inducedTopology J
    have : (b.functor.sheafPushforwardContinuous Ab.{1} J K).IsEquivalence :=
      inferInstanceAs ((b.sheafCongr J K Ab.{1}).inverse.IsEquivalence)
    have : HasSheafify K Ab.{1} := Functor.IsDenseSubsite.hasSheafify_of_isEquivalence J K b.functor
    exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J Ab.{1}
  have : EnoughInjectives (Sheaf J Ab.{1}) := IsGrothendieckAbelian.enoughInjectives.{1}
  have : HasExt.{1} (Sheaf J Ab.{1}) := inferInstance
  let Q := (sheafCompose J V).obj P
  let w : Q.obj ≅ G.op ⋙ C.sheaf.obj ⋙ V := Functor.isoWhiskerRight i V
  let Q' : Sheaf J Ab.{1} := ⟨_, (Presheaf.isSheaf_of_iso_iff (J := J) w).mp Q.property⟩
  let φ : Q ≅ Q' := ObjectProperty.isoMk _ w
  refine isZero_of_forget_sections J R P U (p+1) ?_
  apply IsZero.of_iso _ (((sheafSections J Ab.{1}).obj (op U)).rightDerived (p+1) |>.mapIso φ)
  exact Stacks.CechSite.isZero_rightDerived_sheafSections_of_cechCohomology_isZero.{1, 0}
    J (smallEtaleAffineObjects X.left) (smallEtaleStandardCoverings X.left)
    (smallEtaleStandardCoverings_hasProducts X.left)
    (smallEtaleStandardCoverings_covObjects X.left)
    (smallEtaleStandardCoverings_cofinal X.left)
    Q' (fun E hE n hn ↦ chart_cech G C _ e he hc E.val hE n hn)
    U hU (p+1) (Nat.succ_pos _)

end Masullo.ADIII.RamifiedCrisObj
