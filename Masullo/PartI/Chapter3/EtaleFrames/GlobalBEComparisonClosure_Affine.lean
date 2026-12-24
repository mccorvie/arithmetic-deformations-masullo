module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact
import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure_Affine_Imports

/-!
# The strict affine Taylor span with fixed unit

Complete I.3.5.1.1, pp. 98–99. Use the Taylor map on nerves and two
changes of representative. Choose the comparison over Ŝ by the universal
property of derived completion, so the resulting map to the intrinsic
complex represents the specified completion unit.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab Masullo.ADII.Scholze Masullo.ADII.Higher Higher.IAlgebra
  Masullo.Complete.CrystallineSite CrystallineSite.QOmegaAlgebra
open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "Res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "ResA" => IAlgebra.presentation.functor ⋙ restrictTaylor
local notation "H" => algebraMap S Habiro h
local notation "hs" => algebraMap S Sh h
local notation "red" => derivedReduction (H)
local notation "EH" => Ev ⋙ DerivedCategory.Q
local notation "V" => underlying ⋙ DerivedCategory.Q ⋙ Res
local notation "W" => diagramEquivalences (WH) Sm

section DiscreteComparison
local notation "Coeff" => RelativeTotal.restrictAlgebras taylor

private def moduleIso (A : CommAlgCat.{0} Sh) :
    (ModuleCat.restrictScalars taylor).obj (ModuleCat.of Sh A) ≅
      ModuleCat.of Habiro ((Coeff).obj A) :=
  { hom := ModuleCat.homEquiv.symm
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => Algebra.smul_def (taylor r) (show A from x) }
    inv := ModuleCat.homEquiv.symm
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun r x => (Algebra.smul_def (taylor r) (show A from x)).symm }
    hom_inv_id := rfl
    inv_hom_id := rfl }

private def restrictedDiscrete (P : DiscreteAlgebras (CommRingCat.of Sh)) : Totals.Discrete where
  embed := P.embed ⋙ restrictTaylor
  zero_off A I p hp := by
    have hsub := ModuleCat.isZero_iff_subsingleton.mp (P.zero_off A I p hp)
    exact ModuleCat.isZero_iff_subsingleton.mpr hsub
  value A I := (ModuleCat.restrictScalars taylor).mapIso (P.value A I) ≪≫ moduleIso A
  injection A {I J} u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (P.injection A u) x
  map_value {A B} f I := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom (P.map_value f I) x
  unit_value A := P.unit_value A
  mul_value A I J x y := P.mul_value A I J x y

private def restrictEmbed (P : DiscreteModel) :
    (Coeff) ⋙ (RelativeAlgebra.discrete Habiro).embed ≅ P.embed ⋙ ResA :=
  Totals.discreteIso (restrictedDiscrete P.presentation) ≪≫
    Functor.isoWhiskerRight P.embed_presentation.some.symm restrictTaylor

end DiscreteComparison

section Resolution
open Localization.Construction

private theorem weak_reduction {A B : Sm ⥤ CA} {u : A ⟶ B} (hu : W u) (j : Sm) :
    IsIso ((red).map ((EH).map (u.app j))) := by
  have : IsIso ((EH).map (u.app j)) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hu j)
  exact (red).map_isIso _

private theorem across {A B D : Sm ⥤ CA} (f : A ⟶ D) (w : B ⟶ D)
    (hf : ∀ j, IsIso ((red).map ((EH).map (f.app j)))) (hw : W w) :
    ∃ (T : Sm ⥤ CA) (i : T ⟶ A) (g : T ⟶ B), W i ∧
      ∀ j, IsIso ((red).map ((EH).map (g.app j))) := by
  obtain ⟨T, i, g, hi, _, he⟩ := Spans.squares f w hw
  refine ⟨T, i, g, hi, fun j => ?_⟩
  let F := (evaluation Sm _).obj j ⋙ (EH) ⋙ red
  have h : (W).IsInvertedBy F := fun _ _ v hv => weak_reduction hv j
  have : IsIso (F.map w) := h _ hw
  change IsIso (F.map g)
  rw [← isIso_comp_right_iff _ (F.map w), ← F.map_comp]
  apply (NatIso.isIso_map_iff (eqToIso (fac _ h)) (g ≫ w)).mp
  rw [Functor.comp_map, Functor.map_comp, ← he, ← Functor.map_comp]
  apply (NatIso.isIso_map_iff (eqToIso (fac _ h)) (i ≫ f)).mpr
  rw [F.map_comp]
  exact IsIso.comp_isIso' (h _ hi) (hf j)

private theorem restricted_weak {A B : Sm ⥤ IAlgebra} {r : A ⟶ B}
    (hr : diagramEquivalences weakEquivalences Sm r) :
    W (Functor.whiskerRight r (ResA)) := by
  intro X
  have : QuasiIso (underlying.map (r.app X)) := hr X
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (underlying.map (r.app X))
    (ModuleCat.restrictScalars taylor)

/-- Place the affine Taylor map over the chosen replacement of the target.
Only the source has to change once that replacement is fixed. -/
private theorem strictAffine {P : DiscreteModel} (T : Totalization P)
    {Y : Sm ⥤ IAlgebra} (r : Y ⟶ algebraFunctor T)
    (hr : diagramEquivalences weakEquivalences Sm r) :
    ∃ (C : Sm ⥤ CA) (w : C ⟶ habiroAlgebraFunctor) (η : C ⟶ Y ⋙ ResA),
      W w ∧ ∀ j, IsIso ((red).map ((EH).map (η.app j))) := by
  obtain ⟨u, hu⟩ := AlgebraExpansion.exists_comparison
  obtain ⟨e⟩ := Totals.family T (ResA) rfl (restrictEmbed P) Affine.commonFunctor
  obtain ⟨Z, a, b, ha, hb⟩ := Spans.of_iso Spans.squares e
  obtain ⟨D, i, g, hi, hg⟩ := across u a hu ha
  have hm (j : Sm) : IsIso ((red).map ((EH).map ((g ≫ b).app j))) := by
    rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' (hg j) (weak_reduction hb j)
  obtain ⟨C, l, η, hl, hη⟩ := across (g ≫ b) _ hm (restricted_weak hr)
  refine ⟨C, l ≫ i, η, ?_, hη⟩
  intro j
  change QuasiIso ((Ev).map (l.app j ≫ i.app j))
  rw [Functor.map_comp]
  exact quasiIso_comp _ _ (hφ := hl j) (hφ' := hi j)

end Resolution

section Scalars

private theorem restrictedComplete (B : Sm) :
    IsDerivedCompleteAt ((Res).obj (qOmegaSh.obj B)) (H) := by
  let i := qOmegaSh_restrict_iso.app B
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso i _).mpr
    (taylorCompletion_complete (isTaylorCompletion_obj (habiroCohomology.obj B))
      _ (Ideal.mem_span_singleton_self _))

private theorem precompIso {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) (Z : C) :
    Function.Bijective (fun g : Y ⟶ Z => e.hom ≫ g) :=
  ⟨fun _ _ h => (cancel_epi e.hom).mp h, fun f => ⟨e.inv ≫ f, e.hom_inv_id_assoc f⟩⟩

private theorem universalSh (A B : Sm) :
    Function.Bijective (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B => qOmegaShUnit.app A ≫ g) := by
  let K := qOmegaBaseChange.obj (habiroCohomology.obj A)
  have hc := qOmegaSh_complete B
  have hr : Ideal.span (Set.range (fun _ : Fin 1 => algebraMap S Sh h)) =
      Ideal.span {algebraMap S Sh h} := by
    congr 1
    ext x
    simp
  rw [← hr] at hc
  have h₁ : Function.Bijective (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B =>
      qOmegaCompletionUnit.app K ≫ g) :=
    (DerivedCompletion.derivedCompletion_isReflection Sh
      (fun _ : Fin 1 => algebraMap S Sh h)).2 K _ hc
  let e := qOmegaBaseChange.mapIso ((@asIso _ _ _ _ _ isIso_habiroCohomologyUnit).app A)
  have h₂ := precompIso e (qOmegaSh.obj B)
  rw [show (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B => qOmegaShUnit.app A ≫ g) =
    (fun g : K ⟶ qOmegaSh.obj B => e.hom ≫ g) ∘
    (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B => qOmegaCompletionUnit.app K ≫ g) from by
      funext g
      erw [qOmegaShUnit_app, Category.assoc]
      rfl]
  exact h₂.comp h₁

private theorem universalH (A B : Sm) :
    Function.Bijective (fun g : (Res).obj (qOmegaSh.obj A) ⟶ (Res).obj (qOmegaSh.obj B) =>
      qOmegaShRestrictUnit.app A ≫ g) := by
  obtain ⟨e, he, _⟩ := existsUnique_qOmegaSh_restrict_iso
  have h := TaylorNatural.completedUnit_bijective A _ (restrictedComplete B)
  rw [← he, NatTrans.comp_app] at h
  have b := precompIso (e.app A) ((Res).obj (qOmegaSh.obj B))
  simp only [Category.assoc] at h
  exact (Function.Bijective.of_comp_iff _ b).mp h

private theorem restrict_bijective (A B : Sm) :
    Function.Bijective (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B => (Res).map g) := by
  let L := totalDerivedExtensionScalars.{0, 0, 0} taylor
  have h₁ := ((L.adjunction.homEquiv (TaylorNatural.uncompleted.obj A) (qOmegaSh.obj B)).bijective).comp
    (universalSh A B)
  have h : Function.Bijective (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B =>
      qOmegaShRestrictUnit.app A ≫ (Res).map g) := by
    have eq : (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B =>
        qOmegaShRestrictUnit.app A ≫ (Res).map g) =
        (L.adjunction.homEquiv (TaylorNatural.uncompleted.obj A) (qOmegaSh.obj B)) ∘
          (fun g : qOmegaSh.obj A ⟶ qOmegaSh.obj B => qOmegaShUnit.app A ≫ g) := by
      funext g
      erw [Function.comp_apply, Adjunction.homEquiv_unit, Functor.map_comp, qOmegaShRestrictUnit_app,
        Category.assoc]
    rw [eq]
    exact h₁
  exact (Function.Bijective.of_comp_iff' (universalH A B) _).mp h

private theorem liftEndo {J C D : Type*} [Category* J] [Category* C] [Category* D]
    (F : J ⥤ C) (G : C ⥤ D)
    (hb : ∀ i j, Function.Bijective (fun f : F.obj i ⟶ F.obj j => G.map f))
    (e : F ⋙ G ≅ F ⋙ G) :
    ∃ a : F ≅ F, Functor.isoWhiskerRight a G = e := by
  choose f hf using fun i => (hb i i).surjective (e.hom.app i)
  choose g hg using fun i => (hb i i).surjective (e.inv.app i)
  change ∀ i, G.map (f i) = e.hom.app i at hf
  change ∀ i, G.map (g i) = e.inv.app i at hg
  let a (i : J) : F.obj i ≅ F.obj i :=
    ⟨f i, g i, (hb i i).injective (by
      rw [Functor.map_comp, hf, hg, G.map_id]
      exact e.hom_inv_id_app i),
      (hb i i).injective (by
        rw [Functor.map_comp, hg, hf, G.map_id]
        exact e.inv_hom_id_app i)⟩
  have hn {i j : J} (u : i ⟶ j) : F.map u ≫ (a j).hom = (a i).hom ≫ F.map u := by
    apply (hb i j).injective
    dsimp only [a]
    rw [Functor.map_comp, Functor.map_comp, hf, hf]
    exact e.hom.naturality u
  exact ⟨NatIso.ofComponents a hn, Iso.ext (NatTrans.ext (funext hf))⟩

private theorem liftComparison {D : Sm ⥤ DerivedCategory (ModuleCat.{0} Sh)}
    (b : D ≅ qOmegaSh) (a : D ⋙ Res ≅ qOmega) :
    ∃ e : D ≅ qOmegaSh, a = Functor.isoWhiskerRight e (Res) ≪≫ qOmegaSh_restrict_iso := by
  let c := Functor.isoWhiskerRight b (Res)
  obtain ⟨v, h⟩ := liftEndo qOmegaSh (Res) restrict_bijective
    (c.symm ≪≫ a ≪≫ qOmegaSh_restrict_iso.symm)
  refine ⟨b ≪≫ v, ?_⟩
  apply Iso.ext
  apply NatTrans.ext
  funext i
  have he : (Res).map (v.hom.app i) = c.inv.app i ≫ a.hom.app i ≫ qOmegaSh_restrict_iso.inv.app i :=
    NatTrans.congr_app (congrArg Iso.hom h) i
  change a.hom.app i = (Res).map (b.hom.app i ≫ v.hom.app i) ≫ qOmegaSh_restrict_iso.hom.app i
  erw [Functor.map_comp, he, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  exact (c.hom_inv_id_app_assoc i (a.hom.app i)).symm

end Scalars

section Units

private theorem comparisonOfReduction {D : Sm ⥤ DerivedCategory (ModuleCat.{0} Habiro)}
    (u : habiroCohomology ⟶ D)
    (hu : ∀ A, IsIso ((red).map (u.app A))) (hc : ∀ A, IsDerivedCompleteAt (D.obj A) (H)) :
    ∃ a : D ≅ qOmega, ∀ A, u.app A ≫ a.hom.app A =
      taylorCompletionUnit.app (habiroCohomology.obj A) := by
  choose e he using fun A =>
    (existsUnique_iso_taylorCompletion (u.app A) (hc A) (hu A) _ (Iso.refl _)).exists
  simp only [Iso.refl_hom, Category.id_comp] at he
  have hn {A B : Sm} (f : A ⟶ B) :
      D.map f ≫ (e B).hom = (e A).hom ≫ taylorCompletionFunctor.map (habiroCohomology.map f) := by
    apply (bijective_precomp_of_taylor_reduction (hu A) (taylorCompletion_complete
      (isTaylorCompletion_obj (habiroCohomology.obj B)) _ (Ideal.mem_span_singleton_self _))).injective
    change u.app A ≫ D.map f ≫ _ = u.app A ≫ (e A).hom ≫ _
    rw [← Category.assoc, ← u.naturality, Category.assoc, he, ← Category.assoc, he]
    exact taylorCompletionUnit.naturality _
  exact ⟨NatIso.ofComponents e hn, he⟩

private theorem affineComplete {P : DiscreteModel} (T : Totalization P) (A : Sm) :
    IsDerivedCompleteAt ((V).obj ((algebraFunctor T).obj A)) (H) := by
  obtain ⟨b, _, _⟩ := intrinsic_comparison T
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    ((Res).mapIso (b.app A)) _).mpr (restrictedComplete A)

private theorem unitComparison {P : DiscreteModel} (T : Totalization P)
    {C : Sm ⥤ CA} (w : C ⟶ habiroAlgebraFunctor) (hw : W w)
    (u : C ⟶ algebraFunctor T ⋙ ResA)
    (hu : ∀ A, IsIso ((red).map ((EH).map (u.app A)))) :
    ∃ (b : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ≅ qOmegaSh)
      (a : algebraFunctor T ⋙ V ≅ qOmega),
      a = Functor.isoWhiskerRight b (Res) ≪≫ qOmegaSh_restrict_iso ∧
      ∀ A : Sm, (EH).map (u.app A) ≫
          (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv.app
            (underlying.obj ((algebraFunctor T).obj A)) ≫ a.hom.app A =
        (EH).map (w.app A) ≫ habiroAlgebraToCohomology.app A ≫
          taylorCompletionUnit.app (habiroCohomology.obj A) := by
  have : IsIso (Functor.whiskerRight w (EH)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun A =>
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hw A)
  let i := asIso (Functor.whiskerRight w (EH)) ≪≫
    habiroAlgebraCohomologyIso isIso_habiroCohomologyUnit
  let p := (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors
  let f : habiroCohomology ⟶ algebraFunctor T ⋙ V :=
    i.inv ≫ Functor.whiskerRight u (EH) ≫ Functor.whiskerLeft (algebraFunctor T ⋙ underlying) p.inv
  have hf (A : Sm) : IsIso ((red).map (f.app A)) := by
    change IsIso ((red).map (i.inv.app A ≫ (EH).map (u.app A) ≫
      p.inv.app (underlying.obj ((algebraFunctor T).obj A))))
    erw [(red).map_comp (i.inv.app A), (red).map_comp ((EH).map (u.app A))]
    exact IsIso.comp_isIso' ((red).map_isIso (i.inv.app A))
      (IsIso.comp_isIso' (hu A) ((red).map_isIso (p.inv.app _)))
  obtain ⟨a, ha⟩ := comparisonOfReduction f hf (affineComplete T)
  obtain ⟨e, _, _⟩ := intrinsic_comparison T
  obtain ⟨b, hb⟩ := liftComparison e a
  refine ⟨b, a, hb, fun A => ?_⟩
  have h := congrArg (i.hom.app A ≫ ·) (ha A)
  dsimp only [f, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h
  erw [Category.assoc (i.inv.app A), i.hom_inv_id_app_assoc, Category.assoc] at h
  exact h.trans (Category.assoc _ _ _)

end Units

/-- Paper: Complete I.3.5.1.1, p. 98. Strict representatives for the affine
completion map. The completed source of the reduction tower has regular
terms in all levels. Both changes of representative are weak, and the
Taylor comparison is invertible modulo h with the prescribed unit. -/
theorem affineTaylorSpan {P : DiscreteModel} (T : Totalization P) :
    ∃ (C : Sm ⥤ CA) (w : C ⟶ habiroAlgebraFunctor)
      (Y : Sm ⥤ IAlgebra) (r : Y ⟶ algebraFunctor T) (η : C ⟶ Y ⋙ ResA)
      (b : algebraFunctor T ⋙ underlying ⋙ DerivedCategory.Q ≅ qOmegaSh)
      (a : algebraFunctor T ⋙ V ≅ qOmega),
      W w ∧ diagramEquivalences weakEquivalences Sm r ∧
      (∀ A, IsIso ((red).map ((EH).map (η.app A)))) ∧
      (∀ A I n, IsSMulRegular (((presentation.functor.obj (Y.obj A)).level I).X n) (hs)) ∧
      (∀ A, IsDerivedCompleteAt ((V).obj (Y.obj A)) (H)) ∧
      a = Functor.isoWhiskerRight b (Res) ≪≫ qOmegaSh_restrict_iso ∧
      ∀ A : Sm, (EH).map ((η ≫ Functor.whiskerRight r (ResA)).app A) ≫
          (ModuleCat.restrictScalars taylor).mapDerivedCategoryFactors.inv.app
            (underlying.obj ((algebraFunctor T).obj A)) ≫ a.hom.app A =
        (EH).map (w.app A) ≫ habiroAlgebraToCohomology.app A ≫
          taylorCompletionUnit.app (habiroCohomology.obj A) := by
  obtain ⟨Y, r, hr, hreg⟩ := RegularReplacement.cover (algebraFunctor T)
  obtain ⟨C, w, η, hw, hη⟩ := strictAffine T r hr
  let u := η ≫ Functor.whiskerRight r (ResA)
  have hu (A : Sm) : IsIso ((red).map ((EH).map (u.app A))) := by
    unfold u
    rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' (hη A) (weak_reduction (restricted_weak hr) A)
  obtain ⟨b, a, e, he⟩ := unitComparison T w hw u hu
  refine ⟨C, w, Y, r, η, b, a, hw, hr, hη, hreg, fun A => ?_, e, he⟩
  have hq : IsIso (DerivedCategory.Q.map (underlying.map (r.app A))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hr A)
  exact (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
    ((Res).mapIso (asIso (DerivedCategory.Q.map (underlying.map (r.app A))))) _).mpr
    (affineComplete T A)

end Masullo.Complete.EInfinity
