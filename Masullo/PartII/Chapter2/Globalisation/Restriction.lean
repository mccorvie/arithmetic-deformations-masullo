module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality

/-! # Restriction of the smooth diagram to the étale site of `X` (§II.2.3.2, pp. 166–167)

Complete, Part II, §II.2.3.2 'Reduction by the ideal of the base', pp. 166–167. For `X` smooth over
`A₀` every affine étale `U` over `X` is a smooth affine `A₀`-scheme and every presentation `(U, V)`
of the site `𝒫_fac(X/A)` is a presentation of the smooth algebra `Γ(U, O_U)`. Pulled back along
`U ↦ Γ(U, O_U)`, the diagrams of `Globalisation.SmoothDiagram` are the affine complex
`affineComplex` of §II.2.3.1 and its reduction, with the same maps `C_{H_A,V}(R) → C_{H_A}(R)`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The comparison of a functor applied to limits with the limits of the functor. -/
@[expose] def limitComparison {J C D : Type*} [Category* J] [Category* C] [Category* D]
    [HasLimitsOfShape J C] [HasLimitsOfShape J D] (F : C ⥤ D) :
    lim ⋙ F ⟶ (Functor.whiskeringRight J C D).obj F ⋙ lim where
  app K := limit.post K F
  naturality K K' t := by
    have h : F.map (lim.map t) ≫ limit.post K' F =
        limit.post K F ≫ lim.map (Functor.whiskerRight t F) := by
      refine limit.hom_ext fun j => ?_
      rw [Category.assoc, Category.assoc, limit.post_π, ← F.map_comp, lim_map, lim_map, limMap_π,
        limMap_π, limit.post_π_assoc, F.map_comp, Functor.whiskerRight_app]
    exact h

section NormalizedMap

variable {D : Type*} [Category* D] {F F' : D ⥤ CosimplicialObject (ModuleCat.{u} A)}

/-- The map of normalized cochains induced by a map of diagrams of cosimplicial modules. -/
@[expose] def normalizedMap (t : F ⟶ F') : normalizedCochains F ⟶ normalizedCochains F' :=
  CochainComplex.ofHom
    (fun a =>
      { app := fun C => ModuleCat.ofHom (((t.app C).app (.mk a)).hom.restrict
          (normMap_mem (t.app C) a))
        naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
          (ConcreteCategory.congr_hom (NatTrans.congr_app (t.naturality g) (.mk a)) x.val)) })
    (fun a => NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext
      ((congrArg ((t.app C).app (.mk (a + 1))).hom (normalizedCochains_d F C a x)).trans
        ((normMap_cofaceSum (t.app C) a x.val).trans (normalizedCochains_d F' C a
          ⟨((t.app C).app (.mk a)).hom x.val, normMap_mem (t.app C) a x.val x.property⟩).symm)))))

end NormalizedMap

section Smooth

variable [Smooth f]

/-- The ring `Γ(U, O_U)` of an affine étale `U` over a smooth `X`, as an `A₀`-algebra. -/
@[expose] def etaleAlgebra (U : X.AffineEtale) : CommAlgCat.{u} (A ⧸ G.I) :=
  letI := (chartScalars f U).toAlgebra
  CommAlgCat.of (A ⧸ G.I) U.left.unop

/-- `Γ(U, O_U)` is smooth over `A₀` for `U` étale over a smooth `X`. -/
theorem etaleAlgebra_smooth (U : X.AffineEtale) : Algebra.Smooth (A ⧸ G.I) (etaleAlgebra f U) := by
  have : Etale U.hom := U.prop
  have h : Smooth (Spec.map (CommRingCat.ofHom (chartScalars f U))) := by
    rw [chartScalars_map]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h

/-- Pullback of functions along `U' → U` over `X` as a map of `A₀`-algebras. -/
@[expose] def etaleAlgebraMap {U U' : X.AffineEtale} (g : U' ⟶ U) :
    etaleAlgebra f U ⟶ etaleAlgebra f U' :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f U').toAlgebra
  CommAlgCat.ofHom { g.left.unop.hom with
    commutes' := fun a => RingHom.congr_fun (chartScalars_comp f g) a }

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The functor `U ↦ Γ(U, O_U)` from the affine étale
schemes over a smooth `X` to the smooth `A₀`-algebras. -/
@[expose] def toSmoothAlgebra : X.AffineEtaleᵒᵖ ⥤ SmoothAlgebra (A ⧸ G.I) where
  obj U := ⟨etaleAlgebra f U.unop, etaleAlgebra_smooth f U.unop⟩
  map g := ObjectProperty.homMk (etaleAlgebraMap f g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {f} in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. The presentation `(Γ(U, O_U), V)` of a smooth
algebra underlying a presentation `(U, V)` of the site. -/
@[expose] def Chart.toPresentation : Chart f ⥤ Presentation (A ⧸ G.I) where
  obj C := ⟨(toSmoothAlgebra f).obj (op C.U), C.V, C.generates⟩
  map g := ⟨(toSmoothAlgebra f).map g.base.op, g.labels⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. On the presentations of the site the rings
`B^a_{V,r}` of `Presentation.Level` are the rings `B^a_{U,V,r}` of `Chart.Level`. -/
theorem level_toPresentation (C : Chart f) (a : ℕ) (r : ℕ+) :
    ((Chart.toPresentation (f := f)).obj C).Level N k a r = C.Level N k a r := by rfl

/-- Paper: Complete Definition II.2.1.1.1, p. 158. On the presentations of the site the transition
maps of `Presentation.levels` are those of `levelFunctor`. -/
theorem levelMap_toPresentation {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D) (θ : a ⟶ b)
    {r s : ℕ+} (h : s ≤ r) :
    Presentation.levelMap N k ((Chart.toPresentation (f := f)).map g) θ h =
      Chart.levelMap N k g θ h := by rfl

/-- The diagram of the rings `B^a_{V,r}` on the presentations of the site. -/
@[expose] def restrictedLevels : (Chart f × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.prod (Chart.toPresentation (f := f)) (𝟭 SimplexCategory)) (𝟭 ℕ+ᵒᵈ) ⋙
    Presentation.levels N k

/-- The identification of the diagram of the rings `B^a_{V,r}` on the presentations of the site with
`levelFunctor`; every component is an identity. -/
@[expose] def levelsComparison : restrictedLevels f N k ≅ levelFunctor f N k where
  hom := { app := fun i => 𝟙 ((levelFunctor f N k).obj i)
           naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  inv := { app := fun i => 𝟙 ((levelFunctor f N k).obj i)
           naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  hom_inv_id := NatTrans.ext (funext fun _ => Category.comp_id _)
  inv_hom_id := NatTrans.ext (funext fun _ => Category.comp_id _)

/-- The comparison of `lim_r B^a_{U,V,r}` computed in algebras and in modules. -/
@[expose] def completedComparisonLimit :
    Chart.toPresentation (f := f) ⋙ Presentation.completedAlgebras N k ⋙ cosimplicialModule ⟶
      Functor.curry.obj (Functor.curry.obj (restrictedLevels f N k ⋙ algebraModule A) ⋙ lim) :=
  Functor.curry.map (Functor.whiskerLeft (Functor.curry.obj (restrictedLevels f N k))
    (limitComparison (J := ℕ+ᵒᵈ) (algebraModule A)))

/-- The cosimplicial modules `D^a_{U,V} = lim_r B^a_{U,V,r}` of a presentation `(U, V)` of the site,
computed from `Presentation.completedAlgebras` and from `completedLevels`. -/
@[expose] def completedComparison :
    Chart.toPresentation (f := f) ⋙ Presentation.completedAlgebras N k ⋙ cosimplicialModule ⟶
      completedLevels f N k :=
  completedComparisonLimit f N k ≫ Functor.curry.map (Functor.whiskerRight (Functor.curry.map
    (Functor.whiskerRight (levelsComparison f N k).hom (algebraModule A))) lim)

/-- Limits of algebras are computed on modules, so `completedComparison` is an isomorphism. -/
theorem completedComparison_isIso : IsIso (completedComparison f N k) := by
  have := preservesLimitsOfSize_shrink.{0, u, 0, u} (algebraModule.{u, u} A)
  have : IsIso (limitComparison (J := ℕ+ᵒᵈ) (algebraModule.{u, u} A)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun K =>
      have : PreservesLimit K (algebraModule.{u, u} A) := inferInstance
      inferInstanceAs (IsIso (limit.post K (algebraModule.{u, u} A)))
  have : IsIso (completedComparisonLimit f N k) := inferInstanceAs (IsIso (Functor.curry.map
    (Functor.whiskerLeft (Functor.curry.obj (restrictedLevels f N k))
      (limitComparison (J := ℕ+ᵒᵈ) (algebraModule A)))))
  let h₁ := Functor.isoWhiskerRight (levelsComparison f N k) (algebraModule A)
  let h₂ := Functor.curry.mapIso (Functor.isoWhiskerRight (Functor.curry.mapIso h₁) lim)
  have h₃ : IsIso h₂.hom := inferInstance
  exact IsIso.comp_isIso' this h₃

/-- The identification of the complexes `C_{H_A,V}(R)` of a presentation `(U, V)` of the site and of
the presentation `(Γ(U, O_U), V)`. -/
@[expose] def presentationComparison (C : Chart f) :
    (presentationCochains N k).asFunctor.obj ((Chart.toPresentation (f := f)).obj C) ⟶
      cechNatAt (completedLevels f N k) C where
  f n := ((normalizedMap (completedComparison f N k)).f n).app C
  comm' := by
    rintro i _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
    exact (normalizedCochains_d (completedLevels f N k) C i
      ⟨(((completedComparison f N k).app C).app (.mk i)).hom x.val,
        normMap_mem ((completedComparison f N k).app C) i x.val x.property⟩).trans
      ((normMap_cofaceSum ((completedComparison f N k).app C) i x.val).symm.trans
        (congrArg (((completedComparison f N k).app C).app (.mk (i + 1))).hom
          (normalizedCochains_d (Presentation.completedAlgebras N k ⋙ cosimplicialModule)
            ((Chart.toPresentation (f := f)).obj C) i x).symm))

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The affine complex `U ↦ C_{H_A}(Γ(U, O_U))` in
nonnegative degrees, as a diagram of complexes; its extension by zero is `affineComplex`, and its
value at `U` is `affineNatAt`. -/
@[expose] def affineNatDiagram : X.AffineEtaleᵒᵖ ⥤ CochainComplex (ModuleCat.{u} A) ℕ :=
  (((Functor.lan (Chart.toAffineEtale f) : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (normalizedCochains (completedLevels f N k))).asFunctor

/-- Characterizing lemma for `affineNatDiagram` on objects. -/
theorem affineNatDiagram_obj (U : X.AffineEtale) (n : ℕ) :
    ((affineNatDiagram f N k).obj (op U)).X n = (affineNatAt (completedLevels f N k) U).X n := by
  rfl

section

-- Passing from a complex of diagrams to a diagram of complexes computes the Kan extension
-- degree by degree.
private def res349_pointwise {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) [∀ F : C ⥤ ModuleCat.{u} A, L.HasLeftKanExtension F]
    [∀ Y : D, HasColimitsOfShape (CostructuredArrow L Y) (ModuleCat.{u} A)]
    (K : CochainComplex (C ⥤ ModuleCat.{u} A) ℕ) :
    (Functor.LeftExtension.mk (L := L) (F := K.asFunctor)
      ((L.lan.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).asFunctor
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
        (((L.lanAdjunction (ModuleCat.{u} A)).unit.mapHomologicalComplex
          (ComplexShape.up ℕ)).app K))).IsPointwiseLeftKanExtension := by
  rw [Functor.lanAdjunction_unit]
  intro Y
  exact HomologicalComplex.isColimitOfEval _ _ fun n =>
    IsColimit.ofIsoColimit
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit L (K.X n) Y)
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)

private def res349_comma (U : X.AffineEtaleᵒᵖ) :
    CostructuredArrow (Chart.toAffineEtale f) U ⥤
      CostructuredArrow (Presentation.projection (A ⧸ G.I)) ((toSmoothAlgebra f).obj U) where
  obj C := CostructuredArrow.mk (Y := Chart.toPresentation.obj C.left)
    ((toSmoothAlgebra f).map C.hom)
  map g := CostructuredArrow.homMk (Chart.toPresentation.map g.left) (by
    exact ((toSmoothAlgebra f).map_comp ((Chart.toAffineEtale f).map g.left) _).symm.trans
      (congrArg (toSmoothAlgebra f).map (CostructuredArrow.w g)))
  map_id C := CostructuredArrow.hom_ext _ _ (Chart.toPresentation.map_id C.left)
  map_comp g h := CostructuredArrow.hom_ext _ _ (Chart.toPresentation.map_comp g.left h.left)

private def res349_inclusion (U : X.AffineEtale) :
    GeneratingSet f U ⥤ CostructuredArrow (Chart.toAffineEtale f) (op U) where
  obj V := CostructuredArrow.mk (Y := (GeneratingSet.toChart U).obj V) (𝟙 (op U))
  map h := CostructuredArrow.homMk ((GeneratingSet.toChart U).map h) (Category.comp_id _)
  map_id V := CostructuredArrow.hom_ext _ _ ((GeneratingSet.toChart U).map_id V)
  map_comp g h := CostructuredArrow.hom_ext _ _ ((GeneratingSet.toChart U).map_comp g h)

private theorem res349_generates_mono {B R : Type*} [CommRing B] [CommRing R]
    (φ : B →+* R) {V W : Finset R} (h : V ⊆ W)
    (hV : Function.Surjective (MvPolynomial.eval₂Hom φ (Subtype.val : V → R))) :
    Function.Surjective (MvPolynomial.eval₂Hom φ (Subtype.val : W → R)) := by
  intro y
  obtain ⟨x, rfl⟩ := hV y
  exact ⟨MvPolynomial.rename (fun v : V => (⟨v.1, h v.2⟩ : W)) x,
    MvPolynomial.eval₂Hom_rename _ _ _ _⟩

private theorem res349_superset (U : X.AffineEtale) (S : Finset U.left.unop) :
    ∃ V : GeneratingSet f U, S ⊆ V.1 := by
  classical
  obtain ⟨C, rfl⟩ := exists_chart (f := f) U
  exact ⟨⟨C.V ∪ S, res349_generates_mono (chartScalars f C.U)
    Finset.subset_union_left C.generates⟩, Finset.subset_union_right⟩

-- In both comma categories the generating sets over the identity of U are cofinal.
private theorem res349_comma_final (U : X.AffineEtale) : (res349_comma f (op U)).Final := by
  classical
  have := generatingSet_isFiltered (f := f) U
  let J := res349_inclusion f U
  have : J.Final := by
    refine Functor.final_of_exists_of_isFiltered J (fun d => ?_) (fun {d V} s t => ?_)
    · let g : U ⟶ d.left.U := d.hom.unop
      obtain ⟨V, hV⟩ := res349_superset f U (d.left.V.image g.left.unop)
      exact ⟨V, ⟨CostructuredArrow.homMk
        ⟨g, fun v hv => hV (Finset.mem_image_of_mem _ hv)⟩ (Category.comp_id d.hom)⟩⟩
    · have eq : s = t := CostructuredArrow.hom_ext _ _ (Chart.Hom.ext (Quiver.Hom.op_inj
        ((Category.comp_id _).symm.trans
          ((CostructuredArrow.w s).trans ((CostructuredArrow.w t).symm.trans
            (Category.comp_id _))))))
      exact ⟨V, 𝟙 V, congrArg (· ≫ J.map (𝟙 V)) eq⟩
  let M := J ⋙ res349_comma f (op U)
  have hId (V : GeneratingSet f U) : (M.obj V).hom = 𝟙 ((toSmoothAlgebra f).obj (op U)) :=
    (toSmoothAlgebra f).map_id _
  have : M.Final := by
    refine Functor.final_of_exists_of_isFiltered M (fun d => ?_) (fun {d V} s t => ?_)
    · let g := SmoothAlgebra.map d.hom
      obtain ⟨V, hV⟩ := res349_superset f U (d.left.V.image g)
      refine ⟨V, ⟨CostructuredArrow.homMk
        ⟨d.hom, fun v hv => hV (Finset.mem_image_of_mem g hv)⟩ ?_⟩⟩
      rw [hId V]
      exact Category.comp_id d.hom
    · have hbase (p : d ⟶ M.obj V) : p.left.base = d.hom := by
        have hp := CostructuredArrow.w p
        rw [hId V] at hp
        exact (Category.comp_id p.left.base).symm.trans hp
      have eq : s = t := CostructuredArrow.hom_ext _ _
        (Presentation.Hom.ext ((hbase s).trans (hbase t).symm))
      exact ⟨V, 𝟙 V, congrArg (· ≫ M.map (𝟙 V)) eq⟩
  exact Functor.final_of_final_comp J _

-- The normalized comparison on presentations is natural and invertible.
private def res349_presentationIso :
    Chart.toPresentation (f := f) ⋙ (presentationCochains N k).asFunctor ≅
      (normalizedCochains (completedLevels f N k)).asFunctor := by
  let t := completedComparison f N k
  let τ : Chart.toPresentation (f := f) ⋙ (presentationCochains N k).asFunctor ⟶
      (normalizedCochains (completedLevels f N k)).asFunctor :=
    { app := presentationComparison f N k
      naturality := fun C D g => HomologicalComplex.hom_ext _ _ fun n =>
        ((normalizedMap t).f n).naturality g }
  letI : IsIso t := completedComparison_isIso f N k
  haveI (C : Chart f) : IsIso (τ.app C) := by
    have (n : ℕ) : IsIso ((τ.app C).f n) := by
      let invMap := ((normalizedMap (inv t)).f n).app C
      refine ⟨⟨invMap, ?_, ?_⟩⟩
      · refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (NatTrans.congr_app (IsIso.hom_inv_id t) C) (.mk n)) x.val
      · refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (NatTrans.congr_app (IsIso.inv_hom_id t) C) (.mk n)) x.val
    exact HomologicalComplex.Hom.isIso_of_components _
  letI : IsIso τ := (NatTrans.isIso_iff_isIso_app _).2 inferInstance
  exact asIso τ

end

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. For `X` smooth over `A₀` the affine complex of
§II.2.3.1 on the small étale site of `X` is the restriction along `U ↦ Γ(U, O_U)` of the diagram
`R ↦ C_{H_A}(R)` on all smooth `A₀`-algebras, compatibly with the maps `C_{H_A,V}(R) → C_{H_A}(R)`
(`chartToAffineNat` on the site, `presentationToSmooth` on all smooth algebras). So the natural and
multiplicative statement `fac_classical_natural` applies on the site, by applying
`liftedReduction`. -/
theorem affineComplex_restriction :
    ∃ ω : toSmoothAlgebra f ⋙ (smoothCochains N k).asFunctor ≅ affineNatDiagram f N k,
      ∀ C : Chart f, (presentationToSmooth N k).app ((Chart.toPresentation (f := f)).obj C) ≫
        ω.hom.app (op C.U) =
          presentationComparison f N k C ≫ chartToAffineNat (completedLevels f N k) C := by
  let L := Chart.toAffineEtale f
  let J := Chart.toPresentation (f := f)
  let S := toSmoothAlgebra f
  let P := (presentationCochains N k).asFunctor
  let R := (smoothCochains N k).asFunctor
  let T := (normalizedCochains (completedLevels f N k)).asFunctor
  let η : J ⋙ P ⟶ L ⋙ (S ⋙ R) := Functor.whiskerLeft J (presentationToSmooth N k)
  let θ : T ⟶ L ⋙ affineNatDiagram f N k :=
    HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
      ((NatTrans.mapHomologicalComplex (L.lanAdjunction (ModuleCat.{u} A)).unit
        (ComplexShape.up ℕ)).app (normalizedCochains (completedLevels f N k)))
  have hSmooth :
      (Functor.LeftExtension.mk R (presentationToSmooth N k)).IsPointwiseLeftKanExtension :=
    res349_pointwise (Presentation.projection (A ⧸ G.I)) (presentationCochains N k)
  have hRestrict : (Functor.LeftExtension.mk (S ⋙ R) η).IsPointwiseLeftKanExtension := by
    intro U
    have : (res349_comma f U).Final := res349_comma_final f U.unop
    exact (Functor.Final.isColimitWhiskerEquiv (res349_comma f U) _).symm (hSmooth (S.obj U))
  have hSite :
      (Functor.LeftExtension.mk (affineNatDiagram f N k) θ).IsPointwiseLeftKanExtension :=
    res349_pointwise L (normalizedCochains (completedLevels f N k))
  have : (S ⋙ R).IsLeftKanExtension η := hRestrict.isLeftKanExtension
  have : (affineNatDiagram f N k).IsLeftKanExtension θ := hSite.isLeftKanExtension
  let e := res349_presentationIso f N k
  let ω := Functor.leftKanExtensionUniqueOfIso (S ⋙ R) η e (affineNatDiagram f N k) θ
  refine ⟨ω, fun C => ?_⟩
  exact Functor.descOfIsLeftKanExtension_fac_app (S ⋙ R) η
    (affineNatDiagram f N k) (e.hom ≫ θ) C

end Smooth

end Masullo.PartII.Chapter2
