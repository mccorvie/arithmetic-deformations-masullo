module

public import Masullo.PartII.Chapter3.Relative.SmoothSiteFunctorPullbacks

/-! # Functoriality of cohomology with completed coefficients

Complete Theorem II.3.5.1.2, p. 187, clause c3. Restriction of compatible families preserves
identities and composition. The laws for derived limits follow from uniqueness of the natural
transformation extending restriction along the right derived functor unit.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.CompletedFunctoriality

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2

universe u

attribute [local instance] HasDerivedCategory.standard

section Limits

variable (A : Type u) [CommRing A]
variable {S T U : Type (u + 1)} [Category.{u} S] [Category.{u} T] [Category.{u} U]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T] [EssentiallySmall.{u} U]

private theorem ssff333_limitPullback_id :
    limitPullback A (𝟭 S) = 𝟙 (DerivedCategory.Plus.Q ⋙ derivedLimit A S) := by
  symm
  refine limitPullback_unique A (𝟭 S) ?_
  refine NatTrans.ext (funext fun K => ?_)
  have h : (limitRestriction (V := ModuleCat.{u} A) (𝟭 S)).mapCochainComplexPlus.app K =
      𝟙 _ := by
    refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
    refine limit.hom_ext fun j => ?_
    exact (limit.pre_π (K.obj.X n) (𝟭 S) j).trans (Category.id_comp _).symm
  let unit := (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app K
  change unit ≫ 𝟙 _ = DerivedCategory.Plus.Q.map
    ((limitRestriction (V := ModuleCat.{u} A) (𝟭 S)).mapCochainComplexPlus.app K) ≫ unit
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

private theorem ssff333_limitPullback_comp (v : U ⥤ T) (w : T ⥤ S) :
    limitPullback A (v ⋙ w) =
      limitPullback A w ≫ Functor.whiskerLeft (reindex A w).mapCochainComplexPlus
        (limitPullback A v) := by
  symm
  refine limitPullback_unique A (v ⋙ w) ?_
  refine NatTrans.ext (funext fun K => ?_)
  have hvw : (limitRestriction (V := ModuleCat.{u} A) w).mapCochainComplexPlus.app K ≫
      (limitRestriction (V := ModuleCat.{u} A) v).mapCochainComplexPlus.app
        ((reindex A w).mapCochainComplexPlus.obj K) =
      (limitRestriction (V := ModuleCat.{u} A) (v ⋙ w)).mapCochainComplexPlus.app K := by
    refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
    exact limit.pre_pre (K.obj.X n) w v
  have hw := NatTrans.congr_app (limitPullback_fac A w) K
  have hv := NatTrans.congr_app (limitPullback_fac A v) ((reindex A w).mapCochainComplexPlus.obj K)
  let Kw := (reindex A w).mapCochainComplexPlus.obj K
  let t := (limitPullback A v).app Kw
  let r := DerivedCategory.Plus.Q.map
    ((limitRestriction (V := ModuleCat.{u} A) w).mapCochainComplexPlus.app K)
  have hfinal : r ≫ (familyRestriction A v).app Kw =
      (familyRestriction A (v ⋙ w)).app K := by
    have hmap := (DerivedCategory.Plus.Q.map_comp _ _).symm.trans
      (congrArg DerivedCategory.Plus.Q.map hvw)
    exact (Category.assoc r _ _).symm.trans (congrArg (· ≫ _) hmap)
  let unit := (lim : (S ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app K
  change unit ≫ ((limitPullback A w).app K ≫ t) = (familyRestriction A (v ⋙ w)).app K
  exact (Category.assoc unit _ t).symm.trans
    ((congrArg (· ≫ t) hw).trans
      ((Category.assoc r _ t).trans ((congrArg (r ≫ ·) hv).trans hfinal)))

private theorem ssff333_limitPullback_app_congr {v w : T ⥤ S} (h : v = w)
    (K : CochainComplex.Plus (S ⥤ ModuleCat.{u} A)) :
    HEq ((limitPullback A v).app K) ((limitPullback A w).app K) := by
  subst w
  rfl

end Limits

section Functoriality

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
  {X Y Z : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

private theorem ssff333_chartFunctor_ext {V : Type*} [Category* V]
    {F H : V ⥤ SmoothChart X.structureMap}
    (hobj : ∀ C, F.obj C = H.obj C)
    (hP : F ⋙ SmoothChart.toPresentation X.structureMap =
      H ⋙ SmoothChart.toPresentation X.structureMap) : F = H := by
  refine CategoryTheory.Functor.ext hobj ?_
  intro C D s
  apply SmoothChart.Hom.ext
  let P := SmoothChart.toPresentation X.structureMap
  change P.map (F.map s) = P.map (eqToHom (hobj C) ≫ H.map s ≫ eqToHom (hobj D).symm)
  simp only [Functor.map_comp, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom hP s

private theorem ssff333_postcompose_id :
    SmoothChart.postcompose (SmoothOver.map (𝟙 X)) (SmoothOver.map_structureMap (𝟙 X)) =
      𝟭 (SmoothChart X.structureMap) := by
  refine ssff333_chartFunctor_ext (fun C => ?_) rfl
  cases C
  exact (SmoothChart.mk.injEq _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq (Category.comp_id _)⟩

private theorem ssff333_postcompose_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    SmoothChart.postcompose (SmoothOver.map (f ≫ g)) (SmoothOver.map_structureMap (f ≫ g)) =
      SmoothChart.postcompose (SmoothOver.map f) (SmoothOver.map_structureMap f) ⋙
        SmoothChart.postcompose (SmoothOver.map g) (SmoothOver.map_structureMap g) := by
  refine ssff333_chartFunctor_ext (fun C => ?_) rfl
  exact (SmoothChart.mk.injEq _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq (Category.assoc C.point _ _).symm⟩

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Clause c3, identity law. Pullback along the
identity of a smooth A₀-scheme is the identity on P_A(X). -/
theorem smoothPullback_id (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) :
    smoothPullback N k (SmoothOver.map (𝟙 X)) (SmoothOver.map_structureMap (𝟙 X)) =
      𝟙 (smoothCohomology X.structureMap N k) := by
  have h := eq_of_heq
    (ssff333_limitPullback_app_congr A (ssff333_postcompose_id (X := X))
      (smoothDiagram X.structureMap N k))
  exact h.trans (NatTrans.congr_app (ssff333_limitPullback_id A) _)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Clause c3, composition law. Pullback along
X → Y → Z is the composite of the pullbacks along the two maps in reverse order. -/
theorem smoothPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    smoothPullback N k (SmoothOver.map (f ≫ g)) (SmoothOver.map_structureMap (f ≫ g)) =
      smoothPullback N k (SmoothOver.map g) (SmoothOver.map_structureMap g) ≫
        smoothPullback N k (SmoothOver.map f) (SmoothOver.map_structureMap f) := by
  have h := eq_of_heq
    (ssff333_limitPullback_app_congr A (ssff333_postcompose_comp f g)
      (smoothDiagram Z.structureMap N k))
  exact h.trans (NatTrans.congr_app (ssff333_limitPullback_comp A _ _) _)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Clause c3 packages P_A and its pullbacks as a
contravariant functor on smooth A₀-schemes. -/
@[expose] def smoothCohomologyFunctor :
    (SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))ᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{u} A) where
  obj X := smoothCohomology X.unop.structureMap N k
  map f := smoothPullback N k (SmoothOver.map f.unop) (SmoothOver.map_structureMap f.unop)
  map_id X := smoothPullback_id N k X.unop
  map_comp f g := smoothPullback_comp N k g.unop f.unop

end Functoriality

section Witness

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}

/-- A cocycle that maps to a nonzero element in degree zero of a nonnegative complex detects
a nonzero map on degree-zero cohomology. -/
private theorem ssff333_Q_h0_ne_zero {K L : CochainComplex.Plus (ModuleCat.{u} A)} (φ : K ⟶ L)
    (hL : IsZero (L.obj.X (-1))) (x : ModuleCat.of A A ⟶ K.obj.X 0)
    (hx : x ≫ K.obj.d 0 1 = 0) (hφ : x ≫ φ.hom.f 0 ≠ 0) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).map
      (DerivedCategory.Plus.Q.map φ) ≠ 0 := by
  intro h
  have hmap : HomologicalComplex.homologyMap φ.hom 0 = 0 := by
    have hnat := DerivedCategory.homologyFunctorFactors_hom_naturality φ.hom 0
    change (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
      (DerivedCategory.Q.map φ.hom) = 0 at h
    rw [h, zero_comp] at hnat
    exact (cancel_epi _).mp (hnat.symm.trans comp_zero.symm)
  have h01 : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have hp : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have hπ : IsIso (L.obj.homologyπ 0) :=
    L.obj.isIso_homologyπ (-1) 0 hp (hL.eq_of_src _ _)
  have hz : K.obj.liftCycles x 1 h01 hx ≫ HomologicalComplex.cyclesMap φ.hom 0 = 0 := by
    rw [← cancel_mono (L.obj.homologyπ 0), Category.assoc,
      ← HomologicalComplex.homologyπ_naturality, hmap, comp_zero, comp_zero, zero_comp]
  apply hφ
  simpa only [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.liftCycles_i_assoc, zero_comp] using congrArg (· ≫ L.obj.iCycles 0) hz

private def ssff333_units {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (CommAlgCat.{u} A)) :
    (Functor.const D).obj (ModuleCat.of A A) ⟶
      (normalizedCochains (F ⋙ cosimplicialModule)).X 0 where
  app C := ModuleCat.ofHom ((Algebra.linearMap A ((F.obj C).obj (.mk 0))).codRestrict
    (Foundations.ChartSite.cosimplicialNormSubmodule ((F ⋙ cosimplicialModule).obj C) 0)
      (fun _ => trivial))
  naturality _ _ g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ?_)
    exact (((F.map g).app (.mk 0)).hom.commutes a).symm

private theorem ssff333_coface_sum_zero (M : CosimplicialObject (ModuleCat.{u} A))
    (x : M.obj (.mk 0)) (y : M.obj (.mk 1))
    (h : ∀ i : Fin 2, (M.map (SimplexCategory.δ i)).hom x = y) :
    Foundations.ChartSite.cosimplicialCofaceSum M 0 x = 0 := by
  rw [Foundations.ChartSite.cosimplicialCofaceSum, LinearMap.sum_apply, Fin.sum_univ_two,
    LinearMap.smul_apply, LinearMap.smul_apply, h 0, h 1]
  simp

private theorem ssff333_units_d {D : Type*} [Category* D]
    (F : D ⥤ CosimplicialObject (CommAlgCat.{u} A)) :
    ssff333_units F ≫ (normalizedCochains (F ⋙ cosimplicialModule)).d 0 1 = 0 := by
  refine NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ?_))
  exact (normalizedCochains_d (F ⋙ cosimplicialModule) C 0 _).trans
    (ssff333_coface_sum_zero _ _ (algebraMap A ((F.obj C).obj (.mk 1)) a)
      fun i => ((F.obj C).map (SimplexCategory.δ i)).hom.commutes a)

private def ssff333_constants (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice) :
    (Functor.const (Presentation (A ⧸ G.I))).obj (ModuleCat.of A A) ⟶
      (completedCochains N k).obj.X 0 :=
  ssff333_units (completedCoefficients N k) ≫
    ((normalizedCochains (completedCoefficients N k ⋙ cosimplicialModule)).extendXIso
      ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv

private theorem ssff333_constants_d (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) :
    ssff333_constants N k ≫ (completedCochains N k).obj.d 0 1 = 0 := by
  let P := normalizedCochains (completedCoefficients N k ⋙ cosimplicialModule)
  change (ssff333_units (completedCoefficients N k) ≫
      (P.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv) ≫
        (P.extend ComplexShape.embeddingUpNat).d 0 1 = 0
  rw [P.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
    Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% ssff333_units_d _, zero_comp]

private theorem ssff333_app_comp_iso_ne_zero {D : Type*} [Category* D]
    {K L M : D ⥤ ModuleCat.{u} A} (x : K ⟶ L) (e : M ≅ L) (c : D) (hx : x.app c ≠ 0) :
    (x ≫ e.inv).app c ≠ 0 := by
  intro h
  apply hx
  exact (cancel_mono (e.inv.app c)).mp (h.trans zero_comp.symm)

private theorem ssff333_constants_app (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) (V : Presentation (A ⧸ G.I))
    (hV : Nontrivial (((completedCoefficients N k).obj V).obj (.mk 0))) :
    (ssff333_constants N k).app V ≠ 0 := by
  refine ssff333_app_comp_iso_ne_zero (ssff333_units (completedCoefficients N k)) _ V fun h => ?_
  have hone := congrArg Subtype.val
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : A))
  exact one_ne_zero (α := ((completedCoefficients N k).obj V).obj (.mk 0))
    ((map_one (algebraMap A (((completedCoefficients N k).obj V).obj (.mk 0)))).symm.trans hone)

private theorem ssff333_pullback_h0_ne_zero (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice)
    {X Y : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))} (h : X ⟶ Y)
    (C : SmoothChart X.structureMap)
    (hC : Nontrivial (((completedCoefficients N k).obj C.presentation).obj (.mk 0))) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).map
      ((smoothCohomologyFunctor N k).map h.op) ≠ 0 := by
  intro h₀
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0
  let D := (SmoothChart.postcompose (SmoothOver.map h) (SmoothOver.map_structureMap h)).obj C
  let K := smoothDiagram Y.structureMap N k
  change H.map (smoothPullback N k (SmoothOver.map h) (SmoothOver.map_structureMap h)) = 0 at h₀
  have hp : H.map (chartProjection Y.structureMap N k D) = 0 := by
    have he := smoothPullback_chartProjection N k (SmoothOver.map h)
      (SmoothOver.map_structureMap h) C
    exact (congrArg H.map he).symm.trans ((H.map_comp _ _).trans
      ((congrArg (· ≫ _) h₀).trans zero_comp))
  have hq : H.map (DerivedCategory.Plus.Q.map ((limitValue A D).mapCochainComplexPlus.app K)) =
      0 := by
    let limitFunctor : (SmoothChart Y.structureMap ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A := lim
    have he : limitFunctor.rightDerivedFunctorPlusUnit.app K ≫ chartProjection Y.structureMap N k D =
        DerivedCategory.Plus.Q.map ((limitValue A D).mapCochainComplexPlus.app K) :=
      NatTrans.congr_app (limitProjection_fac A D) K
    exact (congrArg H.map he).symm.trans ((H.map_comp _ _).trans
      ((congrArg (_ ≫ ·) hp).trans comp_zero))
  let unit : (Functor.const (SmoothChart Y.structureMap)).obj (ModuleCat.of A A) ⟶ K.obj.X 0 :=
    Functor.whiskerLeft (SmoothChart.toPresentation Y.structureMap) (ssff333_constants N k)
  have hu : unit ≫ K.obj.d 0 1 = 0 :=
    congrArg (Functor.whiskerLeft (SmoothChart.toPresentation Y.structureMap))
      (ssff333_constants_d N k)
  let x : ModuleCat.of A A ⟶ lim.obj (K.obj.X 0) := limit.lift _ ⟨_, unit⟩
  refine ssff333_Q_h0_ne_zero _ ?_ x ?_ ?_ hq
  · refine (valueAt A _ C.presentation).map_isZero ?_
    exact HomologicalComplex.isZero_extend_X _ _ _ (by simp)
  · refine limit.hom_ext fun E => ?_
    change (x ≫ lim.map (K.obj.d 0 1)) ≫ limit.π _ E = _
    rw [Category.assoc, lim_map, limMap_π, ← Category.assoc, limit.lift_π, zero_comp]
    exact NatTrans.congr_app hu E
  · intro hx
    exact ssff333_constants_app N k C.presentation hC ((limit.lift_π _ D).symm.trans hx)

private theorem ssff333_polynomial_projection_smooth (B : Type u) [CommRing B] :
    Smooth (Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))) := by
  refine (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ?_
  exact RingHom.smooth_algebraMap.2 (⟨inferInstance, inferInstance⟩ :
    Algebra.Smooth B (Polynomial B))

private theorem ssff333_polynomial_zero_not_etale (B : Type u) [CommRing B] [Nontrivial B] :
    ¬ Etale (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B)))) := by
  intro h
  have hp : Flat (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B)))) := inferInstance
  have hf : (Polynomial.evalRingHom (0 : B)).Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).1 hp
  let _ : Algebra (Polynomial B) B := (Polynomial.evalRingHom (0 : B)).toAlgebra
  have hm : Module.Flat (Polynomial B) B := hf
  have hX : IsSMulRegular (Polynomial B) (Polynomial.X : Polynomial B) :=
    Polynomial.monic_X.isRegular.left
  have hr := hX.of_flat (S := B)
  refine one_ne_zero (α := B) (hr ?_)
  change Polynomial.eval 0 Polynomial.X • (1 : B) = Polynomial.eval 0 Polynomial.X • (0 : B)
  rw [Polynomial.eval_X, zero_smul, zero_smul]

private theorem ssff333_polynomial_zero_section (B : Type u) [CommRing B] :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) =
      𝟙 (Spec (CommRingCat.of B)) := by
  rw [← Spec.map_comp]
  refine (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b => ?_))).trans (Spec.map_id _)
  exact Polynomial.eval_C

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. Non-vacuity of clause c3. For the cyclotomic prism,
the coordinate zero sections from the point into the affine line and from the line into the affine
plane are both non-étale. Their composed pullback preserves the nonzero constant class in H⁰. -/
theorem smoothPullback_comp_witness (k : ADIV.AllOrders.Choice) :
    ∃ (G : ADIV.AllOrders.Prism (Polynomial ℤ)) (N : ADIV.AllOrders.Normalized G)
      (X Y Z : SmoothOver (Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I))))
      (f : X ⟶ Y) (g : Y ⟶ Z),
      G.I = Ideal.span {(Polynomial.X - 1 : Polynomial ℤ)} ∧
        ¬ Etale (SmoothOver.map f) ∧ ¬ Etale (SmoothOver.map g) ∧
        (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} (Polynomial ℤ)) 0).map
          ((smoothCohomologyFunctor N k).map g.op ≫ (smoothCohomologyFunctor N k).map f.op) ≠ 0 := by
  obtain ⟨G, hJ, -, ⟨N⟩⟩ := exists_cyclotomicPrism
  have hI : G.I = Ideal.span {(Polynomial.X - 1 : Polynomial ℤ)} := by
    rw [← G.J_one, hJ 1, Polynomial.cyclotomic_one]
  let B := Polynomial ℤ ⧸ G.I
  have hB : Nontrivial B := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun h => ?_
    have h₁ : (1 : Polynomial ℤ) ∈ Ideal.span {(Polynomial.X - 1 : Polynomial ℤ)} :=
      hI ▸ (Ideal.eq_top_iff_one _).mp h
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h₁
    simpa using congrArg (Polynomial.eval 1) hc
  let S := Spec (CommRingCat.of B)
  let p := Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))
  let q := Spec.map (CommRingCat.ofHom (Polynomial.C : Polynomial B →+* Polynomial (Polynomial B)))
  let X : SmoothOver S := ⟨Over.mk (𝟙 S), inferInstanceAs (Smooth (𝟙 S))⟩
  let Y : SmoothOver S := ⟨Over.mk p, ssff333_polynomial_projection_smooth B⟩
  let Z : SmoothOver S := ⟨Over.mk (q ≫ p), by
    have hp : Smooth p := ssff333_polynomial_projection_smooth B
    have hq : Smooth q := ssff333_polynomial_projection_smooth (Polynomial B)
    exact inferInstanceAs (Smooth (q ≫ p))⟩
  let f : X ⟶ Y := ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B))))
    (ssff333_polynomial_zero_section B))
  let g : Y ⟶ Z := ObjectProperty.homMk (Over.homMk
    (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : Polynomial B)))) (by
      change _ ≫ q ≫ p = p
      rw [← Category.assoc, ssff333_polynomial_zero_section, Category.id_comp]))
  have : Smooth X.structureMap := X.smooth
  obtain ⟨C, hC⟩ := exists_chart (f := X.structureMap) (AffineEtale.whole (CommRingCat.of B))
  have hn : Nontrivial C.U.left.unop := by rw [hC]; exact hB
  refine ⟨G, N, X, Y, Z, f, g, hI, ssff333_polynomial_zero_not_etale B,
    ssff333_polynomial_zero_not_etale (Polynomial B), ?_⟩
  rw [← (smoothCohomologyFunctor N k).map_comp]
  exact ssff333_pullback_h0_ne_zero N k (f ≫ g) ((SmoothChart.ofEtale X.structureMap).obj C)
    (completedCoefficients_nontrivial N k C hn)

end Witness

end Masullo.PartII.Chapter3.CompletedFunctoriality
