module

public import Masullo.PartII.Chapter2.Globalisation.CupProducts
public import Mathlib.Algebra.Category.CommAlgCat.FiniteType
public import Mathlib.RingTheory.Smooth.Basic

/-! # The diagram of all smooth affine `A₀`-schemes (§II.2.3.2, pp. 166–167)

Complete, Part II, §II.2.3.2 'Reduction by the ideal of the base', pp. 166–167. The comparison
(II.2.3.2.1) is compatible with the substitutions between polynomial presentations, including those
over maps of smooth affine `A₀`-schemes which are not étale, such as `T ↦ 0` from the affine line to
a point on rings. So the presentations `(R, V)` are taken here over *all* smooth `A₀`-algebras `R`,
with the labelled substitutions `T_{j,v} ↦ T_{j,g(v)}` (distinct labels may have the same image).
The rings `B^a_{V,r}` are those of `UncompletedSite.Charts`: the Adams algebra
`ADIV.AllOrders.adams`, its levels `factorialLevel` and the substitutions `adamsMap` of the unified
base. The restriction to the small étale site of `X` is in `Globalisation.Restriction`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Smooth algebras -/

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The smooth algebras over `B`, that is the smooth
affine schemes over `Spec B`, with arrows in the direction of ring maps. -/
@[expose] def SmoothAlgebra (B : Type u) [CommRing B] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun R : CommAlgCat.{u} B => Algebra.Smooth B R)

/-- Arrows of `SmoothAlgebra` are all maps of `B`-algebras. -/
instance instCategorySmoothAlgebra (B : Type u) [CommRing B] : Category.{u} (SmoothAlgebra B) :=
  inferInstanceAs (Category.{u}
    (ObjectProperty.FullSubcategory (fun R : CommAlgCat.{u} B => Algebra.Smooth B R)))

/-- The inclusion of smooth algebras in all commutative algebras. -/
@[expose] def SmoothAlgebra.toAlgebra (B : Type u) [CommRing B] :
    SmoothAlgebra B ⥤ CommAlgCat.{u} B :=
  ObjectProperty.ι _

/-- The underlying ring of a smooth algebra. -/
@[expose] def SmoothAlgebra.ring {B : Type u} [CommRing B] (R : SmoothAlgebra B) :
    CommAlgCat.{u} B :=
  (SmoothAlgebra.toAlgebra B).obj R

/-- The underlying algebra map of an arrow. -/
@[expose] def SmoothAlgebra.map {B : Type u} [CommRing B] {R R' : SmoothAlgebra B} (g : R ⟶ R') :
    R.ring →ₐ[B] R'.ring :=
  ((SmoothAlgebra.toAlgebra B).map g).hom

/-- Smooth algebras are of finite type, so they form an essentially small category. -/
instance instEssentiallySmallSmoothAlgebra (B : Type u) [CommRing B] :
    EssentiallySmall.{u} (SmoothAlgebra B) := by
  have h : (fun R : CommAlgCat.{u} B => Algebra.Smooth B R : ObjectProperty (CommAlgCat.{u} B)) ≤
      (fun R : CommAlgCat.{u} B => Algebra.FiniteType B R) := fun R hR => by
    have : Algebra.Smooth B R := hR
    infer_instance
  let F : SmoothAlgebra B ⥤ FGAlgCat.{u} B := ObjectProperty.ιOfLE h
  have : F.Full := (ObjectProperty.fullyFaithfulιOfLE h).full
  have : F.Faithful := (ObjectProperty.fullyFaithfulιOfLE h).faithful
  exact essentiallySmall_of_fully_faithful F

/-! ### Presentations of smooth algebras -/

/-- Paper: Complete Theorem II.2.3.2.1, p. 166 (Definition II.1.6.1.1). A smooth `B`-algebra `R`
with a finite set `V` of generators. -/
structure Presentation (B : Type u) [CommRing B] where
  R : SmoothAlgebra B
  V : Finset R.ring
  generates : Function.Surjective
    (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : V → R.ring))

namespace Presentation

section Category

variable {B : Type u} [CommRing B]

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. An arrow of presentations is any map `g : R → R'` of
`B`-algebras with `g(V) ⊆ V'`. Nothing is required of `g` on `V`; distinct labels may have the same
image. -/
@[ext] structure Hom (C D : Presentation B) where
  base : C.R ⟶ D.R
  labels : ∀ v ∈ C.V, SmoothAlgebra.map base v ∈ D.V

/-- Presentations of smooth algebras, with arrows in the direction of ring maps. -/
instance instCategoryPresentation : Category (Presentation B) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ h => h⟩
  comp g h := ⟨g.base ≫ h.base, fun v hv => h.labels _ (g.labels v hv)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (B) in
/-- The projection `(R, V) ↦ R` from presentations to smooth algebras. -/
@[expose] def projection : Presentation B ⥤ SmoothAlgebra B where
  obj C := C.R
  map g := g.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Non-vacuity: every smooth algebra has a presentation. -/
theorem exists_presentation (R : SmoothAlgebra B) : ∃ C : Presentation B, C.R = R := by
  have hR : Algebra.Smooth B R.ring := R.property
  obtain ⟨V, hV⟩ := (inferInstance : Algebra.FiniteType B R.ring).out
  refine ⟨⟨R, V, fun y => ?_⟩, rfl⟩
  have hy : y ∈ Algebra.adjoin B (V : Set R.ring) := hV ▸ Algebra.mem_top
  rw [Algebra.adjoin_eq_range] at hy
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

/-- A generating set can be transported along an isomorphism of algebras. -/
private theorem ii23Fix_exists_transport (C : Presentation B) {R : SmoothAlgebra B} (e : C.R ≅ R) :
    ∃ (V : Finset R.ring) (h : Function.Surjective
      (MvPolynomial.eval₂Hom (algebraMap B R.ring) (Subtype.val : V → R.ring))),
      Nonempty (C ≅ ⟨R, V, h⟩) := by
  classical
  have h1 (x) : SmoothAlgebra.map e.inv (SmoothAlgebra.map e.hom x) = x :=
    congrArg (fun t => SmoothAlgebra.map t x) e.hom_inv_id
  have h2 (x) : SmoothAlgebra.map e.hom (SmoothAlgebra.map e.inv x) = x :=
    congrArg (fun t => SmoothAlgebra.map t x) e.inv_hom_id
  let V := C.V.image (fun v => SmoothAlgebra.map e.hom v)
  have hmem (v : C.V) : SmoothAlgebra.map e.hom v.val ∈ V :=
    Finset.mem_image_of_mem _ v.property
  refine ⟨V, fun y => ?_, ⟨?_⟩⟩
  · obtain ⟨x, hx⟩ := C.generates (SmoothAlgebra.map e.inv y)
    refine ⟨MvPolynomial.rename (fun v : C.V => (⟨_, hmem v⟩ : V)) x, ?_⟩
    rw [← h2 y, ← hx, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename,
      ← (SmoothAlgebra.map e.hom).comp_algebraMap]
    exact (MvPolynomial.hom_eval₂ x (algebraMap B C.R.ring)
      (SmoothAlgebra.map e.hom).toRingHom _).symm
  · exact
      { hom := (⟨e.hom, fun v hv => hmem ⟨v, hv⟩⟩ : Hom _ _)
        inv := (⟨e.inv, fun v hv => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
          exact (h1 w).symm ▸ hw⟩ : Hom _ _)
        hom_inv_id := Hom.ext e.hom_inv_id
        inv_hom_id := Hom.ext e.inv_hom_id }

/-- Presentations form an essentially small category. -/
instance instEssentiallySmallPresentation : EssentiallySmall.{u} (Presentation B) := by
  let e := equivSmallModel.{u} (SmoothAlgebra B)
  let s (x : Σ x : SmallModel.{u} (SmoothAlgebra B),
      {V : Finset (e.inverse.obj x).ring // Function.Surjective (MvPolynomial.eval₂Hom
        (algebraMap B (e.inverse.obj x).ring) (Subtype.val : V → (e.inverse.obj x).ring))}) :
      Presentation B := ⟨e.inverse.obj x.1, x.2.val, x.2.property⟩
  rw [essentiallySmall_iff]
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  obtain ⟨V, h, ⟨t⟩⟩ := ii23Fix_exists_transport ((fromSkeleton _).obj y)
    (e.unitIso.app ((fromSkeleton _).obj y).R)
  exact ⟨⟨_, V, h⟩, toSkeleton_eq_iff.mpr ⟨t.symm⟩⟩

end Category

/-! ### The rings `B^a_{V,r}` -/

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The variables `T_{j,v}`, `0 ≤ j ≤ a`, `v ∈ V`. -/
@[expose] def Variables (C : Presentation (A ⧸ G.I)) (a : ℕ) : Type u := Fin (a + 1) × C.V

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The evaluation `T_{j,v} ↦ v` from `A[T_{j,v}]` to
`R`. -/
@[expose] def evaluation (C : Presentation (A ⧸ G.I)) (a : ℕ) :
    MvPolynomial (C.Variables a) A →+* C.R.ring :=
  MvPolynomial.eval₂Hom ((algebraMap (A ⧸ G.I) C.R.ring).comp (Ideal.Quotient.mk G.I))
    (fun i => i.2.val)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The ideal `K` of the diagonal immersion. -/
@[expose] def kernel (C : Presentation (A ⧸ G.I)) (a : ℕ) :
    Ideal (MvPolynomial (C.Variables a) A) :=
  RingHom.ker (C.evaluation a)

/-- The ideal `I` lies in the kernel of evaluation, since `R` is an `A₀`-algebra. -/
theorem ideal_le_kernel (C : Presentation (A ⧸ G.I)) (a : ℕ) :
    G.I.map (algebraMap A (MvPolynomial (C.Variables a) A)) ≤ C.kernel a := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change C.evaluation a (MvPolynomial.C x) = 0
  rw [evaluation, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

variable {C D E : Presentation (A ⧸ G.I)} {a b c : SimplexCategory}

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The substitution `T_{j,v} ↦ T_{θ(j), g(v)}`. -/
@[expose] def substitute (g : C ⟶ D) (θ : a ⟶ b) (i : C.Variables a.len) : D.Variables b.len :=
  (θ.toOrderHom i.1, ⟨SmoothAlgebra.map g.base i.2.val, g.labels _ i.2.property⟩)

/-- Substitution is compatible with evaluation on the diagonals. -/
theorem evaluation_substitute (g : C ⟶ D) (θ : a ⟶ b) (x) :
    D.evaluation b.len (MvPolynomial.rename (substitute g θ) x) =
      SmoothAlgebra.map g.base (C.evaluation a.len x) := by
  have h : (D.evaluation b.len).comp (MvPolynomial.rename (R := A) (substitute g θ)).toRingHom =
      (SmoothAlgebra.map g.base).toRingHom.comp (C.evaluation a.len) := by
    refine MvPolynomial.ringHom_ext (fun y => ?_) (fun i => ?_)
    · change D.evaluation b.len (MvPolynomial.rename _ (MvPolynomial.C y)) =
        SmoothAlgebra.map g.base (C.evaluation a.len (MvPolynomial.C y))
      rw [MvPolynomial.rename_C, evaluation, evaluation, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply]
      exact ((SmoothAlgebra.map g.base).commutes _).symm
    · change D.evaluation b.len (MvPolynomial.rename _ (MvPolynomial.X i)) =
        SmoothAlgebra.map g.base (C.evaluation a.len (MvPolynomial.X i))
      rw [MvPolynomial.rename_X, evaluation, evaluation, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_X']
      rfl
  exact RingHom.congr_fun h x

/-- Substitution preserves the kernels of the presentations. -/
theorem kernel_substitute (g : C ⟶ D) (θ : a ⟶ b) :
    C.kernel a.len ≤ (D.kernel b.len).comap (MvPolynomial.rename (R := A) (substitute g θ)) := by
  intro x hx
  change D.evaluation b.len (MvPolynomial.rename _ x) = 0
  rw [evaluation_substitute, show C.evaluation a.len x = 0 from hx, map_zero]

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The ring `B^a_{V,r} = F^a_V/G_r` of a
presentation of a smooth `A₀`-algebra; for a presentation `(U, V)` of the site it is
`Chart.Level`. -/
@[expose] def Level (C : Presentation (A ⧸ G.I)) (a : ℕ) (r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a) ⧸
    N.factorialLevel k (C.ideal_le_kernel a) r)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The map `B^a_{V,r} → B^{a'}_{V',r'}` for `r' ≤
r`, which sends `T_{j,v}` to `T_{θ(j), g(v)}` and reduces modulo `G_{r'}`. -/
@[expose] def levelMap (g : C ⟶ D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    C.Level N k a.len r ⟶ D.Level N k b.len s :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _
    (N.adamsMap k (substitute g θ) (kernel_substitute g θ))
    (N.adamsMap_level k (C.ideal_le_kernel a.len) (D.ideal_le_kernel b.len) _
      (kernel_substitute g θ) h))

/-- Characterizing lemma for `levelMap` on classes. -/
theorem levelMap_mk (g : C ⟶ D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r)
    (x : ADIV.AllOrders.adams N (C.Variables a.len) k (C.kernel a.len)) :
    (levelMap N k g θ h).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (N.adamsMap k (substitute g θ) (kernel_substitute g θ) x) := by rfl

/-- The transition maps preserve identities. -/
theorem levelMap_id (C : Presentation (A ⧸ G.I)) (a : SimplexCategory) (r : ℕ+) :
    levelMap N k (𝟙 C) (𝟙 a) (le_refl r) = 𝟙 _ := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (levelMap_mk N k _ _ _ x).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a.len)) x.val

/-- The transition maps compose. -/
theorem levelMap_comp (g : C ⟶ D) (h : D ⟶ E) (θ : a ⟶ b) (η : b ⟶ c) {r s t : ℕ+}
    (hs : s ≤ r) (ht : t ≤ s) :
    levelMap N k (g ≫ h) (θ ≫ η) (ht.trans hs) =
      levelMap N k g θ hs ≫ levelMap N k h η ht := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (levelMap_mk N k _ _ _ x).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_comp (substitute g θ) (substitute h η)) x.val

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The diagram of rings
`(R, V, a, r) ↦ B^a_{V,r}`. -/
@[expose] def levels :
    (Presentation (A ⧸ G.I) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A where
  obj i := i.1.1.Level N k i.1.2.len (OrderDual.ofDual i.2)
  map g := levelMap N k g.1.1 g.1.2 (leOfHom g.2)
  map_id i := levelMap_id N k i.1.1 i.1.2 _
  map_comp g h := levelMap_comp N k g.1.1 h.1.1 g.1.2 h.1.2 _ _

/-- Paper: Complete Definition II.1.6.1.1, p. 155. (II.1.6.1.1) The cosimplicial algebras
`D^a_V = lim_r B^a_{V,r}`, functorially in the presentation. -/
@[expose] def completedAlgebras :
    Presentation (A ⧸ G.I) ⥤ CosimplicialObject (CommAlgCat.{u} A) :=
  Functor.curry.obj (Functor.curry.obj (levels N k) ⋙ lim)

end Presentation

/-! ### The affine complex on all smooth algebras and its reduction -/

section Affine

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Colimits of modules over the comma categories of the projection `(R, V) ↦ R`. -/
instance instHasColimitsOfShapeCostructuredProjection (R : SmoothAlgebra (A ⧸ G.I)) :
    HasColimitsOfShape (CostructuredArrow (Presentation.projection (A ⧸ G.I)) R)
      (ModuleCat.{u} A) :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

/-- Left Kan extensions of diagrams of modules along `(R, V) ↦ R` exist. -/
instance instHasLeftKanExtensionProjection (F : Presentation (A ⧸ G.I) ⥤ ModuleCat.{u} A) :
    (Presentation.projection (A ⧸ G.I)).HasLeftKanExtension F :=
  Functor.HasLeftKanExtension.mk _ (Functor.pointwiseLeftKanExtensionUnit _ F)

/-- The left Kan extension along `(R, V) ↦ R` is additive. -/
instance instAdditiveLanProjection :
    (Functor.lan (Presentation.projection (A ⧸ G.I)) :
      (Presentation (A ⧸ G.I) ⥤ ModuleCat.{u} A) ⥤ _).Additive :=
  ((Presentation.projection (A ⧸ G.I)).lanAdjunction (ModuleCat.{u} A)).left_adjoint_additive

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The complexes
`(R, V) ↦ C_{H_A,V}(R) = Tot(D^•_V)`, in nonnegative degrees. -/
@[expose] def presentationCochains :
    CochainComplex (Presentation (A ⧸ G.I) ⥤ ModuleCat.{u} A) ℕ :=
  normalizedCochains (Presentation.completedAlgebras N k ⋙ cosimplicialModule)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The complexes `R ↦ C_{H_A}(R) = colim_V
C_{H_A,V}(R)` on all smooth `A₀`-algebras, the left Kan extension along `(R, V) ↦ R`. -/
@[expose] def smoothCochains : CochainComplex (SmoothAlgebra (A ⧸ G.I) ⥤ ModuleCat.{u} A) ℕ :=
  ((Functor.lan (Presentation.projection (A ⧸ G.I)) :
    (Presentation (A ⧸ G.I) ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (presentationCochains N k)

/-- Paper: Complete Equation (II.2.3.1.1), p. 164. The maps `C_{H_A,V}(R) → C_{H_A}(R)`, naturally
in the presentation: the unit of the left Kan extension. -/
@[expose] def presentationToSmooth : (presentationCochains N k).asFunctor ⟶
    Presentation.projection (A ⧸ G.I) ⋙ (smoothCochains N k).asFunctor :=
  (HomologicalComplex.complexOfFunctorsToFunctorToComplex).map
    ((NatTrans.mapHomologicalComplex
      ((Presentation.projection (A ⧸ G.I)).lanAdjunction (ModuleCat.{u} A)).unit
        (ComplexShape.up ℕ)).app (presentationCochains N k))

variable (G) in
/-- Paper: Complete §II.2.3.2, p. 166. The reduction `K ↦ K ⊗^L_A A₀` of a complex of `A`-modules,
as an object of `D(A₀)`, after the lift to the universe of the crystalline sections. -/
@[expose] def liftedReduction :
    CochainComplex (ModuleCat.{u} A) ℕ ⥤ DerivedCategory (ModuleCat.{u + 1} (A ⧸ G.I)) :=
  (ModuleCat.uliftFunctor.{u + 1, u} A).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    representedBy ⋙ liftedBaseChange (Ideal.Quotient.mk G.I)

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The diagram `(R, V) ↦ C_{H_A,V}(R) ⊗^L_A A₀` on the
presentations of all smooth `A₀`-algebras. -/
@[expose] def reducedPresentations :
    Presentation (A ⧸ G.I) ⥤ DerivedCategory (ModuleCat.{u + 1} (A ⧸ G.I)) :=
  (presentationCochains N k).asFunctor ⋙ liftedReduction G

/-- Paper: Complete Theorem II.2.3.2.1, p. 166. The diagram `R ↦ C_{H_A}(R) ⊗^L_A A₀` on all smooth
`A₀`-algebras. -/
@[expose] def reducedAffine :
    SmoothAlgebra (A ⧸ G.I) ⥤ DerivedCategory (ModuleCat.{u + 1} (A ⧸ G.I)) :=
  (smoothCochains N k).asFunctor ⋙ liftedReduction G

/-- Paper: Complete Theorem II.2.3.2.1, p. 166, first arrow of (II.2.3.2.1). The maps
`C_{H_A,V}(R) ⊗^L_A A₀ → C_{H_A}(R) ⊗^L_A A₀`, naturally in the presentation. -/
@[expose] def reducedUnit : reducedPresentations N k ⟶
    Presentation.projection (A ⧸ G.I) ⋙ reducedAffine N k :=
  Functor.whiskerRight (presentationToSmooth N k) (liftedReduction G)

end Affine

end Masullo.PartII.Chapter2
