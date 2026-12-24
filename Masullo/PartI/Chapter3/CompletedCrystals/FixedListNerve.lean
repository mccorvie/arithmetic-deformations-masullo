module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedCrystalCoefficients
public import Masullo.PartI.Chapter3.CompletedCrystals.StratificationLimit
public import Masullo.PartI.Chapter3.CompletedCrystals.NewtonDiagonalExact
import Masullo.PartI.Chapter3.CompletedCrystals.FixedListNerve_Imports

/-! # Fixed-list completed nerves

Complete I.3.4.2, pp. 95–96. Both precisions are retained on the chart
diagram. We compute the iterated limit on its initial diagonal.
`DV_iterated_π` identifies every projection under this comparison.
`listLimit_bc` gives the natural base-change formula on the diagonal and
`listLimit_value` recovers the module at any pair of orders.

The source and target of a coordinate substitution are labels of a single
small diagram. This gives the map on fractions directly from the whole-chart
functor. Étale uniqueness then controls the endpoints, including simplicial
operators moving the first position.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
local notation "S" => Polynomial ℤ
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory

section Charts
variable {C : Type} [SmallCategory C] {R : C ⥤ Sm}

/-- The underlying C0 index, with the exponent of the ordinary quotient separate. -/
@[expose] def listIndex (L : Label R) (t : Shape) : Index R := ⟨⟨L, t.2.2.unop⟩, t.1⟩

/-- All three indices and the label vary in the direction of ring maps. -/
@[expose] def chartIndices (R : C ⥤ Sm) : Label R × Shape ⥤ (Index R × ℕ+)ᵒᵖ where
  obj p := op (listIndex p.1 p.2, p.2.2.1.unop)
  map f := (CategoryTheory.Prod.mkHom
    (show listIndex _ _ ⟶ listIndex _ _ from
      ⟨⟨f.1, leOfHom f.2.2.2.unop⟩, f.2.1⟩) f.2.2.1.unop).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete (I.3.4.2.5), p. 95. The actual whole-chart quotient diagram,
curried in the label to allow simultaneous substitution of the variables. -/
@[expose] def chartLevels (R : C ⥤ Sm) : Label R ⥤ Shape ⥤ CommRingCat.{0} :=
  Functor.curry.obj (chartIndices R ⋙ modRings R)

variable (L : Label R) (t : Shape)

/-- The action of the polynomial base on an ordinary quotient. -/
@[expose] def chartScalar : S →+* ((chartLevels R).obj L).obj t :=
  (Ideal.Quotient.mk (Ideal.span {imageOfH (listIndex L t) ^ t.2.1.unop.val})).comp
    (listIndex L t).scalarS

theorem chartScalar_map {t u : Shape} (f : t ⟶ u) (c : S) :
    ((chartLevels R).obj L).map f (chartScalar L t c) = chartScalar L u c :=
  congrArg (modRes (listIndex L u) u.2.1.unop)
    (Index.ringMap_scalarS (X := listIndex L u) (Y := listIndex L t)
      ⟨⟨𝟙 L, leOfHom f.2.2.unop⟩, f.1⟩ c)

theorem chartScalar_change {L M : Label R} (g : L ⟶ M) (c : S) :
    ((chartLevels R).map g).app t (chartScalar L t c) = chartScalar M t c :=
  congrArg (modRes (listIndex M t) t.2.1.unop)
    (Index.ringMap_scalarS (X := listIndex M t) (Y := listIndex L t)
      ⟨⟨g, le_rfl⟩, 𝟙 _⟩ c)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Augmentation from a whole
chart modulo both precisions to the residue ring of the affine open. -/
def chartAug : ((chartLevels R).obj L).obj t →+* (R.obj L.chart).obj :=
  let i := listIndex L t
  Ideal.Quotient.lift (Ideal.span {imageOfH i ^ t.2.1.unop.val}) i.augmentation (by
    change Ideal.span {imageOfH i ^ t.2.1.unop.val} ≤ RingHom.ker i.augmentation
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, imageOfH_eq, map_pow,
      Index.augmentation_scalarS]
    simp only [h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
      Int.cast_zero, zero_pow t.2.1.unop.pos.ne'])

theorem chartAug_mk (x : (listIndex L t).ring) :
    chartAug L t (modRes (listIndex L t) t.2.1.unop x) = (listIndex L t).augmentation x := by rfl

theorem chartAug_surjective : Function.Surjective (chartAug L t) := by
  intro y
  obtain ⟨x, rfl⟩ := (listIndex L t).augmentation_surjective y
  exact ⟨_, chartAug_mk L t x⟩

/-- Every element of the kernel dies after raising to the power `3rs`. -/
theorem chartAug_nil (x : ((chartLevels R).obj L).obj t) (hx : chartAug L t x = 0) :
    IsNilpotent x := by
  let i := listIndex L t
  obtain ⟨y, rfl⟩ := modRes_surjective i t.2.1.unop x
  have hy := CrystallineSite.augmentation_ker_pow i y hx
  refine ⟨3 * i.chart.r.val * t.2.1.unop.val, ?_⟩
  refine (map_pow (Ideal.Quotient.mk (Ideal.span {imageOfH i ^ t.2.1.unop.val})) y
    (3 * i.chart.r.val * t.2.1.unop.val)).symm.trans ?_
  erw [Ideal.Quotient.eq_zero_iff_mem, imageOfH_eq, pow_mul,
    Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp hy) _

theorem chartAug_map {t u : Shape} (f : t ⟶ u) (x : ((chartLevels R).obj L).obj t) :
    chartAug L u (((chartLevels R).obj L).map f x) = chartAug L t x := by
  obtain ⟨y, rfl⟩ := modRes_surjective (listIndex L t) t.2.1.unop x
  have he := Index.augmentation_ringMap (X := listIndex L u) (Y := listIndex L t)
    ⟨⟨𝟙 L, leOfHom f.2.2.unop⟩, f.1⟩ y
  refine he.trans ?_
  change (R.map (𝟙 L.chart)).hom.hom _ = _
  rw [R.map_id]
  exact (chartAug_mk L t y).symm

end Charts

/-- A small diagram containing the chosen chart and the polynomial charts
in every dimension. This lets C0 act on a coordinate map even when it is
not surjective. -/
@[expose] def chartBase (U : Sm) : Option ℕ → Sm
  | none => U
  | some d => ⟨_, (polynomial_labels d).1⟩

variable (U : Sm) (V : generatingSets U.obj)

/-- The label of the fixed list in the small diagram. -/
@[expose] def listLabel : Label (inducedFunctor (chartBase U)) := ⟨none, V⟩

/-- Paper: Complete (I.3.4.2.5), p. 95. At fixed `U,V`, the diagram
`(s,r) ↦ (a ↦ Bᵃ_{U,V,r}/hˢ)` with the maps of the whole-chart site. -/
@[expose] def atList : J × J ⥤ Δ ⥤ CommRingCat.{0} :=
  (Functor.curry.obj ((chartLevels _).obj (listLabel U V))).flip

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The tower at equal precisions. -/
@[expose] def diagonalTower : J ⥤ Δ ⥤ CommRingCat.{0} := Functor.diag J ⋙ atList U V

/-- Simultaneous reduction is surjective on every whole chart. -/
theorem diagonalTower_surj : SurjSteps (diagonalTower U V) := by
  intro n a y
  let L := listLabel U V
  obtain ⟨z, rfl⟩ := modRes_surjective (listIndex L (a, op n, op n)) n y
  obtain ⟨x, rfl⟩ := (listIndex L (a, op n, op n)).res_surjective z
  let i := listIndex L (a, op (n+1), op (n+1))
  exact ⟨modRes i (n+1) (i.res x), congrArg (modRes (listIndex L (a, op n, op n)) n)
    (Index.ringMap_precision L a (PNat.lt_add_right n 1).le x)⟩

/-- Every element in an adjacent kernel is killed by a power since it augments to zero. -/
theorem diagonalTower_nil : NilKernels (diagonalTower U V) := by
  intro n a x hx
  let L := listLabel U V
  apply chartAug_nil L (a, op (n+1), op (n+1)) x
  exact (chartAug_map L (t := (a, op (n+1), op (n+1))) (u := (a, op n, op n))
    (𝟙 a, orderStep n, orderStep n) x).symm.trans
      ((congrArg (chartAug L (a, op n, op n)) hx).trans (map_zero _))

section Diagonal

private def maxOrder : J × J ⥤ J where
  obj p := op (max p.1.unop p.2.unop)
  map f := (homOfLE (max_le_max (leOfHom f.1.unop) (leOfHom f.2.unop))).op

private def diagAdj : Functor.diag J ⊣ maxOrder where
  unit := { app := fun n => (homOfLE (max_le le_rfl le_rfl)).op }
  counit := { app := fun p => ((homOfLE (le_max_left _ _)).op, (homOfLE (le_max_right _ _)).op) }

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Equal positive
precisions are initial in the inverse system of pairs. -/
theorem diagonal_initial : (Functor.diag J).Initial := Functor.initial_of_adjunction diagAdj

attribute [local instance] diagonal_initial

/-- The canonical isomorphism from the diagonal model to the two-index limit. -/
def listProductIso : limit (diagonalTower U V) ≅ limit (atList U V) :=
  Functor.Initial.limitIso (Functor.diag J) (atList U V)

/-- Projection of the completed cosimplicial ring to arbitrary, independent precisions. -/
def listProjection (s r : ℕ+) : limit (diagonalTower U V) ⟶ (atList U V).obj (op s, op r) :=
  (listProductIso U V).hom ≫ limit.π (atList U V) (op s, op r)

theorem listProjection_diag (n : ℕ+) :
    listProjection U V n n = limit.π (diagonalTower U V) (op n) := by
  apply (cancel_epi (listProductIso U V).inv).mp
  rw [listProjection, Iso.inv_hom_id_assoc]
  exact (limit.pre_π (atList U V) (Functor.diag J) (op n)).symm

theorem listProjection_map {p q : J × J} (f : p ⟶ q) :
    listProjection U V p.1.unop p.2.unop ≫ (atList U V).map f =
      listProjection U V q.1.unop q.2.unop :=
  (Category.assoc _ _ _).trans (congrArg ((listProductIso U V).hom ≫ ·)
    (limit.w (atList U V) f))

end Diagonal

section Scalars

/-- Underlying cosimplicial ring of an algebra diagram. -/
@[expose] def forgetAlg (B : Δ ⥤ CommAlgCat.{0} S) : Δ ⥤ CommRingCat.{0} :=
  B ⋙ forget₂ _ _

/-- Equip a cosimplicial ring with its specified compatible scalar maps. -/
@[expose] def overS (B : Δ ⥤ CommRingCat.{0})
    (c : (Functor.const Δ).obj (CommRingCat.of S) ⟶ B) : Δ ⥤ CommAlgCat.{0} S where
  obj a := letI : Algebra S (B.obj a) := (c.app a).hom.toAlgebra
           CommAlgCat.of S (B.obj a)
  map {a b} f := by
    letI : Algebra S (B.obj a) := (c.app a).hom.toAlgebra
    letI : Algebra S (B.obj b) := (c.app b).hom.toAlgebra
    exact CommAlgCat.ofHom ({ (B.map f).hom with
      commutes' := fun x => CategoryTheory.congr_fun ((c.naturality f).symm.trans
        (Category.id_comp _)) x } : B.obj a →ₐ[S] B.obj b)
  map_id a := by
    apply ConcreteCategory.hom_ext
    exact fun x => CategoryTheory.congr_fun (B.map_id a) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    exact fun x => CategoryTheory.congr_fun (B.map_comp f g) x

theorem forgetAlg_overS (B : Δ ⥤ CommRingCat.{0})
    (c : (Functor.const Δ).obj (CommRingCat.of S) ⟶ B) : forgetAlg (overS B c) = B := by rfl

private def listScalarCone : Cone (atList U V) where
  pt := (Functor.const Δ).obj (CommRingCat.of S)
  π := {
    app := fun p => {
      app := fun a => CommRingCat.ofHom (chartScalar (listLabel U V) (a, p))
      naturality := fun {a b} f => CommRingCat.hom_ext (RingHom.ext fun x =>
        (chartScalar_map (listLabel U V) (t := (a, p)) (u := (b, p)) (f, 𝟙 _) x).symm) }
    naturality := fun {p q} f => NatTrans.ext (funext fun a =>
      CommRingCat.hom_ext (RingHom.ext fun x =>
        (chartScalar_map (listLabel U V) (t := (a, p)) (u := (a, q)) (𝟙 _, f) x).symm)) }

/-- The canonical polynomial scalars in the completed chart. -/
def listScalar : (Functor.const Δ).obj (CommRingCat.of S) ⟶ limit (diagonalTower U V) :=
  limit.lift _ (listScalarCone U V) ≫ (listProductIso U V).inv

/-- Paper: Complete (I.3.4.2.5), p. 95. The iterated limit, computed on
the initial diagonal, with its natural action of `S`. -/
@[expose] def DV : Δ ⥤ CommAlgCat.{0} S := overS _ (listScalar U V)

theorem forgetAlg_DV : forgetAlg (DV U V) = limit (diagonalTower U V) := by rfl

/-- Paper: Complete (I.3.4.2.5), p. 95. The comparison with the
iterated limit, first in factorial order, then in the exponent of `h`. -/
def DV_iterated : forgetAlg (DV U V) ≅ limit (Functor.curry.obj (atList U V) ⋙ lim) :=
  listProductIso U V ≪≫ limitIsoLimitCurryCompLim (atList U V)

theorem DV_iterated_π (s r : ℕ+) :
    (DV_iterated U V).hom ≫ limit.π _ (op s) ≫
      limit.π ((Functor.curry.obj (atList U V)).obj (op s)) (op r) = listProjection U V s r := by
  erw [DV_iterated, Iso.trans_hom, Category.assoc, limitIsoLimitCurryCompLim_hom_π_π]
  rfl

/-- The ring projection in degree `a`. -/
@[expose] def listProj (a : Δ) (s r : ℕ+) :
    (forgetAlg (DV U V)).obj a ⟶ ((atList U V).obj (op s, op r)).obj a :=
  (listProjection U V s r).app a

theorem listProj_scalar (a : Δ) (s r : ℕ+) (x : S) :
    listProj U V a s r (algebraMap S ((DV U V).obj a) x) =
      chartScalar (listLabel U V) (a, op s, op r) x := by
  have he : listScalar U V ≫ listProjection U V s r = (listScalarCone U V).π.app (op s, op r) := by
    erw [listScalar, listProjection, Category.assoc, Iso.inv_hom_id_assoc, limit.lift_π]
  exact CategoryTheory.congr_fun (NatTrans.congr_app he a) x

/-- The scalar action from the polynomial factor of the completed framed diagonal. -/
def frameScalar (F : Frame) :
    (Functor.const Δ).obj (CommRingCat.of S) ⟶ F.completedDiagonal where
  app a := CommRingCat.ofHom ((F.completedPolynomial a).comp
    ((polyCoeff F.dim a).comp (algebraMap S _)))
  naturality {a b} f := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change F.completedPolynomial b (polyCoeff F.dim b (algebraMap S _ x)) =
      F.completedDiagonal.map f (F.completedPolynomial a (polyCoeff F.dim a (algebraMap S _ x)))
    rw [completedDiagonal_map_polynomial, polySimplexMap_coeff, AlgHom.commutes]

/-- Paper: Complete (I.3.4.2.3), p. 93. The completed framed diagonal as
a cosimplicial algebra over the polynomial base. -/
@[expose] def DXalg (F : Frame) : Δ ⥤ CommAlgCat.{0} S :=
  overS F.completedDiagonal (frameScalar F)

theorem forgetAlg_DXalg (F : Frame) : forgetAlg (DXalg F) = F.completedDiagonal := by rfl

theorem DXalg_scalar (F : Frame) (a : Δ) (x : S) :
    algebraMap S ((DXalg F).obj a) x =
      F.completedPolynomial a (polyCoeff F.dim a (algebraMap S _ x)) := by rfl

end Scalars

section Systems

-- The same adjoint restriction argument used for whole charts in
-- CompletedCrystalCoefficients, now applied to the diagonal of orders.
namespace ListRestriction

section Restriction
variable {D K : Type*} [Category.{0} D] [Category.{0} K] (V : K ⥤ D)
  (O : Dᵒᵖ ⥤ CommRingCat.{0})

private theorem finite_iff (M : PresheafOfModulesOfCommRing.{0} O) :
    finiteCartesian O M ↔ Masullo.ADIV.FiniteCartesian O M := by
  constructor
  · intro h
    refine ⟨h.2, fun {_ _} f => ?_⟩
    rw [Masullo.ADIV.chartPullback_eq]
    exact h.1 f
  · intro h
    refine ⟨fun {_ _} f => ?_, h.1⟩
    have hf := h.2 f
    rw [Masullo.ADIV.chartPullback_eq] at hf
    exact hf

private def restrictFinite : (finiteCartesian O).FullSubcategory ⥤
    (finiteCartesian (V.op ⋙ O)).FullSubcategory :=
  (finiteCartesian (V.op ⋙ O)).lift ((finiteCartesian O).ι ⋙
    PresheafOfModules.pushforward₀OfCommRingCat V O)
    (fun M => ⟨fun _ _ f => M.property.1 (V.op.map f), fun i => M.property.2 (V.op.obj i)⟩)

-- Extension at an unequal pair is determined by its maximum.
private theorem restrictFinite_equivalence {P : D ⥤ K} (adj : P ⊣ V) :
    (restrictFinite V O).IsEquivalence := by
  have : V.op.Initial := Functor.initial_of_adjunction adj.op
  have hb (M N : (finiteCartesian O).FullSubcategory) :
      Function.Bijective ((PresheafOfModules.pushforward₀OfCommRingCat V O).map
        (X := M.obj) (Y := N.obj)) :=
    Masullo.ADIV.restriction_bijective V O ((finite_iff O _).mp M.property)
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro M N f g e
    exact ObjectProperty.hom_ext _ ((hb M N).1 (congrArg (fun t => t.hom) e))
  · intro M N g
    obtain ⟨f, hf⟩ := (hb M N).2 g.hom
    exact ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ hf⟩
  · intro M
    have ht : ∀ (X : Dᵒᵖ) (F : CostructuredArrow V.op X ⥤ ModuleCat.{0} (O.obj X))
        [∀ {i j} (t : i ⟶ j), IsIso (F.map t)],
        ∃ (B : ModuleCat.{0} (O.obj X)) (e : ∀ i, F.obj i ≅ B),
          ∀ {i j} (t : i ⟶ j), F.map t ≫ (e j).hom = (e i).hom := by
      intro X F _
      let t := mkTerminalOfRightAdjoint P.op adj.op X
      exact ⟨_, fun i => asIso (F.map (t.from i)), fun {_ _} g =>
        (F.map_comp g _).symm.trans (congrArg F.map (t.hom_ext _ _))⟩
    obtain ⟨E, hE, ⟨e⟩⟩ := Masullo.ADIV.ChartDescent.extend_of_trivial V O
      (M := M.obj) ((finite_iff _ _).mp M.property) ht
    exact ⟨⟨E, (finite_iff _ _).mpr hE⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

end Restriction

private def prodAdj : (𝟭 Δ).prod (Functor.diag J) ⊣ (𝟭 Δ).prod maxOrder where
  unit := {
    app := fun p => (𝟙 p.1, diagAdj.unit.app p.2)
    naturality := fun _ _ f => CategoryTheory.Prod.hom_ext
      ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (Subsingleton.elim _ _) }
  counit := {
    app := fun p => (𝟙 p.1, diagAdj.counit.app p.2)
    naturality := fun _ _ f => CategoryTheory.Prod.hom_ext
      ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (diagAdj.counit.naturality f.2) }
  left_triangle_components p :=
    CategoryTheory.Prod.hom_ext (Category.id_comp _) (diagAdj.left_triangle_components p.2)
  right_triangle_components _ := CategoryTheory.Prod.hom_ext (Category.id_comp _) (Subsingleton.elim _ _)

end ListRestriction

/-- The uncurried quotient rings used by the two-precision cartesian systems. -/
@[expose] def listRings : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0} :=
  (opOpEquivalence _).functor ⋙ Functor.uncurry.obj (atList U V).flip

/-- The rings of list systems are precisely the restriction of C0 to the given label. -/
theorem listRings_eq : listRings U V =
    (opOpEquivalence _).functor ⋙ (chartLevels _).obj (listLabel U V) :=
  congrArg ((opOpEquivalence Shape).functor ⋙ ·)
    (Functor.uncurry_obj_curry_obj ((chartLevels _).obj (listLabel U V)))

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Finite projectives on the
fixed list with cartesian maps for all simplices and both orders. -/
@[expose] def ListSystems : Type 1 := (finiteCartesian (listRings U V)).FullSubcategory

instance instCategoryListSystems : Category (ListSystems U V) :=
  inferInstanceAs (Category (finiteCartesian (listRings U V)).FullSubcategory)

/-- Restriction to the diagonal is an equivalence on cartesian systems. -/
def listDiagonal : ListSystems U V ≌ systems (diagonalTower U V) :=
  let D := ((𝟭 Δ).prod (Functor.diag J)).op
  letI := ListRestriction.restrictFinite_equivalence D (listRings U V) ListRestriction.prodAdj.op
  (ListRestriction.restrictFinite D (listRings U V)).asEquivalence

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Descent on the fixed list
is normalized stratification on its completed nerve. -/
def listLimit : ListSystems U V ≌ Strat (forgetAlg (DV U V)) :=
  (listDiagonal U V).trans
    (stratLimit _ (diagonalTower_surj U V) (diagonalTower_nil U V)).symm

/-- Evaluation after diagonal restriction is the original module and map. -/
theorem listLimit_evaluation (n : ℕ+) (a : Δ) :
    (listDiagonal U V).functor ⋙ systemAt (diagonalTower U V) n ⋙
      (finiteCartesian (onNerve ((diagonalTower U V).obj (op n)))).ι ⋙
      PresheafOfModules.evaluation (onNerve ((diagonalTower U V).obj (op n)) ⋙
        forget₂ _ RingCat) (op (op a)) =
    (finiteCartesian (listRings U V)).ι ⋙
      PresheafOfModules.evaluation (listRings U V ⋙ forget₂ _ RingCat) (op (op (a, op n, op n))) :=
  by
    rw [systemAt_evaluation]
    rfl

/-- Reduction of the resulting stratification agrees naturally with evaluation
of the input system on the diagonal. -/
def listLimit_bc (n : ℕ+) :
    (listLimit U V).functor ⋙ bc (listProjection U V n n) ⋙
      (nerveEquiv ((diagonalTower U V).obj (op n))).functor ≅
    (listDiagonal U V).functor ⋙ systemAt (diagonalTower U V) n := by
  rw [listProjection_diag]
  let e := stratLimit _ (diagonalTower_surj U V) (diagonalTower_nil U V)
  let X := systemAt (diagonalTower U V) n
  exact Functor.isoWhiskerLeft (listLimit U V).functor
    (stratLimit_bc _ (diagonalTower_surj U V) (diagonalTower_nil U V) n) ≪≫
    Functor.isoWhiskerLeft (listDiagonal U V).functor (Functor.isoWhiskerRight e.counitIso X)

end Systems

section AllOrders

open ModuleCat
local notation "atPair" a:arg s:arg r:arg => op (op (a, op s, op r))

private def diagonalValue (M : ListSystems U V) (a : Δ) (n : ℕ+) :
    (extendScalars (listProj U V a n n).hom).obj
      (fiber _ ((nerveEquiv _).functor.obj ((listLimit U V).functor.obj M)) a) ≅
    M.obj.obj (atPair a n n) := by
  let B := (diagonalTower U V).obj (op n)
  let ev := (finiteCartesian (onNerve B)).ι ⋙
    PresheafOfModules.evaluation (onNerve B ⋙ forget₂ _ RingCat) (op (op a))
  exact nerveChange (listProjection U V n n) ((listLimit U V).functor.obj M) a ≪≫
    ev.mapIso ((listLimit_bc U V n).app M) ≪≫ (eqToIso (listLimit_evaluation U V n a)).app M

private theorem verticalMap (B : J × J ⥤ Δ ⥤ CommRingCat.{0}) (a : Δ)
    {i j : J × J} (f : i ⟶ j) :
    (Functor.uncurry.obj B.flip).map (CategoryTheory.Prod.mkHom (𝟙 a) f) =
      (B.map f).app a := by
  change (B.flip.map (𝟙 a)).app i ≫ (B.flip.obj a).map f = _
  exact (congrArg (· ≫ (B.flip.obj a).map f)
    (NatTrans.congr_app (B.flip.map_id a) i)).trans (Category.id_comp _)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. At any simplex and any
pair of orders the original module is recovered by scalar extension
along the indicated projection. -/
def listLimit_value (M : ListSystems U V) (a : Δ) (s r : ℕ+) :
    (extendScalars (listProj U V a s r).hom).obj
      (fiber _ ((nerveEquiv _).functor.obj ((listLimit U V).functor.obj M)) a) ≅
    M.obj.obj (atPair a s r) := by
  let n := max s r
  let f : (op n, op n) ⟶ (op s, op r) :=
    ((homOfLE (le_max_left s r)).op, (homOfLE (le_max_right s r)).op)
  let g := (CategoryTheory.Prod.mkHom (𝟙 a) f).op.op
  let p := (listProj U V a n n).hom
  let q := ((listRings U V).map g).hom
  have hq : q = (((atList U V).map f).app a).hom :=
    congrArg CommRingCat.Hom.hom (verticalMap (atList U V) a f)
  have he : q.comp p = (listProj U V a s r).hom := by
    rw [hq]
    exact congrArg CommRingCat.Hom.hom (NatTrans.congr_app (listProjection_map U V f) a)
  let j := ((extendRestrictScalarsAdj q).homEquiv _ _).symm (M.obj.map g)
  have hj : IsIso j := M.property.1 g
  rw [← he]
  exact (extendScalarsComp p q).app _ ≪≫
    (extendScalars q).mapIso (diagonalValue U V M a n) ≪≫ @asIso _ _ _ _ j hj

end AllOrders

section Completeness

variable {D : J ⥤ CommRingCat.{0}} (c : Cone D)

/-- A Cauchy sequence has an element inducing all its eventual residues. -/
private theorem compatibleResidues (hc : IsLimit c) (t : c.pt)
    (hn : ∀ i : J, (c.π.app i).hom (t ^ i.unop.val) = 0)
    (x : ℕ → c.pt) (hx : ∀ m n, m ≤ n → t ^ m ∣ x m - x n) :
    ∃ y : c.pt, ∀ (i : J) (n : ℕ), i.unop.val ≤ n →
      (c.π.app i).hom y = (c.π.app i).hom (x n) := by
  have eq (i : J) (n : ℕ) (h : i.unop.val ≤ n) :
      (c.π.app i).hom (x i.unop.val) = (c.π.app i).hom (x n) := by
    obtain ⟨d, hd⟩ := hx _ _ h
    rw [← sub_eq_zero, ← map_sub, hd, map_mul, hn, zero_mul]
  let w : (D ⋙ forget CommRingCat).sections :=
    ⟨fun i => (c.π.app i).hom (x i.unop.val), fun {i j} f =>
      (CategoryTheory.congr_fun (c.w f) (x i.unop.val)).trans
        (eq j _ (leOfHom f.unop)).symm⟩
  let h := isLimitOfPreserves (forget CommRingCat) hc
  exact ⟨(Types.isLimitEquivSections h).symm w, fun i n hi =>
    (Types.isLimitEquivSections_symm_apply h w i).trans (eq i n hi)⟩

-- Cancelling the fixed power tⁿ gives another Cauchy sequence. Its limit
-- witnesses divisibility in the limit ring itself.
private theorem completeOfRegular (hc : IsLimit c) (t : c.pt)
    (hn : ∀ i : J, (c.π.app i).hom (t ^ i.unop.val) = 0)
    (ht : IsLeftRegular t) : IsAdicComplete (Ideal.span {t}) c.pt := by
  rw [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff]
  simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, sub_zero]
  constructor
  · intro x hx
    refine Concrete.isLimit_ext D hc x 0 fun i => ?_
    obtain ⟨d, hd⟩ := hx i.unop.val
    change (c.π.app i).hom x = (c.π.app i).hom 0
    rw [hd, map_mul, hn, zero_mul, map_zero]
  · intro x hx
    obtain ⟨y, hy⟩ := compatibleResidues c hc t hn x (fun _ _ h => hx h)
    refine ⟨y, fun n => ?_⟩
    choose z hz using fun m => hx (Nat.le_add_right n m)
    have hdiff (i j : ℕ) (h : i ≤ j) : t ^ i ∣ z i - z j := by
      obtain ⟨d, hd⟩ := hx (Nat.add_le_add_left h n)
      refine ⟨-d, ht.pow n ?_⟩
      dsimp only
      rw [mul_sub, ← hz, ← hz, sub_sub_sub_cancel_left, ← mul_assoc, ← pow_add,
        mul_neg, ← hd, neg_sub]
    obtain ⟨u, hu⟩ := compatibleResidues c hc t hn z hdiff
    refine ⟨u, Concrete.isLimit_ext D hc _ _ fun i => ?_⟩
    change (c.π.app i).hom (x n - y) = (c.π.app i).hom (t ^ n * u)
    rw [map_sub, hy i (n + i.unop.val) (Nat.le_add_left _ _), ← map_sub, hz, map_mul,
      map_mul, hu i _ le_rfl]

/-- Paper: Complete Lemma I.3.4.2.2, p. 93, and Theorem I.3.4.2.1, p. 96.
The framed nerve is degreewise complete and regular for the base parameter. -/
theorem DXalg_regular (F : Frame) : CompleteRegular (DXalg F) := by
  intro a
  dsimp only
  erw [DXalg_scalar, ← completedDiagonalParameter_def]
  let B := Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim
  have hr := (F.completedDiagonal_h_regular a).left
  refine ⟨completeOfRegular (limit.cone B) (limit.isLimit B) (F.completedDiagonalParameter a)
    ?_ hr, hr⟩
  rintro ⟨s⟩
  obtain ⟨e, he, _⟩ := F.completedDiagonal_quotient a s
  rw [completedPrecisionProjection_def] at he
  refine (RingHom.congr_fun he _).symm.trans ?_
  erw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
    (show F.completedDiagonalParameter a ^ s.val ∈
      Ideal.span {F.completedDiagonalParameter a} ^ s.val by
        rw [Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton_self _), map_zero]

end Completeness

section Cancellation

variable {P T : Type} [CommRing P] [Algebra S P] [CommRing T] [Algebra S T]
  {Z : Presentation P T} {A : CommAlgCat.{0} P} (X : OrderRing Z A)

-- A compatible family at precision s+1 killed by h is a multiple of hˢ.
-- The isomorphism with the quotient of the factorial completion is essential:
-- there is no cancellation in an individual factorial quotient.
private theorem shiftDivisible (s : ℕ+) (w :
    (X.GSystem.addIdeal (Ideal.span {parameter A ^ (s+1 : ℕ+).val})).limit)
    (hw : (X.GSystem.addIdeal (Ideal.span {parameter A ^ (s+1 : ℕ+).val})).of
      (parameter A) * w = 0) :
    (X.GSystem.addIdeal (Ideal.span {parameter A ^ (s+1 : ℕ+).val})).of
      (parameter A ^ s.val) ∣ w := by
  let e := X.G_quotientEquiv (s+1)
  let m := Ideal.Quotient.mk (Ideal.span {X.GSystem.of (parameter A ^ (s+1 : ℕ+).val)})
  have he (b : A) : e (m (X.GSystem.of b)) =
      (X.GSystem.addIdeal (Ideal.span {parameter A ^ (s+1 : ℕ+).val})).of b :=
    (X.GSystem.quotientAddIdealEquiv_mk _ (X.G_colonShrinks (s+1)) _).trans
      (X.GSystem.addIdealMap_of _ b)
  obtain ⟨z, hz⟩ := (e.surjective.comp (show Function.Surjective m from
    Ideal.Quotient.mk_surjective)) w
  change e (m z) = w at hz
  have hzero : m (X.GSystem.of (parameter A) * z) = 0 := by
    apply e.injective
    rw [map_mul, map_mul, he, hz, hw, map_zero]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  rw [PNat.add_coe, PNat.val_ofNat, pow_succ', map_mul, mul_assoc] at hd
  have hzd := X.G_limit_regular hd
  exact ⟨e (m d), by rw [← hz, hzd, map_mul, map_mul, he]⟩

private theorem cancelFamily (s : ℕ+) (b : ℕ+ → A)
    (hb : ∀ i j : ℕ+, i ≤ j → b j - b i ∈
      X.G i.val ⊔ Ideal.span {parameter A ^ (s+1 : ℕ+).val})
    (hk : ∀ i : ℕ+, parameter A * b i ∈
      X.G i.val ⊔ Ideal.span {parameter A ^ (s+1 : ℕ+).val}) (r : ℕ+) :
    b r ∈ X.G r.val ⊔ Ideal.span {parameter A ^ s.val} := by
  let G := X.GSystem.addIdeal (Ideal.span {parameter A ^ (s+1 : ℕ+).val})
  let k : ℕ → ℕ+ := fun n => ⟨n+1, Nat.succ_pos _⟩
  let w : G.limit := ⟨fun n => Ideal.Quotient.mk _ (b (k n)), by
    rw [Masullo.System.limit, TauCeti.mem_ringTowerLimit]
    intro n
    rw [Masullo.System.step, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact G.anti (Nat.le_succ n) (hb (k n) (k (n+1)) (Nat.le_succ _))⟩
  have hw : G.of (parameter A) * w = 0 := by
    refine Subtype.ext (funext fun n => ?_)
    exact (map_mul (Ideal.Quotient.mk (G.level n)) _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (G.anti (Nat.le_succ n) (hk (k n))))
  obtain ⟨d, hd⟩ := shiftDivisible X s w hw
  have he : Ideal.Quotient.mk (G.level r.val) (b r) =
      Ideal.Quotient.mk (G.level r.val) (parameter A ^ s.val) * d.val r.val :=
    (Ideal.Quotient.eq.mpr (hb r (k r.val) (Nat.le_succ _))).symm.trans
      (congrArg (fun z : G.limit => z.val r.val) hd)
  have hle : G.level r.val ≤ X.G r.val ⊔ Ideal.span {parameter A ^ s.val} :=
    sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _
      (Nat.le_succ s.val))) _
  have hz := congrArg (Ideal.Quotient.factor hle) he
  rw [Ideal.Quotient.factor_mk, map_mul, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
    zero_mul] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hz

end Cancellation

section Residues

private theorem doubleKer {B : Type} [CommRing B] (I : Ideal B) (x : B)
    (y : B ⧸ I) (he : y = Ideal.Quotient.mk I x) (s : ℕ) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {y ^ s})).comp (Ideal.Quotient.mk I)) =
      I ⊔ Ideal.span {x ^ s} := by
  subst y
  rw [← map_pow, ← Set.image_singleton, ← Ideal.map_span]
  exact DoubleQuot.ker_quotQuotMk I _

variable {C : Type} [SmallCategory C] {R : C ⥤ Sm} (L : Label R) (t : Shape)

/-- Polynomial blocks of a label, independently of either precision. -/
@[expose] def listPresentation (a : Δ) := (stage (R.obj L.chart) L.generators).blocks a.len

/-- The actual residue from the algebra of fractions, first by G and then by hˢ. -/
@[expose] def chartRes :
    (listPresentation L t.1).toAmbient.Bf (listPresentation L t.1).J →+*
      ((chartLevels R).obj L).obj t :=
  let i := listIndex L t
  (Ideal.Quotient.mk (Ideal.span {imageOfH i ^ t.2.1.unop.val})).comp
    (Ideal.Quotient.mk (i.presentation.fractional.G t.2.2.unop.val))

theorem chartRes_surjective : Function.Surjective (chartRes L t) :=
  (modRes_surjective (listIndex L t) t.2.1.unop).comp (listIndex L t).res_surjective

theorem chartRes_ker :
    RingHom.ker (chartRes L t) =
      (listPresentation L t.1).fractional.G t.2.2.unop.val ⊔
      Ideal.span {parameter ((listPresentation L t.1).toAmbient.Bf
        (listPresentation L t.1).J) ^ t.2.1.unop.val} :=
  doubleKer ((listPresentation L t.1).fractional.G t.2.2.unop.val)
    (parameter ((listPresentation L t.1).toAmbient.Bf (listPresentation L t.1).J))
    (imageOfH (listIndex L t)) (imageOfH_eq (listIndex L t)) t.2.1.unop.val

theorem chartRes_h :
    chartRes L t (parameter ((listPresentation L t.1).toAmbient.Bf
      (listPresentation L t.1).J)) = chartScalar L t h := rfl

theorem chartRes_change (a : Δ) {s s' r r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r) (x) :
    ((chartLevels R).obj L).map (X := (a, op s, op r)) (Y := (a, op s', op r'))
      (𝟙 a, (homOfLE hs).op, (homOfLE hr).op) (chartRes L (a, op s, op r) x) =
        chartRes L (a, op s', op r') x :=
  congrArg (modRes (listIndex L (a, op s', op r')) s') (Index.ringMap_precision L a hr x)

theorem chartScalar_pow : chartScalar L t h ^ t.2.1.unop.val = 0 := by
  rw [← chartRes_h, ← map_pow, ← RingHom.mem_ker, chartRes_ker]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

end Residues

section ListRegular

local notation:max "Q" a:arg s:arg r:arg => chartRes (listLabel U V) (a, op s, op r)

theorem listProj_diag (a : Δ) (n : ℕ+) :
    listProj U V a n n = (limit.π (diagonalTower U V) (op n)).app a :=
  NatTrans.congr_app (listProjection_diag U V n) a

/-- Joint injectivity of the projections, already on equal precisions. -/
theorem listProj_ext (a : Δ) {x y : (DV U V).obj a}
    (he : ∀ n, listProj U V a n n x = listProj U V a n n y) : x = y := by
  let ev := (evaluation Δ CommRingCat.{0}).obj a
  refine Concrete.isLimit_ext _ (isLimitOfPreserves ev (limit.isLimit (diagonalTower U V))) x y ?_
  rintro ⟨n⟩
  have hn := he n
  rw [listProj_diag] at hn
  exact hn

/-- If a residue is represented by a fraction then the same representative
works at any smaller pair of precisions. -/
theorem listProj_reduce (a : Δ) {s s' r r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r)
    (z : (DV U V).obj a) (x) (hx : Q a s r x = (listProj U V a s r).hom z) :
    Q a s' r' x = (listProj U V a s' r').hom z := by
  let f : (op s, op r) ⟶ (op s', op r') := ((homOfLE hs).op, (homOfLE hr).op)
  exact (chartRes_change (listLabel U V) a hs hr x).symm.trans
    ((congrArg (((atList U V).map f).app a) hx).trans
      (CategoryTheory.congr_fun (NatTrans.congr_app (listProjection_map U V f) a) z))

private theorem cancelList (a : Δ) (z : (DV U V).obj a)
    (hz : algebraMap S ((DV U V).obj a) h * z = 0) (s r : ℕ+) :
    (listProj U V a s r).hom z = 0 := by
  let i := listPresentation (listLabel U V) a
  let X := i.fractional
  let t := parameter (i.toAmbient.Bf i.J)
  choose b hb using fun j : ℕ+ =>
    chartRes_surjective (listLabel U V) (a, op (s+1), op j) ((listProj U V a (s+1) j).hom z)
  have compat (j k : ℕ+) (hjk : j ≤ k) :
      b k - b j ∈ X.G j.val ⊔ Ideal.span {t ^ (s+1 : ℕ+).val} := by
    have he := listProj_reduce U V a (le_refl (s+1)) hjk z _ (hb k)
    have he' : Q a (s+1) j (b k - b j) = 0 := by erw [map_sub, he, hb, sub_self]
    rw [← RingHom.mem_ker, chartRes_ker] at he'
    exact he'
  have kill (j : ℕ+) : t * b j ∈ X.G j.val ⊔ Ideal.span {t ^ (s+1 : ℕ+).val} := by
    have he : Q a (s+1) j (t * b j) = 0 := by
      rw [map_mul, hb]
      have h₁ : Q a (s+1) j t = (listProj U V a (s+1) j).hom
          (algebraMap S ((DV U V).obj a) h) := (listProj_scalar U V a (s+1) j h).symm
      rw [h₁]
      exact (map_mul (listProj U V a (s+1) j).hom _ _).symm.trans
        ((congrArg (listProj U V a (s+1) j).hom hz).trans (map_zero _))
    rw [← RingHom.mem_ker, chartRes_ker] at he
    exact he
  erw [← listProj_reduce U V a (PNat.lt_add_right s 1).le (le_refl r) z _ (hb r),
    ← RingHom.mem_ker, chartRes_ker]
  exact cancelFamily X s b compat kill r

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Every degree of the actual
list nerve is complete and h-torsion-free. -/
theorem DV_regular : CompleteRegular (DV U V) := by
  intro a
  let t := algebraMap S ((DV U V).obj a) h
  have hr : IsLeftRegular t := by
    refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun z hz =>
      listProj_ext U V a fun n => ?_
    exact (cancelList U V a z hz n n).trans (map_zero (listProj U V a n n).hom).symm
  let ev := (evaluation Δ CommRingCat.{0}).obj a
  refine ⟨completeOfRegular _ (isLimitOfPreserves ev (limit.isLimit (diagonalTower U V))) t
    ?_ hr, hr⟩
  rintro ⟨n⟩
  have he : (listProj U V a n n).hom (t ^ n.val) = 0 := by
    erw [map_pow]
    exact (congrArg (· ^ n.val) (listProj_scalar U V a n n h)).trans
      (chartScalar_pow (listLabel U V) (a, op n, op n))
  rw [listProj_diag] at he
  exact he

end ListRegular

section PolynomialComparison

variable {C : Type} [SmallCategory C] {R : C ⥤ Sm}

/-- Paper: Complete (I.2.1.1.3), p. 54. The symbol for a chosen generator
in a specified block of the ordinary quotient. -/
@[expose] def chartPoint (L : Label R) (t : Shape) (j : Fin (t.1.len + 1))
    (v : L.generators.val) : ((chartLevels R).obj L).obj t :=
  chartRes L t ((listIndex L t).coeff (MvPolynomial.X
    (finProdFinEquiv (j, L.generators.val.equivFin v))))

theorem chartAug_point (L : Label R) (t : Shape) (j : Fin (t.1.len + 1)) (v : L.generators.val) :
    chartAug L t (chartPoint L t j v) = v.val :=
  (chartAug_mk L t _).trans ((listIndex L t).augmentation_variable j v)

theorem chartPoint_change {L M : Label R} (g : L ⟶ M) (t : Shape) (j : Fin (t.1.len + 1))
    (v : L.generators.val) :
    ((chartLevels R).map g).app t (chartPoint L t j v) =
      chartPoint M t j ⟨(R.map g.base).hom v.val, g.labels _ v.property⟩ := by
  let f : listIndex M t ⟶ listIndex L t := ⟨⟨g, le_rfl⟩, 𝟙 _⟩
  obtain ⟨p, hp, he⟩ := Index.ringMap_spec f
  refine congrArg (modRes (listIndex M t) t.2.1.unop)
    ((he _).trans (congrArg (listIndex M t).res ((fractionalMap_coeff p _).trans
      (congrArg (listIndex M t).coeff ?_))))
  rw [hp]
  refine (MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X ?_)
  rw [Index.Hom.labels, Equiv.symm_apply_apply]
  refine congrArg (fun i => finProdFinEquiv (j, i)) ?_
  exact congrArg M.generators.val.equivFin (Subtype.ext (congrArg (fun v : L.generators.val =>
    (R.map g.base).hom v.val) (L.generators.val.equivFin.symm_apply_apply v)))

variable (F : Frame)

/-- The polynomial source label for the coordinate substitution. -/
@[expose] def coordLabel : Label (inducedFunctor (chartBase F.R)) :=
  ⟨some F.dim, ⟨_, (polynomial_labels F.dim).2⟩⟩

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The list contains every
coordinate of the frame. -/
@[expose] def HasCoords (V : generatingSets F.R.obj) : Prop :=
  ∀ i, F.coord (MvPolynomial.X i) ∈ V.val

variable (V : generatingSets F.R.obj)

/-- The label arrow acts by the given étale homomorphism on the underlying rings. -/
@[expose] def coordArrow (hV : HasCoords F V) : coordLabel F ⟶ listLabel F.R V where
  base := InducedCategory.homMk (ObjectProperty.homMk (CommRingCat.ofHom F.coord))
  labels x hx := by
    change x ∈ Finset.univ.image (MvPolynomial.X (σ := Fin F.dim) (R := ℤ)) at hx
    obtain ⟨i, _, rfl⟩ := (Finset.mem_image (β := MvPolynomial (Fin F.dim) ℤ)).mp hx
    exact hV i

-- Passage from the single quotient by G + (hˢ) to the two successive quotients.
private def polyChart (t : Shape) :
    polyQuotient F.dim t →+* ((chartLevels _).obj (coordLabel F)).obj t :=
  Ideal.Quotient.lift (diagonalIdeal F.dim t.1 t.2.1.unop t.2.2.unop)
    (chartRes (coordLabel F) t) (by
      intro x hx
      apply RingHom.mem_ker.mp
      erw [chartRes_ker]
      rw [diagonalIdeal, Ideal.span_singleton_pow] at hx
      exact hx)

private theorem polyChart_res (t : Shape) (x : polyEnvelope F.dim t.1) :
    polyChart F t (polyResidue F.dim t x) = chartRes (coordLabel F) t x := by
  rw [polyResidue_def]
  rfl

private theorem polyChart_map {t u : Shape} (f : t ⟶ u) (b : polyQuotient F.dim t) :
    ((chartLevels _).obj (coordLabel F)).map f (polyChart F t b) =
      polyChart F u (polyQuotientMap F.dim f b) := by
  obtain ⟨x, rfl⟩ := polyResidue_surjective F.dim t b
  rw [polyQuotientMap_residue, polyChart_res, polyChart_res]
  let L := coordLabel F
  let g : listIndex L u ⟶ listIndex L t := ⟨⟨𝟙 L, leOfHom f.2.2.unop⟩, f.1⟩
  obtain ⟨p, hp, he⟩ := Index.ringMap_spec g
  have hl : Index.Hom.labels g =
      ToricPresentation.blockIndex (e := L.generators.val.card) f.1.toOrderHom := by
    funext k
    refine congrArg (fun i => finProdFinEquiv (f.1.toOrderHom (finProdFinEquiv.symm k).1, i)) ?_
    exact L.generators.val.equivFin.apply_symm_apply _
  have hmap : ToricPresentation.fractionalMap p = polySimplexMap F.dim f.1 := by
    apply polySimplexMap_unique
    intro y
    exact (fractionalMap_coeff p y).trans (congrArg (polyCoeff F.dim u.1)
      (RingHom.congr_fun (hp.trans (congrArg (fun k =>
        (MvPolynomial.rename k (R := S)).toRingHom) hl)) y))
  exact congrArg (modRes (listIndex L u) u.2.1.unop)
    ((he x).trans (congrArg (listIndex L u).res (RingHom.congr_fun hmap x)))

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Substitution on the polynomial
factor, induced on the primewise fractions by the C0 map of labels. -/
def substPoly (hV : HasCoords F V) (t : Shape) :
    polyQuotient F.dim t →+* ((chartLevels _).obj (listLabel F.R V)).obj t :=
  (((chartLevels _).map (coordArrow F V hV)).app t).hom.comp (polyChart F t)

/-- On all polynomial fractions the map is C0's substitution, with the
source residue written as a successive quotient. -/
theorem substPoly_res (hV : HasCoords F V) (t : Shape) (x : polyEnvelope F.dim t.1) :
    substPoly F V hV t (polyResidue F.dim t x) =
      ((chartLevels _).map (coordArrow F V hV)).app t (chartRes (coordLabel F) t x) :=
  congrArg (((chartLevels _).map (coordArrow F V hV)).app t) (polyChart_res F t x)

theorem substPoly_point (hV : HasCoords F V) (t : Shape) (j : Fin (t.1.len + 1)) (i : Fin F.dim) :
    substPoly F V hV t (polyResidue F.dim t (polyPoint F.dim t.1 j i)) =
      chartPoint (listLabel F.R V) t j ⟨F.coord (MvPolynomial.X i), hV i⟩ := by
  rw [substPoly, RingHom.comp_apply, polyChart_res]
  exact chartPoint_change (coordArrow F V hV) t j
    ⟨MvPolynomial.X i, Finset.mem_image_of_mem (MvPolynomial.X (R := ℤ)) (Finset.mem_univ i)⟩

theorem substPoly_scalar (hV : HasCoords F V) (t : Shape) (x : S) :
    substPoly F V hV t (polyResidue F.dim t (polyCoeff F.dim t.1 (algebraMap S _ x))) =
      chartScalar (listLabel F.R V) t x := by
  rw [substPoly, RingHom.comp_apply, polyChart_res]
  exact chartScalar_change t (coordArrow F V hV) x

theorem substPoly_map (hV : HasCoords F V) {t u : Shape} (f : t ⟶ u) (b : polyQuotient F.dim t) :
    ((chartLevels _).obj (listLabel F.R V)).map f (substPoly F V hV t b) =
      substPoly F V hV u (polyQuotientMap F.dim f b) :=
  (CategoryTheory.congr_fun (((chartLevels _).map (coordArrow F V hV)).naturality f).symm
    (polyChart F t b)).trans (congrArg (((chartLevels _).map (coordArrow F V hV)).app u)
      (polyChart_map F f b))

end PolynomialComparison

section Etale

private theorem polyExt {ι D : Type} [CommRing D] {f g : MvPolynomial ι ℤ →+* D}
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun
    (RingHom.ext_int (f.comp MvPolynomial.C) (g.comp MvPolynomial.C)) n) hx

-- Finitely many differences of generators suffice for formal unramifiedness.
private theorem etaleExt {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (c : A →+* B) (hc : c.Etale) (f g : B →+* D) (he : f.comp c = g.comp c)
    (hn : ∀ b, IsNilpotent (f b - g b)) : f = g := by
  algebraize [c]
  let _ : Algebra A D := (f.comp c).toAlgebra
  let φ : B →ₐ[A] D := { f with commutes' := fun _ => rfl }
  let ψ : B →ₐ[A] D := { g with commutes' := fun a => (RingHom.congr_fun he a).symm }
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  let I := Ideal.span ((fun b => f b - g b) '' (s : Set B))
  have hi : IsNilpotent I := by
    refine isNilpotent_of_fg (I := nilradical D) (fun _ h => mem_nilradical.mp h)
      (Ideal.span_le.mpr ?_) (Submodule.fg_span (s.finite_toSet.image _))
    rintro _ ⟨b, _, rfl⟩
    exact mem_nilradical.mpr (hn b)
  have eq : φ = ψ := by
    refine Algebra.FormallyUnramified.lift_unique I hi φ ψ
      (AlgHom.ext_of_adjoin_eq_top hs fun b hb => ?_)
    exact Ideal.Quotient.eq.mpr (show f b - g b ∈ I from
      Ideal.subset_span (Set.mem_image_of_mem _ hb))
  exact RingHom.ext fun b => AlgHom.congr_fun eq b

private theorem etaleSection {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (c : A →+* B) (hc : c.Etale) (p : D →+* B) (hp : Function.Surjective p)
    (hn : ∀ x, p x = 0 → IsNilpotent x) (u : A →+* D) (hu : p.comp u = c) :
    ∃! f : B →+* D, f.comp c = u ∧ ∀ b, p (f b) = b := by
  algebraize [c]
  let _ : Algebra A D := u.toAlgebra
  let e := RingHom.quotientKerEquivOfSurjective hp
  let g : B →ₐ[A] D ⧸ RingHom.ker p := {
    e.symm.toRingHom with
    commutes' := fun a => e.injective ((e.apply_symm_apply (c a)).trans
      ((RingHom.congr_fun hu a).symm.trans
        (RingHom.quotientKerEquivOfSurjective_apply_mk hp (u a)).symm)) }
  obtain ⟨l, hl⟩ := main_theorem07K4 A B D (RingHom.ker p)
    (fun x hx => hn x (RingHom.mem_ker.mp hx)) g
  have h₁ : l.toRingHom.comp c = u := RingHom.ext fun a => l.commutes a
  have h₂ (b) : p (l b) = b :=
    (RingHom.quotientKerEquivOfSurjective_apply_mk hp (l b)).symm.trans
      ((congrArg e (AlgHom.congr_fun hl b)).trans (e.apply_symm_apply b))
  refine ⟨l.toRingHom, ⟨h₁, h₂⟩, fun k hk => etaleExt c hc k l.toRingHom
    (hk.1.trans h₁.symm) fun b => hn _ ?_⟩
  change p (k b - l b) = 0
  rw [map_sub, hk.2, h₂, sub_self]

end Etale

section Substitution

variable (F : Frame) (V : generatingSets F.R.obj)

local notation "L" => listLabel F.R V

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The unique lift of the
identity of R over the specified images of the coordinates at position j. -/
theorem existsUnique_listLift (hV : HasCoords F V) (t : Shape) (j : Fin (t.1.len + 1)) :
    ∃! k : F.R.obj →+* ((chartLevels _).obj L).obj t,
      k.comp F.coord = (substPoly F V hV t).comp (position F.dim t j) ∧
      ∀ r, chartAug L t (k r) = r := by
  refine etaleSection F.coord F.etale (chartAug L t) (chartAug_surjective L t)
    (chartAug_nil L t) _ (polyExt fun i => ?_)
  exact (congrArg (chartAug L t) ((congrArg (substPoly F V hV t)
    (position_X F.dim t j i)).trans (substPoly_point F V hV t j i))).trans
      (chartAug_point L t j ⟨F.coord (MvPolynomial.X i), hV i⟩)

/-- The étale map to a specified position of the list. -/
def listLift (hV : HasCoords F V) (t : Shape) (j : Fin (t.1.len + 1)) :
    F.R.obj →+* ((chartLevels _).obj L).obj t :=
  (existsUnique_listLift F V hV t j).exists.choose

theorem listLift_coord (hV : HasCoords F V) (t : Shape) (j : Fin (t.1.len + 1)) :
    (listLift F V hV t j).comp F.coord = (substPoly F V hV t).comp (position F.dim t j) :=
  (existsUnique_listLift F V hV t j).exists.choose_spec.1

theorem listLift_aug (hV : HasCoords F V) (t : Shape) (j : Fin (t.1.len + 1)) (r : F.R.obj) :
    chartAug L t (listLift F V hV t j r) = r :=
  (existsUnique_listLift F V hV t j).exists.choose_spec.2 r

theorem listLift_map (hV : HasCoords F V) {t u : Shape} (f : t ⟶ u)
    (j : Fin (t.1.len + 1)) (r : F.R.obj) :
    ((chartLevels _).obj L).map f (listLift F V hV t j r) =
      listLift F V hV u (f.1.toOrderHom j) r := by
  let k := (((chartLevels _).obj L).map f).hom.comp (listLift F V hV t j)
  refine RingHom.congr_fun (show k = listLift F V hV u (f.1.toOrderHom j) from
    (existsUnique_listLift F V hV u _).unique ⟨?_, ?_⟩
      ⟨listLift_coord F V hV u _, listLift_aug F V hV u _⟩) r
  · dsimp only [k]
    rw [RingHom.comp_assoc, listLift_coord]
    refine polyExt fun i => ?_
    simp only [RingHom.comp_apply, position_X]
    exact (substPoly_map F V hV f _).trans (congrArg (substPoly F V hV u)
      ((polyQuotientMap_residue F.dim f _).trans (congrArg (polyResidue F.dim u)
        (polySimplexMap_point F.dim f.1 j i))))
  · exact fun x => (chartAug_map L f _).trans (listLift_aug F V hV t j x)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The tensor product map
induced by polynomial substitution and the étale lift at position zero. -/
def substAndLift (hV : HasCoords F V) (t : Shape) : F.diagonalRing t ⟶ ((chartLevels _).obj L).obj t :=
  (F.diagonalRing_isPushout t).desc (CommRingCat.ofHom (listLift F V hV t 0))
    (CommRingCat.ofHom (substPoly F V hV t)) (CommRingCat.hom_ext (listLift_coord F V hV t 0))

theorem substAndLift_chart (hV : HasCoords F V) (t : Shape) (r : F.R.obj) :
    substAndLift F V hV t (F.fromChart t r) = listLift F V hV t 0 r :=
  CategoryTheory.congr_fun ((F.diagonalRing_isPushout t).inl_desc
    (CommRingCat.ofHom (listLift F V hV t 0)) (CommRingCat.ofHom (substPoly F V hV t))
    (CommRingCat.hom_ext (listLift_coord F V hV t 0))) r

theorem substAndLift_poly (hV : HasCoords F V) (t : Shape) (x : polyQuotient F.dim t) :
    substAndLift F V hV t (F.fromPoly t x) = substPoly F V hV t x :=
  CategoryTheory.congr_fun ((F.diagonalRing_isPushout t).inr_desc
    (CommRingCat.ofHom (listLift F V hV t 0)) (CommRingCat.ofHom (substPoly F V hV t))
    (CommRingCat.hom_ext (listLift_coord F V hV t 0))) x

/-- Even when a coface moves the initial vertex, the image of the lift
is determined by the coordinates and nilpotence. -/
theorem substAndLift_endpoint (hV : HasCoords F V) (t : Shape) (j : Fin (t.1.len + 1)) (r : F.R.obj) :
    substAndLift F V hV t (F.endpointLift t j r) = listLift F V hV t j r := by
  let g := (substAndLift F V hV t).hom
  refine RingHom.congr_fun (etaleExt F.coord F.etale (g.comp (F.endpointLift t j))
    (listLift F V hV t j) ?_ ?_) r
  · rw [listLift_coord]
    apply polyExt
    intro i
    rw [RingHom.comp_apply, RingHom.comp_apply, endpointLift_coordinate,
      RingHom.comp_apply, position_X]
    exact substAndLift_poly F V hV t _
  · intro x
    have h₁ := (F.diagonalAugmentation_nil t (F.endpointLift t j x - F.fromChart t x)
      (by rw [map_sub, endpointLift_augmentation, diagonalAugmentation_chart, sub_self])).map g
    rw [map_sub] at h₁
    have h₂ : IsNilpotent (g (F.fromChart t x) - listLift F V hV t j x) := by
      apply chartAug_nil
      erw [map_sub, show g (F.fromChart t x) = _ from substAndLift_chart F V hV t x,
        listLift_aug, listLift_aug, sub_self]
    have h₃ := (Commute.all _ _).isNilpotent_add h₁ h₂
    rw [sub_add_sub_cancel] at h₃
    exact h₃

/-- Naturality for all cofaces, codegeneracies and reductions at once. -/
def finiteFrameMap (hV : HasCoords F V) :
    F.diagonalDiagram ⟶ (chartLevels _).obj L where
  app := substAndLift F V hV
  naturality {t u} f := by
    apply (F.diagonalRing_isPushout t).hom_ext
    · refine ConcreteCategory.hom_ext _ _ fun r => ?_
      change substAndLift F V hV u (F.simplexMap f (F.fromChart t r)) =
        ((chartLevels _).obj L).map f (substAndLift F V hV t (F.fromChart t r))
      rw [substAndLift_chart, ← endpointLift_zero, simplexMap_endpoint, substAndLift_endpoint,
        listLift_map]
    · refine ConcreteCategory.hom_ext _ _ fun b => ?_
      change substAndLift F V hV u (F.simplexMap f (F.fromPoly t b)) =
        ((chartLevels _).obj L).map f (substAndLift F V hV t (F.fromPoly t b))
      rw [simplexMap_poly, substAndLift_poly, substAndLift_poly, substPoly_map]

theorem finiteFrameMap_app (hV : HasCoords F V) (t : Shape) :
    (finiteFrameMap F V hV).app t = substAndLift F V hV t := by rfl

end Substitution

section LimitMaps
variable {A : Δ ⥤ CommAlgCat.{0} S}
  (c : (Functor.const (J × J)).obj (forgetAlg A) ⟶ atList U V)

private def liftRingMap : forgetAlg A ⟶ forgetAlg (DV U V) :=
  limit.lift (atList U V) ⟨forgetAlg A, c⟩ ≫ (listProductIso U V).inv

private theorem liftRingMap_π (s r : ℕ+) :
    liftRingMap U V c ≫ listProjection U V s r = c.app (op s, op r) := by
  change (limit.lift (atList U V) ⟨forgetAlg A, c⟩ ≫ (listProductIso U V).inv) ≫
    (listProductIso U V).hom ≫ limit.π _ (op s, op r) = _
  erw [Category.assoc, Iso.inv_hom_id_assoc]
  exact limit.lift_π (⟨forgetAlg A, c⟩ : Cone (atList U V)) _

private def liftAlgMap
    (hc : ∀ a s r x, (c.app (op s, op r)).app a (algebraMap S (A.obj a) x) =
      chartScalar (listLabel U V) (a, op s, op r) x) :
    A ⟶ DV U V where
  app a := (CommAlgCat.homEquivCommRingCat _ _).symm
    ⟨(liftRingMap U V c).app a, RingHom.ext fun x => listProj_ext U V a fun n =>
      (CategoryTheory.congr_fun (NatTrans.congr_app (liftRingMap_π U V c n n) a)
        (algebraMap S (A.obj a) x)).trans
        ((hc a n n x).trans (listProj_scalar U V a n n x).symm)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x =>
    CategoryTheory.congr_fun ((liftRingMap U V c).naturality f) x

private theorem liftAlgMap_proj
    (hc : ∀ a s r x, (c.app (op s, op r)).app a (algebraMap S (A.obj a) x) =
      chartScalar (listLabel U V) (a, op s, op r) x) (a : Δ) (s r : ℕ+) :
    (forget₂ (CommAlgCat.{0} S) CommRingCat).map ((liftAlgMap U V c hc).app a) ≫
      listProj U V a s r = (c.app (op s, op r)).app a :=
  NatTrans.congr_app (liftRingMap_π U V c s r) a

end LimitMaps

section FrameMap

variable (F : Frame)

/-- Ring projection of the framed nerve at a pair of precisions. -/
@[expose] def dxProj (a : Δ) (s r : ℕ+) :
    (forgetAlg (DXalg F)).obj a ⟶ F.diagonalRing (a, op s, op r) :=
  CommRingCat.ofHom (F.completedProj a s r)

private def dxFamily :
    (Functor.const (J × J)).obj (forgetAlg (DXalg F)) ⟶
      (Functor.curry.obj F.diagonalDiagram).flip where
  app p := {
    app := fun a => dxProj F a p.1.unop p.2.unop
    naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
      F.completedDiagonal_map_proj f p.1.unop p.2.unop x }
  naturality _ _ f := NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    (F.completedProj_transition a (leOfHom f.1.unop) (leOfHom f.2.unop) x).symm)

variable (V : generatingSets F.R.obj)

private def frameFamily (hV : HasCoords F V) :
    (Functor.const (J × J)).obj (forgetAlg (DXalg F)) ⟶ atList F.R V :=
  dxFamily F ≫ (flipFunctor _ _ _).map (Functor.curry.map (finiteFrameMap F V hV))

private theorem frameFamily_scalar (hV : HasCoords F V) (a : Δ) (s r : ℕ+) (x : S) :
    ((frameFamily F V hV).app (op s, op r)).app a (algebraMap S ((DXalg F).obj a) x) =
      chartScalar (listLabel F.R V) (a, op s, op r) x := by
  erw [DXalg_scalar]
  change (finiteFrameMap F V hV).app (a, op s, op r)
    (F.completedProj a s r (F.completedPolynomial a _)) = _
  erw [finiteFrameMap_app, completedPolynomial_proj, substAndLift_poly, substPoly_scalar]

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Comparison of the framed
and fixed-list completed cosimplicial algebras. -/
def frameMap (hV : HasCoords F V) : DXalg F ⟶ DV F.R V :=
  liftAlgMap F.R V (frameFamily F V hV) (frameFamily_scalar F V hV)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The finite components of
the comparison are polynomial substitution tensored with the unique étale lift. -/
theorem frameMap_poly (hV : HasCoords F V) (a : Δ) (s r : ℕ+) :
    (forget₂ (CommAlgCat.{0} S) CommRingCat).map ((frameMap F V hV).app a) ≫
      listProj F.R V a s r = dxProj F a s r ≫ substAndLift F V hV (a, op s, op r) :=
  (liftAlgMap_proj F.R V (frameFamily F V hV) (frameFamily_scalar F V hV) a s r).trans
    (congrArg (dxProj F a s r ≫ ·) (finiteFrameMap_app F V hV _))

end FrameMap

section Images
variable (F : Frame) (V : generatingSets F.R.obj)

/-- On an arbitrary element the comparison is computed at the same pair
of precisions on each side. -/
theorem frameMap_proj (hV : HasCoords F V) (a : Δ) (s r : ℕ+) (z : F.completedDiagonal.obj a) :
    listProj F.R V a s r ((frameMap F V hV).app a z) =
      substAndLift F V hV (a, op s, op r) (F.completedProj a s r z) :=
  CategoryTheory.congr_fun (frameMap_poly F V hV a s r) z

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. At every vertex the
polynomial variable is sent to the corresponding list symbol. -/
theorem frameMap_symbol (hV : HasCoords F V) (a : Δ) (s r : ℕ+) (j : Fin (a.len+1))
    (i : Fin F.dim) :
    listProj F.R V a s r ((frameMap F V hV).app a
      (F.completedPolynomial a (polyPoint F.dim a j i))) =
    chartPoint (listLabel F.R V) (a, op s, op r) j ⟨F.coord (MvPolynomial.X i), hV i⟩ := by
  rw [frameMap_proj, completedPolynomial_proj, substAndLift_poly, substPoly_point]

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The image of R at every
position is the unique étale lift over the corresponding polynomial copy. -/
theorem frameMap_R (hV : HasCoords F V) (a : Δ) (s r : ℕ+) (j : Fin (a.len+1)) (x : F.R.obj) :
    listProj F.R V a s r ((frameMap F V hV).app a (F.completedEndpoint a j x)) =
      listLift F V hV (a, op s, op r) j x := by
  rw [frameMap_proj, completedEndpoint_proj, substAndLift_endpoint]

end Images

section Enlargement

variable {V W Z : generatingSets U.obj}

/-- Inclusion of lists over the identity of the affine open. -/
@[expose] def enlargeArrow (hVW : V ≤ W) : listLabel U V ⟶ listLabel U W :=
  ⟨𝟙 _, fun _ hx => hVW hx⟩

/-- The original chart substitution associated to a list enlargement. -/
@[expose] def enlargeLevel (hVW : V ≤ W) : atList U V ⟶ atList U W :=
  (flipFunctor _ _ _).map (Functor.curry.map ((chartLevels _).map (enlargeArrow U hVW)))

private def listFamily (V : generatingSets U.obj) :
    (Functor.const (J × J)).obj (forgetAlg (DV U V)) ⟶ atList U V where
  app p := listProjection U V p.1.unop p.2.unop
  naturality _ _ f := (Category.id_comp _).trans (listProjection_map U V f).symm

private theorem enlarge_scalar (hVW : V ≤ W) (a : Δ) (s r : ℕ+) (x : S) :
    (((listFamily U V ≫ enlargeLevel U hVW).app (op s, op r)).app a)
      (algebraMap S ((DV U V).obj a) x) = chartScalar (listLabel U W) (a, op s, op r) x :=
  (congrArg (((enlargeLevel U hVW).app (op s, op r)).app a) (listProj_scalar U V a s r x)).trans
    (chartScalar_change (a, op s, op r) (enlargeArrow U hVW) x)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Enlarging the finite
generating set induces a map of completed nerves. -/
def enlargeMap (hVW : V ≤ W) : DV U V ⟶ DV U W :=
  liftAlgMap U W (listFamily U V ≫ enlargeLevel U hVW) (enlarge_scalar U hVW)

theorem enlargeMap_proj (hVW : V ≤ W) (a : Δ) (s r : ℕ+) (x : (DV U V).obj a) :
    listProj U W a s r ((enlargeMap U hVW).app a x) =
      ((enlargeLevel U hVW).app (op s, op r)).app a (listProj U V a s r x) :=
  CategoryTheory.congr_fun (liftAlgMap_proj U W (listFamily U V ≫ enlargeLevel U hVW)
    (enlarge_scalar U hVW) a s r) x

theorem enlargeMap_id (V : generatingSets U.obj) : enlargeMap U (le_refl V) = 𝟙 _ := by
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext U V a fun n => ?_)
  refine (enlargeMap_proj U (le_refl V) a n n x).trans ?_
  exact CategoryTheory.congr_fun (NatTrans.congr_app
    ((chartLevels _).map_id (listLabel U V)) (a, op n, op n)) (listProj U V a n n x)

theorem enlargeMap_comp (hVW : V ≤ W) (hWZ : W ≤ Z) :
    enlargeMap U (hVW.trans hWZ) = enlargeMap U hVW ≫ enlargeMap U hWZ := by
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext U Z a fun n => ?_)
  change _ = listProj U Z a n n ((enlargeMap U hWZ).app a ((enlargeMap U hVW).app a x))
  rw [enlargeMap_proj, enlargeMap_proj, enlargeMap_proj]
  exact CategoryTheory.congr_fun (NatTrans.congr_app
    ((chartLevels _).map_comp (enlargeArrow U hVW) (enlargeArrow U hWZ))
      (a, op n, op n)) (listProj U V a n n x)

end Enlargement

section Compatibility

variable (F : Frame) {V W : generatingSets F.R.obj}

private theorem enlarge_aug (hVW : V ≤ W) (t : Shape)
    (x : ((chartLevels _).obj (listLabel F.R V)).obj t) :
    chartAug (listLabel F.R W) t (((chartLevels _).map (enlargeArrow F.R hVW)).app t x) =
      chartAug (listLabel F.R V) t x := by
  let i := listIndex (listLabel F.R V) t
  let j := listIndex (listLabel F.R W) t
  obtain ⟨y, rfl⟩ := modRes_surjective i t.2.1.unop x
  let f : j ⟶ i := ⟨⟨enlargeArrow F.R hVW, le_rfl⟩, 𝟙 _⟩
  exact (chartAug_mk (listLabel F.R W) t _).trans
    ((Index.augmentation_ringMap f y).trans (chartAug_mk (listLabel F.R V) t y).symm)

private theorem enlarge_poly (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W)
    (t : Shape) (b : polyQuotient F.dim t) :
    ((chartLevels _).map (enlargeArrow F.R hVW)).app t (substPoly F V hV t b) =
      substPoly F W hW t b := by
  obtain ⟨x, rfl⟩ := polyResidue_surjective F.dim t b
  rw [substPoly_res, substPoly_res]
  have he : coordArrow F V hV ≫ enlargeArrow F.R hVW = coordArrow F W hW :=
    Arrow.ext (Category.comp_id _)
  exact CategoryTheory.congr_fun (NatTrans.congr_app
    (((chartLevels _).map_comp (coordArrow F V hV) (enlargeArrow F.R hVW)).symm.trans
      (congrArg (chartLevels _).map he)) t) (chartRes (coordLabel F) t x)

private theorem enlarge_lift (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W)
    (t : Shape) (j : Fin (t.1.len+1)) (x : F.R.obj) :
    ((chartLevels _).map (enlargeArrow F.R hVW)).app t (listLift F V hV t j x) =
      listLift F W hW t j x := by
  let e := ((chartLevels _).map (enlargeArrow F.R hVW)).app t
  have he : e.hom.comp (listLift F V hV t j) = listLift F W hW t j := by
    refine (existsUnique_listLift F W hW t j).unique ⟨?_, ?_⟩
      ⟨listLift_coord F W hW t j, listLift_aug F W hW t j⟩
    · rw [RingHom.comp_assoc, listLift_coord]
      exact RingHom.ext fun _ => enlarge_poly F hVW hV hW t _
    · exact fun y => (enlarge_aug F hVW t _).trans (listLift_aug F V hV t j y)
  exact RingHom.congr_fun he x

/-- Substitution and the lifts at finite precision are compatible with
enlargement of the list. -/
theorem substAndLift_enlarge (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W)
    (t : Shape) :
    substAndLift F V hV t ≫ ((chartLevels _).map (enlargeArrow F.R hVW)).app t =
      substAndLift F W hW t := by
  apply (F.diagonalRing_isPushout t).hom_ext
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (congrArg (((chartLevels _).map (enlargeArrow F.R hVW)).app t)
      (substAndLift_chart F V hV t x)).trans ((enlarge_lift F hVW hV hW t 0 x).trans
        (substAndLift_chart F W hW t x).symm)
  · refine ConcreteCategory.hom_ext _ _ fun b => ?_
    exact (congrArg (((chartLevels _).map (enlargeArrow F.R hVW)).app t)
      (substAndLift_poly F V hV t b)).trans ((enlarge_poly F hVW hV hW t b).trans
        (substAndLift_poly F W hW t b).symm)

/-- The comparison to a larger list factors through the smaller list
whenever the smaller list already contains the coordinates. -/
theorem frameMap_enlarge (hVW : V ≤ W) (hV : HasCoords F V) (hW : HasCoords F W) :
    frameMap F V hV ≫ enlargeMap F.R hVW = frameMap F W hW := by
  refine NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ fun x =>
    listProj_ext F.R W a fun n => ?_)
  refine (enlargeMap_proj F.R hVW a n n ((frameMap F V hV).app a x)).trans ?_
  refine (congrArg (((enlargeLevel F.R hVW).app (op n, op n)).app a)
    (frameMap_proj F V hV a n n x)).trans ?_
  exact (CategoryTheory.congr_fun (substAndLift_enlarge F hVW hV hW (a, op n, op n))
    (F.completedProj a n n x)).trans (frameMap_proj F W hW a n n x).symm

end Compatibility

end Masullo.Complete.Crystals
