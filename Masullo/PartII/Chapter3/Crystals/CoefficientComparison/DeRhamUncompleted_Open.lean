module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Glue
public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Masullo.PartII.Chapter3.Crystals.TaylorLifts.LiftCriterion.Charts
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Reduction
import Masullo.PartI.Chapter1.TaylorModel.DeRham.PDCompletion

/-! # Evaluation of the Taylor bundle on affine opens

Evaluate the global crystal on the identity presentation. At order one
the map on functions is the augmentation, including after change of
residue ring. The resulting section maps are natural in both the open
and the stratification.
-/

noncomputable section

/-! ## The identity presentation -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

section
open ModuleCat
variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
  {P : ModuleCat.{u} R} {Q : ModuleCat.{u} S} {L : ModuleCat.{u} B}

/-- A specified function induces an isomorphism after extension of scalars. -/
@[expose] public def ExtendsAlong (p : R →+* S) (P : ModuleCat.{u} R) (Q : ModuleCat.{u} S)
    (r : P → Q) : Prop :=
  ∃ e : (extendScalars p).obj P ≅ Q, ∀ x, e.hom (ChartDescent.gen p x) = r x

public theorem ExtendsAlong.thenMap {p : R →+* S} {q : S →+* B} {r : P → Q} {s : Q → L}
    (h : ExtendsAlong p P Q r) (k : ExtendsAlong q Q L s) :
    ExtendsAlong (q.comp p) P L (fun x => s (r x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨c,hc⟩ := ChartDescent.comp_iso p q (q.comp p) rfl a
  exact ⟨c ≪≫ b,fun x => (congrArg b.hom (hc x)).trans
    ((hb _).trans (congrArg s (ha x)))⟩

private theorem ExtendsAlong.ofEquiv (p : R →+* S) (hp : Function.Surjective p)
    (P : ModuleCat.{u} R) (Q : ModuleCat.{u} S) (r : P ≃+ Q)
    (h : ∀ a x, r (a • x) = p a • r x) :
    ExtendsAlong p P Q r := by
  let f : P ⟶ (restrictScalars p).obj Q := ConcreteCategory.ofHom (C := ModuleCat.{u} R)
    (X := P) (Y := (restrictScalars p).obj Q) { toFun := fun x => r x, map_add' := r.map_add, map_smul' := h }
  let b := ((extendRestrictScalarsAdj p).homEquiv P Q).symm f
  have hb (x : P) : b (ChartDescent.gen p x) = r x :=
    ConcreteCategory.congr_hom (((extendRestrictScalarsAdj p).homEquiv P Q).apply_symm_apply f) x
  have hs : Function.Surjective (ChartDescent.gen p (M := P)) := by
    let := p.toAlgebra
    intro t
    change S ⊗[R] P at t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨m,rfl⟩ := hx
      obtain ⟨n,rfl⟩ := hy
      exact ⟨m+n,map_add ((extendRestrictScalarsAdj p).unit.app P).hom _ _⟩
    | tmul s x =>
      obtain ⟨a,rfl⟩ := hp s
      refine ⟨a • x,?_⟩
      have he := TensorProduct.smul_tmul (R := R) a (1 : S) x
      rw [Algebra.smul_def,mul_one] at he
      exact he.symm
  have hbij : Function.Bijective b := by
    constructor
    · intro x y hxy
      obtain ⟨x,rfl⟩ := hs x
      obtain ⟨y,rfl⟩ := hs y
      exact congrArg (ChartDescent.gen p (M := P))
        (r.injective ((hb x).symm.trans (hxy.trans (hb y))))
    · intro y
      obtain ⟨x,rfl⟩ := r.surjective y
      exact ⟨_,hb x⟩
  exact ⟨(LinearEquiv.ofBijective b.hom hbij).toModuleIso,hb⟩

end

section
open GlobalCris
variable {H : Situation.{u}} [Smooth H.f]

/-- Use the identity presentation on the given affine open of the smooth scheme. -/
@[expose] public def embedded (c : Chart H) : EmbeddedChart (selfEmbedding H) :=
  have hsm : Algebra.Smooth c.A c.base.R := H.f.smooth_appLE c.V.2 c.U.2 c.over
  let P : CrystalPresentation c.base :=
    { P := c.base.R
      ring := inferInstance
      algebra := c.base.alg
      smooth := hsm
      π := AlgHom.id c.A c.base.R
      surjective := Function.surjective_id }
  { toChart := c
    P := P
    ambient := c.U.2.fromSpec
    ambientOpen := IsAffineOpen.isOpenImmersion_fromSpec c.U.2
    overBase := (IsAffineOpen.SpecMap_appLE_fromSpec H.f c.V.2 c.U.2 c.over).symm
    square := by
      have hid : CommRingCat.ofHom P.π.toRingHom = 𝟙 (CommRingCat.of c.base.R) := rfl
      have hfst : Spec.map (CommRingCat.ofHom P.π.toRingHom) = 𝟙 (Spec (CommRingCat.of c.base.R)) := by
        rw [hid, Spec.map_id]
      have : IsIso (Spec.map (CommRingCat.ofHom P.π.toRingHom)) := by rw [hfst]; infer_instance
      have : IsIso (selfEmbedding H).j := inferInstanceAs (IsIso (𝟙 H.X))
      exact IsPullback.of_horiz_isIso ⟨by
        rw [hfst]
        exact (Category.id_comp c.U.2.fromSpec).trans (Category.comp_id c.U.2.fromSpec).symm⟩
    finiteType := inferInstance }

private theorem trivial_ideal (c : Chart H) :
    ((embedded c).P.fiber 0).B.ideal = ⊥ := by
  have h : (embedded c).P.envelope.object.ideal = ⊥ := by
    let P := (embedded c).P
    have hk : RingHom.ker P.π.toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
    change (compatibleEnvelopeIdeal (embedded c).A (algebraMap (embedded c).A P.P) (RingHom.ker P.π.toRingHom)).carrier = ⊥
    rw [compatibleEnvelopeIdeal_eq_span, hk, eq_bot_iff, Ideal.span_le]
    rintro y ⟨k, x, hk, hx, rfl⟩
    rw [Ideal.mem_bot.mp hx, map_zero, DividedPowers.dpow_eval_zero _ hk.ne']
    exact Submodule.zero_mem ⊥
  exact (congrArg (Ideal.map _) h).trans Ideal.map_bot

public theorem augBij (c : Chart H) :
    Function.Bijective ((embedded c).P.fiber 0).augmentation.toRingHom :=
  ⟨(RingHom.injective_iff_ker_eq_bot _).mpr
    (((embedded c).P.fiber 0).ker_eq.trans (trivial_ideal c)),((embedded c).P.fiber 0).surjective⟩

private theorem uniqueArrow (c : Chart H) {W : Object H}
    (p q : (embedded c).level 0 ⟶ W) : p = q := by
  apply GlobalCris.Hom.ext
  apply RingHom.ext
  intro x
  apply (augBij c).1
  exact (p.aug_comm x).trans (q.aug_comm x).symm

/-- The closed immersion of an affine open into a crystalline thickening
over any larger pair of opens. -/
private theorem arrow (c : Chart H) (W : Object H) (hV : c.V.1 ≤ W.chart.V.1)
    (hU : c.U.1 ≤ W.chart.U.1) : Nonempty ((embedded c).level 0 ⟶ W) := by
  let a := embedded c
  let b := W.chart
  let ea := RingEquiv.ofBijective (a.P.fiber 0).augmentation.toRingHom (augBij c)
  let ringMap : W.D.B →+* (a.P.fiber 0).B :=
    ea.symm.toRingHom.comp ((H.X.presheaf.map (homOfLE hU).op).hom.comp W.D.augmentation.toRingHom)
  have aug (x : W.D.B) : ea (ringMap x) = H.X.presheaf.map (homOfLE hU).op (W.D.augmentation x) :=
    ea.apply_symm_apply _
  have ht (x : W.D.B) (hx : x ∈ W.D.B.ideal) : ringMap x = 0 := by
    apply ea.injective
    have he : W.D.augmentation x = 0 := (show x ∈ RingHom.ker W.D.augmentation.toRingHom by
      rw [W.D.ker_eq]; exact hx)
    rw [aug,he,map_zero]
    exact map_zero (H.X.presheaf.map (homOfLE hU).op).hom
  refine ⟨⟨hV,hU,ringMap,?_,?_,aug⟩⟩
  · change W.D.B.dividedPowers.IsDPMorphism (a.P.fiber 0).B.dividedPowers ringMap
    rw [DividedPowers.isDPMorphism_iff]
    refine ⟨Ideal.map_le_iff_le_comap.mpr (fun x hx => ?_), fun n hn x hx => ?_⟩
    · exact Ideal.mem_comap.mpr ((ht x hx).symm ▸ Ideal.zero_mem _)
    · rw [ht x hx,DividedPowers.dpow_eval_zero _ hn]
      exact (ht _ (W.D.B.dividedPowers.dpow_mem hn hx)).symm
  · intro s
    let s' : Γ(H.S.scheme, b.V.1) := s
    apply ea.injective
    have h1 := ConcreteCategory.congr_hom (H.f.appLE_map b.over (homOfLE hU).op) s'
    have h2 := ConcreteCategory.congr_hom (H.f.map_appLE c.over (homOfLE hV).op) s'
    exact (aug _).trans ((congrArg (H.X.presheaf.map (homOfLE hU).op)
      (W.D.augmentation.commutes s')).trans
        ((h1.trans h2.symm).trans ((a.P.fiber 0).augmentation.commutes _).symm))

public theorem baseChange (E : GlobalCris.Crystal H) {W W' : Object H} (p : W' ⟶ W) :
    let L := (coefficients H).obj E
    ExtendsAlong p.ring (L.obj (op W)) (L.obj (op W')) (fun x => L.map p.op x) := by
  intro L
  let b := ((ModuleCat.extendRestrictScalarsAdj p.ring).homEquiv (L.obj (op W))
    (L.obj (op W'))).symm (L.map p.op)
  have : IsIso b := (coefficients_isCrystal E).2 p
  exact ⟨asIso b,fun x => ConcreteCategory.congr_hom
    (((ModuleCat.extendRestrictScalarsAdj p.ring).homEquiv _ _).apply_symm_apply (L.map p.op)) x⟩

end

variable {B : CrystalSpace.{u}}
local notation "Coeffs" => GlobalCris.coefficients (specialFibreSituation B)
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "SC" => specialFibreChart B
variable {D : AdicCharts B} {M M' : (specialFibreSituation B).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M}
  {conn' : GlobalCris.ZariskiConnection (H := specialFibreSituation B) M'}
  {T T' : PresheafOfModulesOfCommRing.{u} ((adicFirst B).op.op ⋙ D.rings)}
  (J : TaylorIdentification D M conn T) (J' : TaylorIdentification D M' conn' T')

public def point (V : FactorialCharts B) (hV : V.Compatible) (i : Tower) :
    (embedded (SC i.1.1)).level 0 ⟶ V.chart.obj (op i) :=
  (arrow (SC i.1.1) (V.chart.obj (op i))
    (((V.compatible_iff.mp hV).2.1 i).symm.le)
    (((V.compatible_iff.mp hV).2.2.choose i).symm.le)).some

local notation "pt" i:arg => point J.charts J.compatible i

/-- Evaluation on the identity presentation through a factorial chart. -/
@[expose] public def read (i : Tower) (x : T.obj (op (op i.1))) :
    (SC i.1.1).sections M :=
  J.assoc.value (embedded (SC i.1.1))
    (((Coeffs).obj J.crystal).map (pt i).op (J.eval i x))

private theorem commute_square {I : Type*} [Category* I] {P : Iᵒᵖ ⥤ RingCat.{u}}
    (L : PresheafOfModules.{u} P) {U V W Y : I}
    (p : U ⟶ V) (q : V ⟶ Y) (a : U ⟶ W) (b : W ⟶ Y)
    (h : p ≫ q = a ≫ b) (x : L.obj (op Y)) :
    L.map p.op (L.map q.op x) = L.map a.op (L.map b.op x) := by
  rw [← L.map_comp_apply,← L.map_comp_apply,← op_comp,h,op_comp]

private theorem read_natural {i j : Tower} (t : i ⟶ j) (x : T.obj (op (op i.1))) :
    read J j (T.map t.1.op.op x) =
      M.val.map (homOfLE (show j.1.1.U ≤ i.1.1.U from
        (show i.1.1.Refines j.1.1 from leOfHom t.1.1).subset)).op (read J i x) := by
  let e : i.1.1.Refines j.1.1 := leOfHom t.1.1
  obtain ⟨a⟩ := arrow (SC j.1.1) ((embedded (SC i.1.1)).level 0) le_rfl e.subset
  let L := (Coeffs).obj J.crystal
  have h := commute_square L (pt j) (J.charts.chart.map t.op) a (pt i)
    (uniqueArrow (SC j.1.1) _ _) (J.eval i x)
  have k := J.assoc.laws.restrict (a := embedded (SC j.1.1)) (b := embedded (SC i.1.1))
    a (L.map (pt i).op (J.eval i x))
  exact (congrArg (J.assoc.value (embedded (SC j.1.1)))
    ((congrArg (L.map (pt j).op) (J.eval_natural t x).symm).trans h)).trans k

private theorem read_hom (b : { b : M ⟶ M' // TaylorIdentification.IsHorizontal conn conn' b })
    (i : Tower) (x : T.obj (op (op i.1))) :
    read J' i (((J.homEquiv J') b).app (op (op i.1)) x) =
      b.val.val.app (op i.1.1.U) (read J i x) := by
  apply J.homEquiv_induces J' b (embedded (SC i.1.1)) i (pt i) (point J'.charts J'.compatible i) _ x
  obtain ⟨a,ha⟩ := J.charts.comparison_iso J'.charts J.compatible J'.compatible
  let p := point J'.charts J'.compatible i
  have h : pt i = p ≫ a.hom.app (op i) := uniqueArrow (SC i.1.1) _ _
  intro z
  rw [h]
  exact congrArg p.ring (ha i z)

@[expose] public def scalarAt (i : Tower) : ((adicFirst B).op.op ⋙ D.rings).obj (op (op i.1)) →+*
    (SC i.1.1).base.R :=
  ((embedded (SC i.1.1)).P.fiber 0).augmentation.toRingHom.comp
    ((pt i).ring.comp (factorialScalar D J.charts i))

private theorem read_extends (i : Tower) :
    ExtendsAlong (scalarAt J i) (T.obj (op (op i.1))) ((SC i.1.1).sections M) (read J i) := by
  let c := embedded (SC i.1.1)
  let L := (Coeffs).obj J.crystal
  have ht : ExtendsAlong (factorialScalar D J.charts i) (T.obj (op (op i.1)))
      (L.obj (op (J.charts.chart.obj (op i)))) (J.eval i) :=
    ⟨(PresheafOfModules.evaluation _ (op (op i))).mapIso J.iso,fun _ => rfl⟩
  have hs := ExtendsAlong.ofEquiv (c.P.fiber 0).augmentation.toRingHom (augBij (SC i.1.1)).2
    (L.obj (op (c.level 0))) ((SC i.1.1).sections M) (J.assoc.value c) (J.assoc.laws.scalar c)
  exact (ht.thenMap (baseChange J.crystal (pt i))).thenMap hs

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Comparison of augmentations -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped Pointwise AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

section
variable {B : CrystalSpace.{u}}
local notation "Sp" => specialFibreSituation B
local notation "A₀" => B.ring ⧸ B.prism.I
local notation "Tower" => (DiagonalChart B.toBase × SimplexCategory) × ℕ+ᵒᵈ
local notation "Env" i:max => DiagonalChart.pdEnvelope (Prod.fst (Prod.fst i))
  (SimplexCategory.len (Prod.snd (Prod.fst i)))
local notation "SC" => specialFibreChart B

-- Scalar restrictions as in TaylorLifts/LiftCriterion/Charts.
public theorem scalar_restrict {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A₀)))
    {U V : X.Opens} (h : V ≤ U) (z : A₀) :
    X.presheaf.map (homOfLE h).op (openScalars (G := B.prism) f U z) =
      openScalars (G := B.prism) f V z := by
  have eq : ((Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ X.presheaf.map (homOfLE h).op =
      (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op := by
    simp only [Category.assoc, ← Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom eq z

public theorem scalar_over (c : GlobalCris.Chart Sp) (z : A₀) :
    algebraMap c.A c.base.R (openScalars (G := B.prism) (𝟙 _) c.V.1 z) =
      openScalars B.toBase c.U.1 z := by
  have e : openScalars (G := B.prism) (𝟙 _) c.V.1 =
      DividedPowerScheme.specSectionHom (botDPRing (A₀)) c.V.1 := by
    unfold openScalars
    rw [Scheme.Hom.id_appTop, Category.id_comp]
    rfl
  rw [e]
  refine (RingHom.congr_fun (DividedPowerScheme.appLE_comp_specSectionHom B.scheme
    (botDPRing (A₀)) (Sp).f c.V.1 c.U.1 c.over) z).trans ?_
  have hf : (Sp).f = B.toBase := by
    change B.toBase ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id]
  rw [hf]
  rfl

variable (V : FactorialCharts B)

@[expose] public def finiteScalar (hV : V.Compatible) (i : Tower) : (Env i).object →+* (SC i.1.1).base.R :=
  ((embedded (SC i.1.1)).P.fiber 0).augmentation.toRingHom.comp
    ((point V hV i).ring.comp ((V.identify i).toRingHom.comp
      (Ideal.Quotient.mk ((pdSystem (Env i).object.dividedPowers).level
        (OrderDual.ofDual i.2).val))))

public theorem finite_ideal (hV : V.Compatible) (i : Tower) : (Env i).object.ideal ≤ RingHom.ker (finiteScalar V hV i) := by
  have h := (V.compatible_iff.mp hV).1 i
  have hd := (point V hV i).pd.comp _
    (h.comp _ (RelativeDiagonal.factorialPDBase_powers _ _ _))
  intro x hx
  exact ((embedded (SC i.1.1)).P.fiber 0).ker_eq.ge
    (hd.ideal_comp (Ideal.mem_map_of_mem _ hx))

public theorem finite_base (hV : V.Compatible) (i : Tower) (z : A₀) :
    finiteScalar V hV i ((Env i).structureMap.toRingHom z) =
      openScalars B.toBase i.1.1.U z := by
  let c := SC i.1.1
  let p := point V hV i
  let W := V.chart.obj (op i)
  let t := openScalars (G := B.prism) (𝟙 _) W.chart.V.1 z
  have e : (Sp).S.scheme.presheaf.map (homOfLE p.baseLE).op t =
      openScalars (G := B.prism) (𝟙 _) c.V.1 z :=
    scalar_restrict (B := B) (𝟙 _) p.baseLE z
  exact (congrArg (fun y => ((embedded c).P.fiber 0).augmentation (p.ring y))
    ((V.compatible_iff.mp hV).2.2.choose_spec.1 i z)).trans
      ((congrArg ((embedded c).P.fiber 0).augmentation (p.base_comm t)).trans
        ((((embedded c).P.fiber 0).augmentation.commutes _).trans
          ((congrArg (algebraMap c.A c.base.R) e).trans (scalar_over c z))))

public theorem finite_variable (hV : V.Compatible) (i : Tower) (x : Fin (i.1.2.len+1) × i.1.1.V) :
    finiteScalar V hV i ((Env i).algebraMap.toRingHom (MvPolynomial.X x)) = x.2.val := by
  let p := point V hV i
  let z := V.identify i (Ideal.Quotient.mk _ ((Env i).algebraMap.toRingHom (MvPolynomial.X x)))
  have h := V.compatible_iff.mp hV
  have hid : (eqToHom (h.2.2.choose i)).op ≫ (homOfLE p.openLE).op = 𝟙 (op i.1.1.U) :=
    Subsingleton.elim _ _
  exact (p.aug_comm z).trans
    ((congrArg (B.scheme.presheaf.map (homOfLE p.openLE).op) (h.2.2.choose_spec.2.1 i x)).trans
      (ConcreteCategory.congr_hom ((B.scheme.presheaf.map_comp _ _).symm.trans
        ((congrArg B.scheme.presheaf.map hid).trans (B.scheme.presheaf.map_id _))) x.2.val))

end

open Masullo.PartII.Chapter2 SimplexCategory
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable (T : EtaleStratified N f) (C : Chart f)

variable [Smooth f]
local notation "B" => completedCrystalSpace N f
local notation "et" => openToEtale f N
local notation "ord" c:arg => ((c,⦋0⦌),OrderDual.toDual (1 : ℕ+))
local notation "Env" c:arg => DiagonalChart.pdEnvelope c 0

variable (c : DiagonalChart (completedCrystalSpace N f).toBase) (V : FactorialCharts (completedCrystalSpace N f))

private theorem finite_ring (hV : V.Compatible) :
    let Y := (et).obj c
    let m := (openPDEquiv_exists f N (c,⦋0⦌)).choose
    finiteScalar V hV (ord c) =
      ((residue f Y).comp m.toRingHom).comp (pdSystem (Env c).object.dividedPowers).of := by
  intro Y m
  let H := diagonalPD (etaleKernel f (Y,⦋0⦌))
  let F := pdSystem H.object.dividedPowers
  obtain ⟨k,hk,hc,hx,he⟩ := (openPDEquiv_exists f N (c,⦋0⦌)).choose_spec
  have ha (x : (Env c).object) :
      m ((pdSystem (Env c).object.dividedPowers).of x) = F.of (k x) :=
    (RingHom.congr_fun he _).trans (pdMap_of hk _)
  refine FactorialCharts.augmentation_ext (Env c) _ _ (finite_ideal V hV (ord c)) ?_ ?_
  · intro x h
    refine RingHom.mem_ker.mpr ((congrArg (residue f Y) (ha x)).trans ?_)
    have h₁ : F.level 1 = H.object.ideal := by
      change ((1 : ℕ).factorial : H.object) • H.object.dividedPowers.pdFiltration 1 = _
      rw [Nat.factorial_one,Nat.cast_one,one_smul,DividedPowers.pdFiltration_one]
    have hz : (F.of (k x)).val 1 = Ideal.Quotient.mk (F.level 1)
        (H.algebraMap.toRingHom 0) := by
      rw [map_zero,map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h₁.symm ▸ hk.ideal_comp (Ideal.mem_map_of_mem _ h))
    exact ((residue_exists f Y).choose_spec.2.1 _ _ hz).trans (map_zero _)
  · apply MvPolynomial.ringHom_ext
    · intro z
      have h := finite_base V hV (ord c) z
      rw [← (Env c).algebraMap_comp] at h
      have hr := residue_scalar f Y (completedSpecialFibreEquiv N z)
      refine h.trans ((RingHom.congr_fun (affineOpenChart_scalars f N c) z).symm.trans
        (hr.symm.trans (congrArg (residue f Y) ?_)))
      exact ((ha _).trans (congrArg F.of ((hc z).trans
        (RingHom.congr_fun H.algebraMap_comp _)))).symm
    · intro i
      refine (finite_variable V hV (ord c) i).trans ?_
      have h := (ha _).trans (congrArg F.of (hx i))
      exact ((congrArg (residue f Y) h).trans
        (((residue_exists f Y).choose_spec.2.1 _ (MvPolynomial.X i) rfl).trans
          (MvPolynomial.eval₂Hom_X' _ _ _))).symm

public theorem first_order {R : Type u} [CommRing R] {I : Ideal R} {γ : DividedPowers I}
    {S : Type u} [CommRing S] (r : (pdSystem γ).limit →+* S)
    (hr : completedPDIdeal γ ≤ RingHom.ker r) (x : (pdSystem γ).limit) (a : R)
    (h : x.val 1 = Ideal.Quotient.mk _ a) : r x = r ((pdSystem γ).of a) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply RingHom.mem_ker.mp
  apply hr
  rw [mem_completedPDIdeal_iff]
  intro n
  let F := pdSystem γ
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (x.val (n+1))
  have he : F.level 1 = I := by
    change (Nat.factorial 1 : R) • γ.pdFiltration 1 = _
    rw [Nat.factorial_one,Nat.cast_one,one_smul,γ.pdFiltration_one]
  refine ⟨b-a,?_,?_⟩
  · rw [← he,← Ideal.Quotient.eq,← h,← F.compat x (Nat.succ_pos n),← hb,
      Ideal.Quotient.factor_mk]
  rw [map_sub,show Ideal.Quotient.mk (F.level n) b = x.val n by
    rw [← F.compat x (Nat.le_succ n),← hb,Ideal.Quotient.factor_mk]]
  rfl

variable {D : AdicCharts (completedCrystalSpace N f)}
  {M : (specialFibreSituation (completedCrystalSpace N f)).X.Modules}
  {conn : GlobalCris.ZariskiConnection (H := specialFibreSituation (completedCrystalSpace N f)) M}
  {L : PresheafOfModulesOfCommRing.{u} ((adicFirst (completedCrystalSpace N f)).op.op ⋙ D.rings)}
  (J : TaylorIdentification D M conn L)

private theorem scalar_first (x : ((adicFirst (B)).op.op ⋙ D.rings).obj (op (op (c,⦋0⦌)))) :
    scalarAt J (ord c) x =
      residue f ((et).obj c) ((openPDEquiv_exists f N (c,⦋0⦌)).choose (D.fibre (c,⦋0⦌) x)) := by
  let Y := (et).obj c
  let F := pdSystem (Env c).object.dividedPowers
  let m := (openPDEquiv_exists f N (c,⦋0⦌)).choose
  have hker : completedPDIdeal (Env c).object.dividedPowers ≤
      RingHom.ker ((residue f Y).comp m.toRingHom) := by
    obtain ⟨k,hk,_,_,he⟩ := (openPDEquiv_exists f N (c,⦋0⦌)).choose_spec
    change _ ≤ Ideal.comap (openPDEquiv_exists f N (c,⦋0⦌)).choose.toRingHom
      (RingHom.ker (residue f Y))
    rw [he]
    exact Ideal.map_le_iff_le_comap.mp
      ((ADII.Affine.ClassicalCech.pdMap_isDPMorphism hk).ideal_comp.trans
        (residue_exists f Y).choose_spec.2.2.1.ge)
  let y : F.limit := D.fibre (c,⦋0⦌) x
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (y.val 1)
  have h : RelativeDiagonal.pdProjection c ⦋0⦌ 1 y = Ideal.Quotient.mk (F.level 1) z := by
    rw [RelativeDiagonal.pdProjection_def]
    exact hz.symm
  let a := embedded (specialFibreChart (B) c)
  exact (congrArg (fun t => (a.P.fiber 0).augmentation ((point J.charts J.compatible (ord c)).ring
    (J.charts.identify (ord c) t))) h).trans
      ((RingHom.congr_fun (finite_ring f N c J.charts J.compatible) z).trans
        (first_order _ hker y z hz.symm).symm)

/-- The change of scalars, the factorial quotient and the closed immersion
compose to the residue of the original étale presentation. -/
public theorem scalar_eq :
    (scalarAt J (ord c)).comp ((openPDComparison f N D).inv.app (op (op (c,⦋0⦌)))).hom =
      residue f ((et).obj c) := by
  let e := (D.fibre (c,⦋0⦌)).trans (openPDEquiv_exists f N (c,⦋0⦌)).choose
  exact RingHom.ext fun x => (scalar_first f N c J (e.symm x)).trans
    (congrArg (residue f ((et).obj c)) (e.apply_symm_apply x))

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Transport to the Taylor diagram -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

open Masullo.PartII.Chapter2 SimplexCategory
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable [Smooth f] (D : AdicCharts (completedCrystalSpace N f)) (H : TaylorModel D)
  (T : EtaleStratified N f)
local notation "B" => completedCrystalSpace N f
local notation "OpC" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f))
local notation "et" => openToEtale f N
local notation "ord" c:arg => ((c,⦋0⦌),OrderDual.toDual (1 : ℕ+))
local notation "pt" i:arg => op (op i)
local notation "toOp" => etaleToOpen N f D
local notation "cmp" => openPDComparison f N D
local notation "Y" => CategoryTheory.Functor.obj (toOp) T
local notation "q" i:arg => CommRingCat.Hom.hom (NatTrans.app (Iso.inv (cmp)) (pt i))
local notation "smp" i:arg => CategoryTheory.Functor.obj (openSimplex f N) i

/-- The completed bundle specified by the Taylor inverse on affine opens. -/
@[expose] public def bundle : TaylorBundle (B) :=
  H.equivalence.inverse.obj (Y)

local notation "L" => bundle f N D H T
local notation "J" => TaylorModel.identification H (L)
local notation "F" => TaylorModel.diagram H (L)

private def fromEtale (i : OpC × SimplexCategory) (x : T.obj.obj (pt (smp i))) :
    (Y).obj.obj (pt i) :=
  ChartDescent.gen (q i) (M := T.obj.obj (pt (smp i))) x

/-- Transport an element of the étale diagram into the chosen Taylor diagram. -/
public def transportTo (i : OpC × SimplexCategory) (x : T.obj.obj (pt (smp i))) :
    (F).obj (pt i) :=
  (H.equivalence.counitIso.inv.app (Y)).hom.app (pt i) (fromEtale f N D T i x)

public theorem transport_extends (i : OpC × SimplexCategory) :
    ExtendsAlong (q i) (T.obj.obj (pt (smp i))) ((F).obj (pt i)) (transportTo f N D H T i) := by
  let E := H.equivalence.counitIso.symm.app (Y)
  let K := ObjectProperty.ι (FiniteCartesian ((adicFirst (B)).op.op ⋙ D.rings))
  exact ⟨(PresheafOfModules.evaluation _ (pt i)).mapIso (K.mapIso E),fun _ => rfl⟩

public theorem transport_natural {i j : OpC × SimplexCategory} (t : i ⟶ j)
    (x : T.obj.obj (pt (smp i))) :
    transportTo f N D H T j (T.obj.map ((openSimplex f N).map t).op.op x) =
      (F).map t.op.op (transportTo f N D H T i x) := by
  let a := (H.equivalence.counitIso.inv.app (Y)).hom
  have h : (Y).obj.map t.op.op (fromEtale f N D T i x) =
      fromEtale f N D T j (T.obj.map ((openSimplex f N).map t).op.op x) :=
    AdicComparison.changeSystem_gen (openSimplex f N).op.op (cmp).inv T t.op.op x
  exact (congrArg (a.app (pt j)) h.symm).trans
    (PresheafOfModules.naturality_apply a t.op.op _)

variable {T} {T' : EtaleStratified N f}
local notation "L'" => bundle f N D H T'
local notation "J'" => TaylorModel.identification H (L')
local notation "Y'" => CategoryTheory.Functor.obj (toOp) T'

@[expose] public def bundleMap (b : T ⟶ T') : L ⟶ L' :=
  H.equivalence.inverse.map ((toOp).map b)

private theorem transport_hom (b : T ⟶ T') (i : OpC × SimplexCategory)
    (x : T.obj.obj (pt (smp i))) :
    transportTo f N D H T' i (b.hom.app (pt (smp i)) x) =
      (((J).homEquiv (J')) (bundleMap f N D H b)).app (pt i) (transportTo f N D H T i x) := by
  let a := (H.equivalence.counitIso.inv.app (Y')).hom
  have h : ((toOp).map b).hom.app (pt i) (fromEtale f N D T i x) =
      fromEtale f N D T' i (b.hom.app (pt (smp i)) x) :=
    AdicComparison.map_gen (q i) (b.hom.app (pt (smp i))) x
  have ha := H.equivalence.counitIso.inv.naturality ((toOp).map b)
  exact (congrArg (a.app (pt i)) h.symm).trans (ConcreteCategory.congr_hom
    (congrArg (fun z => z.hom.app (pt i)) ha) (fromEtale f N D T i x))

variable (T)

/-- The order-one map takes values in the sections of the bundle itself. -/
@[expose] public def sections (c : OpC) (x : terms f N T ((et).obj c)) :
    (specialFibreChart (B) c).sections (L).sheaf :=
  read (J) (ord c) (transportTo f N D H T (c,⦋0⦌) x)

private theorem sections_extends (c : OpC) :
    ExtendsAlong (residue f ((et).obj c)) (T.obj.obj (pt (smp (c,⦋0⦌))))
      ((specialFibreChart (B) c).sections (L).sheaf) (sections f N D H T c) := by
  have h := (transport_extends f N D H T (c,⦋0⦌)).thenMap (read_extends (J) (ord c))
  rw [scalar_eq f N c (J)] at h
  exact h

private theorem sections_map {c d : OpC} (t : c ⟶ d) (x : terms f N T ((et).obj c)) :
    sections f N D H T d (((Adic.pdDiagram f N).obj T).map
      (CategoryTheory.Prod.mkHom ((et).map t) (𝟙 ⦋0⦌)) x) =
      (L).sheaf.val.map (homOfLE (show c.Refines d from leOfHom t).subset).op
        (sections f N D H T c x) := by
  let a := CategoryTheory.Prod.mkHom t (𝟙 ⦋0⦌)
  let v : ord c ⟶ ord d := CategoryTheory.Prod.mkHom a (𝟙 _)
  exact (congrArg (read (J) (ord d)) (transport_natural f N D H T a x)).trans
    (read_natural (J) v _)

public theorem sections_hom (b : T ⟶ T') (c : OpC) (x : terms f N T ((et).obj c)) :
    sections f N D H T' c (((Adic.pdDiagram f N).map b).app ((et).obj c,⦋0⦌) x) =
      (bundleMap f N D H b).val.val.app (op c.U) (sections f N D H T c x) :=
  (congrArg (read (J') (ord c)) (transport_hom f N D H b (c,⦋0⦌) x)).trans
    (read_hom (J) (J') (bundleMap f N D H b) (ord c) _)

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization

/-! ## Change of residue ring -/

namespace Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
open AlgebraicGeometry CategoryTheory Opposite Crystalline CompletionBridge
open scoped AlgebraicGeometry TensorProduct Simplicial Classical
attribute [local instance] CrystalSpace.smooth specialFibre_smooth
universe u

open Masullo.PartII.Chapter2 SimplexCategory
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
variable [Smooth f] (D : AdicCharts (completedCrystalSpace N f)) (H : TaylorModel D)
  (T : EtaleStratified N f)
local notation "B" => completedCrystalSpace N f
local notation "OpC" => DiagonalChart (CrystalSpace.toBase (completedCrystalSpace N f))
local notation "et" => openToEtale f N

local notation "L" => bundle f N D H T
local notation "M" => CategoryTheory.Functor.obj (fromCompleted N f) (L)
local notation "Z" => zariskiToEtale X
local notation "Ch" => chart f
local notation "SC" => specialFibreChart (B)
local notation "A₀" => A ⧸ G.I
local notation "sect" => sections f N D H T

private theorem over_open (U : X.AffineZariskiSite) :
    (chartScalars f ((Z).obj U)).comp (completedSpecialFibreEquiv N).toRingHom =
      openScalars (B).toBase U.toOpens := by
  obtain ⟨c,hc⟩ := diagonalChart_exists (f := (B).toBase) (B).normalization U.toOpens U.2
  have e : U = (⟨c.U,c.affine⟩ : X.AffineZariskiSite) := Subtype.ext hc.symm
  subst U
  exact affineOpenChart_scalars f N c

/-- A labelled affine open considered over the completed residue ring. -/
@[expose] public def openChart (U : X.AffineZariskiSite) (s : GeneratingSet f ((Z).obj U)) : OpC :=
  ⟨U.toOpens,U.2,s.val,generators_of_residueEquiv (completedSpecialFibreEquiv N).symm _ _ _
    (by
      apply RingHom.ext
      intro r
      have h := RingHom.congr_fun (over_open f N U) ((completedSpecialFibreEquiv N).symm r)
      exact h.symm.trans (congrArg (chartScalars f ((Z).obj U))
        ((completedSpecialFibreEquiv N).apply_symm_apply r))) s.property⟩

/-- The whole base still suffices on either side of the residue equivalence. -/
@[expose] public def whole (U : X.AffineZariskiSite) :
    GlobalCris.Chart (uncompletedSituation f) :=
  ⟨⟨⊤,isAffineOpen_top (Spec (CommRingCat.of A₀))⟩,U,fun _ _ => trivial⟩

local notation "oc" => openChart f N

/-- The connection formula in the Taylor bundle at one affine open. -/
@[expose] public def Formula (c : OpC) : Prop :=
  let a := SC c
  ∀ x : terms f N T ((et).obj c),
    (L).conn.nabla a ((sect) c x) =
      ∑ i : c.V, (sect) c (connection f N T ((et).obj c) i x) ⊗ₜ[a.base.R]
        KaehlerDifferential.D a.A a.base.R i.val

section
attribute [local instance_reducible] GlobalCris.Chart.base GlobalCris.Chart.sections uncompletedSituation
  residuePDSituation specialFibreSituation

public theorem change_formula (U : X.AffineZariskiSite) (s : GeneratingSet f ((Z).obj U))
    (h : Formula f N D H T (oc U s)) (x : terms f N T (Ch U s)) :
    let a := whole f U
    (M).conn.nabla a ((sect) (oc U s) x) =
      ∑ i : (Ch U s).V, (show a.sections (M).sheaf from
        (sect) (oc U s) (connection f N T (Ch U s) i x)) ⊗ₜ[a.base.R]
          KaehlerDifferential.D a.A a.base.R i.val := by
  intro a
  let g := (residueIso N).symm
  let d := residueIso_inverse N f
  let b := residueChart g d a
  let w := (residueDifferential g d a).symm
  let l := w.lTensor (a.sections (M).sheaf)
  refine (congrArg l (h x)).trans ((map_sum l _ _).trans ?_)
  apply Finset.sum_congr rfl
  intro i _
  exact (LinearEquiv.lTensor_tmul _ _ _ _).trans
    (congrArg (fun y => _ ⊗ₜ[a.base.R] y) ((residueDifferential g d a).symm_apply_eq.mpr
      (residueDifferential_apply g d a i.val).symm))

end

variable (E : EtaleMIC f)

/-- The identifications of the sections with the chosen étale realization. -/
public structure Realizes where
  app (U : X.AffineZariskiSite) :
    (M).sheaf.val.obj (op U.toOpens) ≃+ fiber E.M ((Z).obj U)
  scalar (U : X.AffineZariskiSite) (a : Γ(X,U.toOpens)) (v) :
    app U (a • v) = (show ((Z).obj U).left.unop from a) • app U v
  restrict {U V : X.AffineZariskiSite} (g : V ⟶ U) (v) :
    app V ((M).sheaf.val.map ((Scheme.AffineZariskiSite.toOpensFunctor X).map g).op v) =
      E.M.map ((Z).map g).op (app U v)

variable {E} (S : Realizes f N D H T E)
private theorem canonical (U : X.AffineZariskiSite) (s : GeneratingSet f ((Z).obj U)) :
    ∃ e : reduced f N T (Ch U s) ≅ fiber E.M ((Z).obj U),
      ∀ x, evaluate f N T (Ch U s) e x = S.app U ((sect) (oc U s) x) := by
  let c := oc U s
  let P : ModuleCat.{u} (SC c).base.R := fiber E.M ((Z).obj U)
  let l : (SC c).sections (L).sheaf ≃ₗ[(SC c).base.R] P :=
    { S.app U with map_smul' := S.scalar U }
  obtain ⟨e,he⟩ := sections_extends f N D H T c
  exact ⟨e ≪≫ l.toModuleIso,fun x => congrArg l (he x)⟩

private theorem compatible {c d : OpC} (g : (et).obj c ⟶ (et).obj d)
    (k : @Quiver.Hom X.AffineZariskiSite _ ⟨d.U,d.affine⟩ ⟨c.U,c.affine⟩)
    (x : terms f N T ((et).obj c)) :
    S.app ⟨d.U,d.affine⟩ ((sect) d (((Adic.pdDiagram f N).obj T).map
      (CategoryTheory.Prod.mkHom g (𝟙 ⦋0⦌)) x)) =
        E.M.map g.base.op (S.app ⟨c.U,c.affine⟩ ((sect) c x)) := by
  obtain ⟨t,rfl⟩ := openToEtale_full f N g
  exact (congrArg (S.app ⟨d.U,d.affine⟩) (sections_map f N D H T t x)).trans
    (S.restrict (U := ⟨c.U,c.affine⟩) (V := ⟨d.U,d.affine⟩) k ((sect) c x))

public theorem opens :
    ∃ Q : OnOpens f N T E, ∀ U s (x : terms f N T (Ch U s)),
      evaluate f N T (Ch U s) (Q.e U s) x = S.app U ((sect) (oc U s) x) := by
  choose e he using canonical f N D H T S
  refine ⟨⟨e,?_⟩,he⟩
  intro U V s t k g x
  exact (he V t _).trans ((compatible f N D H T S (c := oc U s) (d := oc V t) g k x).trans
    (congrArg (E.M.map g.base.op) (he U s x).symm))

end Masullo.ADIV.UncompletedCoefficientComparison.First.Specialization
