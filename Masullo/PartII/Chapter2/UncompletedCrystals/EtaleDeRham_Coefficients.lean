module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
public import Masullo.PartII.Chapter3.Crystals.TaylorLifts.Change
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Comparing the two towers of coefficients

Reduce the original coefficient modules on whole charts to ordinary PD
thickenings. The maps are surjective. For each precision, the kernel at
a sufficiently high precision maps to zero after reduction. This gives
an isomorphism on limits for an I-crystalline base.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.PDCoefficients
open AlgebraicGeometry CategoryTheory Opposite Limits OrderDual Crystalline
open ADIV.AllOrders ADIV.CompletionBridge ADIV.ChartDescent ADIV.AdicComparison
open scoped TensorProduct ChangeOfRings
universe u
variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : Normalized G) (k : Choice)

local notation "A₀" => A ⧸ G.I
local notation "Pairs" => Chart f × SimplexCategory
local notation "Grid" => (Pairs) × ℕᵒᵈ

local notation "P(" c ")" => coefficientPresentation f c
local notation "E(" c ")" => diagonalPD (etaleKernel f c)

@[expose] public def orders (i : Grid) : Index f := (i.1, toDual (ofDual i.2).succPNat)
local notation "B" i:max => (Functor.obj (levelFunctor f N k) (orders f i) : CommAlgCat A)

@[expose] public def reorder : (Grid) ⥤ Index f where
  obj := orders f
  map g := (g.1, homOfLE (Nat.succ_le_succ (leOfHom g.2)))
  map_id _ := rfl
  map_comp _ _ := rfl

@[expose] public def wholePD : (Grid)ᵒᵖᵒᵖ ⥤ (EtaleChart f N k)ᵒᵖ :=
  (reorder f).op.op ⋙ (wholeDiagram f N k).op

variable [Smooth f]
@[expose] public def red (c : Pairs) :
    letI := (chartScalars f c.1.U).toAlgebra
    P(c).Reduction N k :=
  letI := (chartScalars f c.1.U).toAlgebra
  Classical.choice (P(c).exists_reduction N k)

@[expose] public def reduce (i : Grid) : B i →+* etaleFactorialRing f i := by
  let := (chartScalars f i.1.1.U).toAlgebra
  let ρ := red f N k i.1
  have hl := ρ.uniform_upper (ofDual i.2).succPNat
  rw [P(i.1).weighted_eq_factorialLevel] at hl
  exact Ideal.quotientMap _ ρ.hom (Ideal.map_le_iff_le_comap.mp hl)

public theorem reduce_surj (i : Grid) : Function.Surjective (reduce f N k i) := by
  let := (chartScalars f i.1.1.U).toAlgebra
  intro y
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective
    (show P(i.1).pdEnvelope.object ⧸ P(i.1).pdLevels.level (ofDual i.2 + 1) from y)
  obtain ⟨x,rfl⟩ := (red f N k i.1).surjective y
  exact ⟨Ideal.Quotient.mk (N.factorialLevel k (i.1.1.ideal_le_kernel i.1.2.len)
    (ofDual i.2).succPNat) x, rfl⟩

open MvPolynomial in
public theorem reduce_natural {i j : Grid} (g : i ⟶ j) (x : B i) :
    (etaleFactorialMap_exists f g).choose (reduce f N k i x) =
      reduce f N k j ((levelFunctor f N k).map (X := orders f i) (Y := orders f j)
        (g.1, homOfLE (Nat.succ_le_succ (leOfHom g.2))) x) := by
  let := (chartScalars f i.1.1.U).toAlgebra
  let := (chartScalars f j.1.1.U).toAlgebra
  let b : i.1.1.U.left.unop →ₐ[A₀] j.1.1.U.left.unop :=
    { g.1.1.base.left.unop.hom with commutes' := RingHom.congr_fun (chartScalars_comp f g.1.1.base) }
  let s : Substitution P(i.1) P(j.1) :=
    Substitution.rename b (Chart.substitute g.1.1 g.1.2) (fun _ => rfl)
  have hm : (etalePDMap_exists f g.1).choose = pdMap s.pdMap_isDPMorphism := by
    apply (etalePDMap_exists f g.1).choose_spec.unique
    refine ⟨s.pdMap, s.pdMap_isDPMorphism, fun a => ?_, fun v => ?_, rfl⟩
    · exact (RingHom.congr_fun s.pdMap_comp_algebraMap (C a)).trans
        (congrArg P(j.1).pdEnvelope.algebraMap.toRingHom (s.reducedHom_C a))
    · have hx : s.reducedHom (MvPolynomial.X v) = MvPolynomial.X (Chart.substitute g.1.1 g.1.2 v) := by
        simp only [Substitution.reducedHom, eval₂Hom_X', s, Substitution.rename, rename_X, map_X]
      exact (RingHom.congr_fun s.pdMap_comp_algebraMap (MvPolynomial.X v)).trans
        (congrArg P(j.1).pdEnvelope.algebraMap.toRingHom hx)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective
    (show i.1.1.Level N k i.1.2.len (ofDual i.2).succPNat from x)
  have h := (etaleFactorialMap_exists f g).choose_spec.1
    (P(i.1).pdLevels.of ((red f N k i.1).hom z))
  refine h.trans ?_
  rw [hm]
  exact (congrArg (Ideal.Quotient.mk (P(j.1).pdLevels.level (ofDual j.2 + 1)))
    (s.pdMap_comp_reduction N k (red f N k i.1) (red f N k j.1) z).symm)

@[expose] public def projection : wholePD f N k ⋙ EtaleChart.sections f N k ⟶ etaleFactorialPD f where
  app i := CommRingCat.ofHom (reduce f N k i.unop.unop)
  naturality _ _ g := CommRingCat.hom_ext (RingHom.ext fun x =>
    (reduce_natural f N k g.unop.unop x).symm)

@[expose] public def scalar (i : Grid) : A₀ →+* etaleFactorialRing f i :=
  (etaleFactorialProj f i).comp (completedPDScalars f i.1)

public theorem reduce_scalar (i : Grid) (a : A) :
    reduce f N k i (EtaleChart.scalars N k (.whole N k (orders f i)) a) =
      scalar f i (Ideal.Quotient.mk G.I a) := by
  rw [EtaleChart.scalars_whole]
  let := (chartScalars f i.1.1.U).toAlgebra
  exact congrArg (Ideal.Quotient.mk (P(i.1).pdLevels.level (ofDual i.2 + 1)))
    ((red f N k i.1).hom_algebraMap N k a)

@[expose] public def action : Foundations.ChartSite.ScalarAction (A₀)
    (etaleFactorialPD f ⋙ forget₂ CommRingCat RingCat) where
  hom i := scalar f i.unop.unop
  map {i j} g := by
    apply RingHom.ext
    intro a
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    change (etaleFactorialMap_exists f g.unop.unop).choose (scalar f i.unop.unop _) = scalar f j.unop.unop _
    rw [← reduce_scalar f N k, ← reduce_scalar f N k]
    refine (reduce_natural f N k g.unop.unop _).trans ?_
    apply congrArg (reduce f N k j.unop.unop)
    exact RingHom.congr_fun ((EtaleChart.scalarAction f N k).map ((wholePD f N k).map g)) a

variable (F : (IsFacCrystal f N k).FullSubcategory)
@[expose] public def modulePD : ObjectProperty.FullSubcategory (ADIV.FiniteCartesian (etaleFactorialPD f)) :=
  (changeSystem (wholePD f N k) (projection f N k)).obj ⟨F.obj, F.property.2⟩

section
variable {R : Type u} [CommRing R] {T U : ℕᵒᵈ ⥤ ModuleCat.{u} R}

/-- A levelwise surjection whose kernels die on passage to lower levels gives
an isomorphism of the two inverse limits. -/
private theorem limit_iso (p : T ⟶ U) (hs : ∀ i, Function.Surjective (p.app i))
    (h : ∀ i, ∃ j, ∃ a : j ⟶ i, ∀ x : T.obj j, p.app j x = 0 → T.map a x = 0) :
    IsIso (lim.map p) := by
  choose j a ha using h
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(injective_iff_map_eq_zero (lim.map p).hom).mpr ?_, ?_⟩
  · intro x hx
    refine Concrete.limit_ext T x 0 fun i => ?_
    rw [map_zero, ← ConcreteCategory.congr_hom (limit.w T (a i)) x, ModuleCat.comp_apply]
    apply ha
    exact (ConcreteCategory.congr_hom (limMap_π p (j i)) x).symm.trans
      ((congrArg (limit.π U (j i)) hx).trans (map_zero (limit.π U (j i)).hom))
  · intro y
    choose x hx using fun i => hs i (limit.π U i y)
    have eq (i l : ℕᵒᵈ) (g : l ⟶ j i) : T.map (g ≫ a i) (x l) = T.map (a i) (x (j i)) := by
      rw [Functor.map_comp, ModuleCat.comp_apply, ← sub_eq_zero, ← map_sub]
      apply ha
      rw [map_sub, ← ModuleCat.comp_apply, p.naturality, ModuleCat.comp_apply, hx, hx,
        ← ModuleCat.comp_apply, limit.w, sub_self]
    let z (i) := T.map (a i) (x (j i))
    have hz {i l} (g : i ⟶ l) : T.map g (z i) = z l := by
      let b : j i ⊓ j l ⟶ j i := homOfLE inf_le_left
      let c : j i ⊓ j l ⟶ j l := homOfLE inf_le_right
      unfold z
      rw [← eq i _ b, ← eq l _ c, ← ModuleCat.comp_apply, ← Functor.map_comp,
        Subsingleton.elim ((b ≫ a i) ≫ g) (c ≫ a l)]
    let e := isLimitOfPreserves (forget (ModuleCat.{u} R)) (limit.isLimit T)
    let w : ↥((T ⋙ forget (ModuleCat.{u} R)).sections) := ⟨z, fun g => hz g⟩
    let v : (limit T : ModuleCat.{u} R) := (Types.isLimitEquivSections e).symm w
    have hv (i) : limit.π T i v = z i := Types.isLimitEquivSections_symm_apply e w i
    refine ⟨v, Concrete.limit_ext U _ y fun i => ?_⟩
    refine (ConcreteCategory.congr_hom (limMap_π p i) v).trans ?_
    rw [ModuleCat.comp_apply, hv]
    unfold z
    rw [← ModuleCat.comp_apply, p.naturality, ModuleCat.comp_apply, hx,
      ← ModuleCat.comp_apply, limit.w]
end

section
open ModuleCat
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{u} R} {L : ModuleCat.{u} S}

private theorem gen_surj (p : R →+* T) (hp : Function.Surjective p) :
    Function.Surjective (pullGen p M) := by
  let := p.toAlgebra
  intro z
  change T ⊗[R] M at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | tmul c m =>
    obtain ⟨a, rfl⟩ := hp c
    refine ⟨a • m, (map_smulₛₗ (pullGen p M) a m).trans ?_⟩
    rw [pullGen_apply]
    exact (TensorProduct.smul_tmul' (p a) (1 : T) m).trans (by rw [smul_eq_mul, mul_one])

private theorem coordinate (p : R →+* T) (d : M ⟶ ModuleCat.of R R)
    {x : M} (h : pullGen p M x = 0) : p (d x) = 0 := by
  let b : M ⟶ (restrictScalars p).obj (ModuleCat.of T T) :=
    ModuleCat.ofHom (X := M) (Y := (restrictScalars p).obj (ModuleCat.of T T))
      { toFun z := p (d z)
        map_add' z w := (congrArg p (d.hom.map_add z w)).trans (map_add p _ _)
        map_smul' a z := (congrArg p (d.hom.map_smul a z)).trans (map_mul p _ _) }
  let e := (extendRestrictScalarsAdj p).homEquiv M (ModuleCat.of T T)
  have hb : e.symm b (pullGen p M x) = p (d x) :=
    congrArg (fun g => g x) (e.apply_symm_apply b)
  exact hb.symm.trans ((congrArg (e.symm b) h).trans (map_zero (e.symm b).hom))

private theorem kill [Module.Finite R M] [Module.Projective R M]
    (p : R →+* T) (g : R →+* S) (t : M →ₛₗ[g] L)
    (h : S) (hh : ∀ b : R, p b = 0 → ∃ y : S, h * y = g b)
    (x : M) (hx : pullGen p M x = 0) : ∃ y : L, h • y = t x := by
  obtain ⟨n, b, d, hd⟩ := ADIV.dual_frame M
  choose y hy using fun i => hh (d i x) (coordinate p (d i) hx)
  refine ⟨∑ i, y i • t (b i), ?_⟩
  rw [← hd x, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_smul, hy, map_smulₛₗ]
end

private theorem principal_map {R S : Type*} [CommRing R] [CommRing S] (p : R →+* S)
    (I : Ideal R) (h : R) (hI : I = Ideal.span {h}) {z : S} (hz : z ∈ I.map p) :
    ∃ y, z = p h * y := by
  rw [hI, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hz
  exact hz

private theorem quotient_step {R S : Type u} [CommRing R] [CommRing S] (p : R →+* S)
    (hp : Function.Surjective p) [Algebra A R] (I : Ideal A) (h : A)
    (hI : I = Ideal.span {h}) (hk : RingHom.ker p = I.map (algebraMap A R))
    (J : Ideal R) (z : R) (hz : p z ∈ J.map p) :
    ∃ y : R ⧸ J, algebraMap A (R ⧸ J) h * y = Ideal.Quotient.mk J z := by
  obtain ⟨w, hw, he⟩ := (Ideal.mem_map_iff_of_surjective _ hp).mp hz
  have hx : z - w ∈ RingHom.ker p := RingHom.mem_ker.mpr
    ((map_sub _ _ _).trans (sub_eq_zero.mpr he.symm))
  rw [hk] at hx
  obtain ⟨v,hv⟩ := principal_map _ _ _ hI hx
  have eq := congrArg (Ideal.Quotient.mk J) hv
  rw [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hw, sub_zero] at eq
  exact ⟨Ideal.Quotient.mk J v, eq.symm⟩

private theorem ring_kernel (hc : G.IsICrystalline) (c : Pairs) (n : ℕ)
    (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ m : ℕ, ∃ hm : n ≤ m, ∀ x : B (c, toDual m), reduce f N k (c, toDual m) x = 0 →
      ∃ y : B (c, toDual n), algebraMap A (B (c, toDual n)) h * y =
        (Chart.levelMap N k (𝟙 c.1) (𝟙 c.2)
          (show n.succPNat ≤ m.succPNat from Nat.succ_le_succ hm)).hom x := by
  let := (chartScalars f c.1.U).toAlgebra
  let ρ := red f N k c
  obtain ⟨m, hm, he⟩ := ρ.imageSystem_cofinal hc n
  refine ⟨m, hm, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective
    (show c.1.Level N k c.2.len m.succPNat from x)
  have hz : ρ.hom z ∈ P(c).pdLevels.level (m+1) := Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hw := he (P(c).pdLevels.anti (Nat.le_succ m) hz)
  have hwgt : P(c).weighted N k (n + 1) =
      N.factorialLevel k (c.1.ideal_le_kernel c.2.len) n.succPNat :=
    P(c).weighted_eq_factorialLevel N k n.succPNat
  rw [ρ.imageSystem_level, hwgt] at hw
  obtain ⟨y, hy⟩ := quotient_step ρ.hom ρ.surjective G.I h hI ρ.ker
    (N.factorialLevel k (c.1.ideal_le_kernel c.2.len) n.succPNat) z hw
  let q := Ideal.Quotient.mk (N.factorialLevel k (c.1.ideal_le_kernel c.2.len) n.succPNat)
  exact ⟨y, hy.trans ((Chart.levelMap_mk N k (𝟙 c.1) (𝟙 c.2)
    (show n.succPNat ≤ m.succPNat from Nat.succ_le_succ hm) z).trans
      (congrArg q (Subtype.ext (RingHom.congr_fun
        (N.renameLocalization_id (σ := c.1.Variables c.2.len)) z.val)))).symm⟩

local notation "q" => Ideal.Quotient.mk G.I
@[expose] public def original : (Grid) ⥤ ModuleCat.{u} A :=
  opOp _ ⋙ wholePD f N k ⋙ ((EtaleChart.scalarAction f N k).presheaf.obj F.obj)

@[expose] public def diagram : (Grid) ⥤ ModuleCat.{u} (A₀) :=
  opOp _ ⋙ ((action f N k).presheaf.obj (modulePD f N k F).obj)

@[expose] public def project (i : Grid) :
    (original f N k F).obj i →ₛₗ[q] (diagram f N k F).obj i where
  toFun x := pullGen (reduce f N k i) (F.obj.obj (op (EtaleChart.whole N k (orders f i)))) x
  map_add' := map_add (pullGen (reduce f N k i) (F.obj.obj (op (EtaleChart.whole N k (orders f i)))))
  map_smul' a x := by
    let M : ModuleCat.{u} (B i) := F.obj.obj (op (EtaleChart.whole N k (orders f i)))
    let z : M := x
    refine (map_smulₛₗ (pullGen (reduce f N k i) M)
      (show B i from EtaleChart.scalars N k (.whole N k (orders f i)) a) z).trans ?_
    exact congrArg (fun t : etaleFactorialRing f i => t • pullGen (reduce f N k i) M z)
      (reduce_scalar f N k i a)

@[expose] public def compare : original f N k F ⋙ ModuleCat.extendScalars q ⟶ diagram f N k F where
  app i := pullLift q (project f N k F i)
  naturality i j g := by
    apply pull_hom_ext (p := q) (N := (original f N k F).obj i)
    intro x
    refine (congrArg (pullLift q (project f N k F j))
      (map_gen q ((original f N k F).map g) x)).trans ?_
    refine (pullLift_gen q (project f N k F j) ((original f N k F).map g x)).trans ?_
    refine Eq.trans ?_ (congrArg ((diagram f N k F).map g)
      (pullLift_gen q (project f N k F i) x).symm)
    exact (changeSystem_gen (wholePD f N k) (projection f N k)
      ⟨F.obj, F.property.2⟩ g.op.op x).symm

private theorem project_surjective (i : Grid) :
    Function.Surjective ((compare f N k F).app i) := by
  intro y
  let M : ModuleCat.{u} (B i) := F.obj.obj (op (EtaleChart.whole N k (orders f i)))
  obtain ⟨x,rfl⟩ := gen_surj (M := M) (reduce f N k i) (reduce_surj f N k i) y
  exact ⟨pullGen q ((original f N k F).obj i) x, pullLift_gen q (project f N k F i) x⟩

private theorem module_kernel (hc : G.IsICrystalline) (c : Pairs) (n : ℕ)
    (h : A) (hI : G.I = Ideal.span {h}) :
    ∃ m : ℕ, ∃ hm : n ≤ m, ∀ x : (original f N k F).obj (c, toDual m),
      project f N k F (c,toDual m) x = 0 →
        ∃ y : (original f N k F).obj (c,toDual n), h • y =
          (original f N k F).map (X := (c,toDual m)) (Y := (c,toDual n)) (𝟙 c, homOfLE hm) x := by
  obtain ⟨m, hm, he⟩ := ring_kernel f N k hc c n h hI
  refine ⟨m, hm, fun x hx => ?_⟩
  let i : Grid := (c,toDual m)
  let j : Grid := (c,toDual n)
  let g : i ⟶ j := (𝟙 c, homOfLE hm)
  let t := (wholePD f N k).map g.op.op
  let M : ModuleCat.{u} (B i) := F.obj.obj (op (EtaleChart.whole N k (orders f i)))
  let L : ModuleCat.{u} (B j) := F.obj.obj (op (EtaleChart.whole N k (orders f j)))
  obtain ⟨hf, hp⟩ := F.property.2.1 (op (EtaleChart.whole N k (orders f i)))
  obtain ⟨y,hy⟩ := @kill (B i) (B j) (etaleFactorialRing f i) _ _ _ M L hf hp
    (reduce f N k i) ((levelFunctor f N k).map ((reorder f).map g)).hom.toRingHom
    (F.obj.restrictₛₗ t) (algebraMap A (B j) h) he x hx
  exact ⟨y, (congrArg (fun z : B j => z • (show L from y))
    (RingHom.congr_fun (EtaleChart.scalars_whole N k (orders f j)) h)).trans hy⟩

public theorem compare_iso (hc : G.IsICrystalline) (c : Pairs) :
    IsIso (lim.map ((Functor.curry.map (compare f N k F)).app c)) := by
  refine limit_iso _ (fun i => project_surjective f N k F (c,i)) ?_
  have hex : ∃ h, G.I = Ideal.span {h} := by
    rcases N.principal with hI | ⟨h, _, hI⟩
    · exact ⟨0, hI.trans Ideal.span_singleton_zero.symm⟩
    exact ⟨h,hI⟩
  obtain ⟨h,hI⟩ := hex
  intro i
  obtain ⟨m,hm,he⟩ := module_kernel f N k F hc c (ofDual i) h hI
  refine ⟨toDual m, homOfLE hm, fun z hz => ?_⟩
  let M := (original f N k F).obj (c,toDual m)
  let g : (c,toDual m) ⟶ ((c,i) : Grid) := (𝟙 c, homOfLE hm)
  obtain ⟨x,rfl⟩ := gen_surj (M := M) q Ideal.Quotient.mk_surjective z
  obtain ⟨y,hy⟩ := he x ((pullLift_gen q (project f N k F (c,toDual m)) x).symm.trans hz)
  refine (map_gen q ((original f N k F).map g) x).trans ?_
  change pullGen q ((original f N k F).obj (c,i)) ((original f N k F).map g x) = 0
  have hh : (q) h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hI.symm ▸ Ideal.mem_span_singleton_self h)
  refine (congrArg (pullGen q ((original f N k F).obj (c,i))) hy.symm).trans ?_
  refine (map_smulₛₗ (pullGen q ((original f N k F).obj (c,i))) h y).trans ?_
  exact (congrArg (fun b : A₀ => b • pullGen q ((original f N k F).obj (c,i)) y) hh).trans
    (zero_smul _ _)

end Masullo.PartII.Chapter2.PDCoefficients
