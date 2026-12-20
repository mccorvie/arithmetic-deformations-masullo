module

public import Masullo.PartII.Chapter2.UncompletedCrystals.SiteCrystals
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Towers
public import Masullo.PartII.Chapter2.Globalisation.CrystallineDiagram
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Horizontal
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Gluing
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Forms
import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Affine
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-! # The ordinary crystal of a single affine presentation

Complete, Proposition II.2.2.1.1, pp. 160–161. Evaluate a cartesian coefficient
on all lists of lifts into bounded divided power thickenings. Prepending a
fixed lift contracts these lists after increasing the precision.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.AffineEvaluation
open AlgebraicGeometry CategoryTheory Opposite Crystalline
open ADIV.AllOrders ADIV.ChartDescent ADIV.CompletionBridge
open scoped TensorProduct Pointwise
universe u

variable {A : Type u} [CommRing A] {G : Prism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  (N : Normalized G) (k : Choice) (C : Chart f)

local notation "S₀" => A ⧸ G.I
local notation "I" => ℕ+ᵒᵈ × SimplexCategory

@[expose] public def fixed : I ⥤ ((Chart f × ℕ+ᵒᵈ) × SimplexCategory) where
  obj i := ((C, i.1), i.2)
  map p := ((𝟙 C, p.1), p.2)
  map_id _ := rfl
  map_comp _ _ := Prod.ext (Prod.ext (Category.id_comp _).symm rfl) rfl

open FactorialTower (base)

local notation "O" => Functor.op (Functor.op (fixed C)) ⋙ levelRings f N k
local notation "P(" a ")" => coefficientPresentation f (C, a)
local notation "D(" a ")" => Presentation.pdEnvelope (coefficientPresentation f (C, a))

section
variable [Smooth f]

@[expose] public def red (a : SimplexCategory) :
    letI := (chartScalars f C.U).toAlgebra
    P(a).Reduction N k :=
  letI := (chartScalars f C.U).toAlgebra
  Classical.choice (P(a).exists_reduction N k)

@[expose] public def poly (a : ℕ) (r : ℕ+) :
    MvPolynomial (C.Variables a) A →+* C.Level N k a r :=
  (Ideal.Quotient.mk (N.factorialLevel k (C.ideal_le_kernel a) r)).comp
    (algebraMap _ (adams N (C.Variables a) k (C.kernel a)))

@[expose] public def envelope (a : SimplexCategory) :=
  letI := (chartScalars f C.U).toAlgebra
  D(a)

@[expose] public def scalar (T : Cris (base C)) : S₀ →+* T.B := algebraMap (botDPRing S₀) T.B

public structure Test (T : Cris (base C)) where
  a : SimplexCategory
  r : ℕ+
  x : Fin (a.len+1) → C.V → T.B
  lifts : ∀ i v, T.augmentation (x i v) = v.val
  map : C.Level N k a.len r →+* T.B
  eval : letI := (chartScalars f C.U).toAlgebra
    ∃ e : (envelope C a).object ⟶ T.B,
    e.toRingHom.comp (envelope C a).algebraMap.toRingHom =
      MvPolynomial.eval₂Hom (scalar C T)
        (fun i : C.Variables a.len => x i.1 i.2) ∧
    ∀ z, map (Ideal.Quotient.mk _ z) = e.toRingHom ((red N k C a).hom z)

variable {N k C}
variable {T U : Cris (base C)}

@[expose] public def pt (t : Test N k C T) : Point (O) (CommRingCat.of T.B) :=
  ⟨op (op (OrderDual.toDual t.r, t.a)), t.map⟩

private theorem eval_poly (t : Test N k C T) (p : MvPolynomial (C.Variables t.a.len) A) :
    t.map (poly N k C t.a.len t.r p) =
      MvPolynomial.eval₂Hom (scalar C T)
        (fun i : C.Variables t.a.len => t.x i.1 i.2) (MvPolynomial.map (Ideal.Quotient.mk G.I) p) := by
  let := (chartScalars f C.U).toAlgebra
  obtain ⟨e, he, h⟩ := t.eval
  exact (h _).trans ((congrArg e.toRingHom ((red N k C t.a).base p)).trans (RingHom.congr_fun he _))

public theorem bound (T : Cris (base C)) : ∃ n : ℕ+, (pdSystem T.B.dividedPowers).level n.val = ⊥ := by
  obtain ⟨m,n,h⟩ := T.bounded
  exact ⟨max m n, factorial_smul_pdFiltration_eq_bot _ m.pos n.pos h⟩

variable (N k C) in
@[expose] public def make (T : Cris (base C)) (a : SimplexCategory) (r : ℕ+)
    (hr : (pdSystem T.B.dividedPowers).level r.val = ⊥)
    (v : Fin (a.len+1) → C.V → T.B) (hv : ∀ i j, T.augmentation (v i j) = j.val) :
    Test N k C T := by
  let := (chartScalars f C.U).toAlgebra
  let b := MvPolynomial.eval₂Hom (scalar C T)
    (fun i : C.Variables a.len => v i.1 i.2)
  let ε := MvPolynomial.eval₂Hom (chartScalars f C.U) (fun i : C.Variables a.len => i.2.val)
  have he : T.augmentation.toRingHom.comp b = ε := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact (T.augmentation.commutes z).trans (MvPolynomial.eval₂Hom_C (chartScalars f C.U) (fun i : C.Variables a.len => i.2.val) z).symm
    · intro i
      simp only [b, ε, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      exact (hv i.1 i.2).trans (MvPolynomial.eval₂Hom_X' (chartScalars f C.U) (fun j : C.Variables a.len => j.2.val) i).symm
  have hK : (RingHom.ker ε).map b ≤ T.B.ideal := by
    rw [Ideal.map_le_iff_le_comap, ← T.ker_eq]
    intro x hx
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun he x).trans (RingHom.mem_ker.mp hx))
  let ex := envelopeHom_exists D(a) T.B b hK (isDPMorphism_botDPRing T.B _)
  let e := ex.choose
  have hd := ex.choose_spec.2
  let ρ := red N k C a
  have hfil : P(a).pdLevels.level r.val ≤ RingHom.ker e := by
    intro z hz
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp (hr ▸ pd_le hd r.val hz))
  have hl : N.factorialLevel k (C.ideal_le_kernel a.len) r ≤ RingHom.ker (e.comp ρ.hom) := by
    have h := Ideal.map_le_iff_le_comap.mp ((ρ.uniform_upper r).trans hfil)
    rw [P(a).weighted_eq_factorialLevel N k r] at h
    exact h
  exact ⟨a, r, v, hv, Ideal.Quotient.lift _ (e.comp ρ.hom) (fun z hz => hl hz),
    ⟨.mk' hd, ex.choose_spec.1, fun _ => rfl⟩⟩

-- Compare the PD maps before projecting. A target thickening may have
-- integer torsion, so agreeing on polynomials alone would not suffice.
private theorem pd_ext {a : SimplexCategory}
    (g h : (envelope C a).object →+* T.B)
    (hg : (envelope C a).object.dividedPowers.IsDPMorphism T.B.dividedPowers g)
    (hh : (envelope C a).object.dividedPowers.IsDPMorphism T.B.dividedPowers h)
    (he : g.comp (envelope C a).algebraMap.toRingHom =
      h.comp (envelope C a).algebraMap.toRingHom) : g = h := by
  let E := envelope C a
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext E T.B (.mk' hg) (.mk' hh) ?_ he)
  have hcomp : g.comp E.structureMap.toRingHom = h.comp E.structureMap.toRingHom := by
    rw [← E.algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, he]
  exact DividedPowers.DPMorphism.ext (funext fun x => RingHom.congr_fun hcomp x)

private def post (t : Test N k C T) (q : T ⟶ U) : Test N k C U where
  a := t.a
  r := t.r
  x i v := q.hom (t.x i v)
  lifts i v := (DFunLike.congr_fun q.over (t.x i v)).trans (t.lifts i v)
  map := q.hom.toRingHom.comp t.map
  eval := by
    let := (chartScalars f C.U).toAlgebra
    obtain ⟨e, he, h⟩ := t.eval
    refine ⟨.mk' (q.pd.comp _ e.isDPMorphism), ?_, fun z => congrArg q.hom (h z)⟩
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
    · exact (congrArg q.hom ((RingHom.congr_fun he (MvPolynomial.C z)).trans
        (MvPolynomial.eval₂Hom_C _ _ _))).trans ((q.hom.commutes z).trans
          (MvPolynomial.eval₂Hom_C (scalar C U) _ z).symm)
    · exact (congrArg q.hom ((RingHom.congr_fun he (MvPolynomial.X i)).trans
        (MvPolynomial.eval₂Hom_X' _ _ _))).trans (MvPolynomial.eval₂Hom_X' (scalar C U) (fun j : C.Variables t.a.len => q.hom (t.x j.1 j.2)) i).symm

private theorem step_eq (s t : Test N k C T) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r)
    (hx : ∀ i v, t.x (θ.toOrderHom i) v = s.x i v) :
    t.map.comp (Chart.levelMap N k (𝟙 C) θ hr).hom.toRingHom = s.map := by
  let := (chartScalars f C.U).toAlgebra
  let σ : Substitution P(s.a) P(t.a) :=
    Substitution.rename (AlgHom.id S₀ C.U.left.unop) (Chart.substitute (𝟙 C) θ) (fun _ => rfl)
  obtain ⟨e, he, h⟩ := s.eval
  obtain ⟨e', he', h'⟩ := t.eval
  have hm : e'.toRingHom.comp σ.pdMap = e.toRingHom := by
    apply pd_ext (C := C) (a := s.a) (T := T) _ _
      (e'.isDPMorphism.comp _ σ.pdMap_isDPMorphism) e.isDPMorphism
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
    · exact (congrArg e'.toRingHom ((RingHom.congr_fun σ.pdMap_comp_algebraMap
        (MvPolynomial.C z)).trans (congrArg (envelope C t.a).algebraMap.toRingHom
        (σ.reducedHom_C z)))).trans
        (((RingHom.congr_fun he' (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _)).trans
        ((RingHom.congr_fun he (MvPolynomial.C z)).trans (MvPolynomial.eval₂Hom_C _ _ _)).symm)
    · have hσ : σ.reducedHom (MvPolynomial.X i) =
          MvPolynomial.X (Chart.substitute (𝟙 C) θ i) := by
        simp only [Substitution.reducedHom, MvPolynomial.eval₂Hom_X', σ,
          Substitution.rename, MvPolynomial.rename_X, MvPolynomial.map_X]
      exact (congrArg e'.toRingHom ((RingHom.congr_fun σ.pdMap_comp_algebraMap
        (MvPolynomial.X i)).trans (congrArg (envelope C t.a).algebraMap.toRingHom hσ))).trans
        (((RingHom.congr_fun he' (MvPolynomial.X (Chart.substitute (𝟙 C) θ i))).trans
          (MvPolynomial.eval₂Hom_X' _ _ _)).trans ((hx i.1 i.2).trans
          ((RingHom.congr_fun he (MvPolynomial.X i)).trans (MvPolynomial.eval₂Hom_X' _ _ _)).symm))
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun z => ?_
  exact (h' (N.adamsMap k (Chart.substitute (𝟙 C) θ)
    (Chart.kernel_substitute (𝟙 C) θ) z)).trans
    ((congrArg e'.toRingHom (σ.pdMap_comp_reduction N k (red N k C s.a)
      (red N k C t.a) z)).trans ((RingHom.congr_fun hm _).trans (h z).symm))

private def step (s t : Test N k C T) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r)
    (hx : ∀ i v, t.x (θ.toOrderHom i) v = s.x i v) : Step (pt s) (pt t) :=
  ⟨Quiver.Hom.op (Quiver.Hom.op (X := ((OrderDual.toDual s.r, s.a) : I))
    (Y := ((OrderDual.toDual t.r, t.a) : I)) (homOfLE hr, θ)), step_eq s t θ hr hx⟩

private theorem testX (t : Test N k C T) (i : C.Variables t.a.len) :
    t.map (poly N k C t.a.len t.r (MvPolynomial.X i)) = t.x i.1 i.2 :=
  (eval_poly t _).trans (by rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X'])

private theorem testC (t : Test N k C T) (z : A) :
    t.map (poly N k C t.a.len t.r (MvPolynomial.C z)) = scalar C T (Ideal.Quotient.mk _ z) :=
  (eval_poly t _).trans (by rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C])

variable (N k) in
private theorem map_poly {D : Chart f} {a b : SimplexCategory} (g : C ⟶ D)
    (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) (x : MvPolynomial (C.Variables a.len) A) :
    (Chart.levelMap N k g θ h).hom (Ideal.Quotient.mk _
      (algebraMap _ (adams N (C.Variables a.len) k (C.kernel a.len)) x)) =
    Ideal.Quotient.mk _ (algebraMap _ (adams N (D.Variables b.len) k (D.kernel b.len))
      (MvPolynomial.rename (Chart.substitute g θ) x)) := by
  rw [Chart.levelMap_mk]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  rw [Normalized.adamsMap_val, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    Normalized.renameLocalization_algebraMap]

private theorem coords (s t : Test N k C T) (p : Step (pt s) (pt t))
    (i : Fin (s.a.len+1)) (v : C.V) :
    t.x (p.p.unop.unop.2.toOrderHom i) v = s.x i v := by
  let θ : s.a ⟶ t.a := p.p.unop.unop.2
  let hr : t.r ≤ s.r := leOfHom p.p.unop.unop.1
  let j : C.Variables s.a.len := (i,v)
  let x : MvPolynomial (C.Variables s.a.len) A := MvPolynomial.X j
  have hx := (map_poly N k (𝟙 C) θ hr x).trans
    (congrArg (poly N k C t.a.len t.r) (MvPolynomial.rename_X (Chart.substitute (𝟙 C) θ) j))
  exact (testX t (Chart.substitute (𝟙 C) θ (i,v))).symm.trans
    ((congrArg t.map hx.symm).trans ((RingHom.congr_fun p.comm (poly N k C s.a.len s.r x)).trans
      (testX s (i,v))))

private def skip (a : SimplexCategory) : a ⟶ .mk (a.len+1) :=
  SimplexCategory.Hom.mk ⟨Fin.succ, Fin.strictMono_succ.monotone⟩

private def prepend {a b : SimplexCategory} (θ : a ⟶ b) :
    SimplexCategory.mk (a.len+1) ⟶ .mk (b.len+1) :=
  SimplexCategory.mkHom ⟨Fin.cons 0 (fun i => (θ.toOrderHom i).succ), by
    intro i j hij
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((not_le.mpr (Fin.succ_pos i)) hij)
      | succ j =>
        simp only [Fin.cons_succ]
        exact Fin.succ_le_succ_iff.mpr (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij))⟩

@[expose] public def liftVar (T : Cris (base C)) (v : C.V) : T.B :=
  (T.surjective v.val).choose

private def longer (s : Test N k C T) (i : Fin (s.a.len+2)) : C.V → T.B :=
  Fin.cons (α := fun _ => C.V → T.B) (liftVar T) s.x i

private theorem longer_over (s : Test N k C T) (i : Fin (s.a.len+2)) (v : C.V) :
    T.augmentation (longer s i v) = v.val := by
  cases i using Fin.cases with
  | zero => exact (T.surjective v.val).choose_spec
  | succ i => exact s.lifts i v

private theorem high (T : Cris (base C)) (r : ℕ+) :
    (pdSystem T.B.dividedPowers).level (max (bound T).choose r).val = ⊥ :=
  bot_unique (le_trans ((pdSystem T.B.dividedPowers).anti
    (show (bound T).choose.val ≤ (max (bound T).choose r).val from le_max_left _ _))
      (bound T).choose_spec.le)

variable (N k) in
private def origin (T : Cris (base C)) : Test N k C T :=
  make N k C T (.mk 0) (bound T).choose (bound T).choose_spec (fun _ => liftVar T)
    (fun _ v => (T.surjective v.val).choose_spec)

-- At common precision the two inclusions into the prepended list give
-- a comparison which is functorial in the old list.
private def joinLists (s : Test N k C T) : Join pt (origin N k T) s :=
  let r := max (bound T).choose s.r
  let l := make N k C T s.a r (high T s.r) s.x s.lifts
  let b := make N k C T (.mk 0) r (high T s.r) (fun _ => liftVar T)
    (fun _ v => (T.surjective v.val).choose_spec)
  let u := make N k C T (.mk (s.a.len+1)) r (high T s.r) (longer s) (longer_over s)
  { left := l
    right := b
    both := u
    l := step l s (𝟙 s.a) (le_max_right _ _) (fun _ _ => rfl)
    r := step b (origin N k T) (𝟙 _) (le_max_left _ _) (fun _ _ => rfl)
    a := step l u (skip s.a) le_rfl (fun _ _ => rfl)
    b := step b u (SimplexCategory.const _ _ 0) le_rfl (fun _ _ => rfl) }

private theorem arrow_ext {s t : Test N k C T} {p q : (pt s).i ⟶ (pt t).i}
    (h : p.unop.unop.2 = q.unop.unop.2) : p = q :=
  Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (Prod.ext (Subsingleton.elim _ _) h))

variable (N k C) in
private theorem fibre (T : Cris (base C)) (F : PresheafOfModulesOfCommRing.{u} (O))
    (hF : ADIV.FiniteCartesian (O) F) : Nonempty (Fibre F (pt (T := T) (N := N) (k := k))) := by
  apply contracted hF joinLists
  intro s t p
  let θ : s.a ⟶ t.a := p.p.unop.unop.2
  have hr : max (bound T).choose t.r ≤ max (bound T).choose s.r :=
    max_le_max le_rfl (leOfHom p.p.unop.unop.1)
  have hb (i : Fin (s.a.len+2)) (v : C.V) :
      longer t ((prepend θ).toOrderHom i) v = longer s i v := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact coords s t p i v
  refine ⟨step _ _ θ hr (coords s t p), step _ _ (𝟙 _) hr (fun _ _ => rfl),
    step _ _ (prepend θ) hr hb, ?_, ?_, ?_, ?_⟩
  · apply arrow_ext
    exact (Category.id_comp θ).trans (Category.comp_id θ).symm
  · apply arrow_ext
    rfl
  · apply arrow_ext
    rfl
  · apply arrow_ext
    exact (Category.id_comp _).symm

variable (N k C) in
public def lists : Charts (O) (unopUnop _ ⋙ Cris.structureFunctor (S := base C))
    (fun Y => Test N k C Y.unop.unop) where
  pt _ := pt
  base Y := origin N k Y.unop.unop
  linked _ := joined joinLists
  push q i := ⟨post i q.unop.unop, rfl⟩

variable (N k C)
@[expose] public def restrict (F : (IsFacCrystal f N k).FullSubcategory) :
    PresheafOfModulesOfCommRing.{u} (O) :=
  (PresheafOfModules.pushforward₀OfCommRingCat (fixed C).op (levelRings f N k)).obj
    ((facRestrict f N k).obj F.obj)

private theorem restrict_cart (F : (IsFacCrystal f N k).FullSubcategory) :
    ADIV.FiniteCartesian (O) (restrict N k C F) := by
  have h := facRestrict_finiteCartesian f N k F.property
  refine ⟨fun i => h.1 _, fun g => ?_⟩
  have h' := h.2 ((fixed C).op.op.map g)
  rw [← ADIV.chartPullback_pushforward₀] at h'
  exact h'

variable [Algebra.FiniteType (botDPRing (A ⧸ G.I)) (base C).R]

public theorem crystal_exists (F : (IsFacCrystal f N k).FullSubcategory) :
    ∃ E : Crystal (base C), Nonempty (Realization (lists N k C) (restrict N k C F) E.obj) := by
  let M := restrict N k C F
  have h := restrict_cart N k C F
  obtain ⟨E, hE, ⟨P⟩⟩ := descend (lists N k C) h (fun Y => fibre N k C Y.unop.unop M h)
  exact ⟨⟨E, fun {_ _} q => by
    have hc := hE.2 q.op.op
    rw [ADIV.chartPullback_eq] at hc
    exact hc⟩, ⟨P⟩⟩

open ADIV.FibreConnection

variable {N k C}
variable {F : (IsFacCrystal f N k).FullSubcategory} {E : Crystal (base C)}

@[expose] public def testModule (F : (IsFacCrystal f N k).FullSubcategory) (s : Test N k C T) :
    ModuleCat.{u} (C.Level N k s.a.len s.r) := (restrict N k C F).obj (pt s).i

public def evaluate (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (s : Test N k C T) :

    testModule F s →ₛₗ[s.map] E.value T :=
  let M := testModule F s
  let a : Pull s.map M ⟶ E.value T := (P.e (op (op T)) s).hom
  a.hom.comp (pullGen s.map M)

private theorem compatible (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (s : Test N k C T) (t : Test N k C U) (q : T ⟶ U) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r)
    (hx : ∀ i v, t.x (θ.toOrderHom i) v = q.hom (s.x i v)) (x : (restrict N k C F).obj (pt s).i) :
    E.obj.map q.op.op (evaluate P s x) =
      evaluate P t ((restrict N k C F).map (step (post s q) t θ hr hx).p x) :=
  P.compat q.op.op s t (step (post s q) t θ hr hx) x

public def isoAt (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (s : Test N k C T) : Pull s.map (testModule F s) ≅ E.value T := P.e (op (op T)) s

public theorem isoAt_gen (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (s : Test N k C T) (x) :
    (isoAt P s).hom (pullGen s.map (testModule F s) x) = evaluate P s x := by rfl

public theorem compatibleAt (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (s : Test N k C T) (t : Test N k C U) (q : T ⟶ U) (θ : s.a ⟶ t.a) (hr : t.r ≤ s.r)
    (hx : ∀ i v, t.x (θ.toOrderHom i) v = q.hom (s.x i v)) (x : testModule F s) :
    E.obj.map q.op.op (evaluate P s x) =
      evaluate P t ((restrict N k C F).map
        (Quiver.Hom.op (Quiver.Hom.op (X := ((OrderDual.toDual s.r, s.a) : I))
          (Y := ((OrderDual.toDual t.r, t.a) : I)) (homOfLE hr, θ))) x) :=
  compatible P s t q θ hr hx x

public theorem closed_bound (T : Cris (base C)) (hT : Function.Bijective T.augmentation)
    (n : ℕ+) : (pdSystem T.B.dividedPowers).level n.val = ⊥ := by
  have ht : T.B.ideal = ⊥ := T.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot T.augmentation.toRingHom).mp hT.1)
  refine bot_unique (((pdSystem T.B.dividedPowers).anti (show 1 ≤ n.val from n.pos)).trans ?_)
  change ((Nat.factorial 1 : T.B) • T.B.dividedPowers.pdFiltration 1 : Ideal T.B) ≤ ⊥
  rw [DividedPowers.pdFiltration_one, ht, Submodule.smul_bot']

variable (N k) in
@[expose] public def vertex (T : Cris (base C)) (hT : Function.Bijective T.augmentation) (r : ℕ+) :
    Test N k C T :=
  make N k C T (.mk 0) r (closed_bound T hT r) (fun _ => liftVar T)
    (fun _ v => (T.surjective v.val).choose_spec)

private def edgeLift (T : Cris (base C)) (i : Fin 2) (v : C.V) : T.firstOrder.B :=
  (face T (if i = 0 then .right else .left)).hom (liftVar T v)

variable (N k) in
private def edgeTest (T : Cris (base C)) (r : ℕ+)
    (hr : (pdSystem T.firstOrder.B.dividedPowers).level r.val = ⊥) :
    Test N k C T.firstOrder :=
  make N k C T.firstOrder (.mk 1) r hr (edgeLift T) (fun i v =>
    (DFunLike.congr_fun (face T (if i = 0 then .right else .left)).over
      (liftVar T v)).trans (T.surjective v.val).choose_spec)

private theorem compareFaces (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (T : Cris (base C)) (hT : Function.Bijective T.augmentation) (r : ℕ+)
    (hr : (pdSystem T.firstOrder.B.dividedPowers).level r.val = ⊥)
    (i : Fin 2) (x : ((facConnection f N k).obj F).obj.system.value (C, OrderDual.toDual r)) :
    let c := (C, OrderDual.toDual r)
    pull E T (if i = 0 then .right else .left) (evaluate P (vertex N k T hT r) x) =
      evaluate P (edgeTest N k T r hr)
        (Cosimplicial.trans ((facRestrict f N k).obj F.obj) (𝟙 c)
          (SimplexCategory.const (.mk 0) (.mk 1) i) x) :=
  compatible P (vertex N k T hT r) (edgeTest N k T r hr)
    (face T (if i = 0 then .right else .left)) (SimplexCategory.const _ _ i)
    le_rfl (fun _ _ => rfl) x

private theorem compareVertex (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (T : Cris (base C)) (hT : Function.Bijective T.augmentation) (r : ℕ+)
    (x : ((facConnection f N k).obj F).obj.system.value (C, OrderDual.toDual r)) :
    let h : ((C, OrderDual.toDual r) : Chart f × ℕ+ᵒᵈ) ⟶ (C, OrderDual.toDual (1 : ℕ+)) :=
      (𝟙 C, homOfLE (show 1 ≤ r from one_le))
    evaluate P (vertex N k T hT r) x = evaluate P (vertex N k T hT 1)
      (((facConnection f N k).obj F).obj.system.trans h x) := by
  intro h
  have h₀ := compatible P (vertex N k T hT r) (vertex N k T hT 1) (𝟙 T)
    (𝟙 _) one_le (fun _ _ => rfl) x
  exact (ConcreteCategory.congr_hom (E.obj.presheaf.map_id (op (op T))) (evaluate P (vertex N k T hT r) x)).symm.trans h₀

section
private theorem gen_bijective {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T)
    (L : ModuleCat.{u} S) : Function.Bijective (pullGen e.toRingHom L) := by
  let M := (ModuleCat.restrictScalars e.symm.toRingHom).obj L
  let g : L →ₛₗ[e.toRingHom] M :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun z : S => z • x) (e.symm_apply_apply a).symm }
  constructor
  · intro x y h
    exact (pullLift_gen _ g x).symm.trans
      ((congrArg (pullLift _ g) h).trans (pullLift_gen _ g y))
  · intro y
    refine pull_induction e.toRingHom L (P := fun z => ∃ x, pullGen e.toRingHom L x = z)
      (fun b v => ?_) (fun a b ha hb => ?_) y
    · obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a • v, map_smulₛₗ (pullGen e.toRingHom L) a v⟩
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨z, rfl⟩ := hb
      exact ⟨x+z, map_add _ _ _⟩

end

private theorem vertex_map (T : Cris (base C)) (hT : Function.Bijective T.augmentation)
    (e : C.Level N k 0 1 ≃+* C.U.left.unop)
    (he : ∀ x, e (poly N k C 0 1 x) = C.evaluation 0 x) (x : C.Level N k 0 1) :
    T.augmentation ((vertex N k T hT 1).map x) = e x := by
  let s := vertex N k T hT 1
  have hx : T.augmentation.toRingHom.comp (s.map.comp (poly N k C 0 1)) =
      C.evaluation 0 := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
    · exact (congrArg T.augmentation (testC s z)).trans
        ((T.augmentation.commutes _).trans (MvPolynomial.eval₂Hom_C
          ((chartScalars f C.U).comp (Ideal.Quotient.mk G.I)) (fun i : C.Variables 0 => i.2.val) z).symm)
    · exact (congrArg T.augmentation (testX s i)).trans ((s.lifts i.1 i.2).trans
        (MvPolynomial.eval₂Hom_X' ((chartScalars f C.U).comp (Ideal.Quotient.mk G.I))
          (fun i : C.Variables 0 => i.2.val) i).symm)
  obtain ⟨p, hp⟩ := C.generates (e x)
  obtain ⟨w, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective p
  let u := MvPolynomial.rename (fun v : C.V => ((0, v) : C.Variables 0)) w
  have hu : C.evaluation 0 u = e x :=
    (MvPolynomial.eval₂Hom_rename ((chartScalars f C.U).comp (Ideal.Quotient.mk G.I))
      (fun v : C.V => ((0, v) : C.Variables 0)) (fun i => i.2.val) w).trans
      ((MvPolynomial.eval₂Hom_map_hom _ _ _ _).symm.trans hp)
  have hx' := e.injective ((he u).trans hu)
  rw [← hx']
  exact (RingHom.congr_fun hx u).trans (he u).symm

public theorem vertex_equiv (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (T : Cris (base C)) (hT : Function.Bijective T.augmentation)
    (e : C.Level N k 0 1 ≃+* C.U.left.unop)
    (he : ∀ x, e (poly N k C 0 1 x) = C.evaluation 0 x) :
    let Y := ((facConnection f N k).obj F).obj
    let c := (C, OrderDual.toDual (1 : ℕ+))
    ∃ a : Y.system.value c ≃+ E.value T,
      (∀ m, a m = evaluate P (vertex N k T hT 1) m) ∧
      ∀ (b : degRing (levelRings f N k) c 0) m, a (b • m) = (RingEquiv.ofBijective T.augmentation.toRingHom hT).symm (e b) • a m := by
  intro Y c
  let s := vertex N k T hT 1
  let g : T.B ≃+* C.U.left.unop := RingEquiv.ofBijective T.augmentation.toRingHom hT
  have hm : s.map = (e.trans g.symm).toRingHom :=
    RingHom.ext fun z => g.injective ((vertex_map T hT e he z).trans (g.apply_symm_apply _).symm)
  let M : ModuleCat.{u} (C.Level N k 0 1) := Y.system.value c
  have hb : Function.Bijective (pullGen s.map M) := by
    rw [hm]
    exact gen_bijective _ _
  let a : Pull s.map M ≅ E.value T := P.e (op (op T)) s
  refine ⟨(AddEquiv.ofBijective (pullGen s.map M).toAddMonoidHom hb).trans
    a.toLinearEquiv.toAddEquiv, fun _ => rfl, fun b m => ?_⟩
  exact (map_smulₛₗ (evaluate P s) b m).trans
    (congrArg (fun z : T.B => z • evaluate P s m) (RingHom.congr_fun hm b))

end

section
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
@[expose, instance_reducible] public def formsOp : Module Rᵐᵒᵖ (KaehlerDifferential S R) :=
  Module.oppositeOfCommSemiring R _
attribute [local instance] formsOp
public theorem formsCentral : IsCentralScalar R (KaehlerDifferential S R) :=
  Module.isCentralScalar_oppositeOfCommSemiring R _

end

section
open ADIV.FibreConnection TrivSqZeroExt
attribute [local instance] formsOp formsCentral

variable {B : DividedPowerRing.{u}} {S : CrisBase B} [Algebra.FiniteType B S.R]
  (E : Crystal S) (T : Cris S)

private theorem faceRight (x : T.B) :
    T.exists_principalParts_coordinates.choose ((face T .right).hom x) = (x, 0) :=
  (congrArg T.exists_principalParts_coordinates.choose
    (DFunLike.congr_fun (T.firstOrder_sections.choose_spec.2 .right).choose_spec.1 x)).trans
    (T.exists_principalParts_coordinates.choose_spec.2.1 x)

private theorem faceLeft (b : T.B) :
    T.exists_principalParts_coordinates.choose ((face T .left).hom b) = (b, T.d b) := by
  refine (congrArg T.exists_principalParts_coordinates.choose
    (DFunLike.congr_fun (T.firstOrder_sections.choose_spec.2 .left).choose_spec.1 b)).trans ?_
  let q : T.bOne →+* T.principalParts := Ideal.Quotient.mk T.dividedSquare
  let e := T.exists_principalParts_coordinates.choose
  obtain ⟨h, hd⟩ := T.d_apply b
  let z : T.iOne.carrier := ⟨_, h⟩
  have hz : (z : T.bOne) + T.inclusion .right b = T.inclusion .left b := sub_add_cancel _ _
  show e (q (T.inclusion .left b)) = _
  have hq : e (q z) = (0, T.d b) :=
    (T.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
      (congrArg (fun w ↦ ((0 : T.B), w)) hd.symm)
  have hr : e (q (T.inclusion .right b)) = (b, 0) :=
    T.exists_principalParts_coordinates.choose_spec.2.1 b
  rw [← hz, q.map_add, e.map_add, hq, hr]
  exact Prod.ext (zero_add _) (add_zero _)

local notation "Ω" => KaehlerDifferential B S.R

-- Identify the right section with the constant section and the left
-- with its graph under the universal derivation.
private theorem firstOrderCoordinates (hT : Function.Bijective T.augmentation)
    (L : ModuleCat.{u} S.R) (a : E.value T ≃+ L)
    (ha : ∀ b m, a (b • m) = T.augmentation b • a m) :
    ∃ (g : T.firstOrder.B →+* TrivSqZeroExt S.R Ω)
      (w : E.value T ⊗[T.B] T.Omega ≃+ L ⊗[S.R] Ω)
      (ι : L ⊗[S.R] Ω →+ E.value T.firstOrder), Function.Injective ι ∧
      (∀ x, g ((face T .right).hom x) = inl (T.augmentation x)) ∧
      (∀ x, g ((face T .left).hom x) = inl (T.augmentation x) +
        inr (KaehlerDifferential.D B S.R (T.augmentation x))) ∧
      (∀ m x, w (m ⊗ₜ[T.B] T.d x) =
        a m ⊗ₜ[S.R] KaehlerDifferential.D B S.R (T.augmentation x)) ∧
      (∀ y, (g y).fst = 0 → ∀ m, ι (a m ⊗ₜ[S.R] (g y).snd) = y • pull E T .right m) ∧
      ∀ m, ι (w (E.connection T m)) = pull E T .left m - pull E T .right m := by
  let q := RingEquiv.ofBijective T.augmentation.toRingHom hT
  have : RingHomInvPair q.toRingHom q.symm.toRingHom := RingHomInvPair.of_ringEquiv q
  have : RingHomInvPair q.symm.toRingHom q.toRingHom := RingHomInvPair.of_ringEquiv q.symm
  have ht : T.B.ideal = ⊥ := T.ker_eq.symm.trans
    ((RingHom.injective_iff_ker_eq_bot T.augmentation.toRingHom).mp hT.1)
  obtain ⟨l₀, hl⟩ := omega T (RingHom.id B) Function.surjective_id q T.augmentation.commutes ht
  let l : T.Omega →ₛₗ[q.toRingHom] KaehlerDifferential B S.R := l₀.toLinearMap
  let e := T.exists_principalParts_coordinates.choose
  have hm := T.exists_principalParts_coordinates.choose_spec.2.2.2.2
  have h1 : e 1 = (1, 0) := (congrArg e (map_one (face T .right).hom).symm).trans (faceRight T 1)
  let g : T.principalParts →+* TrivSqZeroExt S.R Ω := {
    toFun y := ⟨q (e y).1, l (e y).2⟩
    map_zero' := by simp only [map_zero, Prod.fst_zero, Prod.snd_zero]; rfl
    map_one' := by simp only [h1, map_one, map_zero]; rfl
    map_add' := fun y z => by simp only [map_add, Prod.fst_add, Prod.snd_add]; rfl
    map_mul' := fun y z => by
      have h : e (y * z) = ((e y).1 * (e z).1, (e y).1 • (e z).2 + (e z).1 • (e y).2) := hm y z
      simp only [h, map_mul, map_add, map_smulₛₗ]
      rfl }
  let a' : E.value T ≃ₛₗ[q.toRingHom] L := { a with map_smul' := ha }
  let w := (TensorProduct.congr a' l₀).toAddEquiv
  have hw (m : E.value T) (z : T.Omega) : w (m ⊗ₜ[T.B] z) = a m ⊗ₜ[S.R] l z :=
    TensorProduct.congr_tmul a' l₀ m z
  have hleft := (T.firstOrder_sections.choose_spec.2 .left).choose_spec.1
  have hright := (T.firstOrder_sections.choose_spec.2 .right).choose_spec.1
  obtain ⟨j, hj, hd, hc⟩ := (E.existsUnique_connection T).exists.choose_spec
    (face T .left) (face T .right) hleft hright
  let ι := j.comp w.symm.toAddMonoidHom
  refine ⟨g, w, ι, hj.comp w.symm.injective, ?_, ?_, fun m x => (hw m _).trans
    (congrArg (a m ⊗ₜ[S.R] ·) (hl x)), ?_, ?_⟩
  · intro x
    have h : e ((face T .right).hom x) = (x, 0) := faceRight T x
    exact TrivSqZeroExt.ext (congrArg (fun p => q p.1) h)
      ((congrArg (fun p => l p.2) h).trans l.map_zero)
  · intro x
    have h : e ((face T .left).hom x) = (x, T.d x) := faceLeft T x
    refine (TrivSqZeroExt.inl_fst_add_inr_snd_eq (g _)).symm.trans ?_
    exact congrArg₂ (fun x y => inl x + inr y) (congrArg (fun p => q p.1) h)
      ((congrArg (fun p => l p.2) h).trans (hl x))
  · intro y hy m
    have hz : (e y).1 = 0 := q.injective (hy.trans q.map_zero.symm)
    obtain ⟨z, h⟩ := Submodule.Quotient.mk_surjective _ (e y).2
    have he : Ideal.Quotient.mk T.dividedSquare z.val = y :=
      e.injective ((T.exists_principalParts_coordinates.choose_spec.2.2.1 z).trans
        (Prod.ext hz.symm h))
    have hω : w (m ⊗ₜ[T.B] (Submodule.Quotient.mk z : T.Omega)) = a m ⊗ₜ[S.R] (g y).snd :=
      (hw _ _).trans (congrArg (fun u => a m ⊗ₜ[S.R] l u) h)
    refine (congrArg ι hω.symm).trans ?_
    exact (congrArg j (w.symm_apply_apply _)).trans
      ((hd m z).trans (congrArg (· • pull E T .right m) he))
  · intro m
    exact (congrArg j (w.symm_apply_apply _)).trans (hc m)

end

section Basis

-- The étale basis construction of GB §6, specialized below to a coefficient module.
private def etaleKaehlerBasis {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) :
    Module.Basis (Fin d) R (KaehlerDifferential A R) :=
  letI : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  haveI : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  haveI : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  ((KaehlerDifferential.mvPolynomialBasis A (Fin d)).baseChange R).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin d) A) R)

private theorem etaleKaehlerBasis_apply {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) (j : Fin d) :
    etaleKaehlerBasis t ht j = KaehlerDifferential.D A R (t j) := by
  let : Algebra (MvPolynomial (Fin d) A) R := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin d) A) R :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      show algebraMap A R a = MvPolynomial.aeval (R := A) t (MvPolynomial.C a)
      rw [MvPolynomial.aeval_C]
  have : Algebra.Etale (MvPolynomial (Fin d) A) R := ht
  dsimp only [etaleKaehlerBasis]
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.mapBaseChange_tmul,
    one_smul, KaehlerDifferential.map_D]
  show KaehlerDifferential.D A R (MvPolynomial.aeval (R := A) t (MvPolynomial.X j)) = _
  rw [MvPolynomial.aeval_X]

private theorem extract {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (N : ModuleCat.{u} R) {d : ℕ} (t : Fin d → R)
    (ht : letI := (MvPolynomial.aeval (R := A) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) A) R) :
    ∃ p : Fin d → (N ⊗[R] KaehlerDifferential A R →+ N),
      ∀ i (m : Fin d → N), p i (∑ j, m j ⊗ₜ[R] KaehlerDifferential.D A R (t j)) = m i := by
  let b := etaleKaehlerBasis t ht
  let p (i : Fin d) := (TensorProduct.rid R N).toLinearMap.comp ((b.coord i).lTensor N)
  refine ⟨fun i => (p i).toAddMonoidHom, ?_⟩
  intro i m
  rw [map_sum]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ h
    change (TensorProduct.rid R N) (((b.coord i).lTensor N) (m j ⊗ₜ[R] KaehlerDifferential.D A R (t j))) = 0
    rw [LinearMap.lTensor_tmul, ← etaleKaehlerBasis_apply t ht j, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right h, TensorProduct.tmul_zero, map_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim
  · change (TensorProduct.rid R N) (((b.coord i).lTensor N) (m i ⊗ₜ[R] KaehlerDifferential.D A R (t i))) = m i
    rw [LinearMap.lTensor_tmul, ← etaleKaehlerBasis_apply t ht i, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_left rfl, TensorProduct.rid_tmul, one_smul]

end Basis

section Operators

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  {P : CrystalPresentation S} {q : P.Frame}

private theorem descend_multiple (M : P.ModuleSystem) (m : M.limit) (n : ℕ) (r : ℕ)
    (h : ∃ y : M.level r, M.proj r m = n • y) : ∃ y : M.level 0, M.proj 0 m = n • y := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨y, hy⟩ := h
    exact ih ⟨M.step r y, (M.compat r m).symm.trans
      ((congrArg (M.step r) hy).trans (map_nsmul _ _ _))⟩

private theorem descend_operators (K : CrystalMIC q) {N : Type u} [AddCommGroup N]
    (e : K.system.level 0 ≃+ N) (θ : Fin q.dim → N →+ N)
    (h : ∀ i m, θ i (e (K.system.proj 0 m)) =
      e (K.system.proj 0 (K.connection.component q i m))) :
    (∀ i j m, θ i (θ j m) = θ j (θ i m)) ∧
      ∀ (n : ℕ+) j m, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ y : N, ((θ j)^[k]) m = (n : ℕ).factorial • y := by
  have hs : Function.Surjective (fun m => e (K.system.proj 0 m)) :=
    e.surjective.comp (K.system.proj_surjective 0)
  constructor
  · intro i j m
    obtain ⟨x, rfl⟩ := hs m
    rw [h, h, h, h, (K.connection.isIntegrable_iff_commute q).mp K.integrable i j x]
  · intro n j m
    obtain ⟨x, rfl⟩ := hs m
    have sc : Function.Semiconj (fun z => e (K.system.proj 0 z)) (K.connection.component q j)
        (θ j) := fun z => (h j z).symm
    obtain ⟨k₀, hk⟩ := K.quasiNilpotent.2 x (n.val - 1) j
    refine ⟨k₀, fun k hle => ?_⟩
    obtain ⟨y, hy⟩ := descend_multiple K.system _ _ _ (hk k hle)
    rw [Nat.sub_add_cancel n.pos] at hy
    exact ⟨e y, (sc.iterate_right k x).symm.trans ((congrArg e hy).trans (map_nsmul e _ _))⟩

private theorem parameter (P : CrystalPresentation S) (p : P.P) :
    (P.fiber 0).augmentation (P.parameterMap 0 p) = P.π p :=
  DFunLike.congr_fun (Cris.presentation_augmentation S P.π P.surjective 1 1).choose_spec.1 p

end Operators

section
variable {B : DividedPowerRing.{u}} {S : CrisBase B} [Algebra.FiniteType B S.R]
  [Algebra.Smooth B S.R]

private def identityPresentation (S : CrisBase B) [Algebra.FiniteType B S.R]
    [Algebra.Smooth B S.R] : CrystalPresentation S :=
  { P := S.R, π := AlgHom.id _ _, surjective := Function.surjective_id }

private theorem coordinates (E : Crystal S) (L : ModuleCat.{u} S.R)
    (D : TauCeti.ModuleConnection (KaehlerDifferential.D B S.R) L)
    (a : E.value ((identityPresentation S).fiber 0) ≃+ L)
    (hc : let T := (identityPresentation S).fiber 0
          ∃ w : E.value T ⊗[T.B] T.Omega →+ L ⊗[S.R] KaehlerDifferential B S.R,
            (∀ m x, w (m ⊗ₜ[T.B] T.d x) =
              a m ⊗ₜ[S.R] KaehlerDifferential.D B S.R (T.augmentation x)) ∧
            ∀ m, w (E.connection T m) = D (a m))
    (d : ℕ) (t : Fin d → S.R)
    (ht : letI := (MvPolynomial.aeval (R := B) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) B) S.R) :
    ∃ θ : Fin d → (L →+ L),
      (∀ m, D m = ∑ i, θ i m ⊗ₜ[S.R] KaehlerDifferential.D B S.R (t i)) ∧
      (∀ i j m, θ i (θ j m) = θ j (θ i m)) ∧
      ∀ (n : ℕ+) j m, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ y : L,
        ((θ j)^[k]) m = (n : ℕ).factorial • y := by
  let P := identityPresentation S
  let q : P.Frame := ⟨d, t, ht⟩
  obtain ⟨Φ, v, _, hv, _⟩ := crystals_equiv_integrable_connections P q
  let K := Φ.functor.obj E
  let e : K.system.level 0 ≃+ L := (v E 0).toAddEquiv.trans a
  let p := fun m => e (K.system.proj 0 m)
  obtain ⟨k, hk, h⟩ := hc
  have hexp (m : K.system.limit) : D (p m) =
      ∑ j : Fin d, p (K.connection.component q j m) ⊗ₜ[S.R] KaehlerDifferential.D B S.R (t j) := by
    refine (h (v E 0 (K.system.proj 0 m))).symm.trans ((congrArg k (hv E 0 m).symm).trans ?_)
    refine (congrArg (fun z => k ((v E 0).toLinearMap.rTensor (P.fiber 0).Omega z))
      (K.connection.eval_eq_sum q 0 m)).trans ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.rTensor_tmul]
    refine (hk _ _).trans ?_
    exact congrArg (p (K.connection.component q j m) ⊗ₜ[S.R] ·)
      (congrArg (KaehlerDifferential.D B S.R) (parameter P (q.coord j)))
  obtain ⟨l, hl⟩ := extract L t ht
  let θ (j : Fin d) := (l j).comp (D).toAddMonoidHom
  have he (j : Fin d) (m : K.system.limit) :
      θ j (p m) = p (K.connection.component q j m) :=
    (congrArg (l j) (hexp m)).trans (hl j (fun i => p (K.connection.component q i m)))
  refine ⟨θ, ?_, descend_operators K e θ he⟩
  intro m
  have hs : Function.Surjective p := e.surjective.comp (K.system.proj_surjective 0)
  obtain ⟨x, rfl⟩ := hs m
  exact (hexp x).trans (Finset.sum_congr rfl fun j _ =>
    congrArg (· ⊗ₜ[S.R] KaehlerDifferential.D B S.R (t j)) (he j x).symm)

end

section
open ADIV.FibreConnection Cosimplicial TrivSqZeroExt
attribute [local instance] formsOp formsCentral
variable [Smooth f]
variable {N k C}
variable [Algebra.FiniteType (botDPRing (A ⧸ G.I)) (base C).R]
variable {F : (IsFacCrystal f N k).FullSubcategory} {E : Crystal (base C)}

private theorem face_sum (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (T : Cris (base C)) (hT : Function.Bijective T.augmentation) (r : ℕ+)
    (hr : (pdSystem T.firstOrder.B.dividedPowers).level r.val = ⊥) :
    let Y := ((facConnection f N k).obj F).obj
    let c := (C, OrderDual.toDual r)
    let B := levelRings f N k
    let h : c ⟶ (C, OrderDual.toDual (1 : ℕ+)) := (𝟙 C, homOfLE (show 1 ≤ r from one_le))
    let v := fun x => evaluate P (vertex N k T hT 1) (Y.system.trans h x)
    ∀ (x : Y.system.value c) (n : ℕ) (u : Fin n → diagIdeal B c) (y : Fin n → Y.system.value c),
      Y.nabla c x = ∑ i, idealTmul (posMap B c 1 0) _ (u i) (y i) →
        pull E T .left (v x) - pull E T .right (v x) =
          ∑ i, (edgeTest N k T r hr).map (u i).val • pull E T .right (v (y i)) := by
  intro Y c B h v x n u y hn
  let M := (facRestrict f N k).obj F.obj
  let p : Pull (posMap B c 1 0) (Y.system.value c) ⟶ value M c 1 := position M c 1 0
  let t := edgeTest N k T r hr
  let ρ : degRing B c 1 →+* T.firstOrder.B := t.map
  let a : value M c 1 →ₛₗ[ρ]
      E.value T.firstOrder := evaluate P t
  have hv (z : Y.system.value c) (i : Fin 2) :
      pull E T (if i = 0 then .right else .left) (v z) =
        a (position M c 1 i (pullGen _ _ z)) := by
    refine (congrArg (pull E T _) (compareVertex P T hT r z).symm).trans
      ((compareFaces P T hT r hr i z).trans (congrArg a (position_gen M c 1 i z).symm))
  have he := facConnection_incl_nabla f N k F c x
  rw [facStratification_map] at he
  have he' := congrArg p.hom he
  have hp : p.hom (idealIncl (posMap B c 1 0) _ _ (Y.nabla c x)) =
      position M c 1 1 (pullGen _ _ x) - p.hom (pullGen _ _ x) :=
    he'.trans ((map_sub p.hom _ _).trans (congrArg (· - p.hom (pullGen _ _ x))
      (position_edge (facRestrict_finiteCartesian f N k F.property) c (pullGen _ _ x))))
  refine (congrArg₂ Sub.sub (hv x 1) (hv x 0)).trans ((map_sub a _ _).symm.trans
    ((congrArg a hp.symm).trans ?_))
  erw [hn, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (congrArg (fun z => a (p.hom z))
    (idealIncl_tmul (posMap B c 1 0) (Y.system.value c) (u i) (y i))).trans ?_
  refine (congrArg a (p.hom.map_smul (u i).val (pullGen _ _ (y i)))).trans ?_
  refine (map_smulₛₗ a (u i).val _).trans ?_
  exact congrArg ((edgeTest N k T r hr).map (u i).val • ·) (hv (y i) 0).symm

private theorem lift_ok (T : Cris (base C)) (r : ℕ+)
    (hr : (pdSystem T.firstOrder.B.dividedPowers).level r.val = ⊥)
    (g : T.firstOrder.B →+* TrivSqZeroExt (base C).R
      (KaehlerDifferential (botDPRing S₀) (base C).R))
    (h₀ : ∀ x, g ((face T .right).hom x) = inl (T.augmentation x))
    (h₁ : ∀ x, g ((face T .left).hom x) = inl (T.augmentation x) +
      inr (KaehlerDifferential.D (botDPRing S₀) (base C).R (T.augmentation x))) :
    let φ := g.comp (edgeTest N k T r hr).map
    (∀ z : A, φ (poly N k C 1 r (MvPolynomial.C z)) =
      inl (chartScalars f C.U (Ideal.Quotient.mk G.I z))) ∧
    ∀ i : C.Variables 1, φ (poly N k C 1 r (MvPolynomial.X i)) =
      if i.1 = 0 then inl i.2.val else
        inl i.2.val + inr (KaehlerDifferential.D (botDPRing S₀) (base C).R i.2.val) := by
  intro φ
  constructor
  · intro z
    let b : botDPRing S₀ := Ideal.Quotient.mk G.I z
    exact (congrArg g (testC (edgeTest N k T r hr) z)).trans
      ((congrArg g ((face T .right).hom.commutes b).symm).trans
        ((h₀ _).trans (congrArg inl (T.augmentation.commutes b))))
  · intro i
    refine (congrArg g (testX (edgeTest N k T r hr) i)).trans ?_
    change g ((face T (if i.1 = 0 then .right else .left)).hom (liftVar T i.2)) = _
    have h : T.augmentation (liftVar T i.2) = i.2.val := (T.surjective i.2.val).choose_spec
    split
    · exact (h₀ _).trans (congrArg inl h)
    · exact (h₁ _).trans (congrArg (fun b => inl b +
        inr (KaehlerDifferential.D (botDPRing S₀) (base C).R b)) h)

private theorem system_surjective {K : Type*} [Category* K]
    {B : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}
    (P : (IsConnectionSystem B).FullSubcategory) {i j : K} (g : i ⟶ j)
    (h : Function.Surjective (degMap B g (𝟙 (SimplexCategory.mk 0)))) :
    Function.Surjective (P.obj.system.trans g) :=
  ADIV.CoefficientReduction.restriction_surjective P.property g.op.op h

private theorem level_surj (N : Normalized G) (k : Choice) (C : Chart f) (r : ℕ+) :
    Function.Surjective (Chart.levelMap N k (𝟙 C) (𝟙 (SimplexCategory.mk 0))
      (show 1 ≤ r from one_le)).hom := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  refine (Chart.levelMap_mk N k (𝟙 C) (𝟙 (SimplexCategory.mk 0)) (show 1 ≤ r from one_le) x).trans
    (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables 0)) x.val

private theorem trans_surj (F : (IsFacCrystal f N k).FullSubcategory) (C : Chart f) (r : ℕ+) :
    let h : ((C, OrderDual.toDual r) : Chart f × ℕ+ᵒᵈ) ⟶ (C, OrderDual.toDual (1 : ℕ+)) :=
      (𝟙 C, homOfLE (show 1 ≤ r from one_le))
    Function.Surjective (((facConnection f N k).obj F).obj.system.trans h) := by
  intro h
  exact system_surjective ((facConnection f N k).obj F) h (level_surj N k C r)

@[expose] public def ReadsJets (s : ℕ+)
    (L : ModuleCat.{u} (base C).R)
    (D : TauCeti.ModuleConnection (KaehlerDifferential.D (botDPRing S₀) (base C).R) L)
    (q : ((facConnection f N k).obj F).obj.system.value (C, OrderDual.toDual (1 : ℕ+)) ≃+ L) : Prop :=
  let Y := ((facConnection f N k).obj F).obj
  let B := levelRings f N k
  ∀ (r : ℕ+), s ≤ r →
    let c := (C, OrderDual.toDual r)
    let h : c ⟶ (C, OrderDual.toDual (1 : ℕ+)) := (𝟙 C, homOfLE (show 1 ≤ r from one_le))
    ∀ φ : C.Level N k 1 r →+* TrivSqZeroExt (base C).R
        (KaehlerDifferential (botDPRing S₀) (base C).R),
      (∀ z : A, φ (poly N k C 1 r (MvPolynomial.C z)) =
        inl (chartScalars f C.U (Ideal.Quotient.mk G.I z))) →
      (∀ i : C.Variables 1, φ (poly N k C 1 r (MvPolynomial.X i)) =
        if i.1 = 0 then inl i.2.val else
          inl i.2.val + inr (KaehlerDifferential.D (botDPRing S₀) (base C).R i.2.val)) →
      (∀ u : diagIdeal B c, (φ u.val).fst = 0) ∧
      ∀ (x : Y.system.value c) (n : ℕ) (u : Fin n → diagIdeal B c) (y : Fin n → Y.system.value c),
        Y.nabla c x = ∑ i, idealTmul (posMap B c 1 0) _ (u i) (y i) →
          D (q (Y.system.trans h x)) =
            ∑ i, q (Y.system.trans h (y i)) ⊗ₜ[(base C).R] (φ (u i).val).snd

public theorem agreement (P : Realization (lists N k C) (restrict N k C F) E.obj)
    (T : Cris (base C)) (hT : Function.Bijective T.augmentation)
    (L : ModuleCat.{u} (base C).R)
    (D : TauCeti.ModuleConnection (KaehlerDifferential.D (botDPRing S₀) (base C).R) L)
    (q : ((facConnection f N k).obj F).obj.system.value (C, OrderDual.toDual (1 : ℕ+)) ≃+ L)
    (s : ℕ+) (hD : ReadsJets (F := F) s L D q)
    (a : E.value T ≃+ L) (ha : ∀ b m, a (b • m) = T.augmentation b • a m)
    (hq : ∀ m, a (evaluate P (vertex N k T hT 1) m) = q m) :
    ∃ w : E.value T ⊗[T.B] T.Omega →+ L ⊗[(base C).R]
        KaehlerDifferential (botDPRing S₀) (base C).R,
      (∀ m x, w (m ⊗ₜ[T.B] T.d x) =
        a m ⊗ₜ[(base C).R] KaehlerDifferential.D (botDPRing S₀) (base C).R (T.augmentation x)) ∧
      ∀ m, w (E.connection T m) = D (a m) := by
  obtain ⟨g, w, ι, hi, h₀, h₁, hw, hm, hc⟩ := firstOrderCoordinates E T hT L a ha
  let r := max (bound T.firstOrder).choose s
  have hr : (pdSystem T.firstOrder.B.dividedPowers).level r.val = ⊥ := high T.firstOrder s
  have htest := lift_ok (N := N) (k := k) T r hr g h₀ h₁
  obtain ⟨hf, hd⟩ := hD r (le_max_right _ _) (g.comp (edgeTest N k T r hr).map) htest.1 htest.2
  let Y := ((facConnection f N k).obj F).obj
  let c := (C, OrderDual.toDual r)
  let h : c ⟶ (C, OrderDual.toDual (1 : ℕ+)) := (𝟙 C, homOfLE (show 1 ≤ r from one_le))
  let v := fun x => evaluate P (vertex N k T hT 1) (Y.system.trans h x)
  have hv (x : Y.system.value c) : a (v x) = q (Y.system.trans h x) := hq _
  refine ⟨w.toAddMonoidHom, hw, fun m => ?_⟩
  obtain ⟨z, hz⟩ := q.surjective (a m)
  obtain ⟨x, rfl⟩ := trans_surj F C r z
  have hvx := a.injective ((hv x).trans hz)
  subst m
  obtain ⟨n, u, y, hn⟩ := exists_sum_idealTmul _ _ (Y.nabla c x)
  apply hi
  refine (hc _).trans ((face_sum P T hT r hr x n u y hn).trans ?_)
  refine Eq.trans ?_ (congrArg ι ((congrArg D (hv x)).trans (hd x n u y hn)).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hm _ (hf (u i)) (v (y i))).symm.trans
    (congrArg ι (congrArg (· ⊗ₜ[(base C).R] _) (hv (y i))))

end

section
open ADIV.FibreConnection TrivSqZeroExt

/-- Paper: Complete Proposition II.2.2.1.1, pp. 160–161. On one chart, a connection
read from the stratification by first-order tests at all sufficiently high orders
is integrable and pd quasi-nilpotent in every étale frame. -/
public theorem flat_of_tests [Smooth f] (F : (IsFacCrystal f N k).FullSubcategory) :
    letI := (chartScalars f C.U).toAlgebra
    let Ω := KaehlerDifferential S₀ C.U.left.unop
    letI : Module C.U.left.unopᵐᵒᵖ Ω := Module.oppositeOfCommSemiring C.U.left.unop Ω
    letI : IsCentralScalar C.U.left.unop Ω :=
      Module.isCentralScalar_oppositeOfCommSemiring C.U.left.unop Ω
    let Y := ((facConnection f N k).obj F).obj
    let B := levelRings f N k
    let c := fun r : ℕ+ => (C, OrderDual.toDual r)
    let poly : ∀ a r, MvPolynomial (C.Variables a) A →+* C.Level N k a r := fun a r =>
      (Ideal.Quotient.mk (N.factorialLevel k (C.ideal_le_kernel a) r)).comp
        (algebraMap _ (adams N (C.Variables a) k (C.kernel a)))
    ∀ (L : ModuleCat.{u} C.U.left.unop)
      (D : TauCeti.ModuleConnection (KaehlerDifferential.D S₀ C.U.left.unop) L)
      (e : degRing B (c 1) 0 ≃+* C.U.left.unop) (q : Y.system.value (c 1) ≃+ L),
      (∀ x, e (poly 0 1 x) = C.evaluation 0 x) →
      (∀ b m, q (b • m) = e b • q m) →
      (∀ (r : ℕ+), 2 ≤ r →
        let h : c r ⟶ c 1 := (𝟙 C, homOfLE (show 1 ≤ r from one_le))
        ∀ φ : C.Level N k 1 r →+* TrivSqZeroExt C.U.left.unop Ω,
          (∀ z : A, φ (poly 1 r (MvPolynomial.C z)) =
            inl (chartScalars f C.U (Ideal.Quotient.mk G.I z))) →
          (∀ i : C.Variables 1, φ (poly 1 r (MvPolynomial.X i)) =
            if i.1 = 0 then inl i.2.val else
              inl i.2.val + inr (KaehlerDifferential.D S₀ C.U.left.unop i.2.val)) →
          (∀ u : diagIdeal B (c r), (φ u.val).fst = 0) ∧
          ∀ (x : Y.system.value (c r)) (n : ℕ) (u : Fin n → diagIdeal B (c r))
            (y : Fin n → Y.system.value (c r)),
            Y.nabla (c r) x = ∑ i, idealTmul (posMap B (c r) 1 0) _ (u i) (y i) →
              D (q (Y.system.trans h x)) =
                ∑ i, q (Y.system.trans h (y i)) ⊗ₜ[C.U.left.unop] (φ (u i).val).snd) →
      ∀ (d : ℕ) (t : Fin d → C.U.left.unop),
        letI := (MvPolynomial.aeval (R := S₀) t).toRingHom.toAlgebra
        Algebra.Etale (MvPolynomial (Fin d) S₀) C.U.left.unop →
        ∃ θ : Fin d → (L →+ L),
          (∀ m, D m = ∑ i, θ i m ⊗ₜ[C.U.left.unop]
            KaehlerDifferential.D S₀ C.U.left.unop (t i)) ∧
          (∀ i j m, θ i (θ j m) = θ j (θ i m)) ∧
          ∀ (n : ℕ+) j m, ∃ l : ℕ, ∀ s ≥ l, ∃ y : L, ((θ j)^[s]) m = (n : ℕ).factorial • y := by
  let := (chartScalars f C.U).toAlgebra
  intro Ω Y B c pol L D e q he hq hD
  have hs : Algebra.Smooth S₀ C.U.left.unop :=
    (coefficientPresentation f (C, SimplexCategory.mk 0)).smooth
  have : Algebra.FiniteType (botDPRing S₀) (base C).R :=
    inferInstanceAs (Algebra.FiniteType S₀ C.U.left.unop)
  have : Algebra.Smooth (botDPRing S₀) (base C).R := hs
  obtain ⟨E, ⟨P⟩⟩ := crystal_exists N k C F
  let T := (identityPresentation (base C)).fiber 0
  have hT : Function.Bijective T.augmentation := level_zero (identityPresentation (base C))
  obtain ⟨a, ha, has⟩ := vertex_equiv P T hT e he
  let l : E.value T ≃+ L := a.symm.trans q
  let g : T.B ≃+* C.U.left.unop := RingEquiv.ofBijective T.augmentation.toRingHom hT
  have hl (b : T.B) (m : E.value T) : l (b • m) = g b • l m := by
    obtain ⟨v, rfl⟩ := a.surjective m
    obtain ⟨x, hx⟩ := e.surjective (g b)
    have hb : a (x • v) = b • a v := by
      exact (has x v).trans (congrArg (· • a v)
        ((congrArg g.symm hx).trans (g.symm_apply_apply b)))
    have hv (z) : l (a z) = q z := congrArg q (a.symm_apply_apply _)
    exact (congrArg l hb.symm).trans ((hv _).trans ((hq _ _).trans
      (congrArg₂ (fun z : C.U.left.unop => fun w : L => z • w) hx (hv v).symm)))
  have hv (m) : l (evaluate P (vertex N k T hT 1) m) = q m :=
    congrArg l (ha m).symm |>.trans (congrArg q (a.symm_apply_apply _))
  exact coordinates E L D l (agreement P T hT L D q 2 hD l hl hv)

end
end Masullo.PartII.Chapter2.AffineEvaluation
