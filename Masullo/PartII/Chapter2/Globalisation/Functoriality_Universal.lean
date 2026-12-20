module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Evaluation
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Bounded
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Cochains
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.EstimateFlat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre

/-! # A universal tuple within each factorial bound -/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory Crystalline MvPolynomial
open scoped Simplicial Pointwise

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable (V : Presentation (A ⧸ G.I)) (a : SimplexCategory)
local notation "P" => chart V a.len
local notation "D" => ADIV.AllOrders.Presentation.pdEnvelope (chart V a.len)
local notation "S" => ADIV.AllOrders.Presentation.pdLevels (chart V a.len)

namespace Universal

private theorem compatible {R : Type u} [CommRing R] (T : DividedPowerRing.{u})
    (f : botDPRing R →+* T) : DividedPowerRing.IsCompatible (botDPRing R) T f := by
  have h : T.ideal + (botDPRing R).ideal.map f = T.ideal := by
    change T.ideal + (⊥ : Ideal (botDPRing R)).map f = _
    rw [Ideal.map_bot, Ideal.add_eq_sup, sup_bot_eq]
  change ∃ ε : DividedPowers (T.ideal + (botDPRing R).ideal.map f), _
  rw [h]
  exact ⟨T.dividedPowers, ADIV.AllOrders.isDPMorphism_botDPRing _ _,
    (DividedPowers.DPMorphism.id _).isDPMorphism⟩

private theorem existsAug :
    ∃ p : (D).object →+* V.R.ring,
      p.comp (D).algebraMap.toRingHom = (P).baseEval ∧ Function.Surjective p ∧
      RingHom.ker p = (D).object.ideal := by
  have surj : Function.Surjective (P).baseEval := by
    intro y
    obtain ⟨z, hz⟩ := (P).eval_surjective y
    exact ⟨MvPolynomial.map (Ideal.Quotient.mk G.I) z, ((P).baseEval_map z).trans hz⟩
  obtain ⟨_, p, hp, _, hs, hk, _⟩ := dividedPowerEnvelope_factorization _ _ _ _ (D)
  let e := RingHom.quotientKerEquivOfSurjective surj
  refine ⟨e.toRingHom.comp p, ?_, e.surjective.comp hs, ?_⟩
  · erw [RingHom.comp_assoc, hp]
    exact RingHom.ext fun _ => rfl
  · rw [← hk]
    ext x
    exact map_eq_zero_iff e e.injective

variable (N : ℕ)

private theorem sub : (D).object.dividedPowers.IsSubDPIdeal ((S).level (N+1)) :=
  truncationIdeal_isSubDPIdeal _ ⟨(N+1).factorial, Nat.factorial_pos _⟩ ⟨N+1, by omega⟩

private def trunc : DividedPowerRing.{u} :=
  Cris.pdQuotient (D).object
    ⟨_, (sub V a N).isSubideal, (sub V a N).dpow_mem⟩

local notation "π" => Ideal.Quotient.mk (System.level (S) (N+1))

private theorem trunc_pd :
    (D).object.dividedPowers.IsDPMorphism (trunc V a N).dividedPowers (π) :=
  DividedPowers.Quotient.isDPMorphism _ ((inf_eq_left.mpr (sub V a N).isSubideal).symm ▸ sub V a N)

private theorem trunc_bound : (pdSystem (trunc V a N).dividedPowers).level (N+1) = ⊥ := by
  have hmap := (trunc_pd V a N).map_pdFiltration_eq rfl (N+1)
  have h : (((N+1).factorial : (D).object) •
      (D).object.dividedPowers.pdFiltration (N+1)).map (π) = ⊥ :=
    Ideal.map_quotient_self _
  erw [Ideal.map_pointwise_smul, map_natCast, hmap] at h
  exact h


private def aug :
    trunc V a N →+* V.R.ring :=
  Ideal.Quotient.lift _ (existsAug V a).choose
    (fun _ h => RingHom.mem_ker.mp ((existsAug V a).choose_spec.2.2.symm ▸
      (sub V a N).isSubideal h))

private theorem aug_ker : RingHom.ker (aug V a N) = (trunc V a N).ideal := by
  apply Ideal.comap_injective_of_surjective (π) Ideal.Quotient.mk_surjective
  change RingHom.ker (existsAug V a).choose = ((D).object.ideal.map (π)).comap (π)
  erw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker,
    (existsAug V a).choose_spec.2.2, sup_eq_left.mpr (sub V a N).isSubideal]

private theorem aug_scalar (r : B) :
    aug V a N ((π) ((D).structureMap.toRingHom r)) = algebraMap B V.R.ring r := by
  change (existsAug V a).choose ((D).structureMap.toRingHom r) = _
  exact (congrArg (existsAug V a).choose (RingHom.congr_fun (D).algebraMap_comp r).symm).trans
    ((RingHom.congr_fun (existsAug V a).choose_spec.1 (C r)).trans (aeval_C (P).gen _))

/-- The truncated PD envelope, as a thickening of the smooth algebra. -/
private def origin : Thickening V.R.ring :=
  letI : Algebra (botDPRing B) (trunc V a N) :=
    ((π).comp (D).structureMap.toRingHom).toAlgebra
  { «S» := V.R.ring
    point := 𝟙 _
    «D» := {
      «B» := trunc V a N
      compatible := compatible _ _
      augmentation := { aug V a N with commutes' := aug_scalar V a N }
      surjective := fun y => by
        obtain ⟨x, hx⟩ := (existsAug V a).choose_spec.2.1 y
        exact ⟨(π) x, hx⟩
      ker_eq := aug_ker V a N
      bounded := ⟨⟨(N+1).factorial, Nat.factorial_pos _⟩, ⟨N+1, by omega⟩, trunc_bound V a N⟩ } }


/-- The distinguished tuple of variables modulo the factorial ideal. -/
private def universalTuple : Tuple V a (origin V a N) where
  val i := (π) ((D).algebraMap.toRingHom (X i))
  aug i := (RingHom.congr_fun (existsAug V a).choose_spec.1 (X i)).trans (aeval_X (P).gen i)

private theorem variables_raw :
    (universalTuple V a N).raw = (π) := by
  apply Eq.symm
  refine Tuple.raw_unique (universalTuple V a N) (π) (trunc_pd V a N) ?_
  suffices (π).comp (D).algebraMap.toRingHom =
      (aeval (R := B) (universalTuple V a N).val).toRingHom from RingHom.congr_fun this
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · exact (congrArg (π) (RingHom.congr_fun (D).algebraMap_comp r)).trans
      (aeval_C (R := B) (universalTuple V a N).val r).symm
  · exact (aeval_X (R := B) (universalTuple V a N).val i).symm

private theorem evaluate (x : ((diagram G).obj V).obj a) :
    (universalTuple V a N).eval.hom x =
      (show (S).limit from (coord V a).hom.hom x).val (N+1) := by
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective
    ((show (S).limit from (coord V a).hom.hom x).val (N+1))
  exact ((universalTuple V a N).eval_bound (N+1) (trunc_bound V a N) x d hd).trans
    ((RingHom.congr_fun (variables_raw V a N) d).trans hd)


/-- Vanishing of the indicated factorial level. -/
@[expose] def Fits {R : CommAlgCat.{u} B} (N : ℕ) (T : Thickening R) : Prop :=
  (pdSystem T.D.B.dividedPowers).level (N+1) = ⊥

private theorem origin_fits : Fits N (origin V a N) := trunc_bound V a N

variable {V a} {T : Thickening V.R.ring}

private theorem raw_aug (t : Tuple V a T) (d : (D).object) :
    T.D.augmentation (t.raw d) = T.point.hom ((existsAug V a).choose d) := by
  let h := (existsAug V a).choose_spec
  have he : T.D.augmentation.toRingHom.comp (aeval (R := B) t.val).toRingHom =
      T.point.hom.toRingHom.comp (P).baseEval := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · change T.D.augmentation (aeval (R := B) t.val (C r)) =
        T.point.hom (aeval (P).gen (C r))
      rw [aeval_C, aeval_C]
      exact (T.D.augmentation.commutes r).trans (T.point.hom.commutes r).symm
    · change T.D.augmentation (aeval (R := B) t.val (X j)) =
        T.point.hom (aeval (P).gen (X j))
      rw [aeval_X, aeval_X]
      exact t.aug j
  obtain ⟨z, hz⟩ := (P).eval_surjective ((existsAug V a).choose d)
  let p := MvPolynomial.map (Ideal.Quotient.mk G.I) z
  have hp : (P).baseEval p = (existsAug V a).choose d := ((P).baseEval_map z).trans hz
  have hk : d - (D).algebraMap.toRingHom p ∈ (D).object.ideal := by
    apply h.2.2.le
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact ((RingHom.congr_fun h.1 p).trans hp).symm
  have hm := t.raw_pd.1 (Ideal.mem_map_of_mem _ hk)
  rw [← T.D.ker_eq, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at hm
  exact hm.trans ((congrArg T.D.augmentation (t.raw_poly p)).trans
    ((RingHom.congr_fun he p).trans (congrArg T.point.hom hp)))

private def classifyRing (h : Fits N T) (t : Tuple V a T) : (origin V a N).D.B →+* T.D.B :=
  Ideal.Quotient.lift ((S).level (N+1)) t.raw fun _ hx => by
    have hm := pd_le t.raw_pd (N+1) hx
    exact Ideal.mem_bot.mp (show t.raw _ ∈ (⊥ : Ideal T.D.B) from h ▸ (show t.raw _ ∈
      (pdSystem T.D.B.dividedPowers).level (N+1) from hm))

/-- A tuple in a bounded thickening determines a map from the universal tuple. -/
private def classify (h : Fits N T) (t : Tuple V a T) : origin V a N ⟶ T where
  base := T.point
  under := Category.id_comp _
  ring := { classifyRing N h t with commutes' := t.raw_alg }
  pd := DividedPowers.IsDPMorphism.of_comp _ _ _ (π) (classifyRing N h t) rfl
    (trunc_pd V a N) t.raw_pd
  aug x := by
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective (show (D).object ⧸ (S).level (N+1) from x)
    exact raw_aug t d


private theorem classify_val (h : Fits N T) (t : Tuple V a T) (i : V.Variables a.len) :
    (classify N h t).ring ((universalTuple V a N).val i) = t.val i :=
  (t.raw_poly (X i)).trans (aeval_X _ i)

private theorem classify_natural {T' : Thickening V.R.ring}
    (h : Fits N T) (h' : Fits N T') (t : Tuple V a T) (t' : Tuple V a T') (f : T ⟶ T')
    (he : ∀ i, f.ring (t.val i) = t'.val i) :
    classify N h t ≫ f = classify N h' t' := by
  have hr : f.ring.toRingHom.comp t.raw = t'.raw := by
    apply t'.raw_unique _ (f.pd.comp _ t.raw_pd)
    have hv : (Thickening.Hom.functions f).hom.comp (aeval (R := B) t.val) =
        aeval (R := B) t'.val := by
      apply MvPolynomial.algHom_ext
      intro i
      erw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact he i
    intro p
    exact (congrArg f.ring (t.raw_poly p)).trans (AlgHom.congr_fun hv p)
  refine Thickening.Hom.ext f.under ?_
  apply AlgHom.ext
  intro x
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective (show (D).object ⧸ (S).level (N+1) from x)
  exact RingHom.congr_fun hr d

private theorem classify_variable {M : ℕ} (h : Fits N (origin V a M)) (d : (D).object) :
    (classify N h (universalTuple V a M)).ring ((π) d) =
      Ideal.Quotient.mk ((S).level (M+1)) d :=
  RingHom.congr_fun (variables_raw V a M) d

end Universal

open Thickening Universal Chains

/-- A lift of the whole list of generators, functorially in the thickening. -/
@[expose] def choices : Thickening V.R.ring ⥤ Type u where
  obj T := {f : V.V → T.D.B // ∀ v : V.V, T.D.augmentation (f v) = T.point.hom v.val}
  map g := ↾fun f =>
    ⟨fun v => g.ring (f.val v), fun v =>
      (g.aug _).trans ((congrArg g.base.hom (f.property v)).trans
        (ConcreteCategory.congr_hom g.under v.val))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The same choice as used in evaluation on chains. -/
@[expose] def choice (T : Thickening V.R.ring) : (choices V).obj T :=
  ⟨chosen (V := V) T, chosen_aug (V := V) T⟩

variable {V} {T : Thickening V.R.ring}

/-- Assemble independent lifts into one tuple. -/
@[expose] def bundle (t : Fin (a.len+1) → (choices V).obj T) : Tuple V a T where
  val i := (t i.1).val i.2
  aug i := (t i.1).property i.2

private def unpack (x : Tuple V a T) (j : Fin (a.len+1)) : (choices V).obj T :=
  ⟨fun v => x.val (j,v), fun v => x.aug (j,v)⟩

private theorem bundle_unpack (x : Tuple V a T) : bundle a (unpack a x) = x := rfl

variable (V)

private theorem monoFits {N N' : ℕ} {U : Thickening V.R.ring}
    (h : N ≤ N') (hu : Fits N U) : Fits N' U :=
  le_bot_iff.mp (((pdSystem U.D.B.dividedPowers).anti (Nat.succ_le_succ h)).trans hu.le)

private def stages : Stages (choices V) (a.len+1) where
  ok := Fits
  mono h hu := monoFits V h hu
  covers U := by
    obtain ⟨m,n,h⟩ := U.D.bounded
    refine ⟨max m.val n.val, le_bot_iff.mp (((pdSystem U.D.B.dividedPowers).anti
      (Nat.le_succ _)).trans ?_)⟩
    exact (factorial_smul_pdFiltration_eq_bot _ m.pos n.pos h).le
  obj N := origin V a N
  bounded N := origin_fits V a N
  labels N := unpack a (universalTuple V a N)
  lift N {_} h t := classify N h (bundle a t)
  recovers N {_} h t j := Subtype.ext (funext fun v =>
    classify_val N h (bundle a t) (j,v))
  natural N {_ _} h h' t f := classify_natural N h h' _ _ f (fun _ => rfl)


local notation "M" r:arg => column (sections V.R.ring) (choices V) r
local notation "K" => Functor.obj (cochains G) V
open ComposableArrows

/-- Evaluate on all tuples at once. This is the augmentation of the positive columns. -/
@[expose] def allEval (n : ℕ) : (K).X n →ₗ[B] (M (n+1)).X 0 where
  toFun x _ t := (bundle ⦋n⦌ t).eval.hom x.down
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => map_smul _ _ _

variable {V} in
theorem eval_along {a b : SimplexCategory} (θ : a ⟶ b)
    {U U' : Thickening V.R.ring} (t : Fin (a.len+1) → (choices V).obj U)
    (s : Fin (b.len+1) → (choices V).obj U') (f : U ⟶ U')
    (he : ∀ j, (choices V).map f (t j) = s (θ.toOrderHom j))
    (x : ((diagram G).obj V).obj a) :
    (bundle b s).eval.hom ((((diagram G).obj V).map θ).hom x) =
      ((sections V.R.ring).map f).hom ((bundle a t).eval.hom x) := by
  have h := Tuple.eval_natural (bundle a t) (bundle b s) (𝟙 V) θ
    (Thickening.Hom.functions f) f.pd
    (fun i => congrFun (congrArg Subtype.val (he i.1)) i.2)
  rw [(diagram G).map_id, NatTrans.id_app, Category.id_comp] at h
  exact ConcreteCategory.congr_hom h x

theorem eval_closed (n : ℕ) (x : (K).X n) : (M (n+1)).d 0 1 (allEval V n x) = 0 := by
  funext σ
  obtain ⟨U,U',f,rfl⟩ := mk₁_surjective σ
  funext t
  erw [Stages.d_zero (allEval V n x) f t]
  apply sub_eq_zero.mpr
  have h := eval_along (V := V) (𝟙 ⦋n⦌) t (fun i => (choices V).map f (t i)) f
    (fun _ => rfl) x.down
  rw [((diagram G).obj V).map_id] at h
  exact h


section
variable {R : Type*} [CommRing R] (H : System R)
private theorem ext_succ (x y : H.limit) (h : ∀ n, x.val (n+1) = y.val (n+1)) : x = y := by
  apply Subtype.ext
  funext i
  exact (H.compat x (Nat.le_succ i)).symm.trans
    ((congrArg (Ideal.Quotient.factor _) (h i)).trans (H.compat y (Nat.le_succ i)))

private theorem coherent (z : ∀ n, R ⧸ H.level (n+1))
    (hz : ∀ n, H.step (n+1) (z (n+1)) = z n) :
    ∃ x : H.limit, ∀ n, x.val (n+1) = z n := by
  let y : ∀ n, R ⧸ H.level n := fun n =>
    Nat.casesOn (motive := fun k => R ⧸ H.level k) n (H.step 0 (z 0)) z
  have hy : y ∈ H.limit := by
    unfold System.limit
    rw [TauCeti.mem_ringTowerLimit]
    rintro (_|n)
    · rfl
    · exact hz n
  exact ⟨⟨y, hy⟩, fun _ => rfl⟩

end

variable (n : ℕ)
local notation "U" => stages V ⦋n⦌
local notation "R" => ADIV.AllOrders.Presentation.pdLevels (chart V n)

private def atOrigin (x : (M (n+1)).X 0) (N : ℕ) :
    (chart V n).pdEnvelope.object ⧸ (R).level (N+1) :=
  x (mk₀ ((U).obj N)) ((U).labels N)

private theorem atOrigin_eval (x : (K).X n) (N : ℕ) :
    atOrigin V n (allEval V n x) N =
      (show (R).limit from (coord V ⦋n⦌).hom.hom x.down).val (N+1) :=
  evaluate V ⦋n⦌ N x.down

private theorem atOrigin_compat (x : (M (n+1)).X 0)
    (hx : (M (n+1)).d 0 1 x = 0) (N : ℕ) :
    (R).step (N+1) (atOrigin V n x (N+1)) = atOrigin V n x N := by
  let h := (U).mono (Nat.le_succ N) ((U).bounded N)
  let f := (U).lift (N+1) h ((U).labels N)
  have he := (U).eval_zero (N+1) x (fun σ _ => congrFun hx σ) h ((U).labels N)
  refine Eq.trans ?_ he.symm
  change (R).step (N+1) (atOrigin V n x (N+1)) =
    f.ring (atOrigin V n x (N+1))
  obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective (atOrigin V n x (N+1))
  erw [← hd]
  exact (classify_variable (V := V) (a := ⦋n⦌) (N+1) («M» := N) h d).symm

private theorem atOrigin_ext (x y : (M (n+1)).X 0)
    (hx : (M (n+1)).d 0 1 x = 0) (hy : (M (n+1)).d 0 1 y = 0)
    (he : ∀ N, atOrigin V n x N = atOrigin V n y N) : x = y := by
  funext σ
  obtain ⟨T, rfl⟩ := mk₀_surjective σ
  funext t
  obtain ⟨N, h⟩ := (U).covers T
  exact ((U).eval_zero N x (fun τ _ => congrFun hx τ) h t).trans
    ((congrArg ((sections V.R.ring).map ((U).lift N h t)).hom (he N)).trans
      ((U).eval_zero N y (fun τ _ => congrFun hy τ) h t).symm)

theorem eval_injective : Function.Injective (allEval V n) := by
  intro x y h
  apply ULift.ext
  apply (ConcreteCategory.bijective_of_isIso (coord V ⦋n⦌).hom).injective
  apply ext_succ (R)
  intro N
  exact (atOrigin_eval V n x N).symm.trans
    ((congrArg (fun z => atOrigin V n z N) h).trans (atOrigin_eval V n y N))

private theorem eval_exists (z : (R).limit) :
    ∃ x : (K).X n, ∀ N, atOrigin V n (allEval V n x) N = z.val (N+1) := by
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (coord V ⦋n⦌).hom).surjective z
  exact ⟨ULift.up x, fun N => (atOrigin_eval V n (ULift.up x) N).trans
    (congrArg (fun w : (R).limit => w.val (N+1)) hx)⟩

/-- The compatible systems of evaluations are the factorial completion. -/
theorem eval_exact (x : (M (n+1)).X 0) :
    (M (n+1)).d 0 1 x = 0 ↔ ∃ y, allEval V n y = x := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := coherent (R) (atOrigin V n x) (atOrigin_compat V n x hx)
    obtain ⟨y, hy⟩ := eval_exists V n z
    exact ⟨y, atOrigin_ext V n _ _ (eval_closed V n y) hx (fun N => (hy N).trans (hz N))⟩
  · rintro ⟨y, rfl⟩
    exact eval_closed V n y

/-- Positive degrees of every column indexed by nonempty tuples are exact. -/
theorem column_positive (q : ℕ) (x : (M (n+1)).X (q+1))
    (hx : (M (n+1)).d (q+1) (q+2) x = 0) : ∃ y, (M (n+1)).d q (q+1) y = x := by
  refine (U).positive ?_ q x hx
  intro N y
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective
    (show (chart V n).pdEnvelope.object ⧸ (R).level (N+1) from y)
  obtain ⟨w, hw⟩ := eval_exists V n ((R).of d)
  exact ⟨_, eval_closed V n w, (hw N).trans hd⟩

end Masullo.PartII.Chapter2.FactorialNerve
