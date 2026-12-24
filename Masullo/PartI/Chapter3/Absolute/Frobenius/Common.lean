module

public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
import Masullo.PartI.Chapter1.TaylorModel.DeRham.Naturality
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Fractions
public import Masullo.PartI.Chapter3.Absolute.Frobenius.Finite
import Masullo.PartI.Chapter3.Absolute.Frobenius.Adic
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-! Proposition I.3.5.2.2. Pass the operation on the p-factors through
the common diagram, then take the limit of the finite quotients. -/

noncomputable section
namespace Masullo.ADII.Scholze.PrimeAction

open CategoryTheory Limits Masullo.ADII.Affine
open scoped TensorProduct Simplicial
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "poly" => (Exists.intro _ (Nonempty.intro AlgEquiv.refl))
local notation "D(" A "," a ")" => (Functor.obj (common A) a : CommAlgCat Sh)
local notation "U(" A "," a "," i ")" => ToricPresentation.blocks (stage A i) (SimplexCategory.len a)
local notation "q(" B ")" => algebraMap Sh B (algebraMap S Sh Polynomial.X)

variable {T : Type} [CommRing T]

section Scalar

private theorem param_eq (B : CommAlgCat.{0} Sh) : parameter B = q(B) - 1 := by
  have hs : algebraMap S Sh h = algebraMap S Sh Polynomial.X - algebraMap S Sh 1 :=
    map_sub _ _ _
  rw [parameter, hs, map_one, map_sub, map_one]

private theorem nil_q {B : CommAlgCat.{0} Sh} {f g : B →+* T}
    (hh : IsNilpotent (f (parameter B))) (p : Nat.Primes) (he : g q(B) = f q(B) ^ p.val) :
    IsNilpotent (g (parameter B)) := by
  rw [param_eq, map_sub, map_one] at hh
  rw [param_eq, map_sub, map_one, he]
  obtain ⟨a, ha⟩ := sub_one_dvd_pow_sub_one (f q(B)) p.val
  rw [ha]
  exact (Commute.all _ _).isNilpotent_mul_right hh

private theorem comp_nil {B C : CommAlgCat.{0} Sh} (f : C →+* T)
    (hf : IsNilpotent (f (parameter C))) (g : B →ₐ[Sh] C) :
    IsNilpotent ((f.comp g.toRingHom) (parameter B)) := by
  change IsNilpotent (f (g (algebraMap Sh B (algebraMap S Sh h))))
  rw [g.commutes]
  exact hf

private theorem stage_action {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) (p : Nat.Primes) (f : coefficient U →+* T)
    (hp : IsNilpotent (p.val : T)) (hh : IsNilpotent (f (parameter (coefficient U)))) :
    ∃ g : coefficient U →+* T, IsNilpotent (g (parameter (coefficient U))) ∧
      ∀ x, g (includeAt U p x) = f (includeAt U p (action U.toAmbient U.J p x)) := by
  let i := includeAt U p
  let φ := action U.toAmbient U.J p
  let E := U.Ef U.J p
  let s := (algebraMap (MvPolynomial (Fin e) S) E).comp (algebraMap S _)
  have hq : (f.comp (i.comp φ)) (s Polynomial.X) = f q(coefficient U) ^ p.val := by
    have he : φ (s Polynomial.X) = s Polynomial.X ^ p.val := action_q _ _ _
    have hi : i (s Polynomial.X) = q(coefficient U) := includeAt_scalar U p _
    rw [RingHom.comp_apply, RingHom.comp_apply, he, map_pow, hi, map_pow]
  have hn : IsNilpotent ((f.comp (i.comp φ)) (s h)) := by
    have hk : s h = s Polynomial.X - s 1 := map_sub _ _ _
    rw [hk, map_one, map_sub, map_one, hq]
    rw [param_eq, map_sub, map_one] at hh
    obtain ⟨a, ha⟩ := sub_one_dvd_pow_sub_one (f q(coefficient U)) p.val
    rw [ha]
    exact (Commute.all _ _).isNilpotent_mul_right hh
  obtain ⟨g, hg⟩ := extendAt U p (f.comp (i.comp φ)) hp hn
  refine ⟨g, nil_q hh p ?_, hg⟩
  exact (congrArg g (includeAt_scalar U p Polynomial.X).symm).trans ((hg _).trans hq)

end Scalar

section Common

variable (A : SmoothZ) (a : SimplexCategory)

private def diagram := stages A ⋙ (evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj a

private def cone : Cocone (diagram A a) :=
  ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj a).mapCocone (colimit.cocone (stages A))

private def isColim : IsColimit (cone A a) :=
  isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj a)
    (colimit.isColimit (stages A))

private def leg (i : generatingSets A.obj) : coefficient U(A,a,i) →ₐ[Sh] D(A,a) :=
  ((colimit.ι (stages A) i).app a).hom

private theorem rep (x : D(A,a)) : ∃ i y, leg A a i y = x := by
  let := generatingSets_filtered A
  exact Concrete.isColimit_exists_rep _ (isColim A a) x

/-- Multiplication by p is injective modulo h on the common algebra. -/
public theorem cancel_common (p : Nat.Primes) (x y : D(A,a))
    (hx : (p.val : D(A,a)) * x = parameter D(A,a) * y) : parameter D(A,a) ∣ x := by
  let := generatingSets_filtered A
  obtain ⟨i, u, rfl⟩ := rep A a x
  obtain ⟨j, v, rfl⟩ := rep A a y
  have hrep : leg A a i (p.val * u) = leg A a j (parameter (coefficient U(A,a,j)) * v) := by
    rw [map_mul, map_natCast, map_mul, parameter, AlgHom.commutes]
    exact hx
  obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq (diagram A a)
    (isColim A a) (i := i) (j := j) _ _ hrep
  let F : coefficient U(A,a,i) →ₐ[Sh] coefficient U(A,a,k) := ((diagram A a).map f).hom
  let G : coefficient U(A,a,j) →ₐ[Sh] coefficient U(A,a,k) := ((diagram A a).map g).hom
  have he : F (p.val * u) = G (parameter (coefficient U(A,a,j)) * v) := hfg
  rw [map_mul, map_natCast, map_mul, parameter, AlgHom.commutes] at he
  obtain ⟨w, hw⟩ := cancel_mod U(A,a,k) p (F u) (G v) he
  have hleg : leg A a k (F u) = leg A a i u := ConcreteCategory.congr_hom ((cone A a).w f) u
  refine ⟨leg A a k w, ?_⟩
  rw [← hleg, hw, map_mul, parameter, AlgHom.commutes]
  rfl

private theorem glue {J : Type} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ CommAlgCat.{0} Sh} {c : Cocone D} (hc : IsColimit c)
    (g : ∀ i, D.obj i →+* T)
    (hg : ∀ i j (f : i ⟶ j), (g j).comp (D.map f).hom.toRingHom = g i) :
    ∃ k : c.pt →+* T, ∀ i x, k (c.ι.app i x) = g i x := by
  let F := forget₂ (CommAlgCat.{0} Sh) CommRingCat.{0}
  let s : Cocone (D ⋙ F) := {
    pt := CommRingCat.of T
    ι := {
      app := fun i => CommRingCat.ofHom (g i)
      naturality := fun i j f => by
        erw [Functor.const_obj_map, Category.comp_id]
        exact CommRingCat.hom_ext (hg i j f) } }
  let H := isColimitOfPreserves F hc
  exact ⟨(H.desc s).hom, fun i x => ConcreteCategory.congr_hom (H.fac s i) x⟩

variable (p : Nat.Primes)

private def insertAt (i : generatingSets A.obj) :=
  (leg A a i).toRingHom.comp (includeAt U(A,a,i) p)

private theorem stage_substitution {A B : SmoothZ} (f : A ⟶ B)
    (i : generatingSets A.obj) (j : generatingSets B.obj)
    (hw : ∀ x ∈ i.val, f.hom.hom x ∈ j.val) (a : SimplexCategory) :
    let U := U(A,a,i)
    let V := U(B,a,j)
    ∃ g : PresentationMap U.toAmbient U.J V.toAmbient V.J,
      ((stageMap f i j hw).app a).hom.toRingHom =
        U.localCompletedMap V.toPresentation poly poly g := by
  obtain ⟨g, _, hg⟩ := substitution_spec _ _ _ _ (labelMap_eval f i j hw) a
  exact ⟨g, hg⟩

private theorem finite_action (f : D(A,a) →+* T) (hp : IsNilpotent (p.val : T))
    (hh : IsNilpotent (f (parameter D(A,a)))) :
    ∃ g : D(A,a) →+* T, IsNilpotent (g (parameter D(A,a))) ∧
      ∀ i x, g (insertAt A a p i x) = f (insertAt A a p i (action _ _ p x)) := by
  let := generatingSets_filtered A
  choose g hn hg using fun i => stage_action U(A,a,i) p (f.comp (leg A a i).toRingHom)
    hp (comp_nil f hh (leg A a i))
  have hw (i j : generatingSets A.obj) (u : i ⟶ j) :
      (g j).comp ((diagram A a).map u).hom.toRingHom = g i := by
    symm
    apply ext_at U(A,a,i) p hp (hn i)
    intro x
    obtain ⟨v, hv⟩ := stage_substitution (𝟙 A) i j (fun _ hx => leOfHom u hx) a
    let k := ((diagram A a).map u).hom.toRingHom
    have hk (z) : k (includeAt U(A,a,i) p z) =
        includeAt U(A,a,j) p ⟨v.localized p z, v.maps_fraction p z⟩ :=
      (RingHom.congr_fun hv _).trans (includeAt_map _ _ _ v z)
    have hj (z) : leg A a j (k z) = leg A a i z := ConcreteCategory.congr_hom ((cone A a).w u) z
    change g i _ = g j (k _)
    rw [hg, hk, hg, action_map]
    exact congrArg f ((hj _).symm.trans (congrArg (leg A a j) (hk _)))
  obtain ⟨l, hl⟩ := glue (isColim A a) g hw
  let m : D(A,a) →+* T := l
  have hl' (i) (x) : m (leg A a i x) = g i x := hl i x
  refine ⟨m, ?_, fun i x => (hl' i _).trans (hg i x)⟩
  let i := Classical.choice (IsFiltered.nonempty (C := generatingSets A.obj))
  have he := hl' i (parameter (coefficient U(A,a,i)))
  rw [parameter, AlgHom.commutes] at he
  exact he.symm ▸ hn i

local notation "PC(" p "," B ")" => primeCompletion p B

private def inc (p : Nat.Primes) (B : CommAlgCat.{0} Sh) : B →+* PC(p,B) :=
  algebraMap B (AdicCompletion (primeIdeal p B) B)

private theorem inc_scalar (p : Nat.Primes) (B : CommAlgCat.{0} Sh) (s : Sh) :
    inc p B (algebraMap Sh B s) = algebraMap Sh PC(p,B) s :=
  (IsScalarTower.algebraMap_apply Sh B (AdicCompletion (primeIdeal p B) B) s).symm

private theorem inc_map {B C : CommAlgCat.{0} Sh} (p : Nat.Primes) (f : B →ₐ[Sh] C) (x : B) :
    primeCompletionMap p f (inc p B x) = inc p C (f x) := AdicCompletion.mapₐ_of _ _ x

private def gen (i : generatingSets A.obj) :=
  (inc p D(A,a)).comp (insertAt A a p i)

private theorem gen_scalar (i : generatingSets A.obj) (s : S) :
    let U := U(A,a,i)
    gen A a p i (algebraMap (MvPolynomial (Fin ((a.len+1)*i.val.card)) S) (U.Ef U.J p) (algebraMap S _ s)) =
      algebraMap Sh PC(p,D(A,a)) (algebraMap S Sh s) := by
  change inc p D(A,a) (leg A a i (includeAt U(A,a,i) p _)) = _
  rw [includeAt_scalar, AlgHom.commutes, inc_scalar]

private theorem gen_ext {f g : PC(p,D(A,a)) →+* T}
    (hp : IsNilpotent (p.val : T)) (hh : IsNilpotent (f (parameter PC(p,D(A,a)))))
    (he : ∀ i x, f (gen A a p i x) = g (gen A a p i x)) : f = g := by
  let B := D(A,a)
  have hh' : IsNilpotent ((f.comp (inc p B)) (parameter B)) := by
    rw [RingHom.comp_apply, parameter, inc_scalar]
    exact hh
  obtain ⟨n, hn⟩ := kills_power p _ _ hp hh'
  have hfg : (primeIdeal p B).FG := Submodule.fg_span (Set.toFinite _)
  apply ext_quotient (primeIdeal p B) hfg f g hn
  intro b
  obtain ⟨i, x, rfl⟩ := rep A a b
  exact RingHom.congr_fun (ext_at U(A,a,i) p
    (g := (g.comp (inc p B)).comp (leg A a i).toRingHom)
    hp (comp_nil (f.comp (inc p B)) hh' (leg A a i)) (he i)) x

private def proj (p : Nat.Primes) (B : CommAlgCat.{0} Sh) (n : ℕ) :
    PC(p,B) →+* B ⧸ primeIdeal p B ^ n :=
  (AdicCompletion.evalₐ (primeIdeal p B) n).toRingHom

private theorem proj_inc (p : Nat.Primes) (B : CommAlgCat.{0} Sh) (n : ℕ) (x : B) :
    proj p B n (inc p B x) = Ideal.Quotient.mk _ x := rfl

private theorem nil_residue (p : Nat.Primes) (B : CommAlgCat.{0} Sh) (n : ℕ) :
    IsNilpotent (p.val : B ⧸ primeIdeal p B ^ n) ∧
      IsNilpotent (proj p B n (parameter PC(p,B))) := by
  let I := primeIdeal p B
  have hn (x : B) (hx : x ∈ I) : IsNilpotent (Ideal.Quotient.mk (I ^ n) x) := by
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)
  have hp := hn p.val (Ideal.subset_span (Set.mem_insert _ _))
  rw [map_natCast] at hp
  refine ⟨hp, ?_⟩
  rw [parameter, ← inc_scalar, proj_inc]
  exact hn (parameter B) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem finite_end (n : ℕ) :
    ∃ g : PC(p,D(A,a)) →+* (D(A,a) ⧸ primeIdeal p D(A,a) ^ n),
      IsNilpotent (g (parameter PC(p,D(A,a)))) ∧
      ∀ i x, g (gen A a p i x) = proj p D(A,a) n (gen A a p i (action _ _ p x)) := by
  let B := D(A,a)
  obtain ⟨hp, hh⟩ := nil_residue p B n
  have hπ : IsNilpotent (((proj p B n).comp (inc p B)) (parameter B)) := by
    rw [RingHom.comp_apply, parameter, inc_scalar]
    exact hh
  obtain ⟨g, hg, he⟩ := finite_action A a p _ hp hπ
  obtain ⟨m, hm⟩ := kills_power p _ _ hp hg
  obtain ⟨k, hk⟩ := extend_quotient (primeIdeal p B) g hm
  have ht : k (parameter PC(p,B)) = g (parameter B) := by
    rw [parameter, ← inc_scalar]
    exact hk _
  exact ⟨k, ht.symm ▸ hg, fun i x => (hk _).trans (he i x)⟩

private theorem exists_operation :
    ∃ φ : PC(p,D(A,a)) →+* PC(p,D(A,a)),
      ∀ i x, φ (gen A a p i x) = gen A a p i (action _ _ p x) := by
  let B := D(A,a)
  let I := primeIdeal p B
  choose g hn hg using finite_end A a p
  have hc {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow I h).comp (g n) = g m := by
    refine gen_ext A a p (nil_residue p B m).1 ((hn n).map (Ideal.Quotient.factorPow I h)) (fun i x => ?_)
    rw [RingHom.comp_apply, hg, hg]
    exact AdicCompletion.factor_evalₐTC h _
  refine ⟨AdicCompletion.liftRingHom I g hc, fun i x => AdicCompletion.ext_evalₐ fun n => ?_⟩
  exact (AdicCompletion.evalₐ_liftRingHom I g hc n _).trans (hg n i x)

/-- Paper: Proposition I.3.5.2.2, p. 101. The limit of the compatible Frobenius
operations on the finite quotients in one simplex degree. -/
public def operation : PC(p,D(A,a)) →+* PC(p,D(A,a)) :=
  (exists_operation A a p).choose

private theorem op_gen (i : generatingSets A.obj) (x) :
    operation A a p (gen A a p i x) = gen A a p i (action _ _ p x) :=
  (exists_operation A a p).choose_spec i x

/-- Paper: Proposition I.3.5.2.2, p. 101. On the canonical image of the
p-factor of each generating stage, the completed operation is the toric
Frobenius. This formula holds before passing to cohomology. -/
public theorem operation_on_stage (i : generatingSets A.obj) (x : U(A,a,i).Ef U(A,a,i).J p) :
    let toStage := fun y => algebraMap D(A,a) (AdicCompletion (primeIdeal p D(A,a)) D(A,a))
      (((colimit.ι (stages A) i).app a) (includeAt U(A,a,i) p y))
    operation A a p (toStage x) = toStage (action _ _ p x) := by
  exact op_gen A a p i x

private theorem op_q : operation A a p q(PC(p,D(A,a))) = q(PC(p,D(A,a))) ^ p.val := by
  let := generatingSets_filtered A
  let i := Classical.choice (IsFiltered.nonempty (C := generatingSets A.obj))
  rw [← gen_scalar A a p i Polynomial.X, op_gen]
  exact (congrArg (gen A a p i) (action_q _ _ _)).trans (map_pow _ _ _)

private theorem op_nil (n : ℕ) :
    IsNilpotent (((proj p D(A,a) n).comp (operation A a p)) (parameter PC(p,D(A,a)))) := by
  apply nil_q (nil_residue p D(A,a) n).2 p
  rw [RingHom.comp_apply, op_q, map_pow]

private theorem scalar_ext {f g : Sh →+* T}
    (hn : IsNilpotent (f (algebraMap S Sh h)))
    (he : f (algebraMap S Sh Polynomial.X) = g (algebraMap S Sh Polynomial.X)) : f = g := by
  obtain ⟨n, hn⟩ := hn
  have hk : Ideal.span {h} ^ n ≤ RingHom.ker (f.comp (algebraMap S Sh)) := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
      RingHom.comp_apply, map_pow, map_pow, hn]
  refine ext_quotient _ (Submodule.fg_span_singleton _) _ _ hk (fun s => ?_)
  have e : f.comp (algebraMap S Sh) = g.comp (algebraMap S Sh) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · exact he
  exact RingHom.congr_fun e s

/-- Paper: Proposition I.3.5.2.2, p. 101. The action is semilinear for the unique
continuous substitution taking q to its p-th power. -/
public theorem operation_base (σ : Sh →+* Sh)
    (hσ : σ (algebraMap S Sh Polynomial.X) = (algebraMap S Sh Polynomial.X) ^ p.val)
    (s : Sh) : operation A a p (algebraMap Sh _ s) = algebraMap Sh _ (σ s) := by
  let B := PC(p,D(A,a))
  let i := algebraMap Sh B
  apply AdicCompletion.ext_evalₐ
  intro n
  let π := proj p D(A,a) n
  let f := (π.comp (operation A a p)).comp i
  let g := π.comp (i.comp σ)
  have he : f (algebraMap S Sh Polynomial.X) = g (algebraMap S Sh Polynomial.X) := by
    change π (operation A a p q(B)) = π (i (σ (algebraMap S Sh Polynomial.X)))
    rw [op_q, hσ, map_pow i]
  exact RingHom.congr_fun (scalar_ext (f := f) (g := g) (op_nil A a p n) he) s

private theorem congr_approx {B : CommAlgCat.{0} Sh} (f : PC(p,B) →+* T)
    (hp : IsNilpotent (p.val : T)) (hh : IsNilpotent (f (parameter PC(p,B)))) :
    ∃ n, ∀ x y, x - y ∈ (primeIdeal p B ^ n).map (inc p B) → f x = f y := by
  have h₀ : IsNilpotent ((f.comp (inc p B)) (parameter B)) := by
    rw [RingHom.comp_apply, parameter, inc_scalar]
    exact hh
  obtain ⟨n, hn⟩ := kills_power p _ _ hp h₀
  have hle : (primeIdeal p B ^ n).map (inc p B) ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr hn
  exact ⟨n, fun x y hxy => sub_eq_zero.mp ((map_sub f _ _).symm.trans (RingHom.mem_ker.mp (hle hxy)))⟩

private theorem approx_gen (x : PC(p,D(A,a))) (n : ℕ) :
    ∃ i y, x - gen A a p i y ∈ (primeIdeal p D(A,a) ^ n).map (inc p D(A,a)) := by
  let B := D(A,a)
  let I := primeIdeal p B
  obtain ⟨b, hb⟩ := approx I (Submodule.fg_span (Set.toFinite _)) x n
  obtain ⟨i, u, rfl⟩ := rep A a b
  obtain ⟨y, hy⟩ := represent_pow U(A,a,i) p n u
  have hm : leg A a i u - insertAt A a p i y ∈ I ^ n := by
    have hs := Ideal.mem_map_of_mem (leg A a i) hy
    rw [Ideal.map_pow, primeIdeal, parameter, Ideal.map_span, Set.image_insert_eq,
      Set.image_singleton, map_natCast, AlgHom.commutes, map_sub] at hs
    exact hs
  refine ⟨i, y, ?_⟩
  have hs := Ideal.mem_map_of_mem (inc p B) hm
  rw [map_sub] at hs
  change x - inc p B (leg A a i u) ∈ (I ^ n).map (inc p B) at hb
  have hw := Ideal.add_mem _ hb hs
  rw [sub_add_sub_cancel] at hw
  exact hw

private theorem finite_lift (x : PC(p,D(A,a))) (n : ℕ) :
    ∃ b : D(A,a), proj p D(A,a) n (operation A a p x - x ^ p.val) =
      Ideal.Quotient.mk _ (p.val * b) := by
  let B := D(A,a)
  let π := proj p B n
  let φ := operation A a p
  obtain ⟨hp, hh⟩ := nil_residue p B n
  obtain ⟨k, hk⟩ := congr_approx p π hp hh
  obtain ⟨m, hm⟩ := congr_approx p (π.comp φ) hp (op_nil A a p n)
  obtain ⟨i, y, hy⟩ := approx_gen A a p x (k+m)
  have h₁ : π x = π (gen A a p i y) :=
    hk _ _ (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_add_right k m)) hy)
  have h₂ : π (φ x) = π (φ (gen A a p i y)) :=
    hm _ _ (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_add_left m k)) hy)
  obtain ⟨z, hz⟩ := action_sub p y
  refine ⟨insertAt A a p i z, ?_⟩
  change π (φ x - x ^ p.val) = _
  rw [map_sub, map_pow, h₁, h₂, ← map_pow, ← map_sub, op_gen, ← map_pow, ← map_sub,
    hz, map_mul, map_natCast, map_mul, map_natCast, map_mul, map_natCast]
  rfl

/-- The parameter is regular on the common algebra in every simplex. -/
public theorem common_regular : Function.Injective (parameter D(A,a) * ·) := by
  intro x y hxy
  cases a with
  | mk n =>
    apply common_h_regular A n
    dsimp only
    rw [Algebra.smul_def, Algebra.smul_def]
    exact hxy

/-- Paper: Proposition I.3.5.2.2, p. 101. The p-factor congruence passes to the
limit because multiplication by p can be cancelled with controlled precision. -/
public theorem operation_lift (x : PC(p,D(A,a))) :
    operation A a p x - x ^ p.val ∈ Ideal.span {(p.val : PC(p,D(A,a)))} := by
  have he : (p.val : PC(p,D(A,a))) = inc p D(A,a) p.val := (map_natCast _ _).symm
  rw [Ideal.mem_span_singleton, he]
  exact closed_multiple _ _ (common_regular A a) (cancel_common A a p) _ rfl _
    (finite_lift A a p x)

private theorem operation_map {B : SmoothZ} {b : SimplexCategory}
    (f : D(A,a) →ₐ[Sh] D(B,b))
    (hf : ∀ i : generatingSets A.obj, ∃ j : generatingSets B.obj,
      let U := U(A,a,i)
      let V := U(B,b,j)
      ∃ g : PresentationMap U.toAmbient U.J V.toAmbient V.J, ∀ x,
        f (leg A a i x) = leg B b j (U.localCompletedMap V.toPresentation poly poly g x))
    (x : PC(p,D(A,a))) :
    operation B b p (primeCompletionMap p f x) =
      primeCompletionMap p f (operation A a p x) := by
  let F := primeCompletionMap p f
  have gens (i : generatingSets A.obj) (z) :
      operation B b p (F (gen A a p i z)) = F (operation A a p (gen A a p i z)) := by
    obtain ⟨j, g, hg⟩ := hf i
    have hm (y) : F (gen A a p i y) =
        gen B b p j ⟨g.localized p y, g.maps_fraction p y⟩ := by
      change primeCompletionMap p f (inc p _ (leg A a i (includeAt U(A,a,i) p y))) = _
      rw [inc_map, hg, includeAt_map]
      rfl
    rw [hm, op_gen, op_gen, hm, action_map]
  apply AdicCompletion.ext_evalₐ
  intro n
  let π := proj p D(B,b) n
  have he : (π.comp (operation B b p)).comp F.toRingHom =
      (π.comp F.toRingHom).comp (operation A a p) :=
    gen_ext A a p (nil_residue p D(B,b) n).1 (comp_nil _ (op_nil B b p n) F)
      (fun i y => congrArg π (gens i y))
  exact RingHom.congr_fun he x

/-- Paper: Proposition I.3.5.2.2, p. 101. Every simplex operator intertwines
the action, including all block duplications and identifications. -/
public theorem operation_simplex {b : SimplexCategory} (f : a ⟶ b)
    (x : PC(p,D(A,a))) :
    operation A b p (primeCompletionMap p ((common A).map f).hom x) =
      primeCompletionMap p ((common A).map f).hom (operation A a p x) := by
  refine operation_map A a p _ (fun i => ?_) x
  let U := stage A i
  let g := ((U.blocks a.len).exists_rename (U.blocks b.len)
    (ToricPresentation.blockIndex f.toOrderHom) (U.blockIndex_eval f.toOrderHom)).choose
  exact ⟨i, g, fun z => ConcreteCategory.congr_hom ((colimit.ι (stages A) i).naturality f).symm z⟩

/-- Paper: Proposition I.3.5.2.2, p. 101. Naturality in a smooth integral algebra,
using any enlargement that contains the image labels. -/
public theorem operation_natural {B : SmoothZ} (f : A ⟶ B) (x : PC(p,D(A,a))) :
    operation B a p (primeCompletionMap p ((commonMap f).app a).hom x) =
      primeCompletionMap p ((commonMap f).app a).hom (operation A a p x) := by
  refine operation_map A a p _ (fun i => ?_) x
  obtain ⟨j, hj⟩ := exists_targetStage f i
  obtain ⟨g, hg⟩ := stage_substitution f i j hj a
  refine ⟨j, g, fun z => ?_⟩
  have e := NatTrans.congr_app (ι_commonMap f i j hj) a
  exact (ConcreteCategory.congr_hom e z).trans
    (congrArg (leg B a j) (RingHom.congr_fun hg z))

end Common
end Masullo.ADII.Scholze.PrimeAction
