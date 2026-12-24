module

public import Masullo.PartI.Chapter3.CompletedCrystals.StratificationLimit
import Masullo.PartI.Chapter3.CompletedCrystals.CrystalListEvaluation_Reduction_Imports

/-! # Simultaneous reduction on a tower

The comparison with list substitutions needs *one* family of generators,
natural in both the simplex and the precision. The public `stratLimit_bc`
gives an isomorphism separately for each precision. Here we use the
split-presentation argument of `StratificationLimit` (its private tower
lemmas) to prove the equivalence for **any specified** extension along
the cone projections. The same base-change calculus will be used to
compare different towers and to glue across labels.
-/

noncomputable section
namespace Masullo.Complete.Crystals.ListDescent
open CategoryTheory Limits Opposite ModuleCat Masullo.ADII.Site Masullo.ADII.Site.Lifting
open scoped TensorProduct
local notation "J" => ℕ+ᵒᵖ


section BaseChange

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} S} {P : ModuleCat.{0} T}
    {p : R →+* S} {a : M → N}

@[expose] public def Base (p : R →+* S) (a : M → N) : Prop :=
  ∃ e : (extendScalars p).obj M ≅ N, ∀ x, e.hom (gen p x) = a x

private theorem adj (u : M ⟶ (restrictScalars p).obj N) (x : M) :
    ((extendRestrictScalarsAdj p).homEquiv _ _).symm u (gen p x) = u x :=
  congrArg (fun g => g x) (((extendRestrictScalarsAdj p).homEquiv M N).apply_symm_apply u)

public theorem base_iff (p : R →+* S) (u : M ⟶ (restrictScalars p).obj N) :
    Base p (fun x => u x : M → N) ↔
      IsIso (((extendRestrictScalarsAdj p).homEquiv _ _).symm u) := by
  constructor
  · rintro ⟨e, he⟩
    have h : ((extendRestrictScalarsAdj p).homEquiv _ _).symm u = e.hom :=
      ExtendScalars.hom_ext fun x => (adj u x).trans (he x).symm
    rw [h]
    infer_instance
  · intro h
    exact ⟨asIso _, adj u⟩

private def Base.semi (ha : Base p a) : M →ₛₗ[p] N where
  toFun := a
  map_add' x y := by
    let v := (extendRestrictScalarsAdj p).homEquiv M N ha.choose.hom
    have hv (z) : v z = a z := ha.choose_spec z
    rw [← hv, ← hv, ← hv]
    exact v.hom.map_add _ _
  map_smul' r x := by
    let v := (extendRestrictScalarsAdj p).homEquiv M N ha.choose.hom
    have hv (z) : v z = a z := ha.choose_spec z
    rw [← hv, ← hv]
    exact v.hom.map_smul _ _

private theorem Base.induction (ha : Base p a) (Q : N → Prop)
    (add : ∀ x y, Q x → Q y → Q (x+y)) (mul : ∀ b : S, ∀ x : M, Q (b • a x))
    (y : N) : Q y := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨z, rfl⟩ := e.toLinearEquiv.surjective y
  let := p.toAlgebra
  change Q (e.hom z)
  change TensorProduct R S M at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact (congrArg Q (e.hom.hom.map_add x y)).mpr (add _ _ hx hy)
  | tmul b x =>
    have h : b • gen p x = (b ⊗ₜ[R] x : TensorProduct R S M) := by
      rw [gen, extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' b (1 : S) x).trans (by rw [smul_eq_mul, mul_one])
    rw [← h, map_smul, he]
    exact mul _ _

private theorem Base.onto (ha : Base p a) (hp : Function.Surjective p) :
    Function.Surjective a := by
  apply ha.induction (fun y => ∃ x, a x = y)
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x+y, ha.semi.map_add x y⟩
  · intro b x
    obtain ⟨c, rfl⟩ := hp b
    exact ⟨c • x, ha.semi.map_smulₛₗ c x⟩

private theorem Base.dual (ha : Base p a) (s : M →ₗ[R] R) :
    ∃ l : N →ₗ[S] S, ∀ x, l (a x) = p (s x) := by
  obtain ⟨e, he⟩ := ha
  let b : M ⟶ (restrictScalars p).obj (ModuleCat.of S S) :=
    ofHom (X := M) (Y := (restrictScalars p).obj (ModuleCat.of S S)) {
      toFun x := p (s x)
      map_add' x y := by rw [map_add, map_add]; rfl
      map_smul' r x := by rw [map_smul, smul_eq_mul, map_mul]; rfl }
  let l := ((extendRestrictScalarsAdj p).homEquiv _ _).symm b
  refine ⟨(e.inv ≫ l).hom, fun x => ?_⟩
  rw [← he]
  exact (congrArg (fun g => g (gen p x)) (e.hom_inv_id_assoc l)).trans (adj b x)

public theorem Base.comp {s : S →+* T} {q : R →+* T} {b : N → P}
    (ha : Base p a) (hb : Base s b) (h : s.comp p = q) :
    Base q (fun x => b (a x)) := by
  subst q
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨(extendScalarsComp p s).app M ≪≫ (extendScalars s).mapIso e ≪≫ d, fun x => ?_⟩
  have m (y) : (extendScalars s).map e.hom (gen s y) = gen s (e.hom y) :=
    congrArg (fun g => g y) ((extendRestrictScalarsAdj s).unit.naturality e.hom).symm
  have w : ((extendScalarsComp p s).app M).hom (gen (s.comp p) x) = gen s (gen p x) :=
    extendScalarsComp_hom_app_one_tmul p s M x
  simp only [Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, w, m, he, hd]

end BaseChange

section Splittings
variable {R S : Type} [CommRing R] [CommRing S]
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} S}
    {p : R →+* S} {a : M → N} {d : ℕ}

private structure Frame (M : ModuleCat.{0} R) (d : ℕ) where
  v : Fin d → M
  s : M →ₗ[R] (Fin d → R)
  split (x : M) : ∑ i, s x i • v i = x

private theorem frame (M : ModuleCat.{0} R) (h : Module.Finite R M ∧ Module.Projective R M) :
    ∃ d, Nonempty (Frame M d) := by
  obtain ⟨_, _⟩ := h
  obtain ⟨d, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  rw [← Fintype.range_linearCombination] at hv
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective _ hv
  exact ⟨d, ⟨v, s, fun x => LinearMap.congr_fun hs x⟩⟩

private theorem Frame.finite (F : Frame M d) : Module.Finite R M ∧ Module.Projective R M := by
  let q := Fintype.linearCombination R F.v
  exact ⟨Module.Finite.of_surjective q (fun x => ⟨F.s x, F.split x⟩),
    Module.Projective.of_split F.s q (LinearMap.ext F.split)⟩

private def Frame.Compatible (p : R →+* S) (a : M → N) (F : Frame M d) (G : Frame N d) : Prop :=
  (∀ i, a (F.v i) = G.v i) ∧ ∀ x i, p (F.s x i) = G.s (a x) i

/-- In a split presentation, the entries of the error lie in the kernel.
They generate a nilpotent ideal, and the entries of each power of the error
belong to the corresponding power of this ideal. -/
private theorem nil_error (ha : Base p a) (hn : ∀ x, p x = 0 → IsNilpotent x)
    (h : Module.Finite R M ∧ Module.Projective R M)
    (b : Module.End R M) (hb : ∀ x, a (b x) = 0) : IsNilpotent b := by
  obtain ⟨k, ⟨F⟩⟩ := frame M h
  let c (ij : Fin k × Fin k) := F.s (b (F.v ij.1)) ij.2
  let I := Ideal.span (Set.range c)
  have hi : I.FG := Submodule.fg_span (Set.finite_range c)
  have hi' : I ≤ nilradical R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨l, hl⟩ := ha.dual ((LinearMap.proj j).comp F.s)
    apply hn
    exact (hl (b (F.v i))).symm.trans (by rw [hb, map_zero])
  obtain ⟨n, hn' : I ^ n = ⊥⟩ := hi.isNilpotent_iff_le_nilradical.mpr hi'
  have pow_mem (x : M) (m : ℕ) (j : Fin k) : F.s ((b ^ m) x) j ∈ I ^ m := by
    induction m generalizing j with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ m ih =>
      rw [pow_succ' b, mul_apply_eq_comp, ← F.split ((b ^ m) x), map_sum, map_sum,
        Finset.sum_apply, pow_succ]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (ih i) (Ideal.subset_span ⟨(i, j), rfl⟩)
  refine ⟨n, LinearMap.ext fun x => (F.split _).symm.trans (Finset.sum_eq_zero fun i _ => ?_)⟩
  have hz := pow_mem x n i
  rw [hn', Submodule.mem_bot] at hz
  rw [hz, zero_smul]

private theorem cubic {A : Type} [Ring A] (b : A) (n : ℕ) (h : b ^ (n+2) = 0) :
    (1 - (1-b) * (1+b-2*b^2)) ^ (n+1) = 0 := by
  have eq : 1 - (1-b) * (1+b-2*b^2) = b^2 * (3-2*b) := by noncomm_ring
  have hc : Commute b (3-2*b) :=
    (Commute.ofNat_right b 3).sub_right ((Commute.ofNat_right b 2).mul_right (.refl b))
  rw [eq, (hc.pow_left 2).mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : n+2 ≤ 2*(n+1)) h,
    zero_mul]

private theorem vanish (ha : Base p a) (G : Frame N d) (v : Fin d → M)
    (hv : ∀ i, a (v i) = G.v i) (s : M →ₗ[R] (Fin d → R))
    (hs : ∀ x i, p (s x i) = G.s (a x) i)
    (x : M) : a ((1 - (Fintype.linearCombination R v).comp s : Module.End R M) x) = 0 := by
  let q := Fintype.linearCombination R v
  change ha.semi (x - q (s x)) = 0
  rw [map_sub, sub_eq_zero, Fintype.linearCombination_apply, map_sum]
  refine (G.split (a x)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smulₛₗ, hs]
  exact congrArg (_ • ·) (hv i).symm

/-- The new section is the old one precomposed with `3t - 2t²` for `t = q ∘ s`.
Thus the free endomorphism `e = s ∘ q` undergoes the cubic correction
`3e² - 2e³`. The new error is a multiple of the square of the old error. -/
private theorem correct (ha : Base p a) (G : Frame N d) (v : Fin d → M)
    (hv : ∀ i, a (v i) = G.v i) (s : M →ₗ[R] (Fin d → R))
    (hs : ∀ x i, p (s x i) = G.s (a x) i)
    (n : ℕ) (h : (1 - (Fintype.linearCombination R v).comp s : Module.End R M) ^ (n+1) = 0) :
    ∃ F : Frame M d, F.Compatible p a G := by
  induction n generalizing s with
  | zero =>
    rw [pow_one, sub_eq_zero] at h
    exact ⟨⟨v, s, fun x => LinearMap.congr_fun h.symm x⟩, hv, hs⟩
  | succ n ih =>
    let q := Fintype.linearCombination R v
    let b : Module.End R M := 1 - q.comp s
    have hb : ∀ x, a (b x) = 0 := vanish ha G v hv s hs
    let t : Module.End R M := q.comp s
    let g : Module.End R M := 3 * t - 2 * t ^ 2
    have eg : g = 1 + b - 2 * b ^ 2 := by
      change 3 * t - 2 * t ^ 2 = 1 + (1 - t) - 2 * (1 - t) ^ 2
      noncomm_ring
    have hg (x : M) : a (g x) = a x := by
      rw [eg, two_mul, pow_two]
      change ha.semi (x + b x - (b (b x) + b (b x))) = ha.semi x
      rw [map_sub, map_add, map_add, show ∀ z, ha.semi (b z) = 0 from hb,
        add_zero, show ha.semi (b (b x)) = 0 from hb _, add_zero, sub_zero]
    refine ih (s.comp g) (fun x i => (hs _ i).trans (congrArg (fun y => G.s y i) (hg x))) ?_
    rw [eg]
    have hc := cubic b n h
    rw [show 1 - b = q.comp s from sub_sub_cancel _ _] at hc
    exact hc

private theorem liftFrame (ha : Base p a) (hp : Function.Surjective p)
    (hn : ∀ x, p x = 0 → IsNilpotent x) (h : Module.Finite R M ∧ Module.Projective R M)
    (G : Frame N d) : ∃ F : Frame M d, F.Compatible p a G := by
  choose v hv using fun i => ha.onto hp (G.v i)
  let := Module.compHom S p
  let u : R →ₗ[R] S := { toFun := p, map_add' := p.map_add, map_smul' := p.map_mul }
  have := h.2
  have lift (i : Fin d) : ∃ l : M →ₗ[R] R, ∀ x, p (l x) = G.s (a x) i := by
    let g : M →ₗ[R] S := {
      toFun x := G.s (ha.semi x) i
      map_add' x y := by rw [map_add, map_add, Pi.add_apply]
      map_smul' r x := by rw [map_smulₛₗ, map_smul, Pi.smul_apply]; rfl }
    obtain ⟨l, hl⟩ := Module.projective_lifting_property u g hp
    exact ⟨l, fun x => LinearMap.congr_fun hl x⟩
  choose l hl using lift
  let s := LinearMap.pi l
  have hs (x : M) (i) : p (s x i) = G.s (a x) i := hl i x
  obtain ⟨n, hb⟩ := nil_error ha hn h _ (vanish ha G v hv s hs)
  exact correct ha G v hv s hs n (pow_eq_zero_of_le n.le_succ hb)

private theorem Frame.Compatible.base (u : M →ₛₗ[p] N) (F : Frame M d) (G : Frame N d)
    (h : F.Compatible p u G) : Base p (fun x => u x) := by
  let g : M ⟶ (restrictScalars p).obj N := ofHom (X := M) (Y := (restrictScalars p).obj N)
    { toFun := u, map_add' := u.map_add, map_smul' := u.map_smulₛₗ }
  let f := ((extendRestrictScalarsAdj p).homEquiv M N).symm g
  have hf (x : M) : f (gen p x) = u x := adj g x
  let l := (Fintype.linearCombination S (fun j => gen p (F.v j))).comp G.s
  let i := ofHom (X := N) (Y := (extendScalars p).obj M) l
  refine ⟨⟨f, i, ?_, ?_⟩, hf⟩
  · apply ExtendScalars.hom_ext
    intro x
    change l (f (gen p x)) = gen p x
    rw [hf, LinearMap.comp_apply, Fintype.linearCombination_apply]
    let z : M →ₛₗ[p] (extendScalars p).obj M :=
      (show Base p (gen p (M := M)) from ⟨Iso.refl _, fun _ => rfl⟩).semi
    refine Eq.trans ?_ (congrArg z (F.split x))
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smulₛₗ, h.2]; rfl
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun y => ?_
    change f.hom (l y) = y
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (G.split y)
    rw [map_smul]
    exact congrArg (_ • ·) ((hf _).trans (h.1 j))

end Splittings

section SingleRing

private structure Scalars where
  A : CommRingCat.{0}
  R : ℕ+ → CommRingCat.{0}
  p (n) : A →+* R n
  r (n) : R (n+1) →+* R n
  comm (n) (x) : r n (p (n+1) x) = p n x
  glue (z : ∀ n, R n) (hz : ∀ n, r n (z (n+1)) = z n) : ∃! x, ∀ n, p n x = z n

private theorem Scalars.ext (D : Scalars) {x y : D.A} (h : ∀ n, D.p n x = D.p n y) : x = y :=
  (D.glue (fun n => D.p n y) (fun n => D.comm n y)).unique h (fun _ => rfl)

/-- The object and its specified reductions in the single-ring comparison. -/
private structure Lift (D : Scalars) (N : ∀ n, ModuleCat.{0} (D.R n))
    (t : ∀ n, N (n+1) → N n) where
  M : ModuleCat.{0} D.A
  fin : Module.Finite D.A M ∧ Module.Projective D.A M
  ev (n) : M → N n
  base (n) : Base (D.p n) (ev n)
  comm (n) (x) : t n (ev (n+1) x) = ev n x

private theorem frames (D : Scalars) (N : ∀ n, ModuleCat.{0} (D.R n))
    (t : ∀ n, N (n+1) → N n)
    (hs : ∀ n, Function.Surjective (D.r n))
    (hn : ∀ n x, D.r n x = 0 → IsNilpotent x)
    (hf : ∀ n, Module.Finite (D.R n) (N n) ∧ Module.Projective (D.R n) (N n))
    (ht : ∀ n, Base (D.r n) (t n)) :
    ∃ d, ∃ F : ∀ n, Frame (N n) d,
      ∀ n, Frame.Compatible (D.r n) (t n) (F (n+1)) (F n) := by
  obtain ⟨d, ⟨G⟩⟩ := frame _ (hf 1)
  let next (n : ℕ+) (H : Frame (N n) d) :=
    (liftFrame (ht n) (hs n) (hn n) (hf (n+1)) H).choose
  let F (n : ℕ+) := PNat.recOn (p := fun m => Frame (N m) d) n G next
  refine ⟨d, F, fun n => ?_⟩
  dsimp only [F]
  rw [PNat.recOn_succ]
  exact (liftFrame (ht n) (hs n) (hn n) (hf (n+1)) (F n)).choose_spec

private def seqModule (D : Scalars) (N : ∀ n, ModuleCat.{0} (D.R n))
    (t : ∀ n, N (n+1) → N n) (ht : ∀ n, Base (D.r n) (t n)) :
    Submodule D.A (∀ n, (restrictScalars (D.p n)).obj (N n)) where
  carrier := {x | ∀ n, t n (x (n+1)) = x n}
  zero_mem' n := (ht n).semi.map_zero
  add_mem' {x y} hx hy n := ((ht n).semi.map_add _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  smul_mem' a x hx n := by
    exact ((ht n).semi.map_smulₛₗ (D.p (n+1) a) (x (n+1))).trans
      (congrArg₂ (fun (b : D.R n) (y : N n) => b • y) (D.comm n a) (hx n))

private theorem limitFrame (D : Scalars) (N : ∀ n, ModuleCat.{0} (D.R n))
    (M : ModuleCat.{0} D.A) (ev : ∀ n, M →ₛₗ[D.p n] N n)
    (sep : ∀ x y, (∀ n, ev n x = ev n y) → x = y)
    {d} (F : ∀ n, Frame (N n) d) (v : Fin d → M)
    (hv : ∀ n i, ev n (v i) = (F n).v i)
    (hc : ∀ n x i, D.r n ((F (n+1)).s (ev (n+1) x) i) = (F n).s (ev n x) i) :
    ∃ H : Frame M d, ∀ n, H.Compatible (D.p n) (ev n) (F n) := by
  choose c h using fun x i => (D.glue (fun n => (F n).s (ev n x) i) (fun n => hc n x i)).exists
  let l : M →ₗ[D.A] (Fin d → D.A) := {
    toFun := c
    map_add' x y := by
      funext i
      apply D.ext
      intro n
      rw [Pi.add_apply, map_add, h, h, h, map_add, map_add, Pi.add_apply]
    map_smul' a x := by
      funext i
      apply D.ext
      intro n
      rw [Pi.smul_apply, smul_eq_mul, map_mul, h, h, map_smulₛₗ, map_smul, Pi.smul_apply]
      rfl }
  refine ⟨⟨v, l, fun x => sep _ _ fun n => ?_⟩, fun n => ⟨hv n, fun x i => h x i n⟩⟩
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans ((F n).split (ev n x))
  rw [map_smulₛₗ, hv, show D.p n (l x i) = _ from h x i n]

/-- Lift the two halves of a split presentation recursively from order one.
Their limits exhibit the compatible tuples as a finite free summand. -/
private theorem effective (D : Scalars) (N : ∀ n, ModuleCat.{0} (D.R n))
    (t : ∀ n, N (n+1) → N n)
    (hs : ∀ n, Function.Surjective (D.r n))
    (hn : ∀ n x, D.r n x = 0 → IsNilpotent x)
    (hf : ∀ n, Module.Finite (D.R n) (N n) ∧ Module.Projective (D.R n) (N n))
    (ht : ∀ n, Base (D.r n) (t n)) : Nonempty (Lift D N t) := by
  obtain ⟨d, F, hF⟩ := frames D N t hs hn hf ht
  let M := ModuleCat.of D.A (seqModule D N t ht)
  let ev (n) : M →ₛₗ[D.p n] N n :=
    { toFun x := x.val n, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let v (i) : M := ⟨fun n => (F n).v i, fun n => (hF n).1 i⟩
  have sep (x y : M) (h : ∀ n, ev n x = ev n y) : x = y := Subtype.ext (funext h)
  have he (n) (x : M) : t n (ev (n+1) x) = ev n x := x.property n
  obtain ⟨H, hH⟩ := limitFrame D N M ev sep F v (fun _ _ => rfl)
    (fun n x i => ((hF n).2 _ i).trans (congrArg (fun y => (F n).s y i) (he n x)))
  exact ⟨M, H.finite, fun n => ev n, fun n => Frame.Compatible.base (ev n) H (F n) (hH n), he⟩

variable {D : Scalars} {N : ∀ n, ModuleCat.{0} (D.R n)} {t : ∀ n, N (n+1) → N n}
    (L : Lift D N t)

private theorem Lift.ext {x y : L.M} (w : ∀ n, L.ev n x = L.ev n y) : x = y := by
  obtain ⟨d, ⟨F⟩⟩ := frame _ L.fin
  have eq (i) : F.s x i = F.s y i := by
    apply D.ext
    intro n
    obtain ⟨l, hl⟩ := (L.base n).dual ((LinearMap.proj i).comp F.s)
    exact (hl x).symm.trans ((congrArg l (w n)).trans (hl y))
  exact (F.split x).symm.trans ((Finset.sum_congr rfl fun i _ =>
    congrArg (· • F.v i) (eq i)).trans (F.split y))

private theorem Lift.coord (ht : ∀ n, Base (D.r n) (t n)) (s : L.M →ₗ[D.A] D.A)
    (l : ∀ n, N n →ₗ[D.R n] D.R n) (h : ∀ n x, l n (L.ev n x) = D.p n (s x))
    (n : ℕ+) (y : N (n+1)) :
    D.r n (l (n+1) y) = l n (t n y) := by
  apply (L.base (n+1)).induction
    (fun z => D.r n (l (n+1) z) = l n ((ht n).semi z)) _ _ y
  · intro x z hx hz
    rw [map_add, map_add, map_add, map_add, hx, hz]
  · intro b x
    rw [map_smul, smul_eq_mul, map_mul, h, D.comm, map_smulₛₗ, map_smul,
      show (ht n).semi (L.ev (n+1) x) = L.ev n x from L.comm n x, h, smul_eq_mul]

private theorem Lift.reconstruct {d} (F : Frame L.M d) (n : ℕ+)
    (l : Fin d → N n →ₗ[D.R n] D.R n) (h : ∀ i x, l i (L.ev n x) = D.p n (F.s x i))
    (z : N n) : ∑ i, l i z • L.ev n (F.v i) = z := by
  refine (L.base n).induction (fun y => ∑ i, l i y • L.ev n (F.v i) = y) ?_ ?_ z
  · intro x y hx hy
    simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  · intro b x
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    apply congrArg (b • ·)
    refine Eq.trans ?_ (congrArg (L.base n).semi (F.split x))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, h]; rfl

/-- For any lift, compute the limit in a dual frame by gluing its coefficients.
This step requires neither a choice of compatible bases nor free modules. -/
private theorem Lift.glue (ht : ∀ n, Base (D.r n) (t n))
    (z : ∀ n, N n) (hz : ∀ n, t n (z (n+1)) = z n) :
    ∃ x, ∀ n, L.ev n x = z n := by
  obtain ⟨d, ⟨F⟩⟩ := frame _ L.fin
  choose l hl using fun i n => (L.base n).dual ((LinearMap.proj i).comp F.s)
  choose c hc using fun i => (D.glue (fun n => l i n (z n))
    (fun n => (L.coord ht _ (l i) (hl i) n _).trans (congrArg (l i n) (hz n)))).exists
  refine ⟨∑ i, c i • F.v i, fun n => ?_⟩
  change (L.base n).semi _ = _
  rw [map_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (L.reconstruct F n (fun i => l i n) (fun i => hl i n) (z n))
  rw [map_smulₛₗ, hc]
  rfl

/-- Compatible linear maps out of any module glue uniquely, as seen by
the jointly injective projections. -/
private theorem Lift.map (ht : ∀ n, Base (D.r n) (t n))
    {M : ModuleCat.{0} D.A} (f : ∀ n, M →ₛₗ[D.p n] N n)
    (hf : ∀ n x, t n (f (n+1) x) = f n x) :
    ∃ g : M ⟶ L.M, ∀ n x, L.ev n (g x) = f n x := by
  choose g hg using fun x => L.glue ht (fun n => f n x) (fun n => hf n x)
  refine ⟨ofHom (X := M) (Y := L.M) { toFun := g, map_add' := ?_, map_smul' := ?_ },
    fun n x => hg x n⟩
  · intro x y
    refine L.ext fun n => ?_
    exact (hg _ n).trans (((f n).map_add _ _).trans
      ((congrArg₂ (· + ·) (hg x n).symm (hg y n).symm).trans ((L.base n).semi.map_add _ _).symm))
  · intro r x
    refine L.ext fun n => ?_
    exact (hg _ n).trans (((f n).map_smulₛₗ _ _).trans
      ((congrArg (D.p n r • ·) (hg x n).symm).trans ((L.base n).semi.map_smulₛₗ _ _).symm))

private theorem Lift.iso (K : Lift D N t) (ht : ∀ n, Base (D.r n) (t n)) :
    ∃ e : L.M ≅ K.M, ∀ n x, K.ev n (e.hom x) = L.ev n x := by
  obtain ⟨f, hf⟩ := K.map ht (fun n => (L.base n).semi) L.comm
  obtain ⟨g, hg⟩ := L.map ht (fun n => (K.base n).semi) K.comm
  exact ⟨⟨f, g, ModuleCat.hom_ext (LinearMap.ext fun x =>
    L.ext fun n => (hg n _).trans (hf n x)), ModuleCat.hom_ext (LinearMap.ext fun x =>
    K.ext fun n => (hf n _).trans (hg n x))⟩, hf⟩

end SingleRing

section Transport

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{0} R} {N : ModuleCat.{0} S} {P : ModuleCat.{0} T}
    {p : R →+* S} {s : S →+* T} {a : M → N}

private theorem Base.factor (p : R →+* S) (s : S →+* T)
    {b : M → P} (hb : Base (s.comp p) b) :
    ∃ c : (extendScalars p).obj M → P, Base s c ∧ ∀ x, c (gen p x) = b x := by
  obtain ⟨e, he⟩ := hb
  let k := (extendScalarsComp p s).app M
  let j := k.symm ≪≫ e
  refine ⟨fun y => j.hom (gen s y), ⟨j, fun _ => rfl⟩, fun x => ?_⟩
  have h : k.hom (gen (s.comp p) x) = gen s (gen p x) :=
    extendScalarsComp_hom_app_one_tmul p s M x
  dsimp only
  rw [← h, ← ModuleCat.comp_apply, show k.hom ≫ j.hom = e.hom from k.hom_inv_id_assoc _, he]

private theorem Base.add (ha : Base p a) (x y) : a (x+y) = a x + a y := ha.semi.map_add x y

private theorem Base.smul (ha : Base p a) (r : R) (x) : a (r • x) = p r • a x :=
  ha.semi.map_smulₛₗ r x

public theorem Base.hom (ha : Base p a) :
    ∃ g : M ⟶ (restrictScalars p).obj N, ∀ x, g x = a x :=
  ⟨(extendRestrictScalarsAdj p).homEquiv _ _ ha.choose.hom, ha.choose_spec⟩

public theorem Base.unique {b c : N → P} (ha : Base p a) (hb : Base s b) (hc : Base s c)
    (w : ∀ x, b (a x) = c (a x)) (y) : b y = c y := by
  refine ha.induction (fun z => b z = c z) ?_ ?_ y
  · intro x y hx hy
    rw [hb.add, hc.add, hx, hy]
  · intro r x
    rw [hb.smul, hc.smul, w]

public theorem Base.compare {N' : ModuleCat.{0} S} {a' : M → N'} (ha : Base p a) (hb : Base p a') :
    ∃ e : N ≅ N', ∀ x, e.hom (a x) = a' x := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨i.symm ≪≫ j, fun x => ?_⟩
  rw [← hi, ← ModuleCat.comp_apply, Iso.trans_hom, Iso.symm_hom, i.hom_inv_id_assoc, hj]

private theorem extend_fin (p : R →+* S) (M : ModuleCat.{0} R)
    (h : Module.Finite R M ∧ Module.Projective R M) :
    Module.Finite S ((extendScalars p).obj M) ∧ Module.Projective S ((extendScalars p).obj M) := by
  let := p.toAlgebra
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstanceAs (Module.Finite S (TensorProduct R S M)),
    inferInstanceAs (Module.Projective S (TensorProduct R S M))⟩

/-- Transport an arrow between the two towers. After extending the source
to the target limit ring, both modules lift the very same system. -/
private theorem transport {D E : Scalars} {V : ∀ n, ModuleCat.{0} (D.R n)}
    {W : ∀ n, ModuleCat.{0} (E.R n)} {t : ∀ n, V (n+1) → V n} {u : ∀ n, W (n+1) → W n}
    (L : Lift D V t) (K : Lift E W u) (hu : ∀ n, Base (E.r n) (u n))
    (f : D.A →+* E.A) (s : ∀ n, D.R n →+* E.R n)
    (h : ∀ n, (s n).comp (D.p n) = (E.p n).comp f)
    (b : ∀ n, V n → W n) (hb : ∀ n, Base (s n) (b n))
    (w : ∀ n x, u n (b (n+1) x) = b n (t n x)) :
    ∃ g : L.M → K.M, Base f g ∧ ∀ n x, K.ev n (g x) = b n (L.ev n x) := by
  choose c hc he using fun n =>
    Base.factor f (E.p n) ((L.base n).comp (hb n) (h n))
  have comm (n : ℕ+) (x : (extendScalars f).obj L.M) : u n (c (n+1) x) = c n x := by
    have hq : (E.r n).comp (E.p (n+1)) = E.p n := RingHom.ext (E.comm n)
    have hg : Base f (gen f (M := L.M)) := ⟨Iso.refl _, fun _ => rfl⟩
    refine hg.unique ((hc (n+1)).comp (hu n) hq) (hc n) (fun y => ?_) x
    rw [he, he, w, L.comm]
  let H : Lift E W u := ⟨_, extend_fin f L.M L.fin, c, hc, comm⟩
  obtain ⟨e, he'⟩ := H.iso K hu
  exact ⟨fun x => e.hom (gen f x), ⟨e, fun _ => rfl⟩, fun n x =>
    (he' n _).trans (he n x)⟩

end Transport
local notation "pt" i:arg => op (op i)
local notation "atₙ" i:arg n:arg => op (op (i, op n))
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
open scoped CategoryTheory.Prod
local notation:max "over" A:arg => Equivalence.functor (opOpEquivalence _) ⋙ A
local notation:max "Sys" B:arg => Cart (systemRings B)

section
private theorem all_steps {F : J ⥤ Type} (z : ∀ n, F.obj (op n))
    (h : ∀ n, F.map (orderStep n) (z (n+1)) = z n) :
    (fun j : J => z j.unop) ∈ F.sections := by
  have w : ∀ m n : ℕ+, ∀ e : n ≤ m, F.map (homOfLE e).op (z m) = z n := by
    intro m
    induction m with
    | one =>
      intro n e
      obtain rfl := le_antisymm e one_le
      exact ConcreteCategory.congr_hom (F.map_id _) _
    | succ m ih =>
      intro n e
      by_cases he : n = m+1
      · subst n
        exact ConcreteCategory.congr_hom (F.map_id _) _
      have le : n ≤ m := by
        have hl : n.val < (m+1).val := (lt_of_le_of_ne e he : n < m + 1)
        exact Nat.le_of_lt_succ hl
      rw [show (homOfLE e).op = orderStep m ≫ (homOfLE le).op from Subsingleton.elim _ _,
        F.map_comp]
      exact (congrArg (F.map (homOfLE le).op) (h m)).trans (ih n le)
  exact fun j k f => w j.unop k.unop (leOfHom f.unop)
end

section Diagram
variable {C : Type} [SmallCategory C] (B : J ⥤ (C ⥤ CommRingCat.{0}))

@[reducible] private def scalars (i : C) : Scalars where
  A := (limit B).obj i
  R n := (B.obj (op n)).obj i
  p n := ((limit.π B (op n)).app i).hom
  r n := ((B.map (orderStep n)).app i).hom
  comm n x := CategoryTheory.congr_fun (NatTrans.congr_app (limit.w B (orderStep n)) i) x
  glue z hz := by
    let V := (evaluation C CommRingCat).obj i ⋙ forget CommRingCat
    let h := isLimitOfPreserves V (limit.isLimit B)
    obtain ⟨x, hx, ux⟩ := (Types.isLimit_iff _).mp ⟨h⟩ _
      (all_steps (F := B ⋙ V) z hz)
    exact ⟨x, fun n => hx (op n), fun y hy => ux y fun j => hy j.unop⟩

private def vertical (i : C) (n : ℕ+) : atₙ i (n+1) ⟶ atₙ i n :=
  (𝟙 i ×ₘ orderStep n).op.op

private def horiz {i j : C} (f : i ⟶ j) (n : ℕ+) : atₙ i n ⟶ atₙ j n :=
  (f ×ₘ 𝟙 (op n)).op.op

private theorem vertical_ring (i : C) (n : ℕ+) :
    (systemRings B).map (vertical i n) = (B.map (orderStep n)).app i := by
  change (B.obj (op (n+1))).map (𝟙 i) ≫ (B.map (orderStep n)).app i = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem horiz_ring {i j : C} (f : i ⟶ j) (n : ℕ+) :
    (systemRings B).map (horiz f n) = (B.obj (op n)).map f := by
  change (B.obj (op n)).map f ≫ (B.map (𝟙 _)).app j = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]

variable {B} (Y : Sys B)

private def values (i : C) (n : ℕ+) : ModuleCat.{0} ((scalars B i).R n) :=
  Y.obj.obj (atₙ i n)

private def tr (i : C) (n : ℕ+) (x : values Y i (n+1)) : values Y i n :=
  Y.obj.map (vertical i n) x

private def along {i j : C} (f : i ⟶ j) (n : ℕ+) (x : values Y i n) : values Y j n :=
  Y.obj.map (horiz f n) x

private theorem tr_base (i : C) (n : ℕ+) : Base ((scalars B i).r n) (tr Y i n) := by
  have e : (scalars B i).r n = ((systemRings B).map (vertical i n)).hom :=
    congrArg CommRingCat.Hom.hom (vertical_ring B i n).symm
  rw [e]
  exact (base_iff _ _).mpr (Y.property.1 (vertical i n))

private theorem along_base {i j : C} (f : i ⟶ j) (n : ℕ+) :
    Base ((B.obj (op n)).map f).hom (along Y f n) := by
  rw [← horiz_ring B f n]
  exact (base_iff _ _).mpr (Y.property.1 (horiz f n))

private theorem map_id {D : Type} [SmallCategory D] {A : Dᵒᵖ ⥤ CommRingCat.{0}}
    (X : Cart A) (i : Dᵒᵖ) (x : X.obj.obj i) : X.obj.map (𝟙 i) x = x := by
  simp only [PresheafOfModules.map_id]
  rfl

private theorem square {i j : C} (f : i ⟶ j) (n : ℕ+) (x : values Y i (n+1)) :
    tr Y j n (along Y f (n+1) x) = along Y f n (tr Y i n x) := by
  have he : horiz f (n+1) ≫ vertical j n = vertical i n ≫ horiz f n := by
    change ((f ≫ 𝟙 j) ×ₘ (𝟙 _ ≫ orderStep n)).op.op =
      ((𝟙 i ≫ f) ×ₘ (orderStep n ≫ 𝟙 _)).op.op
    rw [Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  exact (PresheafOfModules.map_comp_apply Y.obj (horiz f (n+1)) (vertical j n) x).symm.trans
    ((congrArg (fun g : atₙ i (n+1) ⟶ atₙ j n => (Y.obj.map g x : values Y j n)) he).trans
      (PresheafOfModules.map_comp_apply Y.obj (vertical i n) (horiz f n) x))

private theorem along_comp {i j k : C} (f : i ⟶ j) (g : j ⟶ k) (n : ℕ+) (x : values Y i n) :
    along Y (f ≫ g) n x = along Y g n (along Y f n x) := by
  have e : horiz (f ≫ g) n = horiz f n ≫ horiz g n := by
    change ((f ≫ g) ×ₘ 𝟙 (op n)).op.op = ((f ≫ g) ×ₘ (𝟙 (op n) ≫ 𝟙 _)).op.op
    rw [Category.id_comp]
  exact (congrArg (fun a : atₙ i n ⟶ atₙ k n => (Y.obj.map a x : values Y k n)) e).trans
    (PresheafOfModules.map_comp_apply Y.obj (horiz f n) (horiz g n) x)

/-- Specified fibrewise reductions compatible with both directions of the product. -/
private structure Reduction (X : Cart (over (limit B))) (Y : Sys B) where
  ev (i : C) (n : ℕ+) : X.obj.obj (pt i) → values Y i n
  base (i n) : Base ((scalars B i).p n) (ev i n)
  comm (i n x) : tr Y i n (ev i (n+1) x) = ev i n x
  nat {i j : C} (f : i ⟶ j) (n x) : ev j n (X.obj.map f.op.op x) = along Y f n (ev i n x)

private def Reduction.lift {X : Cart (over (limit B))} {Y : Sys B}
    (P : Reduction X Y) (i : C) : Lift (scalars B i) (values Y i) (tr Y i) :=
  ⟨X.obj.obj (pt i), X.property.2 (pt i), P.ev i, P.base i, P.comm i⟩

section Reconstruction

private theorem arrow (L : ∀ i, Lift (scalars B i) (values Y i) (tr Y i))
    {i j : C} (f : i ⟶ j) :
    ∃ g : (L i).M ⟶ (restrictScalars ((limit B).map f).hom).obj (L j).M,
      Base ((limit B).map f).hom (fun x => g x : (L i).M → (L j).M) ∧
      ∀ n x, (L j).ev n (g x) = along Y f n ((L i).ev n x) := by
  have w (n : ℕ+) : ((B.obj (op n)).map f).hom.comp ((scalars B i).p n) =
      ((scalars B j).p n).comp ((limit B).map f).hom :=
    congrArg CommRingCat.Hom.hom ((limit.π B (op n)).naturality f).symm
  obtain ⟨u, hu, he⟩ := transport (L i) (L j) (tr_base Y j) _ _ w _ (along_base Y f) (square Y f)
  obtain ⟨g, hg⟩ := hu.hom
  exact ⟨g, (funext hg).symm ▸ hu, fun n x => (congrArg ((L j).ev n) (hg x)).trans (he n x)⟩

private def back (L : ∀ i, Lift (scalars B i) (values Y i) (tr Y i))
    : PresheafOfModulesOfCommRing.{0} (over (limit B)) :=
  PresheafOfModulesOfCommRing.mk
    (fun i => (L i.unop.unop).M)
    (fun g => (arrow Y L g.unop.unop).choose)
    (fun i => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => (L i.unop.unop).ext fun n => ?_
      exact ((arrow Y L (𝟙 i.unop.unop)).choose_spec.2 n x).trans (map_id Y _ _))
    (fun {i j k} f g => by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => (L k.unop.unop).ext fun n => ?_
      let a := f.unop.unop
      let b := g.unop.unop
      refine ((arrow Y L (a ≫ b)).choose_spec.2 n x).trans ((along_comp Y a b n _).trans ?_)
      exact (congrArg (along Y b n) ((arrow Y L a).choose_spec.2 n x).symm).trans
        ((arrow Y L b).choose_spec.2 n _).symm)

private def backCart (L : ∀ i, Lift (scalars B i) (values Y i) (tr Y i))
    : Cart (over (limit B)) :=
  ⟨back Y L, fun _ _ f => (base_iff _ _).mp (arrow Y L f.unop.unop).choose_spec.1,
    fun i => (L i.unop.unop).fin⟩

private def backReduction (L : ∀ i, Lift (scalars B i) (values Y i) (tr Y i))
    : Reduction (backCart Y L) Y where
  ev i := (L i).ev
  base i := (L i).base
  comm i := (L i).comm
  nat f := (arrow Y L f).choose_spec.2

end Reconstruction

private theorem exists_reduction (hs : SurjSteps B) (hn : NilKernels B) :
    ∃ X : Cart (over (limit B)), Nonempty (Reduction X Y) := by
  let L (i : C) := (effective (scalars B i) (values Y i) (tr Y i)
    (fun n => hs n i) (fun n => hn n i) (fun n => Y.property.2 (atₙ i n))
    (tr_base Y i)).some
  exact ⟨backCart Y L, ⟨backReduction Y L⟩⟩

end Diagram

section Uniqueness

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {M : ModuleCat.{0} R} {N N' : ModuleCat.{0} S} {P P' : ModuleCat.{0} T}
    {p : R →+* S} {s : S →+* T} {a : M → N}

public theorem base_ext (ha : Base p a) (f g : N ⟶ N')
    (h : ∀ x, f (a x) = g (a x)) : f = g := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (ha.induction (fun y => f.hom y = g.hom y) ?_ ?_)
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro r x
    rw [map_smul, map_smul]
    exact congrArg (r • ·) (h x)

public theorem square_ext (ha : Base p a) {b : N → P} {c : N' → P'}
    (hb : Base s b) (hc : Base s c) (f : N ⟶ N') (g : P ⟶ P')
    (h : ∀ x, g (b (a x)) = c (f (a x))) (y : N) : g (b y) = c (f y) := by
  refine ha.induction (fun z => g.hom (b z) = c (f.hom z)) ?_ ?_ y
  · intro x y hx hy
    rw [hb.add, map_add, map_add, hc.add, hx, hy]
  · intro r x
    rw [hb.smul, map_smul, map_smul, hc.smul]
    exact congrArg (s r • ·) (h x)

private def postsemi (a : M →ₛₗ[p] N) (f : N ⟶ N') : M →ₛₗ[p] N' := f.hom.comp a

end Uniqueness

section Compare

variable {C : Type} [SmallCategory C] {B : J ⥤ (C ⥤ CommRingCat.{0})}
    {X X' : Cart (over (limit B))} {Y Y' : Sys B}

private theorem Reduction.all (P : Reduction X Y) {i j : C} (f : i ⟶ j)
    {m n : ℕ+} (g : op m ⟶ op n) (x : X.obj.obj (pt i)) :
    Y.obj.map (f ×ₘ g).op.op (P.ev i m x) = P.ev j n (X.obj.map f.op.op x) := by
  let F := CategoryTheory.Prod.sectR j J ⋙ (opOpEquivalence _).inverse ⋙
    Y.obj.presheaf ⋙ forget AddCommGrpCat
  have hv (y : X.obj.obj (pt j)) :
      Y.obj.map (𝟙 j ×ₘ g).op.op (P.ev j m y) = P.ev j n y :=
    all_steps (F := F) (fun k => P.ev j k y) (fun k => P.comm j k y) g
  have e : (f ×ₘ g).op.op = horiz f m ≫ (𝟙 j ×ₘ g).op.op := by
    change _ = ((f ≫ 𝟙 j) ×ₘ (𝟙 (op m) ≫ g)).op.op
    rw [Category.comp_id, Category.id_comp]
  refine Eq.trans ?_ (hv (X.obj.map f.op.op x))
  rw [e]
  exact (PresheafOfModules.map_comp_apply Y.obj (horiz f m) (𝟙 j ×ₘ g).op.op _).trans
    (congrArg (fun y => (Y.obj.map (𝟙 j ×ₘ g).op.op y : values Y j n)) (P.nat f m x).symm)

/-- Two systems presented by the same limit diagram are canonically isomorphic. -/
private def Reduction.iso (P : Reduction X Y) (Q : Reduction X Y') : Y ≅ Y' := by
  choose e he using fun i n => (P.base i n).compare (Q.base i n)
  refine (finiteCartesian (systemRings B)).isoMk (PresheafOfModules.isoMk
    (fun a => e a.unop.unop.1 a.unop.unop.2.unop) ?_)
  intro a b g
  let i := a.unop.unop.1
  let j := b.unop.unop.1
  let m := a.unop.unop.2.unop
  let n := b.unop.unop.2.unop
  have hY := (base_iff _ _).mpr (Y.property.1 g)
  have hY' := (base_iff _ _).mpr (Y'.property.1 g)
  apply ModuleCat.hom_ext
  refine LinearMap.ext (square_ext (P.base i m) hY hY' (e i m).hom (e j n).hom ?_)
  intro x
  let f := g.unop.unop.1
  let r := g.unop.unop.2
  exact (congrArg (e j n).hom (P.all f r x)).trans
    ((he j n _).trans ((Q.all f r x).symm.trans
      (congrArg (fun z => (Y'.obj.map g z : values Y' j n)) (he i m x).symm)))

private theorem Reduction.descend (P : Reduction X Y) (Q : Reduction X' Y') (u : Y ⟶ Y') :
    ∃ v : X ⟶ X', ∀ i n x, Q.ev i n (v.hom.app (pt i) x) =
      u.hom.app (atₙ i n) (P.ev i n x) := by
  have lift (i : C) : ∃ g : X.obj.obj (pt i) ⟶ X'.obj.obj (pt i),
      ∀ n x, Q.ev i n (g x) = u.hom.app (atₙ i n) (P.ev i n x) := by
    refine (Q.lift i).map (tr_base Y' i)
      (fun n => postsemi (P.base i n).semi (u.hom.app (atₙ i n))) (fun n x => ?_)
    exact (PresheafOfModules.naturality_apply u.hom (vertical i n) _).symm.trans
      (congrArg (u.hom.app (atₙ i n)) (P.comm i n x))
  choose g hg using lift
  let v : X ⟶ X' := ObjectProperty.homMk {
    app a := g a.unop.unop
    naturality := by
      intro a b f
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => (Q.lift b.unop.unop).ext fun n => ?_
      let i := a.unop.unop
      let j := b.unop.unop
      let r := f.unop.unop
      exact (hg j n _).trans ((congrArg (u.hom.app (atₙ j n)) (P.nat r n x)).trans
        ((PresheafOfModules.naturality_apply u.hom (horiz r n) _).trans
        ((congrArg (along Y' r n) (hg i n x).symm).trans (Q.nat r n _).symm))) }
  exact ⟨v, hg⟩

end Compare

section Forward
variable {C : Type} [SmallCategory C] (B : J ⥤ (C ⥤ CommRingCat.{0}))

@[expose] public def proj (C : Type) [SmallCategory C] := (CategoryTheory.Prod.fst C J).op

@[expose] public def diagonal : Cart (over (limit B)) ⥤ Cart ((proj C).op ⋙ (over (limit B))) :=
  (finiteCartesian _).lift ((finiteCartesian _).ι ⋙
    PresheafOfModulesOfCommRing.pushforward₀ (proj C) (over (limit B)))
    (fun X => ⟨fun _ _ f => X.property.1 ((proj C).op.map f),
      fun a => X.property.2 ((proj C).op.obj a)⟩)

/-- The limit projections on the product diagram. -/
@[expose] public def piMap : (proj C).op ⋙ (over (limit B)) ⟶ systemRings B where
  app a := (limit.π B a.unop.unop.2).app a.unop.unop.1
  naturality := by
    intro a b g
    let i := a.unop.unop.1
    let j := b.unop.unop.1
    let m := a.unop.unop.2
    let n := b.unop.unop.2
    let f : i ⟶ j := g.unop.unop.1
    let r : m ⟶ n := g.unop.unop.2
    change (limit B).map f ≫ (limit.π B n).app j =
      (limit.π B m).app i ≫ (B.obj m).map f ≫ (B.map r).app j
    rw [← Category.assoc, ← (limit.π B m).naturality f, Category.assoc,
      ← NatTrans.comp_app, limit.w]

variable {B} (P : Extension (piMap B))

private def reduce : Cart (over (limit B)) ⥤ Sys B := diagonal B ⋙ P.push

private def presentation (X : Cart (over (limit B))) : Reduction X ((reduce P).obj X) where
  ev i n x := P.unit ((diagonal B).obj X) (atₙ i n) x
  base i n := (base_iff _ _).mpr (P.baseChange ((diagonal B).obj X) (atₙ i n))
  comm i n x := (P.natural ((diagonal B).obj X) (vertical i n) x).trans
    (congrArg (P.unit ((diagonal B).obj X) (atₙ i n)) (map_id X (pt i) x))
  nat f n x := (P.natural ((diagonal B).obj X) (horiz f n) x).symm

private theorem reduce_map {X X' : Cart (over (limit B))} (f : X ⟶ X') (i : C) (n : ℕ+) (x) :
    ((reduce P).map f).hom.app (atₙ i n) ((presentation P X).ev i n x) =
      (presentation P X').ev i n (f.hom.app (pt i) x) :=
  P.on_maps ((diagonal B).map f) (atₙ i n) x

private theorem faithful : (reduce P).Faithful where
  map_injective {X X'} f g h := by
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro a
    let i := a.unop.unop
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ((presentation P X').lift i).ext fun n => ?_
    exact (reduce_map P f i n x).symm.trans ((congrArg
      (fun u => u.hom.app (atₙ i n) ((presentation P X).ev i n x)) h).trans
        (reduce_map P g i n x))

private theorem full : (reduce P).Full where
  map_surjective {X X'} u := by
    obtain ⟨f, hf⟩ := (presentation P X).descend (presentation P X') u
    refine ⟨f, ?_⟩
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro a
    let i := a.unop.unop.1
    let n := a.unop.unop.2.unop
    exact base_ext ((presentation P X).base i n) _ _ fun x =>
      (reduce_map P f i n x).trans (hf i n x)

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Simultaneous extension along
the projections to the tower gives an equivalence, for any specified
extension with its natural generators. -/
public theorem reduction_equivalence (hs : SurjSteps B) (hn : NilKernels B) :
    (diagonal B ⋙ P.push).IsEquivalence where
  faithful := faithful P
  full := full P
  essSurj := ⟨fun Y => by
    obtain ⟨X, ⟨Q⟩⟩ := exists_reduction Y hs hn
    exact ⟨X, ⟨(presentation P X).iso Q⟩⟩⟩

end Forward

end Masullo.Complete.Crystals.ListDescent
