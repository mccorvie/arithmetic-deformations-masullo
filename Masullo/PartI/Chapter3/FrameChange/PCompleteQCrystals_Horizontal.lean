module

public import Masullo.PartI.Chapter3.FrameChange.Equivalence.TaylorCrystal.ModuleChain
import Masullo.PartI.Chapter3.FrameChange.PCompleteQCrystals_Horizontal_Imports

/-! # Logarithmic chain rule for a crystal on a mixed test

Complete, I.3.5.7.3. Evaluate the sum of the two families of logarithmic
directions on generators coming from either lift.
-/

noncomputable section
namespace Masullo.ADII.Scholze.PComplete
open CategoryTheory ModuleCat MixedTest TaylorCrystal
open scoped TensorProduct

variable {R : Type} [CommRing R] {d e p m : ℕ} [Fact p.Prime]
  {F : ZFrame d R} {G : ZFrame e R}
  {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "Am(" R "," m ")" => Ah(R) ⧸ (Ideal.span {algebraMap S Ah(R) h}) ^ m
local notation "Bm(" R "," m ")" => Localization.Away ((Nat.factorial (m+1) : ℕ) : Am(R,m))
local notation "P(" k ")" => LogData.map (finiteLog R m) k
local notation "V(" j "," M ")" => (Functor.obj (extendScalars j) M : ModuleCat _)

/-- The specialization data of one frame. These include the action on
the dense formal subring and the two twisted product rules. -/
public structure AtFrame (F : ZFrame d R) (k : Bm(R,m) →+* C) (j : A →+* C)
    (M : ModuleCat.{0} A) (x : Fin d → A)
    (D : Fin d → M →+ M) (δ : Fin d → A →+ A) where
  op : Fin d → V(j,M) →+ V(j,M)
  scalar : Fin d → C →+ C
  gen_op : ∀ i v, op i (gen j M v) = gen j M (D i v)
  gen_scalar : ∀ i a, scalar i (j a) = j (δ i a)
  rule : ∀ i r v, op i (r • v) = scalar i r • v +
    (r + (P(k)).h * j (x i) * scalar i r) • op i v
  scalar_rule : ∀ i r s, scalar i (r*s) = scalar i r * s +
    (r + (P(k)).h * j (x i) * scalar i r) * scalar i s
  coord : ∀ i, j (x i) = k (precMap R m (F.lift.t i))
  on_base : ∀ i a, scalar i (k (precMap R m a)) = k (precMap R m (F.lift.partialOp i a))
  fixed : ∀ i, scalar i (P(k)).h = 0

namespace AtFrame
variable {k : Bm(R,m) →+* C} {j : A →+* C} {M : ModuleCat.{0} A} {x : Fin d → A}
  {D : Fin d → M →+ M} {δ : Fin d → A →+ A}
  (E : AtFrame F k j M x D δ) (i : Fin d)
local notation "L" => LogData.log P(k) (j (x i))
local notation "U" => LogData.log P(k) (j (x i)) (AtFrame.scalar E i)

private theorem log_scalar (z : Ah(R)) :
    (U) (k (precMap R m z)) = k (precPartial F m i (precMap R m z)) := by
  have he := finiteLog_eval F m i k k.toAddMonoidHom (map_mul k)
    (precMap R m) (F.lift.t i) (F.lift.partialOp i) (precJackson F m i)
    (map_mul _ _) (precJackson_precMap F m i) (k.comp (precMap R m)).toAddMonoidHom
    (fun _ => rfl) z
  rw [logOp_unit] at he
  refine Eq.trans ?_ he
  have hu (n : ℕ) : (fun y => j (x i) • E.scalar i y)^[n] (k (precMap R m z)) =
      k (precMap R m ((fun y => F.lift.t i • F.lift.partialOp i y)^[n] z)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,E.on_base,Function.iterate_succ_apply' _ _ z,
        smul_eq_mul,smul_eq_mul,map_mul,map_mul,E.coord]
  simp only [LogData.log_apply,LogData.eval_apply,hu,E.on_base]
  rfl

private theorem log_rule (r : C) (v : V(j,M)) :
    L (E.op i) (r • v) = (U) r • v + r • L (E.op i) v := by
  apply LogData.log_rule
  · intro a
    rw [smul_eq_mul,smul_eq_mul,E.scalar_rule,E.fixed,zero_mul,mul_zero,add_zero,zero_add]
  · intro a
    rw [E.rule,E.fixed,zero_smul,mul_zero,add_zero,zero_add]
  · intro b w
    rw [E.rule,add_smul,mul_smul,add_assoc]

private theorem log_product (r s : C) :
    (U) (r*s) = r * (U) s + (U) r * s := by
  have hh (a : C) : E.scalar i ((P(k)).h • a) = (P(k)).h • E.scalar i a := by
    rw [smul_eq_mul,smul_eq_mul,E.scalar_rule,E.fixed,zero_mul,mul_zero,add_zero,zero_add]
  refine ((P(k)).log_rule (j (x i)) (E.scalar i) (E.scalar i) hh hh ?_ r s).trans (add_comm _ _)
  intro b w
  simp only [smul_eq_mul,E.scalar_rule,add_mul,mul_assoc,add_assoc]

private theorem log_eval (a : A) :
    (U) (j a) = (P(k)).eval j.toAddMonoidHom (x i) (δ i) a := by
  have hu (n : ℕ) : (fun y => j (x i) • E.scalar i y)^[n] (j a) =
      j ((fun y => x i • δ i y)^[n] a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,E.gen_scalar,Function.iterate_succ_apply' _ _ a,
        smul_eq_mul,smul_eq_mul,map_mul]
  simp only [LogData.log_apply,LogData.eval_apply,hu,E.gen_scalar]
  rfl

private theorem log_bound {W : Type} [CommRing W] [Algebra W C] [IsLocalization.Away (p : W) C]
    (h₀ : Uniform p (algebraMap W C) j)
    (h₁ : ∀ y, ∃ z, algebraMap W C y = j z)
    {T : Type} [CommRing T] (f : T →+* C) (hf : Uniform p (algebraMap W C) f) :
    Uniform p (algebraMap W C) (fun z => (U) (f z)) := by
  obtain ⟨r,hr⟩ := Uniform.eval (P(k)) j h₀ (x i) (δ i)
  obtain ⟨s,hs⟩ := hf
  refine ⟨r+s,fun z => ?_⟩
  obtain ⟨w,hw⟩ := hs z
  obtain ⟨a,ha⟩ := h₁ w
  obtain ⟨b,hb⟩ := hr a
  refine ⟨b,?_⟩
  change (p : C) ^ (r+s) * (U) (f z) = _
  rw [pow_add,mul_assoc,← Nat.cast_pow p s,← nsmul_eq_mul,← map_nsmul,nsmul_eq_mul,Nat.cast_pow,
    hw,ha,log_eval,hb]

private theorem chain {W : Type} [CommRing W] [Algebra W C] [IsLocalization.Away (p : W) C]
    [IsNoetherianRing W] [IsAdicComplete (Ideal.span {(p : W)}) W]
    (h₀ : Uniform p (algebraMap W C) j)
    (h₁ : ∀ y, ∃ z, algebraMap W C y = j z)
    (T : MixedTest G F p) (f : T.test.B →+* C) (hf : Uniform p (algebraMap W C) f)
    (hl : f.comp T.left = k.comp (precMap R m)) (hr : f.comp T.right = k.comp (precMap R m))
    (hh : (P(k)).h = f (T.test.q - 1)) (z : T.test.B) :
    (pairTotal T f k i hh).d z = (U) (f z) := by
  let v : Tangent f := ⟨(U).comp f.toAddMonoidHom,fun x y =>
    (congrArg (U) (map_mul f x y)).trans (E.log_product i _ _)⟩
  have hu : IsUnit (p : C) := by
    rw [← map_natCast (algebraMap W C)]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hn : (f T.test.q - 1)^m = 0 := by
    rw [← map_one f,← map_sub,← hh]
    exact (P(k)).nil
  obtain ⟨r,h⟩ := E.log_bound i h₀ h₁ f hf
  obtain ⟨s,hs⟩ := pairTotal_bound T f k i hh hf
  obtain ⟨n,hn'⟩ := hf
  suffices he : (pairTotal T f k i hh).d = v.d from DFunLike.congr_fun he z
  refine tangent_ext T f (algebraMap W C) _ _ hu ⟨m,hn⟩ (pairTotal_q T f k i hh)
    (fun x => ?_) (fun x => ?_) hn' hs h
  · rw [pairTotal_left T f k i hh hl]
    change _ = (U) (f (T.left x))
    rw [← RingHom.comp_apply,hl,RingHom.comp_apply,E.log_scalar]
  rw [pairTotal_right T f k i hh hr]
  change _ = (U) (f (T.right x))
  rw [← RingHom.comp_apply,hr,RingHom.comp_apply,E.log_scalar]

end AtFrame

section Direction

variable {k : Bm(R,m) →+* C} {j : A →+* C} {M : ModuleCat.{0} A} {x : Fin d → A}
  {D : Fin d → M →+ M} {δ : Fin d → A →+ A}
  (E : AtFrame F k j M x D δ) (T : MixedTest G F p)
  {H : Type} [AddCommGroup H] [Module T.test.B H] {Y : ModuleCat.{0} C}
  (g : H →+ Y) (η : M →+ H) (φ : V(j,M) ≅ Y)

private theorem direction_eval {i : Fin d} (J : Direction T H i)
    (hφ : ∀ v, φ.hom (gen j M v) = g (η v))
    (hη : ∀ v, η (x i • v) = T.right (F.lift.t i) • η v)
    (hJ : ∀ v, J.op (η v) = η (D i v)) (v : M) :
    term T g k J (η v) = φ.hom ((P(k)).log (j (x i)) (E.op i) (gen j M v)) := by
  let w := fun y => x i • D i y
  have hu (n : ℕ) : (fun y => T.right (F.lift.t i) • J.op y)^[n] (η v) = η (w^[n] v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,hJ,Function.iterate_succ_apply' w,← hη]
  have hv (n : ℕ) : (fun y => j (x i) • E.op i y)^[n] (gen j M v) = gen j M (w^[n] v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,E.gen_op,Function.iterate_succ_apply' w,← gen_scalar]
  simp only [term,LogData.eval_apply,hu,hJ,LogData.log_apply,hv,E.gen_op,map_smul,map_sum,hφ]

end Direction

public section Horizontal

variable {k : Bm(R,m) →+* C} {j : A →+* C} {l : B →+* C}
  {M : ModuleCat.{0} A} {N : ModuleCat.{0} B} {x : Fin d → A} {y : Fin e → B}
  {D : Fin d → M →+ M} {δ : Fin d → A →+ A} {D' : Fin e → N →+ N} {δ' : Fin e → B →+ B}
  (E : AtFrame F k j M x D δ) (E' : AtFrame G k l N y D' δ')
  (T : MixedTest G F p) {H : Type} [AddCommGroup H] [Module T.test.B H]
  {Y : ModuleCat.{0} C} (f : T.test.B →+* C) (g : H →+ Y)
  (a : M →+ H) (b : N →+ H)
  (φ : V(j,M) ≅ Y) (ψ : V(l,N) ≅ Y) (w : V(l,N) ⟶ V(j,M))
  (i : Fin d) (J : Direction T H i)
local instance instModuleReversePComplete : Module (reversePair T).test.B H :=
  inferInstanceAs (Module T.test.B H)
variable (L : (u : Fin e) → Direction (reversePair T) H u)

private theorem direction_identity
    (hφ : ∀ v, φ.hom (gen j M v) = g (a v))
    (ha : ∀ v, a (x i • v) = T.right (F.lift.t i) • a v)
    (hJ : ∀ v, J.op (a v) = a (D i v)) (hL : ∀ u v, (L u).op (a v) = 0)
    (hg : ∀ r v, g (r • v) = f r • g v)
    (hh : (P(k)).h = f (T.test.q - 1))
    (hc : ∀ z, (pairTotal T f k i hh).d z = (P(k)).log (j (x i)) (E.scalar i) (f z))
    (hi : ∀ R : H → Prop, (∀ v w, R v → R w → R (v+w)) →
      (∀ (r : T.test.B) (v : M), R (r • a v)) → ∀ z, R z) (z : H) :
    φ.hom ((P(k)).log (j (x i)) (E.op i) (φ.inv (g z))) = totalTerm T g k J L z := by
  refine hi (fun z =>
    φ.hom ((P(k)).log (j (x i)) (E.op i) (φ.inv (g z))) = totalTerm T g k J L z) ?_ ?_ z
  · intro v w hv hw
    rw [map_add,map_add,map_add,map_add,hv,hw,map_add]
  intro r v
  have hz : totalTerm T g k J L (a v) =
      φ.hom ((P(k)).log (j (x i)) (E.op i) (gen j M v)) := by
    erw [totalTerm_apply T g k J L,direction_eval E T g a φ J hφ ha hJ,Finset.sum_eq_zero,add_zero]
    exact fun u _ => by erw [term_zero (reversePair T) g k (L u) _ (hL u v),smul_zero]
  rw [totalTerm_rule T f g k J L hg hh,hc,hg,← hφ,map_smul,Iso.hom_inv_id_apply,
    E.log_rule,map_add,map_smul,map_smul,hz]

private theorem clear_eq {Z : Type} [AddCommGroup Z] [Module C Z]
    (hp : IsUnit (p : C)) (hd : ∀ z, ∃ n : ℕ, ∃ a, (p : C)^n * z = l a)
    (u v : V(l,N) →+ Z) (he : ∀ z, u (gen l N z) = v (gen l N z))
    (z : V(l,N)) : u z = v z := by
  obtain ⟨n,y,hy⟩ := clear_gen l N hd z
  have h := he y
  rw [← hy,map_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul C,← Nat.cast_smul_eq_nsmul C,
    Nat.cast_pow] at h
  exact (hp.pow n).smul_left_cancel.mp h

/-- The two directions on the double envelope give the change-of-coordinates
identity for the comparison after diagonal specialization. -/
public theorem horizontal {W : Type} [CommRing W] [Algebra W C] [IsLocalization.Away (p : W) C]
    [IsNoetherianRing W] [IsAdicComplete (Ideal.span {(p : W)}) W]
    (h₀ : Uniform p (algebraMap W C) j) (h₁ : ∀ y, ∃ z, algebraMap W C y = j z)
    (hd : ∀ z, ∃ n : ℕ, ∃ a, (p : C)^n * z = l a)
    (hf : Uniform p (algebraMap W C) f)
    (hl : f.comp T.left = k.comp (precMap R m)) (hr : f.comp T.right = k.comp (precMap R m))
    (hh : (P(k)).h = f (T.test.q - 1))
    (hφ : ∀ v, φ.hom (gen j M v) = g (a v))
    (hψ : ∀ v, ψ.hom (gen l N v) = g (b v)) (hw : w ≫ φ.hom = ψ.hom)
    (ha : ∀ v, a (x i • v) = T.right (F.lift.t i) • a v)
    (hb : ∀ u v, b (y u • v) = T.left (G.lift.t u) • b v)
    (hJ : ∀ v, J.op (a v) = a (D i v)) (hJ' : ∀ v, J.op (b v) = 0)
    (hL : ∀ u v, (L u).op (a v) = 0) (hL' : ∀ u v, (L u).op (b v) = b (D' u v))
    (hg : ∀ r v, g (r • v) = f r • g v)
    (hi : ∀ R : H → Prop, (∀ v w, R v → R w → R (v+w)) →
      (∀ (r : T.test.B) (v : M), R (r • a v)) → ∀ z, R z) (v : V(l,N)) :
    (P(k)).log (j (x i)) (E.op i) (w v) =
      ∑ u, (P(k)).log (j (x i)) (E.scalar i) (l (y u)) •
        w ((P(k)).log (l (y u)) (E'.op u) v) := by
  have hp : IsUnit (p : C) := by
    rw [← map_natCast (algebraMap W C)]
    exact IsLocalization.Away.algebraMap_isUnit _
  let u : V(l,N) →+ V(j,M) := ((P(k)).log (j (x i)) (E.op i)).comp w.hom.toAddMonoidHom
  let u' : V(l,N) →+ V(j,M) := AddMonoidHom.mk' (fun v =>
    ∑ r, (P(k)).log (j (x i)) (E.scalar i) (l (y r)) •
      w ((P(k)).log (l (y r)) (E'.op r) v)) (by
        intro v w
        simp only [map_add,smul_add,Finset.sum_add_distrib])
  refine clear_eq hp hd u u' ?_ v
  intro z
  have he := direction_identity E T f g a φ i J L hφ ha hJ hL hg hh
    (E.chain i h₀ h₁ T f hf hl hr hh) hi (b z)
  have heq (v : V(l,N)) : φ.hom (w v) = ψ.hom v :=
    congrArg (fun t => t v) hw
  erw [← hψ,← heq,Iso.hom_inv_id_apply,totalTerm_apply T g k J L,term_zero _ _ _ _ _ (hJ' z),zero_add] at he
  apply (ConcreteCategory.isIso_iff_bijective φ.hom).mp inferInstance |>.1
  change φ.hom ((P(k)).log (j (x i)) (E.op i) (w (gen l N z))) =
    φ.hom (∑ r, (P(k)).log (j (x i)) (E.scalar i) (l (y r)) •
      w ((P(k)).log (l (y r)) (E'.op r) (gen l N z)))
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hc := E.log_scalar i (G.lift.t r)
  rw [← E'.coord] at hc
  rw [map_smul,heq,hc]
  exact congrArg (_ • ·) (direction_eval E' (reversePair T) g b ψ (L r) hψ (hb r) (hL' r) z)

end Horizontal
end Masullo.ADII.Scholze.PComplete
