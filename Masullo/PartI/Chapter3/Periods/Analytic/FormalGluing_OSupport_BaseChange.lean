module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Henselization
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Product
public import Mathlib.Algebra.Category.Ring.Under.Basic
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_BaseChange_Imports

/-!
# Base change along an isomorphism modulo all powers of `p`

Paper: Complete Theorem I.3.5.3.2, p. 103. For a map of rings `B ⟶ B'` the functor sending a
`B`-algebra `T` to `B' ⊗ T` preserves binary products and directed colimits. If the map is an
isomorphism modulo every power of `p`, then so is every map from `T` to `B' ⊗ T`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits TensorProduct
universe v u

variable {B B' : CommRingCat.{u}} (f : B ⟶ B')

/-- Base change along a ring map, with values in algebras over the source. -/
@[expose] public def pushChange : Under B ⥤ Under B :=
  letI := f.hom.toAlgebra
  CommRingCat.tensorProd B B' ⋙ Under.map f

/-- The canonical map from an algebra to its base change. -/
@[expose] public def toPushChange : 𝟭 (Under B) ⟶ pushChange f :=
  letI := f.hom.toAlgebra
  { app := fun _ ↦ Under.homMk
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := B) (A := B') (B := _)).toRingHom)
      (CommRingCat.hom_ext (RingHom.ext fun x ↦
        ((Algebra.TensorProduct.includeRight (R := B) (A := B') (B := _)).commutes x)))
    naturality := fun _ _ a ↦ Under.UnderMorphism.ext (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (show (1 : B') ⊗ₜ[B] (a.right.hom x) = Algebra.TensorProduct.map (AlgHom.id B' B')
        (CommRingCat.toAlgHom a) ((1 : B') ⊗ₜ[B] x) from rfl))) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The base change squares are pushout squares. -/
public theorem push_square {S T : Under B} (a : S ⟶ T) :
    IsPushout ((toPushChange f).app S).right a.right ((pushChange f).map a).right
      ((toPushChange f).app T).right := by
  let := f.hom.toAlgebra
  have hS := CommRingCat.isPushout_tensorProduct B B' S
  have hT := CommRingCat.isPushout_tensorProduct B B' T
  have w : S.hom ≫ a.right = T.hom := Under.w a
  have hv : CommRingCat.ofHom (algebraMap B S) ≫ a.right = CommRingCat.ofHom (algebraMap B T) := w
  refine IsPushout.of_top (h₁₁ := CommRingCat.ofHom (algebraMap B B'))
    (v₁₁ := CommRingCat.ofHom (algebraMap B S))
    (v₁₂ := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := B) (A := B') (B := S)))
    ?_ (Under.UnderMorphism.ext_iff.mp ((toPushChange f).naturality a).symm) hS
  rw [hv]
  have key : ∀ g, g = CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := B) (A := B') (B := T)) →
      IsPushout (CommRingCat.ofHom (algebraMap B B')) (CommRingCat.ofHom (algebraMap B T)) g
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := B) (A := B')
          (B := T)).toRingHom) := fun g hg ↦ hg ▸ hT
  refine key _ (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  change Algebra.TensorProduct.map (AlgHom.id B' B') (CommRingCat.toAlgHom a) (x ⊗ₜ[B] 1) = x ⊗ₜ 1
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl

private theorem under_square {S T : Under B} (a : S ⟶ T) :
    IsPushout ((toPushChange f).app S) a ((pushChange f).map a) ((toPushChange f).app T) :=
  IsPushout.of_map (Under.forget B) ((toPushChange f).naturality a).symm (push_square f a)

private theorem push_pair {T T₁ T₂ : Under B} (a₁ : T ⟶ T₁) (a₂ : T ⟶ T₂)
    (h : Function.Bijective (fun x : T.right ↦ (a₁.right.hom x, a₂.right.hom x))) :
    Function.Bijective (fun x : ((pushChange f).obj T).right ↦
      (((pushChange f).map a₁).right.hom x, ((pushChange f).map a₂).right.hom x)) := by
  let := f.hom.toAlgebra
  let l : T →ₗ[B] T₁ × T₂ :=
    (CommRingCat.toAlgHom a₁).toLinearMap.prod (CommRingCat.toAlgHom a₂).toLinearMap
  let e := (LinearEquiv.lTensor B' (LinearEquiv.ofBijective l h)).trans
    (TensorProduct.prodRight B B B' T₁ T₂)
  have : (fun x : B' ⊗[B] T ↦ (Algebra.TensorProduct.map (AlgHom.id B' B')
      (CommRingCat.toAlgHom a₁) x, Algebra.TensorProduct.map (AlgHom.id B' B')
      (CommRingCat.toAlgHom a₂) x)) = e := by
    funext x
    induction x with
    | add x y hx hy => rw [map_add e, ← hx, ← hy, map_add, map_add]; rfl
    | tmul x y => rfl
  change Function.Bijective (fun x : B' ⊗[B] T ↦ (Algebra.TensorProduct.map (AlgHom.id B' B')
      (CommRingCat.toAlgHom a₁) x, Algebra.TensorProduct.map (AlgHom.id B' B')
      (CommRingCat.toAlgHom a₂) x))
  rw [this]
  exact e.bijective

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Splitting of binary products survives
precomposition with base change. -/
public theorem splits_push {F : Under B ⥤ AddCommGrpCat.{v}} (h : SplitsPairs F) :
    SplitsPairs (pushChange f ⋙ F) :=
  fun a₁ a₂ hb ↦ h _ _ (push_pair f a₁ a₂ hb)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Compatibility with directed colimits survives
precomposition with base change. -/
public theorem continuous_push {F : Under B ⥤ AddCommGrpCat.{v}} (h : DirectedContinuous F) :
    DirectedContinuous (pushChange f ⋙ F) := by
  intro I _ _ _ G c hc
  obtain ⟨hc⟩ := hc
  have : CategoryTheory.IsConnected I := IsFiltered.isConnected I
  have : PreservesColimitsOfShape I (pushChange f) :=
    Masullo.ADIV.Interpolation.NearbyCycles.Descent.ValuativeUnder.preserves_connected
      (pushChange f) (toPushChange f) (under_square f) I
  exact h ((pushChange f).mapCocone c) ⟨isColimitOfPreserves (Under.forget B)
    (isColimitOfPreserves (pushChange f) (isColimitOfReflects (Under.forget B) hc))⟩

section Powers
variable {f} {p : ℕ}

private theorem mod_equiv (hf : IsoModPowers p f) (n : ℕ) : ∃ e : (B ⧸ Ideal.span {(p : B)^n}) ≃+*
    (B' ⧸ Ideal.span {(p : B')^n}), ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f.hom x) := by
  have hk : ∀ a ∈ Ideal.span {(p : B)^n}, Ideal.Quotient.mk (Ideal.span {(p : B')^n}) (f.hom a) = 0 := by
    intro a ha
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
    have := map_dvd f.hom (Ideal.mem_span_singleton.mp ha)
    rwa [map_pow, map_natCast] at this
  let g := Ideal.Quotient.lift (Ideal.span {(p : B)^n}) ((Ideal.Quotient.mk _).comp f.hom) hk
  have hg : Function.Bijective g := by
    constructor
    · refine (injective_iff_map_eq_zero g).mpr fun x hx ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        (hf.1 n x (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))))
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, hx⟩ := hf.2 n y
      exact ⟨Ideal.Quotient.mk _ x, ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
        (Ideal.mem_span_singleton.mpr hx)).symm⟩
  exact ⟨RingEquiv.ofBijective g hg, fun _ ↦ rfl⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. An isomorphism modulo every power of `p` stays
one after any base change. -/
public theorem iso_mod_push (hf : IsoModPowers p f) (T : Under B) :
    IsoModPowers p ((toPushChange f).app T).right := by
  let := f.hom.toAlgebra
  constructor
  · intro n t ht
    obtain ⟨e, he⟩ := mod_equiv hf n
    let Q := T.right ⧸ Ideal.span {(p : T.right)^n}
    have hk : ∀ a ∈ Ideal.span {(p : B)^n},
        Ideal.Quotient.mk (Ideal.span {(p : T.right)^n}) (T.hom.hom a) = 0 := by
      intro a ha
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
      have := map_dvd T.hom.hom (Ideal.mem_span_singleton.mp ha)
      rwa [map_pow, map_natCast] at this
    let q : B ⧸ Ideal.span {(p : B)^n} →+* Q :=
      Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp T.hom.hom) hk
    let φ : B' →+* Q := (q.comp e.symm.toRingHom).comp (Ideal.Quotient.mk _)
    have hφ (x : B) : φ (f.hom x) = algebraMap B Q x := by
      change q (e.symm (Ideal.Quotient.mk _ (f.hom x))) = _
      rw [← he, e.symm_apply_apply]
      rfl
    let ψ : B' ⊗[B] T →ₐ[B] Q := Algebra.TensorProduct.lift
      ({ φ with commutes' := hφ } : B' →ₐ[B] Q)
      ({ Ideal.Quotient.mk (Ideal.span {(p : T.right)^n}) with commutes' := fun _ ↦ rfl } :
        T →ₐ[B] Q) fun _ _ ↦ Commute.all _ _
    have hψ : ψ ((1 : B') ⊗ₜ[B] t) = Ideal.Quotient.mk _ t :=
      (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
        ((congrArg (· * _) (map_one φ)).trans (one_mul _))
    have h0 : (p : Q)^n = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : T.right)^n})), ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hd := map_dvd ψ (show ((p : B' ⊗[B] T)^n) ∣ (1 : B') ⊗ₜ[B] t from ht)
    rw [map_pow, map_natCast, h0, zero_dvd_iff, hψ] at hd
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hd)
  · intro n
    change ∀ y : B' ⊗[B] T, ∃ x : T, (p : B' ⊗[B] T)^n ∣ y - (1 : B') ⊗ₜ[B] x
    intro y
    induction y with
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [tmul_add, add_sub_add_comm]; exact dvd_add ha hb⟩
    | tmul b t =>
      obtain ⟨a, c, hc⟩ := hf.2 n b
      refine ⟨algebraMap B T a * t, c ⊗ₜ t, ?_⟩
      have h1 : (1 : B') ⊗ₜ[B] (algebraMap B T a * t) = f.hom a ⊗ₜ[B] t := by
        rw [← Algebra.smul_def, ← smul_tmul, Algebra.smul_def, mul_one]
        rfl
      have h2 : (p : B' ⊗[B] T)^n = ((p : B')^n) ⊗ₜ[B] (1 : T) := by
        rw [← map_natCast (Algebra.TensorProduct.includeLeftRingHom (R := B) (A := B') (B := T)),
          ← map_pow]
        rfl
      rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hc, sub_tmul]

end Powers

end Masullo.Complete.BettiLattices.FormalGluing.Support
