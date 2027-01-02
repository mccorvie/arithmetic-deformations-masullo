module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback.Adams
public import Masullo.PartII.Chapter3.PrimewiseComparison.Reduced
import Masullo.PartII.Chapter3.Comparisons.Classical.Laurent.BaseChange
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import TauCeti.RingTheory.AdicCompletion.Algebra
import Masullo.PartII.Chapter3.PrimeBase.PrimePrism

/-! The residue point of a crystalline base change. The Adams pullback
specializes along b to the pullback by the divided power map ψ followed
by the ordinary coefficient map to D/H. -/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.CrystallinePullback

open CategoryTheory PrimeComparison TauCeti
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Cech

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)}

/-- The residue points of a relative Čech diagram are natural in the simplex.
The two composites agree on T/H and on a generating set. -/
theorem relativeCech_respects (D : RelativeCech p R) {a b : SimplexCategory} (θ : a ⟶ b) :
    Respects (D.point a) (D.point b) (D.rings.map θ) := by
  refine ⟨D.natural_delta θ, ?_⟩
  let f := (D.rings.map θ).hom
  let L := H.map (algebraMap T (D.rings.obj a))
  let M := H.map (algebraMap T (D.rings.obj b))
  have hk : L ≤ M.comap f.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap]
    exact (Ideal.map_map _ _).trans_le (congrArg (fun g => H.map g) f.comp_algebraMap).le
  let j := Ideal.quotientMap M f.toRingHom hk
  let c := (Ideal.quotientMap M (algebraMap T (D.rings.obj b)) Ideal.le_comap_map)
  let := c.toAlgebra
  have h₀ (x : T ⧸ H) : (D.point b).mark (algebraMap (T ⧸ H) R x) = c x := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (D.point b).over_base t
  have h₁ (x : T ⧸ H) : j ((D.point a).mark (algebraMap (T ⧸ H) R x)) = c x := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [(D.point a).over_base]
    exact congrArg (Ideal.Quotient.mk M) (f.commutes t)
  let g₀ : R →ₐ[T ⧸ H] (D.rings.obj b) ⧸ M := { (D.point b).mark with commutes' := h₀ }
  let g₁ : R →ₐ[T ⧸ H] (D.rings.obj b) ⧸ M := { j.comp (D.point a).mark with commutes' := h₁ }
  have he : g₀ = g₁ := by
    apply AlgHom.ext_of_adjoin_eq_top D.generates
    intro x hx
    let i : D.generators := ⟨x, hx⟩
    refine (D.residue b (θ.toOrderHom 0, i)).symm.trans ?_
    refine Eq.trans ?_ (congrArg j (D.residue a (0, i)))
    exact congrArg (Ideal.Quotient.mk M) (D.substitution θ (0, i)).symm
  exact fun r x hx => (DFunLike.congr_fun he r).trans (congrArg j hx)

/-- Paper: Complete Equation (II.3.8.2.4), p. 208. The representing property
of a relative Čech–Alexander diagram determines an indexed family with the
same cosimplicial ring. -/
theorem relativeCech_family (D : RelativeCech p R) :
    ∃ F : Family p (fun i : D.generators => i.val), Nonempty (F.rings ≅ D.rings) := by
  let F : Family p (fun i : D.generators => i.val) := ⟨fun a =>
    { ring := D.rings.obj a
      point := D.point a
      x := D.lifts a
      residue := D.residue a
      universal := fun Q Z t ht => by
        obtain ⟨f, ⟨hf, hx, hm⟩, hu⟩ := D.universal a Q Z t ht
        exact ⟨f, ⟨⟨hf, hm⟩, hx⟩, fun g hg => hu g ⟨hg.1.1, hg.2, hg.1.2⟩⟩ }⟩
  refine ⟨F, ⟨NatIso.ofComponents (fun a => Iso.refl (D.rings.obj a)) ?_⟩⟩
  intro a b θ
  have h : F.rings.map θ = D.rings.map θ :=
    (F.step θ).unique (F.step_spec θ) ⟨relativeCech_respects D θ, D.substitution θ⟩
  exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

end Cech

section Completion

variable {p : Nat.Primes} {C T V : Type u} [CommRing C] [CommRing T] [CommRing V]
    [Algebra C T] [Algebra C V]

/-- A tensor product over a ring killing p does not change when the second
factor is p-completed. -/
private def tensor_completion (hp : (p.val : V) = 0) :
    (V ⊗[C] T) ≃ₐ[V] (V ⊗[C] AdicCompletion (Ideal.span {(p.val : T)}) T) := by
  let P := Ideal.span {(p.val : T)}
  let U := AdicCompletion P T
  let i := IsScalarTower.toAlgHom C T U
  let f := Algebra.TensorProduct.map (AlgHom.id V V) i
  let j : T →ₐ[C] V ⊗[C] T := Algebra.TensorProduct.includeRight
  have hj : P.map j ≤ ⊥ := by
    have hz : (p.val : V ⊗[C] T) = 0 :=
      (map_natCast (algebraMap V _) p.val).symm.trans
        ((congrArg (algebraMap V _) hp).trans (map_zero _))
    rw [Ideal.map_span, Set.image_singleton, map_natCast, hz, Ideal.span_singleton_zero]
  have hq := AdicCompletion.exists_algHom_of_isAdicComplete P ⊥ j hj
  let g := AlgHom.liftEquiv C V U (V ⊗[C] T) hq.choose
  have hg (x : T) : g (1 ⊗ₜ[C] i x) = j x :=
    (AlgHom.liftEquiv_tmul hq.choose 1 (i x)).trans ((one_smul _ _).trans (hq.choose_spec x))
  have hgf : g.comp f = AlgHom.id V _ :=
    Algebra.TensorProduct.ext_ring (AlgHom.ext hg)
  have hfg : f.comp g = AlgHom.id V _ := by
    apply Algebra.TensorProduct.ext_ring
    apply AdicCompletion.algHom_ext_of_isHausdorff P (Submodule.fg_span_singleton _) ⊥
    · exact fun x => congrArg f (hg x)
    · intro x hx
      have hz : j x = 0 := Ideal.mem_bot.mp (hj (Ideal.mem_map_of_mem j hx))
      exact Ideal.mem_bot.mpr ((congrArg f ((hg x).trans hz)).trans (map_zero f))
  exact AlgEquiv.ofAlgHom f g hfg hgf

end Completion

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
    {N : Normalization G} {V : Chart G R} {p : Nat.Primes} [Fact p.val.Prime]

local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "Cₚ" => B ⧸ Ideal.map (algebraMap A B) (G.J p)
local notation:max "coord" V:arg => fun i : Chart.generators V => pullbackCoordinate G R p i.val

section Family

variable [δ : DeltaRing p.val (CompletedBase G p)]

/-- The marked Čech–Alexander diagram over the completed base, with its
points indexed by the generators of the chart. Its terms are flat. -/
theorem cechAlexander_family (Z : MarkedDiagram N V p) (hZ : Z.IsCechAlexander)
    (hδ : ∀ b : B, δ.delta b = (completedBaseEquiv G p).symm
      ((G.completedDeltaRing p (N.bounded p)).delta (completedBaseEquiv G p b))) :
    ∃ D : Family (R := adamsPullback G R p) p (coord V),
      (∀ a, Module.Flat B (D.atDeg a).ring) ∧ Nonempty (D.rings ≅ Z.algebras) := by
  let X (a : SimplexCategory) : RelativeMark p (adamsPullback G R p) (Z.algebras.obj a) :=
    { delta := (Z.point a).delta
      prism := (Z.point a).prism
      bounded := (Z.point a).bounded
      ideal_eq := (Z.point a).ideal_eq
      delta_base := fun b => ((Z.point a).base_delta b).trans
        (congrArg (algebraMap B _) (hδ b).symm)
      mark := (Z.point a).mark
      over_base := (Z.point a).over }
  let M (a : SimplexCategory) : Model (R := adamsPullback G R p) p (copies (coord V) a) :=
    { ring := Z.algebras.obj a
      point := X a
      x := Z.lift a
      residue := Z.residue a
      universal := fun Q W t ht => by
        let W' : Marking (R := R) N p Q :=
          { delta := W.delta
            prism := W.prism
            bounded := W.bounded
            ideal_eq := W.ideal_eq
            base_delta := fun b => (W.delta_base b).trans (congrArg (algebraMap B Q) (hδ b))
            mark := W.mark
            over := W.over_base }
        exact hZ a Q W' t ht }
  let D : Family (R := adamsPullback G R p) p (coord V) := ⟨M⟩
  refine ⟨D, cechAlexander_flat_completedBase Z hZ, ⟨NatIso.ofComponents
    (fun a => Iso.refl (Z.algebras.obj a)) ?_⟩⟩
  intro a c θ
  have h : D.rings.map θ = Z.algebras.map θ :=
    (D.step θ).unique (D.step_spec θ) ⟨Z.compatible θ, Z.substitution θ⟩
  exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

end Family

variable {D : Type u} [CommRing D] [δD : DeltaRing p.val D]

/-- A map which intertwines the coefficient Frobenius maps is a δ-map
when p is regular on its target. -/
theorem completedBase_deltaMap (N : Normalization G) (hr : IsRegular (p.val : D)) (b : B →+* D)
    (hφ : ∀ x, b (completedFrobenius p N x) = DeltaRing.frobenius p.val D (b x)) :
    letI := (completedBase_delta N p).choose
    DeltaRing.IsDeltaMap p.val b := by
  let := (completedBase_delta N p).choose
  apply (DeltaRing.isDeltaMap_iff_comp_frobenius hr _).mpr
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply, ← hφ]
  apply congrArg b
  let := G.completedDeltaRing p (N.bounded p)
  let e := completedBaseEquiv G p
  change DeltaRing.frobenius p.val B x = e.symm (DeltaRing.frobenius p.val _ (e x))
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
    map_natCast, e.symm_apply_apply, (completedBase_delta N p).choose_spec]

/-- Paper: Complete Equation (II.3.8.2.5), p. 208. The change of marked
points along b. On special fibres it is the pullback by ψ after the
ordinary map u : A/I → D/H, where ψ(x mod H) = xᵖ mod p. -/
theorem crystalline_change (N : Normalization G) (hr : IsRegular (p.val : D)) (b : B →+* D)
    (hJ : Ideal.map b J = pI D)
    (hφ : ∀ x, b (completedFrobenius p N x) = DeltaRing.frobenius p.val D (b x))
    (H : Ideal D) (hI : G.I ≤ H.comap (b.comp (toCompletedBase G p)))
    (ψ : D ⧸ H →+* D ⧸ pI D)
    (hψ : ∀ x : D, ψ (Ideal.Quotient.mk H x) = Ideal.Quotient.mk _ (x ^ p.val)) :
    letI := (completedBase_delta N p).choose
    Nonempty (Change p b (adamsPullback G R p)
      (fibre (ψ.comp (Ideal.quotientMap H (b.comp (toCompletedBase G p)) hI)) R)) := by
  let := (completedBase_delta N p).choose
  let u := Ideal.quotientMap H (b.comp (toCompletedBase G p)) hI
  let k := D ⧸ pI D
  let ρ : Cₚ →+* k := Ideal.quotientMap (pI D) b (Ideal.map_le_iff_le_comap.mp hJ.le)
  have hp : (p.val : k) = 0 := (map_natCast (Ideal.Quotient.mk (pI D)) p.val).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  have hs : ρ.comp (completedResidue G p) = ψ.comp u := by
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h : ρ (completedResidue G p (Ideal.Quotient.mk G.I a)) =
        Ideal.Quotient.mk (pI D) (b (toCompletedBase G p (G.phi p a))) :=
      congrArg ρ (completedResidue_mk G p a)
    let f := ((Ideal.Quotient.mk (pI D)).comp b).comp (toCompletedBase G p)
    have hf : f (p.val : A) = 0 := (map_natCast f _).trans hp
    have h' : f (G.phi p a) = f a ^ p.val := by
      rw [GlobalPrism.phi, G.special.coe_adamsRingHom p.property.ne_zero,
        adams_eq_pow_add_delta G.lambda G.special p, map_add, map_pow, map_mul, hf, zero_mul,
        add_zero]
    exact h.trans (h'.trans ((map_pow (Ideal.Quotient.mk (pI D)) _ p.val).symm.trans
      (hψ (b (toCompletedBase G p a))).symm))
  let := ρ.toAlgebra
  let := (ψ.comp u).toAlgebra
  let := (completedResidue G p).toAlgebra
  let : IsScalarTower (A ⧸ G.I) Cₚ k := IsScalarTower.of_algebraMap_eq' hs.symm
  let e := tensor_completion (p := p) (C := Cₚ) (T := Cₚ ⊗[A ⧸ G.I] R) hp
  let d := Algebra.TensorProduct.cancelBaseChange (A ⧸ G.I) Cₚ k k R
  exact Change.of_tensor (completedBase_deltaMap N hr b hφ) hJ ρ (fun _ => rfl)
    (adamsPullback G R p) (fibre (ψ.comp u) R) (d.symm.trans e)

end Masullo.ADIV.Interpolation.CrystallinePullback
