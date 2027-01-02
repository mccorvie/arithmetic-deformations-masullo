module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Toric
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Fractions
import Masullo.PartII.Chapter3.PrimewiseComparison.Frob
import TauCeti.RingTheory.AdicCompletion.Algebra

/-! Complete II.3.8.2.5, p. 208. The map from the Adams diagonal to the
completed PD envelopes over a crystalline target, natural for all
substitutions of the vertices. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison
namespace CrystallineTarget

open Crystalline CategoryTheory MvPolynomial TauCeti DeltaRing CrystallineChange
open Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G}
    {p : Nat.Primes} [Fact p.val.Prime]
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
    {D : Type u} [CommRing D] [DeltaRing p.val D] (S : CrystallineTarget N p D)
    (Z : MarkedDiagram N V p)

local notation "B" => CompletedBase G p

section Universal

variable {T : Type u} [CommRing T] [DeltaRing p.val T] [IsAdicComplete (Ideal.span {(p.val : T)}) T]

/-- The completed Adams diagonal is universal for maps on the unraised
variables such that Frobenius raises them to the p-th power and sends the
residue ideal into (p). -/
theorem adams_lift
    (hZ : Z.IsAdamsDiagonal) (c : D →+* T) (hc : IsDeltaMap p.val c)
    (hr : IsLeftRegular (p.val : T)) (a : SimplexCategory)
    (f : MvPolynomial (Fin (a.len+1) × V.generators) A →+* T)
    (hC : ∀ x, f (C x) = c (S.b (toCompletedBase G p x)))
    (hX : ∀ i, DeltaRing.frobenius p.val T (f (X i)) = f (X i) ^ p.val)
    (hK : ∀ x ∈ RingHom.ker (V.augmentation a.len), (p.val : T) ∣ DeltaRing.frobenius p.val T (f x)) :
    ∃ g : Z.algebras.obj a →+* T, ∀ x, g (Z.polynomialMap hZ a x) = f x := by
  obtain ⟨g, hg, _⟩ := envelope_lift_existsUnique N (V.toric a.len)
    (RingHom.ker (V.augmentation a.len)) p hr f (S.poly_delta V c hc hr a.len f hC hX)
    (S.poly_generator V c a.len f hC) p.val (S.poly_nilpotent V c a.len f hC)
    (fun x hx => (S.poly_adams V c hc a.len f hC hX x).symm ▸ hK x hx) G.locallyPrincipal.fg
  refine ⟨g.comp (hZ.choose a).symm.toRingHom, fun x => ?_⟩
  exact (congrArg g ((hZ.choose a).symm_apply_apply _)).trans (RingHom.congr_fun hg x)

/-- Maps out of the completed Adams diagonal agree if they agree on the
unraised variables. -/
theorem adams_ext
    (hZ : Z.IsAdamsDiagonal) (c : D →+* T) (hc : IsDeltaMap p.val c)
    (hr : IsLeftRegular (p.val : T)) (a : SimplexCategory)
    (f : MvPolynomial (Fin (a.len+1) × V.generators) A →+* T)
    (hC : ∀ x, f (C x) = c (S.b (toCompletedBase G p x)))
    (hX : ∀ i, DeltaRing.frobenius p.val T (f (X i)) = f (X i) ^ p.val) {g h : Z.algebras.obj a →+* T}
    (hb : ∀ x, h (Z.polynomialMap hZ a (C x)) = c (S.b (toCompletedBase G p x)))
    (he : ∀ x, g (Z.polynomialMap hZ a x) = h (Z.polynomialMap hZ a x)) : g = h := by
  have := envelope_ext N (V.toric a.len)
    (RingHom.ker (V.augmentation a.len)) p hr f (S.poly_delta V c hc hr a.len f hC hX)
    (S.poly_generator V c a.len f hC) p.val (S.poly_nilpotent V c a.len f hC)
    G.locallyPrincipal.fg (g := g.comp (hZ.choose a).toRingHom) (h := h.comp (hZ.choose a).toRingHom)
    (fun x => (hb x).trans (hC x).symm) he
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (hZ.choose a).surjective x
  exact RingHom.congr_fun this y

omit [DeltaRing p.val T] in
/-- Maps out of the completed base are determined on A. -/
theorem base_ext
    (c : D →+* T) {g : B →+* T}
    (h : ∀ x : A, g (toCompletedBase G p x) = c (S.b (toCompletedBase G p x))) : g = c.comp S.b := by
  let I := (G.I.map (toCompletedBase G p)).map (c.comp S.b)
  have hI : I ^ p.val ≤ Ideal.span {(p.val : T)} := by
    have hx : ∃ d ∈ G.I, G.I = Ideal.span {d} := by
      rcases N.principal with h | ⟨d, _, h⟩
      · exact ⟨0, G.I.zero_mem, h.trans Ideal.span_singleton_zero.symm⟩
      · exact ⟨d, h ▸ Ideal.mem_span_singleton_self d, h⟩
    obtain ⟨d, hd, h⟩ := hx
    have he : I = Ideal.span {c (S.b (toCompletedBase G p d))} := by
      change Ideal.map _ (Ideal.map _ _) = _
      rw [Ideal.map_map, h, Ideal.map_span, Set.image_singleton]
      rfl
    rw [he, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
      ← map_pow, ← map_natCast c]
    exact map_dvd c (S.base_nilpotent d hd)
  have := joint_complete p p.val hI
  let J := Ideal.span {(p.val : T)} ⊔ I
  let e := completedBaseEquiv G p
  have cont (k : B →+* T) (hk : ∀ x, k (toCompletedBase G p x) = c (S.b (toCompletedBase G p x))) :
      ((Ideal.span {(p.val : A)} ⊔ G.I).map (algebraMap A (AdicCompletion _ A))).map
        (k.comp e.symm.toRingHom) ≤ J := by
    have hk' : (k.comp e.symm.toRingHom).comp (algebraMap A _) =
        (c.comp S.b).comp (toCompletedBase G p) := RingHom.ext fun x =>
      (congrArg k (e.symm.commutes x)).trans (hk x)
    rw [Ideal.map_map, hk', Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast,
      ← Ideal.map_map]
  have H : g.comp e.symm.toRingHom = (c.comp S.b).comp e.symm.toRingHom := by
    apply AdicCompletion.ringHom_ext (J := J)
      ((Submodule.fg_span_singleton _).sup G.locallyPrincipal.fg)
    · exact Ideal.map_le_iff_le_comap.mp (cont g h)
    · exact Ideal.map_le_iff_le_comap.mp (cont (c.comp S.b) fun _ => rfl)
    · exact RingHom.ext fun x => (congrArg g (e.symm.commutes x)).trans
        ((h x).trans (congrArg (c.comp S.b) (e.symm.commutes x)).symm)
  exact RingHom.ext fun x => (congrArg g (e.symm_apply_apply x)).symm.trans
    ((RingHom.congr_fun H (e x)).trans (congrArg (c.comp S.b) (e.symm_apply_apply x)))

end Universal

section Envelope

variable (V) in
/-- The polynomial map of the diagonal chart into the completed PD
envelope, with coefficients changed along b. -/
@[expose] def coordinates (n : ℕ) :
    MvPolynomial (Fin (n+1) × V.generators) A →+* (S.diagram V).obj ⦋n⦌ :=
  (S.poly V n).comp (MvPolynomial.map (S.b.comp (toCompletedBase G p)))

theorem coordinates_C (n : ℕ) (x : A) : S.coordinates V n (C x) =
    algebraMap D ((S.diagram V).obj ⦋n⦌) (S.b (toCompletedBase G p x)) := by
  rw [coordinates, RingHom.comp_apply, MvPolynomial.map_C, S.poly_C]
  rfl

theorem coordinates_X (n : ℕ) (i) : S.coordinates V n (X i) = S.poly V n (X i) := by
  rw [coordinates, RingHom.comp_apply, MvPolynomial.map_X]

/-- The ordinary presentation of the special fibre extends the diagonal
augmentation along A/I → D/H. -/
theorem presentation_map (n : ℕ) (x : MvPolynomial (Fin (n+1) × V.generators) A) :
    tensorPowerPresentation (S.situation R) (S.presentation V) n
      (MvPolynomial.map (S.b.comp (toCompletedBase G p)) x) = S.coordinate R (V.augmentation n x) := by
  let l := ((tensorPowerPresentation (S.situation R) (S.presentation V) n).toRingHom).comp
    (MvPolynomial.map (S.b.comp (toCompletedBase G p)))
  have h : l = (S.coordinate R).comp (V.augmentation n) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have h1 : V.augmentation n (C a) = algebraMap (A ⧸ G.I) R (Ideal.Quotient.mk G.I a) :=
        eval₂Hom_C _ _ _
      refine Eq.trans ?_ (congrArg (S.coordinate R) h1).symm
      change (tensorPowerPresentation (S.situation R) (S.presentation V) n)
        (MvPolynomial.map (S.b.comp (toCompletedBase G p)) (C a)) = _
      rw [MvPolynomial.map_C, S.coordinate_algebraMap]
      exact (tensorPowerPresentation (S.situation R) (S.presentation V) n).commutes _
    · intro i
      have h1 : V.augmentation n (X i) = i.2.val := eval₂Hom_X' _ _ _
      refine Eq.trans ?_ (congrArg (S.coordinate R) h1).symm
      refine (congrArg (tensorPowerPresentation (S.situation R) (S.presentation V) n)
        (MvPolynomial.map_X (S.b.comp (toCompletedBase G p)) i)).trans ?_
      exact (congrArg (S.presentation V) (rename_X Prod.snd i)).trans (aeval_X _ i.2)
  exact RingHom.congr_fun h x

/-- The map from the Adams diagonal to the completed PD envelope over D,
which is the identity on the unraised variables. -/
theorem adamsMap_exists
    (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) :
    ∃ g : Z.algebras.obj a →+* (S.diagram V).obj a,
      (∀ x, g (Z.polynomialMap hZ a x) = S.coordinates V a.len x) ∧
      ∀ x : B, g (algebraMap B _ x) = algebraMap D _ (S.b x) := by
  obtain ⟨δ, hc, hX, hK⟩ := S.envelope_delta V a.len
  have hcomp : IsAdicComplete (Ideal.span {(p.val : (S.diagram V).obj a)}) ((S.diagram V).obj a) :=
    S.envelope_complete V a.len
  have hr : IsLeftRegular (p.val : (S.diagram V).obj a) := S.envelope_regular V a.len
  let : DeltaRing p.val ((S.diagram V).obj a) := δ
  obtain ⟨g, hg⟩ := S.adams_lift Z hZ (T := (S.diagram V).obj a) (algebraMap D _) hc hr a
    (S.coordinates V a.len) (S.coordinates_C a.len) (fun i => by
      have h : delta p.val (S.coordinates V a.len (X i)) = 0 := by
        rw [S.coordinates_X]; exact hX i
      rw [frobenius_apply, h, mul_zero, add_zero]) (fun x hx => hK _ (RingHom.mem_ker.mpr
        ((S.presentation_map a.len x).trans
          ((congrArg _ (RingHom.mem_ker.mp hx)).trans (map_zero _)))))
  refine ⟨g, hg, fun x => ?_⟩
  have h := S.base_ext (T := (S.diagram V).obj a) (algebraMap D _) (g := g.comp (algebraMap B _))
    (fun x => by
      have h1 := hZ.choose_spec.1 a x
      exact (congrArg g h1).symm.trans ((hg (C x)).trans (S.coordinates_C a.len x)))
  exact RingHom.congr_fun h x

/-- The map from the Adams diagonal to the completed PD envelope over D. -/
def adamsMap
    (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) : Z.algebras.obj a →+* (S.diagram V).obj a :=
  (S.adamsMap_exists Z hZ a).choose

theorem adamsMap_poly
    (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) (x) :
    S.adamsMap Z hZ a (Z.polynomialMap hZ a x) = S.coordinates V a.len x :=
  (S.adamsMap_exists Z hZ a).choose_spec.1 x

theorem adamsMap_base
    (hZ : Z.IsAdamsDiagonal) (a : SimplexCategory) (x : B) :
    S.adamsMap Z hZ a (algebraMap B _ x) = algebraMap D _ (S.b x) :=
  (S.adamsMap_exists Z hZ a).choose_spec.2 x

/-- The maps commute with every substitution of the vertices. -/
theorem adamsMap_natural
    (hZ : Z.IsAdamsDiagonal) {a b : SimplexCategory} (θ : a ⟶ b) (x : Z.algebras.obj a) :
    S.adamsMap Z hZ b ((Z.algebras.map θ).hom x) =
      ((S.diagram V).map θ).hom (S.adamsMap Z hZ a x) := by
  obtain ⟨δ, hc, hX, hK⟩ := S.envelope_delta V b.len
  have hcomp : IsAdicComplete (Ideal.span {(p.val : (S.diagram V).obj b)}) ((S.diagram V).obj b) :=
    S.envelope_complete V b.len
  have hr : IsLeftRegular (p.val : (S.diagram V).obj b) := S.envelope_regular V b.len
  let : DeltaRing p.val ((S.diagram V).obj b) := δ
  let s := fun i : Fin (a.len+1) × V.generators => (θ.toOrderHom i.1, i.2)
  let g := (S.adamsMap Z hZ b).comp (Z.algebras.map θ).hom.toRingHom
  let h := ((S.diagram V).map θ).hom.toRingHom.comp (S.adamsMap Z hZ a)
  let f := (S.coordinates V b.len).comp (rename s).toRingHom
  have hfC (x : A) : f (C x) = algebraMap D _ (S.b (toCompletedBase G p x)) :=
    (congrArg (S.coordinates V b.len) (rename_C s x)).trans (S.coordinates_C b.len x)
  have hfX (i) : f (X i) = S.poly V b.len (X (s i)) :=
    (congrArg (S.coordinates V b.len) (rename_X s i)).trans (S.coordinates_X b.len (s i))
  have hgf : g.comp (Z.polynomialMap hZ a) = f := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [hfC]
      have h1 : Z.polynomialMap hZ a (C x) = algebraMap B _ (toCompletedBase G p x) :=
        hZ.choose_spec.1 a x
      change S.adamsMap Z hZ b ((Z.algebras.map θ).hom (Z.polynomialMap hZ a (C x))) = _
      rw [h1, AlgHom.commutes, adamsMap_base]
    · intro i
      rw [hfX]
      have h1 : (Z.algebras.map θ).hom (Z.polynomialMap hZ a (X i)) = Z.polynomialMap hZ b (X (s i)) :=
        hZ.choose_spec.2.2.2.2 θ i
      change S.adamsMap Z hZ b ((Z.algebras.map θ).hom (Z.polynomialMap hZ a (X i))) = _
      rw [h1, adamsMap_poly, coordinates_X]
  have hhf : h.comp (Z.polynomialMap hZ a) = f := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [hfC]
      change ((S.diagram V).map θ).hom (S.adamsMap Z hZ a (Z.polynomialMap hZ a (C x))) = _
      rw [adamsMap_poly, coordinates_C]
      exact ((S.diagram V).map θ).hom.commutes _
    · intro i
      rw [hfX]
      change ((S.diagram V).map θ).hom (S.adamsMap Z hZ a (Z.polynomialMap hZ a (X i))) = _
      rw [adamsMap_poly, coordinates_X]
      exact completedPDChart_variable _ _ _ θ i
  have he : g = h := S.adams_ext Z hZ (T := (S.diagram V).obj b) (algebraMap D _) hc hr a f hfC
    (fun i => by
      have h : delta p.val (f (X i)) = 0 := by rw [hfX]; exact hX (s i)
      rw [frobenius_apply, h, mul_zero, add_zero])
    (fun x => (RingHom.congr_fun hhf (C x)).trans (hfC x))
    (fun x => (RingHom.congr_fun hgf x).trans (RingHom.congr_fun hhf x).symm)
  exact RingHom.congr_fun he x

end Envelope

end CrystallineTarget
end Masullo.ADIV.PrimeComparison
