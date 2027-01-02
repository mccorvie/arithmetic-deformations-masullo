module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Squares
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedComparison
public import Masullo.PartII.Chapter2.Globalisation.Restriction
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction

/-!
# Reduction of the mixed diagonal modulo `I`

Complete, Part II, Definition II.3.5.2.1, p. 187, and Theorem II.1.5.3.2, p. 154. Let `X → Y` and
`Y → Spec A₀` be smooth. Then the variables `T_{i,v}`, `Z_{j,w}` form a smooth presentation of
`Γ(W)` over `A₀` (`MixedChart.presentation`), with the ideals `G_r` of the mixed diagonal. So the
reduction theorem for a single diagonal applies to the mixed one.

* `mixedToSystem_bijective`: the ring `D^{a,b}_{U,V;W,Q}` is the factorial completion of this
  presentation.
* `mixedReduction_surjective`, `mixedReduction_ker`: over an `I`-crystalline prism the quotient
  `D^{a,b}/I D^{a,b}` is the factorial completion of the divided power envelope of the special fibre.
* `levelReduction_bijective`: the statement at a finite order `r`, for every prism.
* `mixedReduction_natural`: naturality for all arrows of pairs of charts and both simplicial degrees.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2
open Masullo.ADIV.AllOrders (Substitution)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

/-- The ring `Γ(W)` as an algebra over `A₀`. -/
@[expose] def MixedChart.functions (M : MixedChart g f) : CommAlgCat.{u} (A ⧸ G.I) :=
  letI := (chartScalars (fibreStructure f M.base) M.fibre.U).toAlgebra
  CommAlgCat.of (A ⧸ G.I) M.fibre.U.left.unop

/-- `Γ(W)` is smooth over `A₀`. -/
theorem MixedChart.functions_smooth (M : MixedChart g f) :
    Algebra.Smooth (A ⧸ G.I) M.functions := by
  have := fibreStructure_smooth f M.base
  exact etaleAlgebra_smooth (fibreStructure f M.base) M.fibre.U

private theorem adjoin_top {R S σ τ : Type*} [CommRing R] [CommRing S] [Algebra R S] (y : σ → S)
    (e : τ → σ) (h : ∀ z, ∃ x, MvPolynomial.eval₂Hom (algebraMap R S) (y ∘ e) x = z) :
    Algebra.adjoin R (Set.range y) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro z
  obtain ⟨x, hx⟩ := h z
  exact ⟨MvPolynomial.rename e x, (MvPolynomial.eval₂Hom_rename (algebraMap R S) e y x).trans hx⟩

/-- The values of the variables `T_{i,v}`, `Z_{j,w}` in `Γ(W)`. -/
@[expose] def MixedChart.values (M : MixedChart g f) (a b : ℕ) : M.Variables a b → M.functions :=
  M.generator a b

omit [Smooth g] [Smooth f] in
/-- The values of the variables generate `Γ(W)`. -/
theorem MixedChart.values_adjoin (M : MixedChart g f) (a b : ℕ) :
    Algebra.adjoin (A ⧸ G.I) (Set.range (M.values a b)) = ⊤ :=
  adjoin_top (M.values a b) (fun w : M.fibre.V => M.inFibre a b ((0, w) : Fin (b + 1) × M.fibre.V))
    M.fibre.generates

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The variables `T_{i,v}`, `Z_{j,w}` of the mixed
diagonal form a smooth presentation of `Γ(W)` over `A₀`. -/
@[expose] def MixedChart.presentation (M : MixedChart g f) (a b : ℕ) :
    ADIV.AllOrders.Presentation G M.functions (M.Variables a b) where
  finite := inferInstanceAs (Finite ((Fin (a + 1) × M.base.V) ⊕ (Fin (b + 1) × M.fibre.V)))
  gen := M.values a b
  adjoin := M.values_adjoin a b
  smooth := M.functions_smooth

/-- The ideal of the presentation is that of the mixed diagonal. -/
theorem MixedChart.presentation_K (M : MixedChart g f) (a b : ℕ) :
    (M.presentation a b).K = M.kernel a b := by rfl

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The ideals `G_r` of the presentation are those of the mixed diagonal. -/
theorem MixedChart.presentation_level (M : MixedChart g f) (a b : ℕ) (r : ℕ+) :
    (M.presentation a b).weighted N k r.val = frameIdeal N k (M.frame a b) r :=
  (M.presentation a b).weighted_eq_factorialLevel N k r

/-- The change of variables along an arrow of pairs of charts as a substitution of presentations. -/
@[expose] def MixedChart.substitution {M M' : MixedChart g f} {a a' b b' : SimplexCategory}
    (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') :
    Substitution (M.presentation a.len b.len) (M'.presentation a'.len b'.len) where
  hom := MvPolynomial.rename (MixedChart.substitute s θ η)
  psi n hn x := (Substitution.rename (U := M.presentation a.len b.len)
    (U' := M'.presentation a'.len b'.len)
    { s.pull.hom with commutes' := fun c => RingHom.congr_fun (MixedChart.pull_scalars s) c }
    (MixedChart.substitute s θ η) (fun i => by
      rcases i with i | j
      · exact (ConcreteCategory.congr_hom (MixedChart.baseFunctions_naturality s) i.2.val).symm
      · rfl)).psi n hn x
  kernel := MixedChart.kernel_substitute s θ η

section Limit

variable (M : MixedChart g f) (a b : SimplexCategory)

/-- Every element of a limit over the orders `r` of quotients is determined by its coordinates, and
every compatible family occurs. -/
private theorem orders_sections (P : ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A) :
    (∀ x y : ↑(limit P), (∀ r, (limit.π P r).hom x = (limit.π P r).hom y) → x = y) ∧
      ∀ t : ∀ r, P.obj r, (∀ {r r' : ℕ+ᵒᵈ} (s : r ⟶ r'), (P.map s).hom (t r) = t r') →
        ∃ x : ↑(limit P), ∀ r, (limit.π P r).hom x = t r := by
  have : PreservesLimitsOfShape ℕ+ᵒᵈ (forget (CommAlgCat.{u} A)) :=
    inferInstanceAs (PreservesLimitsOfShape ℕ+ᵒᵈ
      ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat.{u}))
  refine ⟨fun x y h => Concrete.limit_ext P x y h, fun t ht => ?_⟩
  let l := isLimitOfPreserves (forget (CommAlgCat.{u} A)) (limit.isLimit P)
  let t' : (P ⋙ forget (CommAlgCat.{u} A)).sections := ⟨t, fun s => ht s⟩
  exact ⟨(Types.isLimitEquivSections l).symm t', Types.isLimitEquivSections_symm_apply l t'⟩

/-- The Adams algebra of the mixed diagonal is that of the presentation. -/
@[expose] def toAdams : FrameAlgebra N k (M.frame a.len b.len) ≃+*
    ADIV.AllOrders.adams N (M.Variables a.len b.len) k (M.presentation a.len b.len).K :=
  RingEquiv.refl (FrameAlgebra N k (M.frame a.len b.len))

private theorem level_le (r : ℕ+) :
    ((M.presentation a.len b.len).system N k).level r.natPred ≤
      (frameIdeal N k (M.frame a.len b.len) r).comap (toAdams N k M a b).symm.toRingHom :=
  le_of_eq ((congrArg ((M.presentation a.len b.len).weighted N k)
    (PNat.natPred_add_one r)).trans (M.presentation_level N k a.len b.len r))

/-- The ideals `G_{n+1}` of the mixed diagonal are the levels of the tower of the presentation. -/
theorem level_comap (n : ℕ) : frameIdeal N k (M.frame a.len b.len) n.succPNat =
    (((M.presentation a.len b.len).system N k).level n).comap (toAdams N k M a b).toRingHom :=
  (M.presentation_level N k a.len b.len n.succPNat).symm

private theorem level_map {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') (z : FrameAlgebra N k (M.frame a.len b.len)) :
    ((((Functor.curry.obj (mixedLevels g f N k)).obj ((M, a), b)).map s).hom
      (Ideal.Quotient.mk (frameIdeal N k (M.frame a.len b.len) (OrderDual.ofDual r)) z) :
        FrameLevel N k (M.frame a.len b.len) (OrderDual.ofDual r')) =
      Ideal.Quotient.mk (frameIdeal N k (M.frame a.len b.len) (OrderDual.ofDual r')) z := by
  refine congrArg (Ideal.Quotient.mk (frameIdeal N k (M.frame a.len b.len) (OrderDual.ofDual r'))) ?_
  exact (congrArg (fun t => frameMap N k t z) ((mixedFrame g f).map_id ((M, a), b))).trans
    (frameMap_id N k (M.frame a.len b.len) z)

variable {M a b} in
/-- A representative of the coordinate at the order `m` represents the coordinates at all smaller
orders. -/
theorem projection_representative {r m : ℕ+} (h : r ≤ m) (x : mixedRing N k M a b)
    (z : FrameAlgebra N k (M.frame a.len b.len))
    (hz : (mixedProjection N k M a b m).hom x = Ideal.Quotient.mk _ z) :
    (mixedProjection N k M a b r).hom x = Ideal.Quotient.mk _ z :=
  (ConcreteCategory.congr_hom (mixedProjection_transition N k M a b h) x).symm.trans
    ((congrArg (frameLevelMap N k (𝟙 (M.frame a.len b.len)) h).hom hz).trans
      (congrArg (Ideal.Quotient.mk (frameIdeal N k (M.frame a.len b.len) r))
        (frameMap_id N k (M.frame a.len b.len) z)))

/-- The coordinate of `D^{a,b}_{U,V;W,Q}` at the order `n + 1`, modulo the level `n` of the tower of
the presentation. -/
@[expose] def systemCoordinate (n : ℕ) : mixedRing N k M a b →+*
    ADIV.AllOrders.adams N (M.Variables a.len b.len) k (M.presentation a.len b.len).K ⧸
      ((M.presentation a.len b.len).system N k).level n :=
  (Ideal.quotientMap _ (toAdams N k M a b).toRingHom (level_comap N k M a b n).le).comp
    (mixedProjection N k M a b n.succPNat).hom.toRingHom

variable {M a b} in
/-- The coordinates in terms of representatives. -/
theorem systemCoordinate_mk (n : ℕ) (x : mixedRing N k M a b)
    (z : FrameAlgebra N k (M.frame a.len b.len))
    (hz : (mixedProjection N k M a b n.succPNat).hom x = Ideal.Quotient.mk _ z) :
    systemCoordinate N k M a b n x = Ideal.Quotient.mk _ (toAdams N k M a b z) :=
  congrArg (Ideal.quotientMap _ (toAdams N k M a b).toRingHom (level_comap N k M a b n).le) hz

private theorem coordinate_step (n : ℕ) (x : mixedRing N k M a b) :
    ((M.presentation a.len b.len).system N k).step n (systemCoordinate N k M a b (n + 1) x) =
      systemCoordinate N k M a b n x := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective
    ((mixedProjection N k M a b (n + 1).succPNat).hom x)
  have h := projection_representative N k (Nat.succPNat_le_succPNat.mpr (Nat.le_succ n)) x z hz.symm
  rw [systemCoordinate_mk N k (n + 1) x z hz.symm, systemCoordinate_mk N k n x z h]
  rfl

private theorem coordinates_mem (x : mixedRing N k M a b) :
    (RingHom.pi (systemCoordinate N k M a b)) x ∈
      ((M.presentation a.len b.len).system N k).limit := by
  unfold Masullo.System.limit
  rw [TauCeti.mem_ringTowerLimit]
  exact fun n => coordinate_step N k M a b n x

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and Theorem II.1.5.3.2, p. 154. The map from
`D^{a,b}_{U,V;W,Q}` to the factorial completion of the presentation, given by the coordinates. The
coordinate `n` belongs to the order `r = n + 1`. -/
def mixedToSystem :
    mixedRing N k M a b →+* ((M.presentation a.len b.len).system N k).limit :=
  (RingHom.pi (systemCoordinate N k M a b)).codRestrict _ (coordinates_mem N k M a b)

/-- The coordinates of `mixedToSystem`. -/
theorem mixedToSystem_val (x : mixedRing N k M a b) (n : ℕ) :
    (mixedToSystem N k M a b x).val n = systemCoordinate N k M a b n x := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and Theorem II.1.5.3.2, p. 154. The ring
`D^{a,b}_{U,V;W,Q}` is the factorial completion of the smooth presentation of `Γ(W)` by the variables
`T_{i,v}`, `Z_{j,w}`. -/
theorem mixedToSystem_bijective : Function.Bijective (mixedToSystem N k M a b) := by
  let T := (M.presentation a.len b.len).system N k
  obtain ⟨h₁, h₂⟩ := orders_sections ((Functor.curry.obj (mixedLevels g f N k)).obj ((M, a), b))
  constructor
  · intro x y hxy
    have key (n : ℕ) : (mixedProjection N k M a b n.succPNat).hom x =
        (mixedProjection N k M a b n.succPNat).hom y :=
      Ideal.quotientMap_injective' (H := (level_comap N k M a b n).le)
        (level_comap N k M a b n).ge ((mixedToSystem_val N k M a b x n).symm.trans
          ((congrArg (fun w => w.val n) hxy).trans (mixedToSystem_val N k M a b y n)))
    refine h₁ x y fun r => ?_
    have h := key (OrderDual.ofDual r).natPred
    rw [PNat.succPNat_natPred] at h
    exact h
  · intro y
    let t (r : ℕ+ᵒᵈ) : FrameLevel N k (M.frame a.len b.len) (OrderDual.ofDual r) :=
      Ideal.quotientMap _ (toAdams N k M a b).symm.toRingHom (level_le N k M a b (OrderDual.ofDual r))
        (y.val (OrderDual.ofDual r).natPred)
    obtain ⟨x, hx⟩ := h₂ t (fun {r r'} s => by
      have hs : (OrderDual.ofDual r').natPred ≤ (OrderDual.ofDual r).natPred :=
        PNat.natPred_le_natPred.mpr (leOfHom s)
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (y.val (OrderDual.ofDual r).natPred)
      have hz' := T.compat y hs
      rw [← hz, Ideal.Quotient.factor_mk] at hz'
      dsimp only [t]
      rw [← hz, ← hz']
      exact level_map N k M a b s _)
    refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (y.val n)
    refine (systemCoordinate_mk N k n x ((toAdams N k M a b).symm z) ?_).trans hz
    exact (hx (OrderDual.toDual n.succPNat)).trans
      (congrArg (Ideal.quotientMap _ (toAdams N k M a b).symm.toRingHom
        (level_le N k M a b n.succPNat)) hz.symm)

end Limit

/-! ### The reduction modulo `I` -/

section Reduction

variable {M : MixedChart g f} {a b : SimplexCategory}

/-- The map `mixedToSystem` respects the scalars from `A`. -/
theorem mixedToSystem_algebraMap (c : A) :
    mixedToSystem N k M a b (algebraMap A (mixedRing N k M a b) c) =
      ((M.presentation a.len b.len).system N k).of (algebraMap A _ c) :=
  Subtype.ext (funext fun n => systemCoordinate_mk N k n _
    (algebraMap A (FrameAlgebra N k (M.frame a.len b.len)) c)
    ((mixedProjection N k M a b n.succPNat).hom.commutes c))

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The reduction map `ρ` from the Adams algebra of the
mixed diagonal to the divided power envelope of its special fibre exists. -/
theorem exists_mixedReduction (M : MixedChart g f) (a b : ℕ) :
    Nonempty ((M.presentation a b).Reduction N k) :=
  ADIV.AllOrders.exists_reduction_proved (M.presentation a b) N k

variable {N k} (ρ : (M.presentation a.len b.len).Reduction N k)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. The
reduction of `D^{a,b}_{U,V;W,Q}` to the factorial completion `lim_r D/(r! 𝒥^{[r]})` of the divided
power envelope of the special fibre. -/
@[expose] def mixedReduction :
    mixedRing N k M a b →+* (M.presentation a.len b.len).pdLevels.limit :=
  ρ.factorialToPD.comp (mixedToSystem N k M a b)

include ρ in
private theorem factorial_surjective (hG : G.IsICrystalline) :
    Function.Surjective ρ.factorialToPD := by
  let := ADIV.FactorialLimit.limitAlgebra ((M.presentation a.len b.len).system N k) A
  let := (M.presentation a.len b.len).pdLimitAlgebra
  let : SMul (A ⧸ G.I) (((M.presentation a.len b.len).system N k).limit ⧸
      G.I.map (algebraMap A ((M.presentation a.len b.len).system N k).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  intro y
  obtain ⟨z, hz⟩ := (ρ.quotientComparison hG).surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, (ρ.quotientComparison_mk hG x).symm.trans hz⟩

private theorem factorial_ker (hG : G.IsICrystalline)
    (x : ((M.presentation a.len b.len).system N k).limit) : ρ.factorialToPD x = 0 ↔
      x ∈ G.I.map (((M.presentation a.len b.len).system N k).of.comp (algebraMap A _)) := by
  let := ADIV.FactorialLimit.limitAlgebra ((M.presentation a.len b.len).system N k) A
  let := (M.presentation a.len b.len).pdLimitAlgebra
  let : SMul (A ⧸ G.I) (((M.presentation a.len b.len).system N k).limit ⧸
      G.I.map (algebraMap A ((M.presentation a.len b.len).system N k).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  have h := ρ.quotientComparison_mk hG x
  have h' : ρ.quotientComparison hG (Ideal.Quotient.mk _ x) = 0 ↔
      (Ideal.Quotient.mk (G.I.map (algebraMap A ((M.presentation a.len b.len).system N k).limit)) x)
        = 0 := EmbeddingLike.map_eq_zero_iff
  exact ((congrArg (· = 0) h).to_iff.symm.trans h').trans Ideal.Quotient.eq_zero_iff_mem

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. The
reduction is surjective over an `I`-crystalline prism. -/
theorem mixedReduction_surjective (hG : G.IsICrystalline) :
    Function.Surjective (mixedReduction ρ) :=
  (factorial_surjective ρ hG).comp (mixedToSystem_bijective N k M a b).surjective

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. The
kernel of the reduction is `I D^{a,b}_{U,V;W,Q}`. -/
theorem mixedReduction_ker (hG : G.IsICrystalline) :
    RingHom.ker (mixedReduction ρ) = G.I.map (algebraMap A (mixedRing N k M a b)) := by
  let e := RingEquiv.ofBijective _ (mixedToSystem_bijective N k M a b)
  have he : e.toRingHom.comp (algebraMap A (mixedRing N k M a b)) =
      ((M.presentation a.len b.len).system N k).of.comp (algebraMap A _) :=
    RingHom.ext (mixedToSystem_algebraMap N k)
  have hm : (G.I.map (algebraMap A (mixedRing N k M a b))).map e.toRingHom =
      G.I.map (((M.presentation a.len b.len).system N k).of.comp (algebraMap A _)) := by
    rw [Ideal.map_map, he]
  ext x
  refine (factorial_ker ρ hG (mixedToSystem N k M a b x)).trans ?_
  rw [← hm]
  refine ⟨fun h => ?_, fun h => Ideal.mem_map_of_mem e.toRingHom h⟩
  obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp h
  exact e.injective hyx ▸ hy

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1, at a
finite order `r`. For every prism `ρ` identifies `F^{a,b}/(G_r + I F^{a,b})` with the quotient of the
divided power envelope of the special fibre by `ρ(G_r)`. -/
theorem levelReduction_bijective (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (ρ.imageSystem.level n) ρ.hom
      (ρ.reduced_level_eq n).le) :=
  ⟨Ideal.quotientMap_injective' (ρ.reduced_level_eq n).ge,
    Ideal.quotientMap_surjective ρ.surjective⟩

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1, at a
finite order `r`. The ideal `ρ(G_r)` is contained in `r! 𝒥^{[r]}`. -/
theorem levelReduction_le (r : ℕ+) :
    ((M.presentation a.len b.len).weighted N k r.val).map ρ.hom ≤
      (M.presentation a.len b.len).pdLevels.level r.val :=
  ρ.uniform_upper r

section Natural

variable {M' : MixedChart g f} {a' b' : SimplexCategory}

private theorem substitution_polynomial (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b')
    (x : MvPolynomial (M.Variables a.len b.len) A) :
    (toAdams N k M' a' b').symm ((MixedChart.substitution s θ η).map N k
      (toAdams N k M a b (framePolynomial N k (M.frame a.len b.len) x))) =
        framePolynomial N k (M'.frame a'.len b'.len)
          (MvPolynomial.rename (MixedChart.frameHom s θ η).map x) :=
  Subtype.ext (((MixedChart.substitution s θ η).map_val N k _).trans
    ((MixedChart.substitution s θ η).loc_algebraMap N.denoms x))

private theorem substitution_adams (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b')
    (x : FrameAlgebra N k (M.frame a.len b.len)) :
    (MixedChart.substitution s θ η).map N k (toAdams N k M a b x) =
      toAdams N k M' a' b' (frameMap N k (MixedChart.frameHom s θ η) x) :=
  (toAdams N k M' a' b').symm_apply_eq.mp
    (frameMap_unique N k (MixedChart.frameHom s θ η)
      ((toAdams N k M' a' b').symm.toRingHom.comp
        (((MixedChart.substitution s θ η).map N k).toRingHom.comp (toAdams N k M a b).toRingHom))
      (substitution_polynomial s θ η) x)

/-- The comparison with the factorial completion of the presentation is natural. -/
theorem mixedToSystem_natural (s : M ⟶ M') (θ : a ⟶ a') (η : b ⟶ b') (x : mixedRing N k M a b) :
    letI := ADIV.FactorialLimit.limitAlgebra ((M.presentation a.len b.len).system N k) A
    letI := ADIV.FactorialLimit.limitAlgebra ((M'.presentation a'.len b'.len).system N k) A
    mixedToSystem N k M' a' b' ((mixedMap N k s θ η).hom x) =
      (MixedChart.substitution s θ η).completedMap N k (mixedToSystem N k M a b x) := by
  let := ADIV.FactorialLimit.limitAlgebra ((M.presentation a.len b.len).system N k) A
  let := ADIV.FactorialLimit.limitAlgebra ((M'.presentation a'.len b'.len).system N k) A
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((mixedProjection N k M a b n.succPNat).hom x)
  have h := (ConcreteCategory.congr_hom (mixedMap_projection N k s θ η n.succPNat) x).trans
    (congrArg (frameLevelMap N k (MixedChart.frameHom s θ η) (le_refl n.succPNat)).hom hz.symm)
  refine (systemCoordinate_mk N k n _ (frameMap N k (MixedChart.frameHom s θ η) z) h).trans ?_
  refine Eq.trans ?_ ((MixedChart.substitution s θ η).completedMap_val N k _ n).symm
  refine Eq.trans ?_ (congrArg (Ideal.quotientMap _ _ _)
    (systemCoordinate_mk N k n x z hz.symm)).symm
  exact congrArg (Ideal.Quotient.mk _) (substitution_adams s θ η z).symm

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. The
reduction is natural for all arrows of pairs of charts and all maps of the two simplicial degrees. In
particular it commutes with the change of base chart and with the restriction of fibre charts. -/
theorem mixedReduction_natural (ρ' : (M'.presentation a'.len b'.len).Reduction N k) (s : M ⟶ M')
    (θ : a ⟶ a') (η : b ⟶ b') (x : mixedRing N k M a b) :
    letI := (M.presentation a.len b.len).pdLimitAlgebra
    letI := (M'.presentation a'.len b'.len).pdLimitAlgebra
    mixedReduction ρ' ((mixedMap N k s θ η).hom x) =
      (MixedChart.substitution s θ η).pdLimitMap (mixedReduction ρ x) :=
  (congrArg ρ'.factorialToPD (mixedToSystem_natural s θ η x)).trans
    ((MixedChart.substitution s θ η).factorialToPD_natural N k ρ ρ' (mixedToSystem N k M a b x))

end Natural

section DerivedReduction

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

/-- Paper: Complete Theorem II.1.5.3.2, p. 154, for the mixed diagonal of Definition II.3.5.2.1. The
derived reduction of `D^{a,b}_{U,V;W,Q}` modulo `I` is concentrated in degree zero. This holds for
every prism. -/
theorem mixedRing_derived_discrete (M : MixedChart g f) (a b : SimplexCategory) :
    IsIso ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (Ideal.Quotient.mk G.I)).comparison.app
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (mixedRing N k M a b)))) := by
  let := ADIV.FactorialLimit.limitAlgebra ((M.presentation a.len b.len).system N k) A
  let e : mixedRing N k M a b ≃ₐ[A] ((M.presentation a.len b.len).system N k).limit :=
    AlgEquiv.ofBijective { mixedToSystem N k M a b with commutes' := mixedToSystem_algebraMap N k }
      (mixedToSystem_bijective N k M a b)
  let i := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).mapIso e.toLinearEquiv.toModuleIso
  exact (NatTrans.isIso_app_iff_of_iso _ i).mpr
    (M.presentation a.len b.len).completed_derived_discrete

end DerivedReduction

end Reduction

end Masullo.PartII.Chapter3.EtaleMixed
