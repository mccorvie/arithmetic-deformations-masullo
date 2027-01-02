module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Orders
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The quotient `L/(n! J^{[n]} L)` as a relative divided power envelope

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15640–15655).

Let `B` be a ring, `E` the ordinary divided power envelope of an ideal `K` of `B[T]`, and `F` that of the
kernel of `ev : B[T, Z] → S`, where `K` maps into the kernel. We write `(D, J)` and `(L, H)` for the two
divided power rings and `φ : D → L` for the map given by the inclusion of the `T`-variables.

The base `D` may be reduced along any surjection `D → V` of divided power rings whose kernel `N` is a
sub-divided-power ideal (`BaseReduction`). Then `L/(N L)` is the divided power envelope of
`V[Z] → S` relative to `V` (`reductionEnvelope`). The structure map `V[Z] → L/(N L)` is the actual map on
generators: it is the structure map on `V` and sends `Z_j` to the class of `Z_j`.

* For `V = D_n` this is the statement of the paper on `L_n` (`relativeEnvelope`).
* For `n = 1` and `D/J = R` the base is `R` with the zero ideal (`residueEnvelope`).

The argument uses only the universal properties. It does not need `J_n` to be nilpotent.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SpecialDiagonal

open Crystalline DividedPowers

universe u

/-! ### Envelopes over a base with zero divided power ideal -/

section Lift

/-- The image of the zero divided power ideal is contained in every ideal. -/
theorem bot_map_le {B P : Type u} [CommRing B] [CommRing P] (c : botDPRing B →+* P) (K : Ideal P) :
    (botDPRing B).ideal.map c ≤ K :=
  (Ideal.map_bot (f := c)).le.trans bot_le

variable {B P : Type u} [CommRing B] [CommRing P] {c : botDPRing B →+* P} {K : Ideal P}
  (E : DividedPowerEnvelope (botDPRing B) c K (bot_map_le c K))
  {T : DividedPowerRing.{u}}

/-- Every ring map out of a ring with the zero divided power ideal respects divided powers. -/
theorem bot_isDPMorphism (h : botDPRing B →+* T) :
    (botDPRing B).dividedPowers.IsDPMorphism T.dividedPowers h := by
  refine ⟨(Ideal.map_bot (f := h)).le.trans bot_le, fun {k} x hx => ?_⟩
  obtain rfl : x = 0 := Ideal.mem_bot.mp hx
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [(botDPRing B).dividedPowers.dpow_zero (Ideal.zero_mem _), map_one, map_zero,
      T.dividedPowers.dpow_zero (Ideal.zero_mem _)]
  · rw [(botDPRing B).dividedPowers.dpow_eval_zero hk.ne', map_zero,
      T.dividedPowers.dpow_eval_zero hk.ne']

private theorem exists_lift (q : P →+* T) (hq : K ≤ T.ideal.comap q) :
    ∃ f : DPMorphism E.object.dividedPowers T.dividedPowers,
      f.toRingHom.comp E.algebraMap.toRingHom = q := by
  let a : DPMorphism (botDPRing B).dividedPowers T.dividedPowers :=
    .mk' (bot_isDPMorphism (q.comp c))
  let t : IdealPair.HomOver (IdealPair.Hom.ofRingHom c (bot_map_le c K)) (IdealPair.Hom.ofDPMorphism a) :=
    ⟨IdealPair.Hom.ofRingHom q (Ideal.map_le_iff_le_comap.mpr hq), IdealPair.Hom.ext_toRingHom _ _ rfl⟩
  refine ⟨((E.homEquiv T a).symm t).val, ?_⟩
  have h := congrArg Subtype.val ((E.homEquiv T a).apply_symm_apply t)
  rw [E.homEquiv_apply] at h
  exact congrArg IdealPair.Hom.toRingHom h

/-- The universal property of an ordinary divided power envelope: a ring map which carries the ideal
into a divided power ideal extends to the envelope. -/
def envelopeLift (q : P →+* T) (hq : K ≤ T.ideal.comap q) :
    DPMorphism E.object.dividedPowers T.dividedPowers := (exists_lift E q hq).choose

/-- The extension restricts to the given map. -/
theorem envelopeLift_algebraMap (q : P →+* T) (hq : K ≤ T.ideal.comap q) (x : P) :
    (envelopeLift E q hq).toRingHom (E.algebraMap.toRingHom x) = q x :=
  RingHom.congr_fun (exists_lift E q hq).choose_spec x

/-- Maps of divided power rings out of an ordinary envelope agree if they agree on the presenting
ring. -/
theorem envelope_hom_ext {f g : DPMorphism E.object.dividedPowers T.dividedPowers}
    (h : ∀ x : P, f.toRingHom (E.algebraMap.toRingHom x) = g.toRingHom (E.algebraMap.toRingHom x)) :
    f = g := by
  refine envelopeHom_ext E T f g ?_ (RingHom.ext h)
  refine DPMorphism.ext (funext fun x => ?_)
  have hx := RingHom.congr_fun E.algebraMap_comp x
  exact (congrArg f.toRingHom hx.symm).trans ((h (c x)).trans (congrArg g.toRingHom hx))

variable {S : Type u} [CommRing S]

/-- The evaluation of the envelope in a ring with the zero divided power ideal. -/
@[expose] def residueHom (q : P →+* S) (hq : K ≤ RingHom.ker q) :
    DPMorphism E.object.dividedPowers (botDPRing S).dividedPowers :=
  envelopeLift (T := botDPRing S) E q hq

/-- The evaluation `residueHom` on the presenting ring. -/
theorem residueHom_algebraMap (q : P →+* S) (hq : K ≤ RingHom.ker q) (x : P) :
    (residueHom E q hq).toRingHom (E.algebraMap.toRingHom x) = q x :=
  envelopeLift_algebraMap (T := botDPRing S) E q hq x

/-- The evaluation of the envelope in a ring where the ideal becomes zero. It kills all divided
powers of positive order. -/
@[expose] def envelopeResidue (q : P →+* S) (hq : K ≤ RingHom.ker q) : E.object →+* S :=
  (residueHom E q hq).toRingHom

/-- The evaluation on the presenting ring. -/
theorem envelopeResidue_algebraMap (q : P →+* S) (hq : K ≤ RingHom.ker q) (x : P) :
    envelopeResidue E q hq (E.algebraMap.toRingHom x) = q x :=
  residueHom_algebraMap E q hq x

/-- The divided power ideal evaluates to zero. -/
theorem ideal_le_ker_envelopeResidue (q : P →+* S) (hq : K ≤ RingHom.ker q) :
    E.object.ideal ≤ RingHom.ker (envelopeResidue E q hq) := fun _ hx =>
  Ideal.mem_bot.mp ((residueHom E q hq).ideal_comp (Ideal.mem_map_of_mem _ hx))

/-- If the presenting ideal is the kernel of `q`, then the divided power ideal is the kernel of the
evaluation of the envelope. -/
theorem ker_envelopeResidue (q : P →+* S) (hq : K = RingHom.ker q) :
    RingHom.ker (envelopeResidue E q hq.le) = E.object.ideal := by
  refine le_antisymm (fun x hx => ?_) (ideal_le_ker_envelopeResidue E q hq.le)
  obtain ⟨-, p, hp, -, -, hker, -⟩ := dividedPowerEnvelope_factorization (botDPRing B) c K
    (bot_map_le c K) E
  have hzero : E.object.ideal ≤
      RingHom.ker ((Ideal.Quotient.lift K q hq.le).comp p) := fun y hy => by
    have : p y = 0 := RingHom.mem_ker.mp (hker.ge hy)
    exact (congrArg (Ideal.Quotient.lift K q hq.le) this).trans (map_zero _)
  let r : DPMorphism E.object.dividedPowers (botDPRing S).dividedPowers :=
    dpMorphismToBot E.object.dividedPowers ((Ideal.Quotient.lift K q hq.le).comp p) hzero
  have he : residueHom E q hq.le = r := envelope_hom_ext E fun y =>
    (residueHom_algebraMap E q hq.le y).trans
      (congrArg (Ideal.Quotient.lift K q hq.le) (RingHom.congr_fun hp y)).symm
  have hx' : Ideal.Quotient.lift K q hq.le (p x) = 0 :=
    (RingHom.congr_fun (congrArg DPMorphism.toRingHom he) x).symm.trans hx
  refine hker.le (RingHom.mem_ker.mpr ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (p x)
  rw [← hy] at hx' ⊢
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hq.ge hx')

/-- The evaluation of the envelope is surjective if the presentation is. -/
theorem envelopeResidue_surjective (q : P →+* S) (hq : K ≤ RingHom.ker q)
    (hs : Function.Surjective q) : Function.Surjective (envelopeResidue E q hq) := fun s =>
  let ⟨x, hx⟩ := hs s
  ⟨E.algebraMap.toRingHom x, (envelopeResidue_algebraMap E q hq x).trans hx⟩

end Lift

/-! ### Two envelopes of the same pair -/

section Unique

variable {V : DividedPowerRing.{u}} {P : Type u} [CommRing P] {c : V →+* P} {K : Ideal P}

/-- The canonical map between two envelopes of the same pair. -/
@[expose] def envelopeCompare
    {hK : V.ideal.map c ≤ K} (E F : DividedPowerEnvelope V c K hK) :
    DPMorphism E.object.dividedPowers F.object.dividedPowers :=
  ((E.homEquiv F.object F.structureMap).symm
    ⟨F.algebraMap, IdealPair.Hom.ext_toRingHom _ _ F.algebraMap_comp⟩).val

/-- The canonical map is the identity on the presenting ring. -/
theorem envelopeCompare_algebraMap
    {hK : V.ideal.map c ≤ K} (E F : DividedPowerEnvelope V c K hK) (x : P) :
    (envelopeCompare E F).toRingHom (E.algebraMap.toRingHom x) = F.algebraMap.toRingHom x := by
  have h := congrArg Subtype.val ((E.homEquiv F.object F.structureMap).apply_symm_apply
    ⟨F.algebraMap, IdealPair.Hom.ext_toRingHom _ _ F.algebraMap_comp⟩)
  rw [E.homEquiv_apply] at h
  exact RingHom.congr_fun (congrArg IdealPair.Hom.toRingHom h) x

/-- Maps of divided power rings out of an envelope agree if they agree on the presenting ring. -/
theorem relative_hom_ext
    {hK : V.ideal.map c ≤ K} (E : DividedPowerEnvelope V c K hK) {T : DividedPowerRing.{u}}
    {f g : DPMorphism E.object.dividedPowers T.dividedPowers}
    (h : ∀ x : P, f.toRingHom (E.algebraMap.toRingHom x) = g.toRingHom (E.algebraMap.toRingHom x)) :
    f = g := by
  refine envelopeHom_ext E T f g ?_ (RingHom.ext h)
  refine DPMorphism.ext (funext fun x => ?_)
  have hx := RingHom.congr_fun E.algebraMap_comp x
  exact (congrArg f.toRingHom hx.symm).trans ((h (c x)).trans (congrArg g.toRingHom hx))

/-- The canonical map from an envelope to itself is the identity. -/
theorem envelopeCompare_comp
    {hK : V.ideal.map c ≤ K} (E F : DividedPowerEnvelope V c K hK) :
    (envelopeCompare F E).comp (envelopeCompare E F) = .id _ :=
  relative_hom_ext E fun x => (congrArg (envelopeCompare F E).toRingHom
    (envelopeCompare_algebraMap E F x)).trans (envelopeCompare_algebraMap F E x)

/-- Two envelopes of the same pair are isomorphic, by maps of divided power rings in both
directions. -/
@[expose] def envelopeEquiv
    {hK : V.ideal.map c ≤ K} (E F : DividedPowerEnvelope V c K hK) : E.object ≃+* F.object :=
  RingEquiv.ofRingHom (envelopeCompare E F).toRingHom (envelopeCompare F E).toRingHom
    (congrArg DPMorphism.toRingHom (envelopeCompare_comp F E))
    (congrArg DPMorphism.toRingHom (envelopeCompare_comp E F))

/-- The isomorphism of envelopes on the presenting ring. -/
theorem envelopeEquiv_algebraMap
    {hK : V.ideal.map c ≤ K} (E F : DividedPowerEnvelope V c K hK) (x : P) :
    envelopeEquiv E F (E.algebraMap.toRingHom x) = F.algebraMap.toRingHom x :=
  envelopeCompare_algebraMap E F x

/-- The isomorphism of envelopes respects the divided powers. -/
theorem envelopeEquiv_isDPMorphism
    {hK : V.ideal.map c ≤ K} (E F : DividedPowerEnvelope V c K hK) :
    E.object.dividedPowers.IsDPMorphism F.object.dividedPowers
      (envelopeEquiv E F : E.object →+* F.object) :=
  (envelopeCompare E F).isDPMorphism

/-- The inverse isomorphism of envelopes respects the divided powers. -/
theorem envelopeEquiv_symm_isDPMorphism
    {hK : V.ideal.map c ≤ K} (E F : DividedPowerEnvelope V c K hK) :
    F.object.dividedPowers.IsDPMorphism E.object.dividedPowers
      ((envelopeEquiv E F).symm : F.object →+* E.object) :=
  (envelopeCompare F E).isDPMorphism

end Unique

/-! ### Reductions of the base -/

/-- A reduction of a divided power ring `D`: a surjective map `D → V` of divided power rings whose
kernel is a sub-divided-power ideal and for which the ideal of `V` is the image of the ideal of `D`. -/
structure BaseReduction (D : DividedPowerRing.{u}) where
  ring : DividedPowerRing.{u}
  proj : DPMorphism D.dividedPowers ring.dividedPowers
  surjective : Function.Surjective proj.toRingHom
  ideal_le : ring.ideal ≤ D.ideal.map proj.toRingHom
  kernel : Ideal D
  kernel_eq : RingHom.ker proj.toRingHom = kernel
  isSub : D.dividedPowers.IsSubDPIdeal kernel

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The reduction `D → D_n`. -/
@[expose] def truncationReduction (D : DividedPowerRing.{u}) (n : ℕ+) : BaseReduction D where
  ring := truncation D n
  proj := quotientMk (order_isSubDPIdeal D n)
  surjective := Ideal.Quotient.mk_surjective
  ideal_le := le_rfl
  kernel := order D n
  kernel_eq := Ideal.mk_ker
  isSub := order_isSubDPIdeal D n

namespace BaseReduction

variable {D L : DividedPowerRing.{u}} (V : BaseReduction D)
  (φ : DPMorphism D.dividedPowers L.dividedPowers)

/-- The quotient `L/(N L)` of `L` by the kernel `N` of `D → V`. -/
@[expose] def total : DividedPowerRing.{u} :=
  quotientRing L (V.kernel.map φ.toRingHom) (isSubDPIdeal_map_of_isSubDPIdeal φ.isDPMorphism V.isSub)

/-- The quotient map `L → L/(N L)`. -/
@[expose] def totalMk : DPMorphism L.dividedPowers (V.total φ).dividedPowers :=
  quotientMk (isSubDPIdeal_map_of_isSubDPIdeal φ.isDPMorphism V.isSub)

private theorem exists_structure : ∃ j : DPMorphism V.ring.dividedPowers (V.total φ).dividedPowers,
    ∀ x, j.toRingHom (V.proj.toRingHom x) = (V.totalMk φ).toRingHom (φ.toRingHom x) := by
  have hk : RingHom.ker V.proj.toRingHom ≤
      RingHom.ker ((V.totalMk φ).toRingHom.comp φ.toRingHom) := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (V.kernel_eq.le hx))
  let j := V.proj.toRingHom.liftOfSurjective V.surjective ⟨_, hk⟩
  have hj (x : D) : j (V.proj.toRingHom x) = (V.totalMk φ).toRingHom (φ.toRingHom x) :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hk⟩ x
  have hi (y : V.ring) (hy : y ∈ V.ring.ideal) : ∃ x ∈ D.ideal, V.proj.toRingHom x = y :=
    (Ideal.mem_map_iff_of_surjective _ V.surjective).mp (V.ideal_le hy)
  refine ⟨⟨j, Ideal.map_le_iff_le_comap.mpr fun y hy => ?_, fun {k} y hy => ?_⟩, hj⟩
  · obtain ⟨x, hx, rfl⟩ := hi y hy
    exact (congrArg (· ∈ (V.total φ).ideal) (hj x)).mpr (((V.totalMk φ).comp φ).ideal_comp
      (Ideal.mem_map_of_mem _ hx))
  · obtain ⟨x, hx, rfl⟩ := hi y hy
    exact (congrArg ((V.total φ).dividedPowers.dpow k) (hj x)).trans
      ((((V.totalMk φ).comp φ).dpow_comp x hx).trans ((hj _).symm.trans
        (congrArg j (V.proj.dpow_comp x hx).symm)))

/-- The structure map `V → L/(N L)`, a map of divided power rings. -/
def structureHom : DPMorphism V.ring.dividedPowers (V.total φ).dividedPowers :=
  (exists_structure V φ).choose

/-- The structure map on the images of elements of `D`. -/
theorem structureHom_proj (x : D) : (V.structureHom φ).toRingHom (V.proj.toRingHom x) =
    (V.totalMk φ).toRingHom (φ.toRingHom x) := (exists_structure V φ).choose_spec x

/-- For `V = D_n` the structure map is the map `D_n → L_n` induced by `φ`. -/
theorem structureHom_truncation (n : ℕ+) :
    (truncationReduction D n).structureHom φ = relativeStructure φ n :=
  quotientRing_hom_ext (order_isSubDPIdeal D n) fun x =>
    (truncationReduction D n).structureHom_proj φ x

end BaseReduction

/-! ### The relative envelope -/

section Relative

variable {B : Type u} [CommRing B] {σ τ : Type u}
  {c : botDPRing B →+* MvPolynomial σ B} {K : Ideal (MvPolynomial σ B)}
  (E : DividedPowerEnvelope (botDPRing B) c K (bot_map_le c K))
  {S : Type u} [CommRing S] (ev : MvPolynomial (σ ⊕ τ) B →+* S)
  {d : botDPRing B →+* MvPolynomial (σ ⊕ τ) B}
  (F : DividedPowerEnvelope (botDPRing B) d (RingHom.ker ev) (bot_map_le d _))

/-- The presentation of `S` restricted to the `T`-variables. -/
@[expose] def baseEvaluation : MvPolynomial σ B →+* S :=
  ev.comp (MvPolynomial.rename (R := B) Sum.inl).toRingHom

/-- The ideal of the base lies in the kernel of the presentation on the `T`-variables. -/
theorem le_ker_baseEvaluation
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)) :
    K ≤ RingHom.ker (baseEvaluation ev) := fun _ hx => hKS hx

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The map `D → L` sends `J` to `H` and respects
divided powers": the map of envelopes given by the inclusion of the `T`-variables. -/
@[expose] def inclusion
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)) :
    DPMorphism E.object.dividedPowers F.object.dividedPowers :=
  envelopeLift E (F.algebraMap.toRingHom.comp (MvPolynomial.rename (R := B) Sum.inl).toRingHom)
    fun _ hx => F.algebraMap.ideal_comp (Ideal.mem_map_of_mem _ (hKS hx))

/-- The map `D → L` on the presentation of the base. -/
theorem inclusion_algebraMap
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (x : MvPolynomial σ B) :
    (inclusion E ev F hKS).toRingHom (E.algebraMap.toRingHom x) =
      F.algebraMap.toRingHom (MvPolynomial.rename Sum.inl x) :=
  envelopeLift_algebraMap E _ _ x

private theorem exists_value
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : ∃ v : V.ring →+* S, ∀ x : E.object,
    v (V.proj.toRingHom x) = envelopeResidue E
      (baseEvaluation ev) (le_ker_baseEvaluation ev hKS) x := by
  have hk : RingHom.ker V.proj.toRingHom ≤ RingHom.ker (envelopeResidue E
      (baseEvaluation ev) (le_ker_baseEvaluation ev hKS)) := fun x hx =>
    ideal_le_ker_envelopeResidue E _ (le_ker_baseEvaluation ev hKS)
      (V.isSub.isSubideal (V.kernel_eq.le hx))
  exact ⟨V.proj.toRingHom.liftOfSurjective V.surjective ⟨_, hk⟩,
    fun x => RingHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hk⟩ x⟩

/-- The map `V → S` induced by the presentation of `S` on the `T`-variables. -/
def baseValue
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : V.ring →+* S := (exists_value E ev hKS V).choose

/-- The map `V → S` on the images of elements of the base envelope. -/
theorem baseValue_proj
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (x : E.object) : baseValue E ev hKS V (V.proj.toRingHom x) =
    envelopeResidue E (baseEvaluation ev) (le_ker_baseEvaluation ev hKS) x :=
  (exists_value E ev hKS V).choose_spec x

/-- The map `V → S` on the presentation of the base. -/
theorem baseValue_algebraMap
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (x : MvPolynomial σ B) :
    baseValue E ev hKS V (V.proj.toRingHom (E.algebraMap.toRingHom x)) =
      ev (MvPolynomial.rename Sum.inl x) :=
  (baseValue_proj E ev hKS V _).trans (envelopeResidue_algebraMap E _ (le_ker_baseEvaluation ev hKS) x)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The presentation `V[Z] → S`, given by `V → S` and
by the values of the `Z`-variables. -/
@[expose] def relativeEvaluation
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : MvPolynomial τ V.ring →+* S :=
  MvPolynomial.eval₂Hom (baseValue E ev hKS V) fun z => ev (MvPolynomial.X (Sum.inr z))

/-- The relative presentation on `V`. -/
theorem relativeEvaluation_C
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (y : V.ring) :
    relativeEvaluation E ev hKS V (MvPolynomial.C y) = baseValue E ev hKS V y :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- The relative presentation on a `Z`-variable. -/
theorem relativeEvaluation_X
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (z : τ) : relativeEvaluation E ev hKS V (MvPolynomial.X z) =
    ev (MvPolynomial.X (Sum.inr z)) := MvPolynomial.eval₂Hom_X' _ _ _

/-- The kernel of the relative presentation `V[Z] → S`. -/
@[expose] def relativeKernel
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : Ideal (MvPolynomial τ V.ring) :=
  RingHom.ker (relativeEvaluation E ev hKS V)

/-- The divided power ideal of `V` extends into the kernel of `V[Z] → S`. -/
theorem ideal_map_le_relativeKernel
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) :
    V.ring.ideal.map (MvPolynomial.C (σ := τ)) ≤ relativeKernel E ev hKS V := by
  refine Ideal.map_le_iff_le_comap.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ V.surjective).mp (V.ideal_le hy)
  exact (MvPolynomial.eval₂Hom_C _ _ _).trans ((baseValue_proj E ev hKS V x).trans
    (ideal_le_ker_envelopeResidue E _ (le_ker_baseEvaluation ev hKS) hx))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The actual map on generators
`V[Z] → L/(N L)`: the structure map on `V`, and `Z_j ↦ Z_j`. -/
@[expose] def generatorHom
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) :
    MvPolynomial τ V.ring →+* V.total (inclusion E ev F hKS) :=
  MvPolynomial.eval₂Hom (V.structureHom (inclusion E ev F hKS)).toRingHom fun z =>
    (V.totalMk (inclusion E ev F hKS)).toRingHom
      (F.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z)))

/-- The map on generators on the base. -/
theorem generatorHom_C
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (x : V.ring) : generatorHom E ev F hKS V (MvPolynomial.C x) =
    (V.structureHom (inclusion E ev F hKS)).toRingHom x := MvPolynomial.eval₂Hom_C _ _ _

/-- The map on generators on the images of elements of `D`. -/
theorem generatorHom_proj
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (w : E.object) :
    generatorHom E ev F hKS V (MvPolynomial.C (V.proj.toRingHom w)) =
      (V.totalMk (inclusion E ev F hKS)).toRingHom ((inclusion E ev F hKS).toRingHom w) :=
  (generatorHom_C E ev F hKS V _).trans (V.structureHom_proj _ w)

/-- The map on generators sends `Z_j` to the class of `Z_j`. -/
theorem generatorHom_X
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (z : τ) : generatorHom E ev F hKS V (MvPolynomial.X z) =
    (V.totalMk (inclusion E ev F hKS)).toRingHom
      (F.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z))) := MvPolynomial.eval₂Hom_X' _ _ _

/-- The map `B[T, Z] → V[Z]` which reduces the `T`-variables to `V`. -/
@[expose] def reduceBase
    (V : BaseReduction E.object) : MvPolynomial (σ ⊕ τ) B →+* MvPolynomial τ V.ring :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C.comp (V.proj.toRingHom.comp E.algebraMap.toRingHom)).comp MvPolynomial.C)
    (Sum.elim (fun t => MvPolynomial.C (V.proj.toRingHom (E.algebraMap.toRingHom (MvPolynomial.X t))))
      MvPolynomial.X)

/-- The reduction map on a `Z`-variable. -/
theorem reduceBase_X
    (V : BaseReduction E.object) (z : τ) :
    reduceBase (τ := τ) E V (MvPolynomial.X (Sum.inr z)) = MvPolynomial.X z :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The reduction map on polynomials in the `T`-variables. -/
theorem reduceBase_rename
    (V : BaseReduction E.object) (x : MvPolynomial σ B) :
    reduceBase (τ := τ) E V (MvPolynomial.rename Sum.inl x) =
      MvPolynomial.C (V.proj.toRingHom (E.algebraMap.toRingHom x)) := by
  refine RingHom.congr_fun (f := (reduceBase (τ := τ) E V).comp
    (MvPolynomial.rename (R := B) Sum.inl).toRingHom)
    (g := MvPolynomial.C.comp (V.proj.toRingHom.comp E.algebraMap.toRingHom))
    (MvPolynomial.ringHom_ext (fun b => ?_) fun t => ?_) x
  · exact (congrArg (reduceBase (τ := τ) E V) (MvPolynomial.rename_C _ b)).trans
      (MvPolynomial.eval₂Hom_C _ _ _)
  · exact (congrArg (reduceBase (τ := τ) E V) (MvPolynomial.rename_X _ t)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem mixed_ext {T : Type*} [CommRing T] {f g : MvPolynomial (σ ⊕ τ) B →+* T}
    (h : ∀ x : MvPolynomial σ B, f (MvPolynomial.rename Sum.inl x) = g (MvPolynomial.rename Sum.inl x))
    (hz : ∀ z : τ, f (MvPolynomial.X (Sum.inr z)) = g (MvPolynomial.X (Sum.inr z))) : f = g := by
  refine MvPolynomial.ringHom_ext (fun b => ?_) fun i => ?_
  · have := h (MvPolynomial.C b)
    rwa [MvPolynomial.rename_C] at this
  · rcases i with t | z
    · have := h (MvPolynomial.X t)
      rwa [MvPolynomial.rename_X] at this
    · exact hz z

/-- The relative presentation extends the presentation of `S` by all variables. -/
theorem relativeEvaluation_reduceBase
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (x : MvPolynomial (σ ⊕ τ) B) :
    relativeEvaluation E ev hKS V (reduceBase E V x) = ev x := by
  refine RingHom.congr_fun (f := (relativeEvaluation E ev hKS V).comp (reduceBase E V)) (g := ev)
    (mixed_ext (fun y => ?_) fun z => ?_) x
  · exact (congrArg (relativeEvaluation E ev hKS V) (reduceBase_rename E V y)).trans
      ((MvPolynomial.eval₂Hom_C _ _ _).trans (baseValue_algebraMap E ev hKS V y))
  · exact (congrArg (relativeEvaluation E ev hKS V) (reduceBase_X E V z)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)

/-- If the presentation of `S` is surjective, then so is `V[Z] → S`. -/
theorem relativeEvaluation_surjective
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (hs : Function.Surjective ev) :
    Function.Surjective (relativeEvaluation E ev hKS V) := fun y =>
  let ⟨x, hx⟩ := hs y
  ⟨reduceBase E V x, (relativeEvaluation_reduceBase E ev hKS V x).trans hx⟩

/-- The map on generators extends the structure map of the mixed envelope. -/
theorem generatorHom_reduceBase
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (x : MvPolynomial (σ ⊕ τ) B) :
    generatorHom E ev F hKS V (reduceBase E V x) =
      (V.totalMk (inclusion E ev F hKS)).toRingHom (F.algebraMap.toRingHom x) := by
  refine RingHom.congr_fun (f := (generatorHom E ev F hKS V).comp (reduceBase E V))
    (g := (V.totalMk (inclusion E ev F hKS)).toRingHom.comp F.algebraMap.toRingHom)
    (mixed_ext (fun y => ?_) fun z => ?_) x
  · exact (congrArg (generatorHom E ev F hKS V) (reduceBase_rename E V y)).trans
      ((generatorHom_C E ev F hKS V _).trans ((V.structureHom_proj _ _).trans
        (congrArg (V.totalMk (inclusion E ev F hKS)).toRingHom (inclusion_algebraMap E ev F hKS y))))
  · exact (congrArg (generatorHom E ev F hKS V) (reduceBase_X E V z)).trans
      (generatorHom_X E ev F hKS V z)

/-- The evaluation `L/(N L) → S`. -/
@[expose] def totalResidue
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : V.total (inclusion E ev F hKS) →+* S :=
  Ideal.Quotient.lift _ (envelopeResidue F ev le_rfl) fun _ hx =>
    ideal_le_ker_envelopeResidue F ev le_rfl ((isSubDPIdeal_map_of_isSubDPIdeal
      (inclusion E ev F hKS).isDPMorphism V.isSub).isSubideal hx)

/-- The evaluation `L/(N L) → S` on classes. -/
theorem totalResidue_mk
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (x : F.object) :
    totalResidue E ev F hKS V ((V.totalMk (inclusion E ev F hKS)).toRingHom x) =
      envelopeResidue F ev le_rfl x := by rfl

/-- The evaluations of `D` and `L` in `S` are compatible. -/
theorem residue_inclusion
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)) (w : E.object) :
    envelopeResidue F ev le_rfl ((inclusion E ev F hKS).toRingHom w) =
      envelopeResidue E (baseEvaluation ev) (le_ker_baseEvaluation ev hKS) w := by
  have h : (residueHom F ev le_rfl).comp (inclusion E ev F hKS) =
      residueHom E (baseEvaluation ev) (le_ker_baseEvaluation ev hKS) :=
    envelope_hom_ext E fun y => (congrArg (residueHom F ev le_rfl).toRingHom
      (inclusion_algebraMap E ev F hKS y)).trans ((residueHom_algebraMap F ev le_rfl _).trans
        (residueHom_algebraMap E _ (le_ker_baseEvaluation ev hKS) y).symm)
  exact RingHom.congr_fun (congrArg DPMorphism.toRingHom h) w

/-- The evaluation `L/(N L) → S` extends the relative presentation `V[Z] → S`. -/
theorem totalResidue_generatorHom
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) (x : MvPolynomial τ V.ring) :
    totalResidue E ev F hKS V (generatorHom E ev F hKS V x) = relativeEvaluation E ev hKS V x := by
  refine RingHom.congr_fun (f := (totalResidue E ev F hKS V).comp (generatorHom E ev F hKS V))
    (g := relativeEvaluation E ev hKS V) (MvPolynomial.ringHom_ext (fun y => ?_) fun z => ?_) x
  · obtain ⟨w, rfl⟩ := V.surjective y
    have h₁ := congrArg (totalResidue E ev F hKS V) (generatorHom_proj E ev F hKS V w)
    have h₂ := totalResidue_mk E ev F hKS V ((inclusion E ev F hKS).toRingHom w)
    have h₃ := residue_inclusion E ev F hKS w
    have h₄ := baseValue_proj E ev hKS V w
    have h₅ := relativeEvaluation_C E ev hKS V (V.proj.toRingHom w)
    exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans h₅.symm)))
  · have h₁ := congrArg (totalResidue E ev F hKS V) (generatorHom_X E ev F hKS V z)
    have h₂ := totalResidue_mk E ev F hKS V
      (F.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z)))
    have h₃ := envelopeResidue_algebraMap F ev le_rfl (MvPolynomial.X (Sum.inr z))
    have h₄ := relativeEvaluation_X E ev hKS V z
    exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

/-- The divided power ideal of `L/(N L)` is the kernel of the evaluation in `S`. -/
theorem ker_totalResidue
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : RingHom.ker (totalResidue E ev F hKS V) =
    (V.total (inclusion E ev F hKS)).ideal := by
  refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.mpr fun x hx =>
    ideal_le_ker_envelopeResidue F ev le_rfl hx)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.mem_map_of_mem _ ((ker_envelopeResidue F ev rfl).le hx)

/-- The map on generators carries the kernel of `V[Z] → S` into the divided power ideal. -/
theorem relativeKernel_le
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : relativeKernel E ev hKS V ≤
    (V.total (inclusion E ev F hKS)).ideal.comap (generatorHom E ev F hKS V) := fun x hx =>
  (ker_totalResidue E ev F hKS V).le ((totalResidue_generatorHom E ev F hKS V x).trans hx)

section Universal

variable {T : DividedPowerRing.{u}}

private theorem relative_lift
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object)
    (a : DPMorphism V.ring.dividedPowers T.dividedPowers) (t : MvPolynomial τ V.ring →+* T)
    (ht : relativeKernel E ev hKS V ≤ T.ideal.comap t)
    (hta : ∀ x, t (MvPolynomial.C x) = a.toRingHom x) :
    ∃ q : DPMorphism (V.total (inclusion E ev F hKS)).dividedPowers T.dividedPowers,
      ∀ x, q.toRingHom (generatorHom E ev F hKS V x) = t x := by
  let l := envelopeLift F (t.comp (reduceBase E V)) fun x hx =>
    ht ((relativeEvaluation_reduceBase E ev hKS V x).trans hx)
  have hl (x : MvPolynomial (σ ⊕ τ) B) :
      l.toRingHom (F.algebraMap.toRingHom x) = t (reduceBase E V x) :=
    envelopeLift_algebraMap F _ _ x
  have h : l.comp (inclusion E ev F hKS) = a.comp V.proj := envelope_hom_ext E fun x =>
    (congrArg l.toRingHom (inclusion_algebraMap E ev F hKS x)).trans ((hl _).trans
      ((congrArg t (reduceBase_rename E V x)).trans (hta _)))
  have hx (x : E.object) : l.toRingHom ((inclusion E ev F hKS).toRingHom x) =
      a.toRingHom (V.proj.toRingHom x) := RingHom.congr_fun (congrArg DPMorphism.toRingHom h) x
  let q := quotientLift (isSubDPIdeal_map_of_isSubDPIdeal
    (inclusion E ev F hKS).isDPMorphism V.isSub) l (Ideal.map_le_iff_le_comap.mpr fun x hk =>
      (hx x).trans ((congrArg a.toRingHom (V.kernel_eq.ge hk)).trans (map_zero _)))
  refine ⟨q, RingHom.congr_fun (f := q.toRingHom.comp (generatorHom E ev F hKS V)) (g := t)
    (MvPolynomial.ringHom_ext (fun y => ?_) fun z => ?_)⟩
  · obtain ⟨w, rfl⟩ := V.surjective y
    exact (congrArg q.toRingHom ((generatorHom_C E ev F hKS V _).trans
      (V.structureHom_proj _ w))).trans ((hx w).trans (hta _).symm)
  · exact (congrArg q.toRingHom (generatorHom_X E ev F hKS V z)).trans
      ((hl _).trans (congrArg t (reduceBase_X E V z)))

private theorem relative_unique
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object)
    {q r : DPMorphism (V.total (inclusion E ev F hKS)).dividedPowers T.dividedPowers}
    (h : ∀ x, q.toRingHom (generatorHom E ev F hKS V x) =
      r.toRingHom (generatorHom E ev F hKS V x)) : q = r := by
  have he : q.comp (V.totalMk (inclusion E ev F hKS)) = r.comp (V.totalMk (inclusion E ev F hKS)) :=
    envelope_hom_ext F fun x => (congrArg q.toRingHom
      (generatorHom_reduceBase E ev F hKS V x)).symm.trans ((h _).trans
        (congrArg r.toRingHom (generatorHom_reduceBase E ev F hKS V x)))
  exact quotientRing_hom_ext (isSubDPIdeal_map_of_isSubDPIdeal
    (inclusion E ev F hKS).isDPMorphism V.isSub) fun x =>
      RingHom.congr_fun (congrArg DPMorphism.toRingHom he) x

end Universal

/-- The map on generators as a map of pairs. -/
@[expose] def generatorPair
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : IdealPair.Hom (relativeKernel E ev hKS V)
    (V.total (inclusion E ev F hKS)).ideal :=
  .ofRingHom (generatorHom E ev F hKS V)
    (Ideal.map_le_iff_le_comap.mpr (relativeKernel_le E ev F hKS V))

/-- A map of divided power rings over `V` restricts to a map of pairs over `V`. -/
theorem generator_over
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) {T : DividedPowerRing.{u}}
    {a : DPMorphism V.ring.dividedPowers T.dividedPowers}
    {q : DPMorphism (V.total (inclusion E ev F hKS)).dividedPowers T.dividedPowers}
    (hq : q.comp (V.structureHom (inclusion E ev F hKS)) = a) :
    IdealPair.Hom.comp (IdealPair.Hom.comp (IdealPair.Hom.ofDPMorphism q)
      (generatorPair E ev F hKS V))
        (IdealPair.Hom.ofRingHom MvPolynomial.C (ideal_map_le_relativeKernel E ev hKS V)) =
      IdealPair.Hom.ofDPMorphism a := by
  subst hq
  exact IdealPair.Hom.ext_toRingHom _ _ (RingHom.ext fun x =>
    congrArg q.toRingHom (generatorHom_C E ev F hKS V x))

/-- The universal property of `L/(N L)`: maps of divided power rings over `V` are the maps of pairs on
the presentation `V[Z] → S`. -/
theorem relative_bijective
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) {T : DividedPowerRing.{u}}
    (a : DPMorphism V.ring.dividedPowers T.dividedPowers) :
    Function.Bijective (fun q : {q : DPMorphism (V.total (inclusion E ev F hKS)).dividedPowers
        T.dividedPowers // q.comp (V.structureHom (inclusion E ev F hKS)) = a} =>
      (⟨IdealPair.Hom.comp (IdealPair.Hom.ofDPMorphism q.val) (generatorPair E ev F hKS V),
        generator_over E ev F hKS V q.property⟩ : IdealPair.HomOver
          (IdealPair.Hom.ofRingHom MvPolynomial.C (ideal_map_le_relativeKernel E ev hKS V))
          (IdealPair.Hom.ofDPMorphism a))) := by
  constructor
  · intro q r h
    exact Subtype.ext (relative_unique E ev F hKS V (RingHom.congr_fun
      (congrArg IdealPair.Hom.toRingHom (congrArg Subtype.val h))))
  · intro t
    have hta (x : V.ring) : t.val.toRingHom (MvPolynomial.C x) = a.toRingHom x :=
      RingHom.congr_fun (congrArg IdealPair.Hom.toRingHom t.property) x
    obtain ⟨q, hq⟩ := relative_lift E ev F hKS V a t.val.toRingHom
      (Ideal.map_le_iff_le_comap.mp t.val.ideal_comp) hta
    refine ⟨⟨q, DPMorphism.ext (funext fun x => ?_)⟩,
      Subtype.ext (IdealPair.Hom.ext_toRingHom _ _ (RingHom.ext hq))⟩
    exact (congrArg q.toRingHom (generatorHom_C E ev F hKS V x)).symm.trans ((hq _).trans (hta x))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. For a reduction `D → V` of the base with kernel
`N`, the divided power ring `L/(N L)` is the divided power envelope of `V[Z] → S` relative to `V`. -/
@[expose] def reductionEnvelope
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) : DividedPowerEnvelope V.ring (MvPolynomial.C (σ := τ))
    (relativeKernel E ev hKS V) (ideal_map_le_relativeKernel E ev hKS V) where
  object := V.total (inclusion E ev F hKS)
  structureMap := V.structureHom (inclusion E ev F hKS)
  algebraMap := generatorPair E ev F hKS V
  algebraMap_comp := RingHom.ext (generatorHom_C E ev F hKS V)
  homEquiv _ a := Equiv.ofBijective _ (relative_bijective E ev F hKS V a)
  homEquiv_apply _ _ _ := rfl

/-- The structure map of the relative envelope is the actual map on generators. -/
theorem reductionEnvelope_algebraMap
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (V : BaseReduction E.object) :
    (reductionEnvelope E ev F hKS V).algebraMap.toRingHom = generatorHom E ev F hKS V := by rfl

/-! ### The base `D_n` -/

section Truncation

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "The universal property of a divided power
envelope identifies `L_n = L/(n! J^{[n]} L)` with the divided power envelope of `D_n[Z_{j,w}] → S`
relative to `(D_n, J_n)`." -/
@[expose] def relativeEnvelope
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)) (n : ℕ+) :
    DividedPowerEnvelope (truncation E.object n) (MvPolynomial.C (σ := τ))
      (relativeKernel E ev hKS (truncationReduction E.object n))
      (ideal_map_le_relativeKernel E ev hKS (truncationReduction E.object n)) :=
  reductionEnvelope E ev F hKS (truncationReduction E.object n)

/-- The divided power ring of the relative envelope is `L_n`. -/
theorem relativeEnvelope_object
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)) (n : ℕ+) :
    (relativeEnvelope E ev F hKS n).object = relativeQuotient (inclusion E ev F hKS) n := by rfl

/-- The base `D_n` acts through the map `D_n → L_n` induced by `D → L`. -/
theorem relativeEnvelope_structureMap
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)) (n : ℕ+) :
    (relativeEnvelope E ev F hKS n).structureMap = relativeStructure (inclusion E ev F hKS) n :=
  BaseReduction.structureHom_truncation (inclusion E ev F hKS) n

/-- The actual map on generators: a class in `D_n` goes to its image in `L_n`. -/
theorem relativeEnvelope_C
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (n : ℕ+) (x : E.object) : (relativeEnvelope E ev F hKS n).algebraMap.toRingHom
    (MvPolynomial.C (Ideal.Quotient.mk (order E.object n) x)) =
      Ideal.Quotient.mk (baseIdeal (inclusion E ev F hKS) n) ((inclusion E ev F hKS).toRingHom x) :=
  generatorHom_proj E ev F hKS (truncationReduction E.object n) x

/-- The actual map on generators: a variable `Z_{j,w}` goes to its class in `L_n`. -/
theorem relativeEnvelope_X
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)) (n : ℕ+) (z : τ) :
    (relativeEnvelope E ev F hKS n).algebraMap.toRingHom (MvPolynomial.X z) =
      Ideal.Quotient.mk (baseIdeal (inclusion E ev F hKS) n)
        (F.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z))) :=
  generatorHom_X E ev F hKS (truncationReduction E.object n) z

/-- The actual map on generators extends the presentation `B[T, Z] → L → L_n`. -/
theorem relativeEnvelope_reduceBase
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (n : ℕ+) (x : MvPolynomial (σ ⊕ τ) B) :
    (relativeEnvelope E ev F hKS n).algebraMap.toRingHom
      (reduceBase E (truncationReduction E.object n) x) =
        Ideal.Quotient.mk (baseIdeal (inclusion E ev F hKS) n) (F.algebraMap.toRingHom x) :=
  generatorHom_reduceBase E ev F hKS (truncationReduction E.object n) x

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The comparison of `L_n` with any given divided
power envelope of `D_n[Z] → S` relative to `(D_n, J_n)`. It is characterized by its values on the
generators (`relativeEnvelopeEquiv_algebraMap`) and respects divided powers in both directions. -/
@[expose] def relativeEnvelopeEquiv
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (n : ℕ+) (R : DividedPowerEnvelope (truncation E.object n)
    (MvPolynomial.C (σ := τ)) (relativeKernel E ev hKS (truncationReduction E.object n))
    (ideal_map_le_relativeKernel E ev hKS (truncationReduction E.object n))) :
    relativeQuotient (inclusion E ev F hKS) n ≃+* R.object :=
  envelopeEquiv (relativeEnvelope E ev F hKS n) R

/-- The comparison on the generators. -/
theorem relativeEnvelopeEquiv_algebraMap
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (n : ℕ+) (R : DividedPowerEnvelope (truncation E.object n)
    (MvPolynomial.C (σ := τ)) (relativeKernel E ev hKS (truncationReduction E.object n))
    (ideal_map_le_relativeKernel E ev hKS (truncationReduction E.object n)))
    (x : MvPolynomial τ (truncation E.object n)) :
    relativeEnvelopeEquiv E ev F hKS n R
      ((relativeEnvelope E ev F hKS n).algebraMap.toRingHom x) = R.algebraMap.toRingHom x :=
  envelopeEquiv_algebraMap (relativeEnvelope E ev F hKS n) R x

end Truncation

/-- For every `n`, the quotient by `n! J^{[n]} L` and by the order `k = 1` is `S`, if the presentation
of `S` is surjective. So the first order `k = 1` forgets all of the mixed envelope. -/
@[expose] def firstMixedOrderEquiv
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (hs : Function.Surjective ev) (n : ℕ+) :
    (F.object ⧸ mixedOrderIdeal (inclusion E ev F hKS) n 1) ≃+* S :=
  (Ideal.quotEquivOfEq ((mixedOrderIdeal_one (inclusion E ev F hKS) n).trans
    (ker_envelopeResidue F ev rfl).symm)).trans
      (RingHom.quotientKerEquivOfSurjective (envelopeResidue_surjective F ev le_rfl hs))

/-- The isomorphism for the order `k = 1` on the presentation. -/
theorem firstMixedOrderEquiv_mk
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (hs : Function.Surjective ev) (n : ℕ+)
    (x : MvPolynomial (σ ⊕ τ) B) : firstMixedOrderEquiv E ev F hKS hs n
      (Ideal.Quotient.mk _ (F.algebraMap.toRingHom x)) = ev x :=
  envelopeResidue_algebraMap F ev le_rfl x

/-! ### The first order of the base -/

section First

variable {R : Type u} [CommRing R]

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The reduction `D → D_1 = R`, with the zero divided
power ideal on `R`. Its kernel is `1! J^{[1]} = J`. -/
@[expose] def residueReduction
    (q : MvPolynomial σ B →+* R) (hq : K = RingHom.ker q) (hs : Function.Surjective q) :
    BaseReduction E.object where
  ring := botDPRing R
  proj := residueHom E q hq.le
  surjective := envelopeResidue_surjective E q hq.le hs
  ideal_le := bot_le
  kernel := order E.object 1
  kernel_eq := (ker_envelopeResidue E q hq).trans (order_one E.object).symm
  isSub := order_isSubDPIdeal E.object 1

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. "In particular `D_{c,1} = R`." -/
@[expose] def truncationOneEquiv
    (q : MvPolynomial σ B →+* R) (hq : K = RingHom.ker q) (hs : Function.Surjective q) :
    truncation E.object 1 ≃+* R :=
  (Ideal.quotEquivOfEq ((order_one E.object).trans (ker_envelopeResidue E q hq).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (envelopeResidue_surjective E q hq.le hs))

/-- The isomorphism `D_1 = R` on the presentation. -/
theorem truncationOneEquiv_mk
    (q : MvPolynomial σ B →+* R) (hq : K = RingHom.ker q) (hs : Function.Surjective q)
    (x : MvPolynomial σ B) :
    truncationOneEquiv E q hq hs
      (Ideal.Quotient.mk (order E.object 1) (E.algebraMap.toRingHom x)) = q x :=
  envelopeResidue_algebraMap E q hq.le x

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189, for `n = 1`. The ring `L_1 = L/(J L)` is the
ordinary divided power envelope of `R[Z_{j,w}] → S`, relative to `R` with the zero ideal. -/
@[expose] def residueEnvelope
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (q : MvPolynomial σ B →+* R) (hq : K = RingHom.ker q) (hs : Function.Surjective q) :
    DividedPowerEnvelope (botDPRing R) (MvPolynomial.C (σ := τ))
    (relativeKernel E ev hKS (residueReduction E q hq hs))
    (ideal_map_le_relativeKernel E ev hKS (residueReduction E q hq hs)) :=
  reductionEnvelope E ev F hKS (residueReduction E q hq hs)

/-- The divided power ring of the envelope over `R` is `L_1`. -/
theorem residueEnvelope_object
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (q : MvPolynomial σ B →+* R) (hq : K = RingHom.ker q) (hs : Function.Surjective q) :
    (residueEnvelope E ev F hKS q hq hs).object = relativeQuotient (inclusion E ev F hKS) 1 := by rfl

/-- The structure map of the envelope over `R` on the presentation of `R`. -/
theorem residueEnvelope_C
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (q : MvPolynomial σ B →+* R) (hq : K = RingHom.ker q) (hs : Function.Surjective q)
    (x : MvPolynomial σ B) :
    (residueEnvelope E ev F hKS q hq hs).algebraMap.toRingHom (MvPolynomial.C (q x)) =
      Ideal.Quotient.mk (baseIdeal (inclusion E ev F hKS) 1)
        (F.algebraMap.toRingHom (MvPolynomial.rename Sum.inl x)) := by
  have h₁ := generatorHom_proj E ev F hKS (residueReduction E q hq hs) (E.algebraMap.toRingHom x)
  have h₂ : (residueReduction E q hq hs).proj.toRingHom (E.algebraMap.toRingHom x) = q x :=
    residueHom_algebraMap E q hq.le x
  rw [h₂] at h₁
  exact h₁.trans (congrArg (Ideal.Quotient.mk (baseIdeal (inclusion E ev F hKS) 1))
    (inclusion_algebraMap E ev F hKS x))

/-- The structure map of the envelope over `R` on the variables. -/
theorem residueEnvelope_X
    (hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl))
    (q : MvPolynomial σ B →+* R) (hq : K = RingHom.ker q) (hs : Function.Surjective q) (z : τ) :
    (residueEnvelope E ev F hKS q hq hs).algebraMap.toRingHom (MvPolynomial.X z) =
      Ideal.Quotient.mk (baseIdeal (inclusion E ev F hKS) 1)
        (F.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z))) :=
  generatorHom_X E ev F hKS (residueReduction E q hq hs) z

end First

end Relative

/-! ### Naturality of the relative envelope -/

section Natural

variable {B : Type u} [CommRing B] {σ τ : Type u}
  {c : botDPRing B →+* MvPolynomial σ B} {K : Ideal (MvPolynomial σ B)}
  {E : DividedPowerEnvelope (botDPRing B) c K (bot_map_le c K)}
  {S : Type u} [CommRing S] {ev : MvPolynomial (σ ⊕ τ) B →+* S}
  {d : botDPRing B →+* MvPolynomial (σ ⊕ τ) B}
  {F : DividedPowerEnvelope (botDPRing B) d (RingHom.ker ev) (bot_map_le d _)}
  {σ₁ τ₁ : Type u}
  {c₁ : botDPRing B →+* MvPolynomial σ₁ B} {K₁ : Ideal (MvPolynomial σ₁ B)}
  {E₁ : DividedPowerEnvelope (botDPRing B) c₁ K₁ (bot_map_le c₁ K₁)}
  {S₁ : Type u} [CommRing S₁] {ev₁ : MvPolynomial (σ₁ ⊕ τ₁) B →+* S₁}
  {d₁ : botDPRing B →+* MvPolynomial (σ₁ ⊕ τ₁) B}
  {F₁ : DividedPowerEnvelope (botDPRing B) d₁ (RingHom.ker ev₁) (bot_map_le d₁ _)}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The identification of `L_n` with the relative
envelope is natural. Let a change of divided power rings send each variable `Z_z` to `Z_{ρ(z)}`. Then
for `n₁ ≤ n` the map `L_n → (L₁)_{n₁}` corresponds to the substitution `D_n[Z] → (D₁)_{n₁}[Z]` which
acts by `D_n → (D₁)_{n₁}` on coefficients and by `ρ` on the variables. -/
theorem relativeEnvelope_natural
    {hKS : K ≤ (RingHom.ker ev).comap (MvPolynomial.rename (R := B) Sum.inl)}
    {hKS₁ : K₁ ≤ (RingHom.ker ev₁).comap (MvPolynomial.rename (R := B) Sum.inl)}
    (e : Change (inclusion E ev F hKS) (inclusion E₁ ev₁ F₁ hKS₁))
    (ρ : τ → τ₁)
    (hρ : ∀ z, e.total.toRingHom (F.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z))) =
      F₁.algebraMap.toRingHom (MvPolynomial.X (Sum.inr (ρ z))))
    {n n₁ : ℕ+} (hn : n₁ ≤ n) (x : MvPolynomial τ (truncation E.object n)) :
    (e.relativeMap hn).toRingHom ((relativeEnvelope E ev F hKS n).algebraMap.toRingHom x) =
      (relativeEnvelope E₁ ev₁ F₁ hKS₁ n₁).algebraMap.toRingHom
        (MvPolynomial.rename ρ (MvPolynomial.map (e.truncationMap hn).toRingHom x)) := by
  refine RingHom.congr_fun
    (f := (e.relativeMap hn).toRingHom.comp (relativeEnvelope E ev F hKS n).algebraMap.toRingHom)
    (g := (relativeEnvelope E₁ ev₁ F₁ hKS₁ n₁).algebraMap.toRingHom.comp
      ((MvPolynomial.rename ρ).toRingHom.comp (MvPolynomial.map (e.truncationMap hn).toRingHom)))
    (MvPolynomial.ringHom_ext (fun y => ?_) fun z => ?_) x
  · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h₁ := congrArg (e.relativeMap hn).toRingHom (relativeEnvelope_C E ev F hKS n w)
    have h₂ := e.relativeMap_mk hn ((inclusion E ev F hKS).toRingHom w)
    have h₃ := congrArg (Ideal.Quotient.mk (baseIdeal (inclusion E₁ ev₁ F₁ hKS₁) n₁))
      (RingHom.congr_fun e.comm w)
    have h₄ := relativeEnvelope_C E₁ ev₁ F₁ hKS₁ n₁ (e.base.toRingHom w)
    have h₅ : MvPolynomial.rename ρ (MvPolynomial.map (e.truncationMap hn).toRingHom
        (MvPolynomial.C (Ideal.Quotient.mk (order E.object n) w))) =
        MvPolynomial.C (Ideal.Quotient.mk (order E₁.object n₁) (e.base.toRingHom w)) :=
      (congrArg (MvPolynomial.rename ρ) (MvPolynomial.map_C _ _)).trans (MvPolynomial.rename_C _ _)
    exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans
      (congrArg (relativeEnvelope E₁ ev₁ F₁ hKS₁ n₁).algebraMap.toRingHom h₅.symm))))
  · have h₁ := congrArg (e.relativeMap hn).toRingHom (relativeEnvelope_X E ev F hKS n z)
    have h₂ := e.relativeMap_mk hn (F.algebraMap.toRingHom (MvPolynomial.X (Sum.inr z)))
    have h₃ := congrArg (Ideal.Quotient.mk (baseIdeal (inclusion E₁ ev₁ F₁ hKS₁) n₁)) (hρ z)
    have h₄ := relativeEnvelope_X E₁ ev₁ F₁ hKS₁ n₁ (ρ z)
    have h₅ : MvPolynomial.rename ρ (MvPolynomial.map (e.truncationMap hn).toRingHom
        (MvPolynomial.X z)) = MvPolynomial.X (ρ z) :=
      (congrArg (MvPolynomial.rename ρ) (MvPolynomial.map_X _ _)).trans (MvPolynomial.rename_X _ _)
    exact h₁.trans (h₂.trans (h₃.trans (h₄.symm.trans
      (congrArg (relativeEnvelope E₁ ev₁ F₁ hKS₁ n₁).algebraMap.toRingHom h₅.symm))))

end Natural

end Masullo.PartII.Chapter3.EtaleMixed.SpecialDiagonal
