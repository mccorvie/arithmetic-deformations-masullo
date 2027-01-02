module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDiagonal_Reduction
import Masullo.Foundations.DividedPowers.Factorial
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.PrimeReduction

/-!
# The divided power levels of the special fibre

Complete, proof of Theorem II.3.5.2.2, p. 189, with Theorem II.1.5.3.2, p. 154. A `SmoothFrame` is a
polynomial presentation of a smooth `A₀`-algebra by finitely many variables. It has a frame, hence
the rings `F/G_r`, and the divided power envelope `(D, J)` of its special fibre, hence the rings
`D/(r! J^{[r]})`. Both are functors of the presentation and of `r ≥ 1`, and the reduction modulo `I`
is a natural transformation `frameReduction` between them. It does not depend on a choice, since a
reduction of a presentation is unique.

`frameReduction_lift`, `frameReduction_kernel`, `frameReduction_regular` and
`frameReduction_kernel_of_bot` describe this transformation on compatible families in `r`. Applied to
`lim_r`, they say that `lim_r F/G_r → lim_r D/(r! J^{[r]})` is the reduction modulo `I`, and that a
generator of `I` is a nonzerodivisor on the source.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.AllOrders (Substitution)

universe u

variable {A : Type u} [CommRing A]

/-- A presentation of a smooth `A₀`-algebra by finitely many variables. -/
structure SmoothFrame (G : ADIV.AllOrders.Prism A) where
  /-- The smooth algebra. -/
  functions : CommAlgCat.{u} (A ⧸ G.I)
  /-- The variables. -/
  σ : Type u
  /-- The presentation. -/
  presentation : ADIV.AllOrders.Presentation G functions σ

variable {G : ADIV.AllOrders.Prism A}

namespace SmoothFrame

/-- A map of the smooth algebras and a map of the variables which respect the values of the
variables. -/
@[ext] structure Hom (E F : SmoothFrame G) where
  /-- The map of algebras. -/
  functions : E.functions ⟶ F.functions
  /-- The map of variables. -/
  map : E.σ → F.σ
  /-- The maps respect the values of the variables. -/
  gen : ∀ i, F.presentation.gen (map i) = functions.hom (E.presentation.gen i)

/-- Presentations of smooth algebras form a category. -/
instance instCategorySmoothFrame : Category (SmoothFrame G) where
  Hom := Hom
  id _ := ⟨𝟙 _, id, fun _ => rfl⟩
  comp s t := ⟨s.functions ≫ t.functions, t.map ∘ s.map, fun i =>
    (t.gen (s.map i)).trans (congrArg t.functions.hom (s.gen i))⟩
  id_comp _ := Hom.ext (Category.id_comp _) rfl
  comp_id _ := Hom.ext (Category.comp_id _) rfl
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) rfl

variable {E F H : SmoothFrame G}

/-- Maps of presentations agree if they agree on the algebras and on the variables. -/
theorem hom_ext {s t : E ⟶ F} (h₁ : s.functions = t.functions) (h₂ : s.map = t.map) : s = t :=
  Hom.ext h₁ h₂

/-- A map of presentations as a substitution of variables. -/
@[expose] def substitution (s : E ⟶ F) : Substitution E.presentation F.presentation :=
  Substitution.rename s.functions.hom s.map s.gen

/-- The variables and the ideal of a presentation. -/
@[expose] def toFrame : SmoothFrame G ⥤ Frame G where
  obj E := ⟨E.σ, E.presentation.K, E.presentation.base_le_K⟩
  map s := ⟨s.map, (substitution s).kernel⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end SmoothFrame

open SmoothFrame

/-! ### The divided power levels -/

section Levels

variable {E F H : SmoothFrame G}

/-- The divided power envelope `D` of the special fibre of a presentation. -/
@[expose] def SpecialEnvelope (E : SmoothFrame G) : Type u := E.presentation.pdEnvelope.object

/-- The ring structure of the envelope. -/
instance instCommRingSpecialEnvelope (E : SmoothFrame G) : CommRing (SpecialEnvelope E) :=
  inferInstanceAs (CommRing E.presentation.pdEnvelope.object)

/-- The envelope as an `A`-algebra, through `A₀`. -/
instance instAlgebraSpecialEnvelope (E : SmoothFrame G) : Algebra A (SpecialEnvelope E) :=
  (E.presentation.pdEnvelope.structureMap.toRingHom.comp (Ideal.Quotient.mk G.I)).toAlgebra

/-- The ideal `r! J^{[r]}` of the envelope. -/
@[expose] def specialIdeal (E : SmoothFrame G) (r : ℕ+) : Ideal (SpecialEnvelope E) :=
  E.presentation.pdLevels.level r.val

/-- The ideals `r! J^{[r]}` decrease. -/
theorem specialIdeal_antitone (E : SmoothFrame G) {r m : ℕ+} (h : r ≤ m) :
    specialIdeal E m ≤ specialIdeal E r :=
  E.presentation.pdLevels.anti h

/-- The ideal `I` acts as zero on the envelope of the special fibre. -/
theorem specialEnvelope_algebraMap (E : SmoothFrame G) {a : A} (ha : a ∈ G.I) :
    algebraMap A (SpecialEnvelope E) a = 0 :=
  (congrArg E.presentation.pdEnvelope.structureMap.toRingHom
    (Ideal.Quotient.eq_zero_iff_mem.mpr ha)).trans (map_zero _)

/-- The divided power map of envelopes given by a map of presentations. -/
@[expose] def specialMap (s : E ⟶ F) : SpecialEnvelope E →ₐ[A] SpecialEnvelope F :=
  { (substitution s).pdMap with
    commutes' := fun a => (substitution s).pdMap_structureMap (Ideal.Quotient.mk G.I a) }

private theorem reducedHom_rename (s : E ⟶ F) (x : MvPolynomial E.σ (A ⧸ G.I)) :
    (substitution s).reducedHom x = MvPolynomial.rename s.map x := by
  have h : (substitution s).reducedHom =
      (MvPolynomial.rename (R := A ⧸ G.I) s.map).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · exact ((substitution s).reducedHom_C a).trans (MvPolynomial.rename_C _ _).symm
    · have hi := (substitution s).reducedHom_map (MvPolynomial.X i)
      rw [MvPolynomial.map_X] at hi
      refine hi.trans ?_
      refine (congrArg (MvPolynomial.map (Ideal.Quotient.mk G.I))
        (MvPolynomial.rename_X s.map i)).trans ?_
      exact (MvPolynomial.map_X _ _).trans (MvPolynomial.rename_X s.map i).symm
  exact RingHom.congr_fun h x

/-- The identity acts as the identity on the envelope. -/
theorem specialMap_id (E : SmoothFrame G) (x : SpecialEnvelope E) : specialMap (𝟙 E) x = x := by
  have h := (substitution (𝟙 E)).pdMap_unique (RingHom.id _)
    ⟨(Ideal.map_id _).le, fun _ _ => rfl⟩ (RingHom.ext fun x => by
      refine congrArg E.presentation.pdEnvelope.algebraMap.toRingHom ?_
      exact ((reducedHom_rename (𝟙 E) x).trans (MvPolynomial.rename_id_apply x)).symm)
  exact (RingHom.congr_fun h x).symm

/-- The maps of envelopes compose. -/
theorem specialMap_comp (s : E ⟶ F) (t : F ⟶ H) (x : SpecialEnvelope E) :
    specialMap (s ≫ t) x = specialMap t (specialMap s x) := by
  have h := (substitution (s ≫ t)).pdMap_unique
    ((substitution t).pdMap.comp (substitution s).pdMap)
    (DividedPowers.IsDPMorphism.comp _ (substitution t).pdMap_isDPMorphism
      (substitution s).pdMap_isDPMorphism)
    (RingHom.ext fun x => by
      have h₁ := RingHom.congr_fun (substitution s).pdMap_comp_algebraMap x
      have h₂ := RingHom.congr_fun (substitution t).pdMap_comp_algebraMap
        ((substitution s).reducedHom x)
      refine (congrArg (substitution t).pdMap h₁).trans (h₂.trans ?_)
      refine congrArg H.presentation.pdEnvelope.algebraMap.toRingHom ?_
      refine (reducedHom_rename t _).trans ((congrArg _ (reducedHom_rename s x)).trans ?_)
      exact (MvPolynomial.rename_rename s.map t.map x).trans (reducedHom_rename (s ≫ t) x).symm)
  exact (RingHom.congr_fun h x).symm

/-- Maps of envelopes carry `q! J^{[q]}` into `r! J^{[r]}` for `r ≤ q`. -/
theorem specialIdeal_le_comap (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) :
    specialIdeal E q ≤ (specialIdeal F r).comap (specialMap s) :=
  (specialIdeal_antitone E h).trans (pd_le (substitution s).pdMap_isDPMorphism r.val)

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The ring `D/(r! J^{[r]})`, as an `A`-algebra. -/
@[expose] def SpecialLevel (E : SmoothFrame G) (r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (SpecialEnvelope E ⧸ specialIdeal E r)

/-- The map `D_E/(q! J^{[q]}) → D_F/(r! J^{[r]})` of a map of presentations, for `r ≤ q`. -/
@[expose] def specialLevelMap (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) :
    SpecialLevel E q ⟶ SpecialLevel F r :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (specialMap s) (specialIdeal_le_comap s h))

/-- Characterizing lemma for `specialLevelMap` on classes. -/
theorem specialLevelMap_mk (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) (x : SpecialEnvelope E) :
    (specialLevelMap s h).hom (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (specialMap s x) := by
  rfl

variable (G) in
/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The rings `D/(r! J^{[r]})` of the special fibres,
functorially in the presentation and the order. -/
@[expose] def specialLevels : SmoothFrame G × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A where
  obj i := SpecialLevel i.1 (OrderDual.ofDual i.2)
  map s := specialLevelMap s.1 (leOfHom s.2)
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (specialMap_id i.1 x))
  map_comp s t := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (specialMap_comp s.1 t.1 x))

end Levels

/-! ### The reduction modulo `I` -/

section Reduction

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable {E F : SmoothFrame G}

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. Every presentation has a reduction modulo `I`. -/
theorem exists_presentationReduction (E : SmoothFrame G) :
    Nonempty (E.presentation.Reduction N k) :=
  ADIV.AllOrders.exists_reduction_proved E.presentation N k

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The reduction modulo `I` of a presentation. It exists,
and it is unique by `Presentation.Reduction.eq`. -/
@[expose] def presentationReduction (E : SmoothFrame G) : E.presentation.Reduction N k :=
  (exists_presentationReduction N k E).some

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The reduction `F_E → D_E` from the Adams algebra to the
divided power envelope of the special fibre. -/
@[expose] def envelopeReduction (E : SmoothFrame G) :
    FrameAlgebra N k (toFrame.obj E) →ₐ[A] SpecialEnvelope E :=
  { (presentationReduction N k E).hom with
    commutes' := (presentationReduction N k E).hom_algebraMap N k }

/-- Every reduction of the presentation is the map `envelopeReduction`. -/
theorem envelopeReduction_eq (ρ : E.presentation.Reduction N k) (x : FrameAlgebra N k (toFrame.obj E)) :
    envelopeReduction N k E x = ρ.hom x :=
  RingHom.congr_fun ((presentationReduction N k E).hom_unique N k ρ) x

private theorem frameMap_substitution (s : E ⟶ F) (x : FrameAlgebra N k (toFrame.obj E)) :
    ((substitution s).map N k x : FrameAlgebra N k (toFrame.obj F)) =
      frameMap N k (toFrame.map s) x :=
  frameMap_unique N k (toFrame.map s) ((substitution s).map N k).toRingHom
    (fun p => (substitution s).map_algebraMap_poly N k p) x

/-- Paper: Complete Lemma II.1.3.3.1, p. 145. The reduction is natural in the presentation. -/
theorem envelopeReduction_natural (s : E ⟶ F) (x : FrameAlgebra N k (toFrame.obj E)) :
    envelopeReduction N k F (frameMap N k (toFrame.map s) x) =
      specialMap s (envelopeReduction N k E x) :=
  (congrArg (presentationReduction N k F).hom (frameMap_substitution N k s x).symm).trans
    ((substitution s).pdMap_comp_reduction N k (presentationReduction N k E)
      (presentationReduction N k F) x)

private theorem frameIdeal_eq (E : SmoothFrame G) (r : ℕ+) :
    frameIdeal N k (toFrame.obj E) r = E.presentation.weighted N k r.val :=
  (E.presentation.weighted_eq_factorialLevel N k r).symm

/-- Paper: Complete Theorem II.1.4.3.2, p. 150. The reduction carries `G_r` into `r! J^{[r]}`. -/
theorem frameIdeal_le_special (E : SmoothFrame G) (r : ℕ+) :
    frameIdeal N k (toFrame.obj E) r ≤ (specialIdeal E r).comap (envelopeReduction N k E) :=
  (frameIdeal_eq N k E r).le.trans
    (Ideal.map_le_iff_le_comap.mp ((presentationReduction N k E).uniform_upper r))

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The reduction modulo `I` as a natural transformation
from the rings `F/G_r` to the rings `D/(r! J^{[r]})`, for all presentations and all orders `r`. -/
@[expose] def frameReduction :
    Functor.prod (toFrame (G := G)) (𝟭 _) ⋙ frameLevels N k ⟶ specialLevels G where
  app i := CommAlgCat.ofHom (X := FrameLevel N k (toFrame.obj i.1) (OrderDual.ofDual i.2))
    (Y := SpecialLevel i.1 (OrderDual.ofDual i.2))
    (Ideal.quotientMapₐ _ (envelopeReduction N k i.1)
      (frameIdeal_le_special N k i.1 (OrderDual.ofDual i.2)))
  naturality i j s := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk (specialIdeal j.1 (OrderDual.ofDual j.2)))
      (envelopeReduction_natural N k s.1 x))

/-- Characterizing lemma for `frameReduction` on classes. -/
theorem frameReduction_mk (E : SmoothFrame G) (r : ℕ+ᵒᵈ) (x : FrameAlgebra N k (toFrame.obj E)) :
    ((frameReduction N k).app (E, r)).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (envelopeReduction N k E x) := by rfl

/-! ### Compatible families -/

private theorem exists_system_element {R : Type*} [CommRing R] (T : Masullo.System R) (z : ℕ → R)
    (hz : ∀ n, z (n + 1) - z n ∈ T.level n) :
    ∃ x : T.limit, ∀ n, x.val n = Ideal.Quotient.mk (T.level n) (z n) := by
  refine ⟨⟨fun n => Ideal.Quotient.mk (T.level n) (z n), ?_⟩, fun _ => rfl⟩
  unfold Masullo.System.limit
  rw [TauCeti.mem_ringTowerLimit]
  exact fun n => Ideal.Quotient.eq.mpr (hz n)

private theorem system_element_rep {R : Type*} [CommRing R] (T : Masullo.System R) (x : T.limit) :
    ∃ z : ℕ → R, (∀ n, x.val n = Ideal.Quotient.mk (T.level n) (z n)) ∧
      ∀ {n m : ℕ}, n ≤ m → z m - z n ∈ T.level n := by
  choose z hz using fun n => Ideal.Quotient.mk_surjective (x.val n)
  refine ⟨z, fun n => (hz n).symm, fun {n m} h => ?_⟩
  have h₁ := T.compat x h
  rw [← hz, ← hz, Ideal.Quotient.factor_mk] at h₁
  exact Ideal.Quotient.eq.mp h₁

/-- A family of elements which defines a compatible family of classes for the ideals `L r`. -/
@[expose] def CompatibleFamily {R : Type*} [CommRing R] (L : ℕ+ → Ideal R) (x : ℕ+ → R) : Prop :=
  ∀ ⦃r m : ℕ+⦄, r ≤ m → x m - x r ∈ L r

private theorem level_natPred (E : SmoothFrame G) (r : ℕ+) :
    (E.presentation.system N k).level r.natPred = frameIdeal N k (toFrame.obj E) r :=
  (congrArg (E.presentation.weighted N k) (PNat.natPred_add_one r)).trans (frameIdeal_eq N k E r).symm

private theorem exists_limit_element (E : SmoothFrame G) (x : ℕ+ → FrameAlgebra N k (toFrame.obj E))
    (hx : CompatibleFamily (frameIdeal N k (toFrame.obj E)) x) :
    ∃ y : (E.presentation.system N k).limit, ∀ n, y.val n =
      Ideal.Quotient.mk ((E.presentation.system N k).level n) (x n.succPNat) :=
  exists_system_element _ (fun n => x n.succPNat) fun n =>
    (frameIdeal_eq N k E n.succPNat).le (hx (Nat.succPNat_le_succPNat.mpr (Nat.le_succ n)))

variable {N k}

private theorem factorial_surjective (hG : G.IsICrystalline) {E : SmoothFrame G}
    (ρ : E.presentation.Reduction N k) : Function.Surjective ρ.factorialToPD := by
  let := ADIV.FactorialLimit.limitAlgebra (E.presentation.system N k) A
  let := E.presentation.pdLimitAlgebra
  let : SMul (A ⧸ G.I) ((E.presentation.system N k).limit ⧸
      G.I.map (algebraMap A (E.presentation.system N k).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  intro y
  obtain ⟨z, hz⟩ := (ρ.quotientComparison hG).surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, (ρ.quotientComparison_mk hG x).symm.trans hz⟩

private theorem factorial_ker (hG : G.IsICrystalline) {E : SmoothFrame G}
    (ρ : E.presentation.Reduction N k) (x : (E.presentation.system N k).limit)
    (hx : ρ.factorialToPD x = 0) :
    x ∈ G.I.map ((E.presentation.system N k).of.comp (algebraMap A _)) := by
  let := ADIV.FactorialLimit.limitAlgebra (E.presentation.system N k) A
  let := E.presentation.pdLimitAlgebra
  let : SMul (A ⧸ G.I) ((E.presentation.system N k).limit ⧸
      G.I.map (algebraMap A (E.presentation.system N k).limit)) :=
    (Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map).toSMul
  have h := (ρ.quotientComparison_mk hG x).trans hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((ρ.quotientComparison hG).injective (h.trans (map_zero _).symm))

private theorem factorial_coordinate {E : SmoothFrame G} (ρ : E.presentation.Reduction N k)
    (y : (E.presentation.system N k).limit) (n : ℕ) (z : FrameAlgebra N k (toFrame.obj E))
    (hz : y.val n = Ideal.Quotient.mk ((E.presentation.system N k).level n) z) :
    (ρ.factorialToPD y).val n = Ideal.Quotient.mk (E.presentation.pdLevels.level n) (ρ.hom z) :=
  (ρ.factorialToPD_val y n).trans (congrArg (Ideal.quotientMap _ ρ.hom (ρ.factorial_le_pd n)) hz)

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. Every compatible family in the rings `D/(r! J^{[r]})`
is the reduction of a compatible family in the rings `F/G_r`. -/
theorem frameReduction_lift (hG : G.IsICrystalline) (E : SmoothFrame G)
    (y : ℕ+ → SpecialEnvelope E) (hy : CompatibleFamily (specialIdeal E) y) :
    ∃ x : ℕ+ → FrameAlgebra N k (toFrame.obj E),
      CompatibleFamily (frameIdeal N k (toFrame.obj E)) x ∧
        ∀ r, envelopeReduction N k E (x r) - y r ∈ specialIdeal E r := by
  let ρ := presentationReduction N k E
  obtain ⟨y₀, hy₀⟩ := exists_system_element E.presentation.pdLevels (fun n => y n.succPNat)
    fun n => E.presentation.pdLevels.anti (Nat.le_succ n)
      (hy (Nat.succPNat_le_succPNat.mpr (Nat.le_succ n)))
  obtain ⟨x₀, hx₀⟩ := factorial_surjective hG ρ y₀
  obtain ⟨z, hz, hz'⟩ := system_element_rep _ x₀
  refine ⟨fun r => z r.val, fun r m h => ?_, fun r => ?_⟩
  · rw [← level_natPred]
    exact (E.presentation.system N k).anti (Nat.pred_le r.val) (hz' h)
  · have h₁ := (factorial_coordinate ρ x₀ r.val (z r.val) (hz r.val)).symm.trans
      ((congrArg (fun w => w.val r.val) hx₀).trans (hy₀ r.val))
    have h₂ : envelopeReduction N k E (z r.val) - y r.val.succPNat ∈ specialIdeal E r := Ideal.Quotient.eq.mp h₁
    have h₃ := hy (show r ≤ r.val.succPNat from Nat.le_succ r.val)
    have h₄ := (specialIdeal E r).add_mem h₂ h₃
    rwa [sub_add_sub_cancel] at h₄

private theorem reduction_zero {E : SmoothFrame G} (x : ℕ+ → FrameAlgebra N k (toFrame.obj E))
    (h₀ : ∀ r, envelopeReduction N k E (x r) ∈ specialIdeal E r)
    (y : (E.presentation.system N k).limit)
    (hy : ∀ n, y.val n =
      Ideal.Quotient.mk ((E.presentation.system N k).level n) (x n.succPNat)) :
    (presentationReduction N k E).factorialToPD y = 0 := by
  refine Subtype.ext (funext fun n => ?_)
  refine (factorial_coordinate _ y n _ (hy n)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
  exact E.presentation.pdLevels.anti (Nat.le_succ n) (h₀ n.succPNat)

private theorem smul_class {B R : Type*} [CommRing B] [CommRing R] [Algebra B R] (J : Ideal R)
    (b : B) (a x : R) (h : Ideal.Quotient.mk J a * Ideal.Quotient.mk J (algebraMap B R b) =
      Ideal.Quotient.mk J x) : b • a - x ∈ J := by
  rw [Algebra.smul_def, mul_comm]
  exact Ideal.Quotient.eq.mp h

private theorem mem_map_span {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {I : Ideal R}
    {h : R} (hI : I = Ideal.span {h}) {y : S} (hy : y ∈ I.map φ) : ∃ t, t * φ h = y := by
  rw [hI, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hy
  exact hy

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. If `I` is generated by `h`, a compatible family in the
rings `F/G_r` with reduction zero is `h` times a compatible family. -/
theorem frameReduction_kernel (hG : G.IsICrystalline) (h : A) (hI : G.I = Ideal.span {h})
    (E : SmoothFrame G) (x : ℕ+ → FrameAlgebra N k (toFrame.obj E))
    (hx : CompatibleFamily (frameIdeal N k (toFrame.obj E)) x)
    (h₀ : ∀ r, envelopeReduction N k E (x r) ∈ specialIdeal E r) :
    ∃ z : ℕ+ → FrameAlgebra N k (toFrame.obj E),
      CompatibleFamily (frameIdeal N k (toFrame.obj E)) z ∧
        ∀ r, h • z r - x r ∈ frameIdeal N k (toFrame.obj E) r := by
  obtain ⟨y, hy⟩ := exists_limit_element N k E x hx
  obtain ⟨t, ht⟩ := mem_map_span _ hI
    (factorial_ker hG (presentationReduction N k E) y (reduction_zero x h₀ y hy))
  obtain ⟨z, hz, hz'⟩ := system_element_rep _ t
  refine ⟨fun r => z r.natPred, fun r m hr => ?_, fun r => ?_⟩
  · rw [← level_natPred]
    exact hz' (PNat.natPred_le_natPred.mpr hr)
  · rw [← level_natPred]
    have e : x r = x r.natPred.succPNat := congrArg x (PNat.succPNat_natPred r).symm
    rw [e]
    exact smul_class ((E.presentation.system N k).level r.natPred) h (z r.natPred)
      (x r.natPred.succPNat) ((congrArg (· * Ideal.Quotient.mk
        ((E.presentation.system N k).level r.natPred) (algebraMap A _ h)) (hz r.natPred)).symm.trans
          ((congrArg (fun w => w.val r.natPred) ht).trans (hy r.natPred)))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. If `I = 0`, a compatible family in the rings `F/G_r`
with reduction zero is zero. -/
theorem frameReduction_kernel_of_bot (hG : G.IsICrystalline) (hI : G.I = ⊥) (E : SmoothFrame G)
    (x : ℕ+ → FrameAlgebra N k (toFrame.obj E))
    (hx : CompatibleFamily (frameIdeal N k (toFrame.obj E)) x)
    (h₀ : ∀ r, envelopeReduction N k E (x r) ∈ specialIdeal E r) (r : ℕ+) :
    x r ∈ frameIdeal N k (toFrame.obj E) r := by
  obtain ⟨z, -, hz⟩ := frameReduction_kernel hG 0 (by rw [hI, Ideal.span_singleton_zero]) E x hx h₀
  have h := hz r
  rw [zero_smul, zero_sub] at h
  exact neg_mem_iff.mp h

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. A regular generator `h` of `I` is a nonzerodivisor on
compatible families in the rings `F/G_r`. This holds for every prism. -/
theorem frameReduction_regular (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h})
    (E : SmoothFrame G) (x : ℕ+ → FrameAlgebra N k (toFrame.obj E))
    (hx : CompatibleFamily (frameIdeal N k (toFrame.obj E)) x)
    (h₀ : ∀ r, h • x r ∈ frameIdeal N k (toFrame.obj E) r) (r : ℕ+) :
    x r ∈ frameIdeal N k (toFrame.obj E) r := by
  obtain hb | ⟨c, hc, hI', hs⟩ := (presentationReduction N k E).completedHypotheses
  · have h₁ : h = 0 := Ideal.span_singleton_eq_bot.mp (hI.symm.trans hb)
    have h₂ : (1 : A) = 0 := hh (show h * 1 = h * 0 by rw [h₁, zero_mul, zero_mul])
    have h₃ : x r = 0 := by rw [← one_smul A (x r), h₂, zero_smul]
    exact h₃ ▸ Ideal.zero_mem _
  · obtain ⟨m, hm, hs⟩ := hs r.natPred
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
      (hI.symm.trans hI' ▸ Ideal.mem_span_singleton_self c : c ∈ Ideal.span {h})
    have h₁ : c • x m.succPNat ∈ frameIdeal N k (toFrame.obj E) m.succPNat := by
      rw [← ha, mul_smul, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (h₀ _)
    rw [Algebra.smul_def] at h₁
    have h₂ := hs _ ((frameIdeal_eq N k E m.succPNat).le h₁)
    rw [level_natPred] at h₂
    have hr : r ≤ m.succPNat := by
      rw [← PNat.succPNat_natPred r]
      exact Nat.succPNat_le_succPNat.mpr hm
    exact (sub_sub_cancel (x m.succPNat) (x r)) ▸ Ideal.sub_mem _ h₂ (hx hr)

end Reduction

end Masullo.PartII.Chapter3.EtaleMixed
