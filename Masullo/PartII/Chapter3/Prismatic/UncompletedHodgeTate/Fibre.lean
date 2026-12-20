module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Divisor
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Bockstein
import Masullo.PartII.Chapter2.Globalisation.CupProducts
import Mathlib.RingTheory.Flat.Localization

/-! Complete, Part II, §II.3.1.1, p. 173.

The complex `C_D = M ⊗ᴸ_A D`, classes of cochains that are cocycles modulo `t`, the Bockstein for
`t, t²`, and the characterization of the Hodge–Tate comparison map by its values on functions,
its products and its differential. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Masullo.ADIV
open Masullo.ADII.Hab (decalageCycles IsLEta derivedBaseChange)
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ChangeOfRings
attribute [local instance] HasDerivedCategory.standard

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

/-! ### Fractions as elements of the completed algebras -/

section Fractions
variable (N : AllOrders.Normalized G) (k : AllOrders.Choice) (C : Pair G) (a : ℕ)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The natural map `F^a_{U,V} → D^a_{U,V}` from the
algebra of fractions to its completion. -/
@[expose] def ofFraction : CommAlgCat.of A (AllOrders.adams N _ k (presentation C.alg C.V a).K) ⟶
    ((fixedAlgebra N k).obj C).obj (.mk a) :=
  limit.lift ((Functor.curry.obj (Pair.levels N k)).obj (C, .mk a))
    { pt := CommAlgCat.of A (AllOrders.adams N _ k (presentation C.alg C.V a).K)
      π :=
        { app := fun r => CommAlgCat.ofHom (Ideal.Quotient.mkₐ A
            (N.factorialLevel k (presentation C.alg C.V a).base_le_K (OrderDual.ofDual r)))
          naturality := fun r s g => by
            refine (Category.id_comp _).trans (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
            refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
            exact (RingHom.congr_fun
              (N.renameLocalization_id (σ := Fin (a + 1) × C.V.val)) x.val).symm } }

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The component of a fraction at the level `r` is
its class modulo `G_r`. -/
theorem ofFraction_π (r : ℕ+ᵒᵈ) : ofFraction N k C a ≫
    limit.π ((Functor.curry.obj (Pair.levels N k)).obj (C, .mk a)) r =
      CommAlgCat.ofHom (Ideal.Quotient.mkₐ A
        (N.factorialLevel k (presentation C.alg C.V a).base_le_K (OrderDual.ofDual r))) :=
  limit.lift_π _ _

/-- Paper: Complete §II.3.1.1, p. 173. A polynomial in the variables `T_{j,v}` as an element of the
completed algebra. -/
@[expose] def ofPolynomial (f : MvPolynomial (Fin (a + 1) × C.V.val) A) :
    ((fixedAlgebra N k).obj C).obj (.mk a) :=
  ofFraction N k C a (algebraMap _ (AllOrders.adams N _ k (presentation C.alg C.V a).K) f)

/-- Paper: Complete §II.3.1.1, p. 173. The definition of the element attached to a polynomial. -/
theorem ofPolynomial_def (f : MvPolynomial (Fin (a + 1) × C.V.val) A) :
    ofPolynomial N k C a f = ofFraction N k C a
      (algebraMap _ (AllOrders.adams N _ k (presentation C.alg C.V a).K) f) := by rfl

end Fractions

/-! ### Cycles of a complex of modules -/

section Cycles
variable {D : Type} [Ring D]

/-- The map `D → P` sending `1` to `x`. -/
@[expose] def elementHom (P : ModuleCat.{0} D) (x : P) : ModuleCat.of D D ⟶ P :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton D P x)

/-- The map `D → P` attached to `x` sends `1` to `x`. -/
theorem elementHom_one (P : ModuleCat.{0} D) (x : P) : elementHom P x (1 : D) = x :=
  one_smul D x

variable (K : CochainComplex (ModuleCat.{0} D) ℤ) (i : ℤ)

/-- The map `D → K^i` attached to a cocycle lands in the cocycles. -/
theorem elementHom_d (x : K.X i) (h : K.d i (i + 1) x = 0) :
    elementHom (K.X i) x ≫ K.d i (i + 1) = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  change K.d i (i + 1) ((a : D) • x) = 0
  rw [map_smul, h, smul_zero]

/-- An element with zero differential, as a cocycle. -/
@[expose] def cycleOf (x : K.X i) (h : K.d i (i + 1) x = 0) : K.cycles i :=
  K.liftCycles (elementHom (K.X i) x) (i + 1) (CochainComplex.next _ _) (elementHom_d K i x h)
    (1 : D)

/-- The cocycle attached to `x` is `x`. -/
theorem iCycles_cycleOf (x : K.X i) (h : K.d i (i + 1) x = 0) :
    K.iCycles i (cycleOf K i x h) = x :=
  (ConcreteCategory.congr_hom (K.liftCycles_i (elementHom (K.X i) x) (i + 1)
    (CochainComplex.next _ _) (elementHom_d K i x h)) (1 : D)).trans (elementHom_one _ x)

end Cycles

/-! ### The fibre and the classes of lifted cocycles -/

section Classes
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. The complex `M ⊗_A D` formed degree by degree
from the normalized cochains. By `fibre_comparison` it computes `C_D = M ⊗ᴸ_A D`. -/
@[expose] def fibre :
    CosimplicialObject (CommAlgCat.{0} A) ⥤ CochainComplex (ModuleCat.{0} (Coeff n M)) ℤ :=
  cochains A ⋙ (ModuleCat.extendScalars (toCoeff n M)).mapHomologicalComplex (.up ℤ)

/-- Paper: Complete Equation (II.3.1.1.3), p. 173. The cohomology `H^i(C_D)`. -/
@[expose] def cohomology (i : ℕ) :
    CosimplicialObject (CommAlgCat.{0} A) ⥤ ModuleCat.{0} (Coeff n M) :=
  fibre n M ⋙ HomologicalComplex.homologyFunctor _ _ (i : ℤ)

/-- Paper: Complete Equation (II.3.1.1.3), p. 173. The value of `H^i(C_D)`. -/
theorem cohomology_obj (i : ℕ) (B : CosimplicialObject (CommAlgCat.{0} A)) :
    (cohomology n M i).obj B = ((fibre n M).obj B).homology (i : ℤ) := by rfl

variable (N : AllOrders.Normalized G)

/-- The map `A → D` kills `t = d_n`. -/
theorem toCoeff_d : toCoeff n M (N.d n.val) = 0 :=
  toCoeff_eq_zero n M (equation n N).property

variable (B : CosimplicialObject (CommAlgCat.{0} A))

/-- The reduction `x ↦ 1 ⊗ x` from a term of the cochain complex to the same term of
`M ⊗_A D`. -/
@[expose] def reduce (i : ℤ) (x : ((cochains A).obj B).X i) : ((fibre n M).obj B).X i :=
  (1 : Coeff n M) ⊗ₜ[A, toCoeff n M] x

/-- The definition of the reduction. -/
theorem reduce_def (i : ℤ) (x : ((cochains A).obj B).X i) :
    reduce n M B i x = (1 : Coeff n M) ⊗ₜ[A, toCoeff n M] x := by rfl

/-- The reduction commutes with the differentials. -/
theorem reduce_d (i j : ℤ) (x : ((cochains A).obj B).X i) :
    ((fibre n M).obj B).d i j (reduce n M B i x) =
      reduce n M B j (((cochains A).obj B).d i j x) := by rfl

/-- The reduction is linear along `A → D`. -/
theorem reduce_smul (i : ℤ) (a : A) (x : ((cochains A).obj B).X i) :
    reduce n M B i (a • x) = toCoeff n M a • reduce n M B i x := by
  have h := TensorProduct.smul_tmul (R := A) (R' := A) a
    (show (ModuleCat.restrictScalars (toCoeff n M)).obj
      (ModuleCat.of (Coeff n M) (Coeff n M)) from (1 : Coeff n M)) x
  refine h.symm.trans ?_
  exact (ModuleCat.ExtendScalars.smul_tmul (f := toCoeff n M) (toCoeff n M a)
    (1 : Coeff n M) x).symm

/-- If `dx` is divisible by `t` then `1 ⊗ x` is a cocycle of `M ⊗_A D`. -/
theorem reduce_d_eq_zero (i : ℤ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) i) :
    ((fibre n M).obj B).d i (i + 1) (reduce n M B i x.val) = 0 := by
  obtain ⟨y, hy⟩ := x.property
  refine (reduce_d n M B i (i + 1) x.val).trans ?_
  refine (congrArg (reduce n M B (i + 1)) hy.symm).trans ?_
  refine (reduce_smul n M B (i + 1) (N.d n.val) y).trans ?_
  rw [toCoeff_d, zero_smul]

/-- Paper: Complete §II.3.1.1, p. 173. The cocycle of `M ⊗_A D` represented by `x`. -/
@[expose] def cocycle (i : ℤ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) i) :
    ((fibre n M).obj B).cycles i :=
  cycleOf ((fibre n M).obj B) i (reduce n M B i x.val) (reduce_d_eq_zero n M N B i x)

/-- The cocycle represented by `x` is `1 ⊗ x`. -/
theorem iCycles_cocycle (i : ℤ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) i) :
    ((fibre n M).obj B).iCycles i (cocycle n M N B i x) = reduce n M B i x.val :=
  iCycles_cycleOf _ _ _ _

/-- Paper: Complete §II.3.1.1, p. 173. The class in `H^i(C_D)` of a cochain `x` with
`dx ∈ t M^{i+1}`, i.e. of a cocycle modulo `t`. -/
@[expose] def cocycleClass (i : ℕ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) (i : ℤ)) :
    (cohomology n M i).obj B :=
  ((fibre n M).obj B).homologyπ (i : ℤ) (cocycle n M N B i x)

/-- The definition of the class of a cocycle modulo `t`. -/
theorem cocycleClass_def (i : ℕ)
    (x : decalageCycles (N.d n.val) ((cochains A).obj B) (i : ℤ)) :
    cocycleClass n M N B i x =
      ((fibre n M).obj B).homologyπ (i : ℤ) (cocycle n M N B i x) := by rfl

section

-- Localizing the quotient is flat, so the Part I description still computes the classes.
private theorem fibreClassIso
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val)) (i : ℕ) :
    ∃ e : (ModuleCat.extendScalars (toCoeff n M)).obj
        ((ADII.Hab.bockstein (N.d n.val) ((cochains A).obj B) hB).X i) ≅ (cohomology n M i).obj B,
      ∀ x : decalageCycles (N.d n.val) ((cochains A).obj B) i,
        e.hom ((1 : Coeff n M) ⊗ₜ[A,toCoeff n M] (Submodule.Quotient.mk x)) =
          cocycleClass n M N B i x := by
  have hf : ∃ g : (A ⧸ Ideal.span {N.d n.val}) →+* Coeff n M,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = toCoeff n M := by
    rw [N.generates n.val n.property]
    exact ⟨algebraMap _ _, RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Coeff n M) M), rfl⟩
  obtain ⟨e, he⟩ := ADII.Hab.bockstein_flat_specialization _ _ hB (toCoeff n M) hf i
  refine ⟨e, fun x => ?_⟩
  obtain ⟨z, hz, hπ⟩ := he x
  have hz' : z = cocycle n M N B i x := by
    apply (ModuleCat.mono_iff_injective (((fibre n M).obj B).iCycles i)).mp inferInstance
    exact hz.trans (iCycles_cocycle n M N B i x).symm
  subst z
  exact hπ

end

/-- Paper: Complete Equation (II.3.1.1.3), p. 173. The Bockstein for `t, t²` on `H^i(C_D)`: for a
complex without `t`-torsion there is a unique `D`-linear map sending the class of `x` to the class
of `dx/t`. -/
theorem exists_bockstein (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val))
    (i : ℕ) : ∃! β : (cohomology n M i).obj B →ₗ[Coeff n M] (cohomology n M (i + 1)).obj B,
      ∀ (x : decalageCycles (N.d n.val) ((cochains A).obj B) (i : ℤ))
        (z : decalageCycles (N.d n.val) ((cochains A).obj B) ((i + 1 : ℕ) : ℤ)),
        N.d n.val • z.val = ((cochains A).obj B).d (i : ℤ) ((i + 1 : ℕ) : ℤ) x.val →
          β (cocycleClass n M N B i x) = cocycleClass n M N B (i + 1) z := by
  let t := N.d n.val
  let X := (cochains A).obj B
  let W := ADII.Hab.bockstein t X hB
  let f := toCoeff n M
  obtain ⟨e, he⟩ := fibreClassIso n M N B hB i
  obtain ⟨e', he'⟩ := fibreClassIso n M N B hB (i + 1)
  let d := (ModuleCat.extendScalars f).map (W.d i (i + 1))
  let β := e.inv ≫ d ≫ e'.hom
  have hβ (x : decalageCycles t X i) :
      β (cocycleClass n M N B i x) =
        cocycleClass n M N B (i + 1) (ADII.Hab.decalageD t X hB i x) := by
    refine (congrArg β (he x).symm).trans ?_
    refine (congrArg (d ≫ e'.hom) (ModuleCat.inv_hom_apply e _)).trans ?_
    let u := (ModuleCat.extendRestrictScalarsAdj f).unit.app (W.X (i + 1))
    exact (congrArg e'.hom (congrArg u (ADII.Hab.bockstein_d_mk t X hB i x))).trans (he' _)
  refine ⟨β.hom, ?_, ?_⟩
  · intro x z hz
    have : z = ADII.Hab.decalageD t X hB i x :=
      Subtype.ext (hB (i + 1) (hz.trans (ADII.Hab.smul_decalageDiv t X hB i x).symm))
    subst z
    exact hβ x
  · intro b hb
    suffices ModuleCat.ofHom b = β from congrArg ModuleCat.Hom.hom this
    apply (cancel_epi e.hom).mp
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (ADII.Hab.bocksteinRel t X i) v
    refine (congrArg b (he x)).trans (Eq.trans ?_ (congrArg β (he x).symm))
    exact (hb x (ADII.Hab.decalageD t X hB i x) (ADII.Hab.smul_decalageDiv t X hB i x)).trans
      (hβ x).symm

/-- Paper: Complete Equation (II.3.1.1.3), p. 173. The Bockstein `β_t : H^i(C_D) → H^{i+1}(C_D)`. -/
@[expose] def bockstein (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val))
    (i : ℕ) : (cohomology n M i).obj B →ₗ[Coeff n M] (cohomology n M (i + 1)).obj B :=
  (exists_bockstein n M N B hB i).exists.choose

/-- Paper: Complete Equation (II.3.1.1.3), p. 173. The Bockstein lifts a cocycle modulo `t`, takes
its differential and divides by `t`. -/
theorem bockstein_cocycleClass
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val)) (i : ℕ)
    (x : decalageCycles (N.d n.val) ((cochains A).obj B) (i : ℤ))
    (z : decalageCycles (N.d n.val) ((cochains A).obj B) ((i + 1 : ℕ) : ℤ))
    (h : N.d n.val • z.val = ((cochains A).obj B).d (i : ℤ) ((i + 1 : ℕ) : ℤ) x.val) :
    bockstein n M N B hB i (cocycleClass n M N B i x) = cocycleClass n M N B (i + 1) z :=
  (exists_bockstein n M N B hB i).exists.choose_spec x z h

end Classes

/-! ### The comparison map -/

section Comparison
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- A function `b ∈ R_D` as a differential form of degree zero. -/
@[expose] def functionForm (R : SmoothAlg G) (b : Coeff n M ⊗[A ⧸ G.I] R.obj) :
    ((forms n M).obj R).X 0 :=
  show ⋀[Coeff n M ⊗[A ⧸ G.I] R.obj]^0 (Ω[(Coeff n M ⊗[A ⧸ G.I] R.obj)⁄(Coeff n M)]) from
    b • exteriorPower.ιMulti _ 0 Fin.elim0

/-- The form `ζ` of degree `i + j` is the exterior product of `ω` and `η`. -/
@[expose] def IsWedge (R : SmoothAlg G) {i j : ℕ} (ω : ((forms n M).obj R).X i)
    (η : ((forms n M).obj R).X j) (ζ : ((forms n M).obj R).X (i + j)) : Prop :=
  (show ⋀[Coeff n M ⊗[A ⧸ G.I] R.obj]^(i + j)
      (Ω[(Coeff n M ⊗[A ⧸ G.I] R.obj)⁄(Coeff n M)]) from ζ).val =
    (show ⋀[Coeff n M ⊗[A ⧸ G.I] R.obj]^i
      (Ω[(Coeff n M ⊗[A ⧸ G.I] R.obj)⁄(Coeff n M)]) from ω).val *
    (show ⋀[Coeff n M ⊗[A ⧸ G.I] R.obj]^j
      (Ω[(Coeff n M ⊗[A ⧸ G.I] R.obj)⁄(Coeff n M)]) from η).val

/-- Any two forms have an exterior product. -/
theorem exists_isWedge (R : SmoothAlg G) {i j : ℕ} (ω : ((forms n M).obj R).X i)
    (η : ((forms n M).obj R).X j) : ∃ ζ, IsWedge n M R ω η ζ :=
  ⟨⟨_, SetLike.mul_mem_graded ω.property η.property⟩, rfl⟩

/-- The inclusion of the first `i + 1` positions, `[i] → [i + j]`. -/
@[expose] def front (i j : ℕ) : SimplexCategory.mk i ⟶ SimplexCategory.mk (i + j) :=
  SimplexCategory.mkHom
    (Fin.castLEOrderEmb (Nat.succ_le_succ (Nat.le_add_right i j))).toOrderHom

/-- The inclusion of the last `j + 1` positions, `[j] → [i + j]`. -/
@[expose] def back (i j : ℕ) : SimplexCategory.mk j ⟶ SimplexCategory.mk (i + j) :=
  SimplexCategory.mkHom (Fin.natAddOrderEmb i).toOrderHom

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Equations (II.3.1.1.3)–(II.3.1.1.4), p. 173. The rules which determine the
comparison of forms with cohomology classes from `θ` on functions and `db ↦ β_t θ(b)`. Here `B` is
a cosimplicial algebra with a map `ι` from the one of a generating set `V`: either `D^•_{U,V}`
itself or the colimit over `V`. The relation `rel i ω c` says that the form `ω` corresponds to the
class `c`; for a map `γ` it is `γ ω = c`, and after inverting `p` it is `γ (1 ⊗ ω) = 1 ⊗ c`.

* `function`: for a polynomial `f` with value `b ∈ R`, the class `θ(b ⊗ 1)` is represented by
  `ψⁿ(f)`, with `ψⁿ(T_v) = T_vⁿ`. It is a cocycle modulo `t`.
* `wedge`: products of forms go to products of classes, represented by the product of the front
  face of one cochain and the back face of the other.
* `differential`: if `ω` corresponds to the class of `x`, then `dω` corresponds to the class of
  `dx/t`. -/
structure RespectsClasses (R : SmoothAlg G) (V : GeneratingSet R)
    {B : CosimplicialObject (CommAlgCat.{0} A)} (ι : (fixedAlgebra N k).obj ⟨R, V⟩ ⟶ B)
    (rel : ∀ i : ℕ, ((forms n M).obj R).X i → (cohomology n M i).obj B → Prop) : Prop where
  function (f : MvPolynomial (Fin 1 × V.val) A) :
    ∃ x : decalageCycles (N.d n.val) ((cochains A).obj B) ((0 : ℕ) : ℤ),
      cochainValue B 0 x.val = (ι.app (.mk 0)).hom
        (ofPolynomial N k ⟨R, V⟩ 0 (AllOrders.polyPsi G _ n.val n.ne_zero f)) ∧
      rel 0 (functionForm n M R (1 ⊗ₜ[A ⧸ G.I] (presentation R V 0).eval f))
        (cocycleClass n M N B 0 x)
  wedge (i j : ℕ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) (i : ℤ))
    (y : decalageCycles (N.d n.val) ((cochains A).obj B) (j : ℤ))
    (ω : ((forms n M).obj R).X i) (η : ((forms n M).obj R).X j)
    (ζ : ((forms n M).obj R).X (i + j)) (hω : rel i ω (cocycleClass n M N B i x))
    (hη : rel j η (cocycleClass n M N B j y)) (hζ : IsWedge n M R ω η ζ) :
    ∃ z : decalageCycles (N.d n.val) ((cochains A).obj B) ((i + j : ℕ) : ℤ),
      cochainValue B (i + j) z.val =
        (B.map (front i j)).hom (cochainValue B i x.val) *
          (B.map (back i j)).hom (cochainValue B j y.val) ∧
      rel (i + j) ζ (cocycleClass n M N B (i + j) z)
  differential (i : ℕ) (x : decalageCycles (N.d n.val) ((cochains A).obj B) (i : ℤ))
    (ω : ((forms n M).obj R).X i) (hω : rel i ω (cocycleClass n M N B i x)) :
    ∃ z : decalageCycles (N.d n.val) ((cochains A).obj B) ((i + 1 : ℕ) : ℤ),
      N.d n.val • z.val = ((cochains A).obj B).d (i : ℤ) ((i + 1 : ℕ) : ℤ) x.val ∧
      rel (i + 1) (((forms n M).obj R).d i (i + 1) ω) (cocycleClass n M N B (i + 1) z)

section

open KaehlerDifferential
open scoped Pointwise

private theorem spanDifferentials {F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    {s : Set S} (hs : Submodule.span F s = ⊤) :
    Submodule.span S (D F S '' s) = ⊤ := by
  rw [eq_top_iff, ← span_range_derivation F S, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  have hb : b ∈ Submodule.span F s := hs.ge Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (Set.mem_image_of_mem _ ha)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [Derivation.map_smul]; exact Submodule.smul_of_tower_mem _ a hb

-- A common representative is only needed on a spanning set. Build the words by
-- differentiating the shorter word, then multiplying by a function on the right.
private theorem spanRepresentedForms {F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    {s : Set S} (hs : Submodule.span F s = ⊤)
    (P : ∀ i : ℕ, ↥(⋀[S]^i (Ω[S⁄F])) → Prop)
    (hf : ∀ b ∈ s, P 0 (b • exteriorPower.ιMulti S 0 Fin.elim0))
    (hd : ∀ i ω, P i ω → P (i + 1) (((deRhamComplex F S).d i (i + 1)).hom ω))
    (hm : ∀ i (b : S), b ∈ s → ∀ ω, P i ω → P i (b • ω)) (i : ℕ) :
    Submodule.span F {ω | P i ω} = ⊤ := by
  have hw (j : ℕ) (b : S) (hb : b ∈ s) (c : Fin j → S) (hc : ∀ a, c a ∈ s) :
      P j (b • exteriorPower.ιMulti S j fun a => D F S (c a)) := by
    induction j generalizing b with
    | zero =>
      rw [Subsingleton.elim (fun a => D F S (c a)) Fin.elim0]
      exact hf b hb
    | succ j ih =>
      apply hm _ b hb
      rw [← deRhamComplex_d_smul_ιMulti_D (A := F) j c]
      exact hd j _ (ih (c 0) (hc 0) (fun a => c a.succ) (fun a => hc a.succ))
  have hspan := exteriorPower.ιMulti_span_of_span S i _ (spanDifferentials hs)
  refine top_unique ?_
  rw [← Submodule.restrictScalars_top F S, ← hspan,
    ← Submodule.span_smul_of_span_eq_top hs]
  apply Submodule.span_mono
  rintro _ ⟨b, hb, _, ⟨a, ha, rfl⟩, rfl⟩
  choose c hc he using fun k => ha (Set.mem_range_self (f := a) k)
  rw [← funext he]
  exact hw i b hb c hc

private theorem wedgeFunction {F S : Type} [CommRing F] [CommRing S] [Algebra F S]
    {i : ℕ} (b : S) (ω : ⋀[S]^i (Ω[S⁄F])) :
    (b • ω : ⋀[S]^i (Ω[S⁄F])).val =
      ω.val * (b • exteriorPower.ιMulti S 0 Fin.elim0 : ⋀[S]^0 (Ω[S⁄F])).val := by
  rw [Submodule.coe_smul, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply, mul_smul_comm, mul_one]

end

/-- Paper: Complete §II.3.1.1, p. 173. The rules determine a linear comparison map. -/
theorem respectsClasses_unique (R : SmoothAlg G) (V : GeneratingSet R)
    {B : CosimplicialObject (CommAlgCat.{0} A)} (ι : (fixedAlgebra N k).obj ⟨R, V⟩ ⟶ B)
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val))
    (γ γ' : ∀ i : ℕ, ((forms n M).obj R).X i →ₗ[Coeff n M] (cohomology n M i).obj B)
    (h : RespectsClasses n M N k R V ι fun i ω c => γ i ω = c)
    (h' : RespectsClasses n M N k R V ι fun i ω c => γ' i ω = c) : γ = γ' := by
  let S := Coeff n M ⊗[A ⧸ G.I] R.obj
  let s : Set S := Set.range (TensorProduct.mk (A ⧸ G.I) (Coeff n M) R.obj 1)
  have hs : Submodule.span (Coeff n M) s = ⊤ := by
    dsimp only [s, S]
    rw [← Set.image_univ, ← Submodule.baseChange_span, Submodule.span_univ, Submodule.baseChange_top]
  let P (i : ℕ) (ω : ((forms n M).obj R).X i) :=
    ∃ x : decalageCycles (N.d n.val) ((cochains A).obj B) i,
      γ i ω = cocycleClass n M N B i x ∧ γ' i ω = cocycleClass n M N B i x
  have hf : ∀ b ∈ s, P 0 (functionForm n M R b) := by
    rintro _ ⟨r, rfl⟩
    obtain ⟨f, rfl⟩ := (presentation R V 0).eval_surjective r
    obtain ⟨x, hx, hγ⟩ := h.function f
    obtain ⟨y, hy, hγ'⟩ := h'.function f
    have : y = x := Subtype.ext (cochainValue_injective B 0 (hy.trans hx.symm))
    subst y
    exact ⟨x, hγ, hγ'⟩
  have hd : ∀ i ω, P i ω → P (i + 1) (((forms n M).obj R).d i (i + 1) ω) := by
    rintro i ω ⟨x, hx, hx'⟩
    obtain ⟨z, hz, hγ⟩ := h.differential i x ω hx
    obtain ⟨w, hw, hγ'⟩ := h'.differential i x ω hx'
    have : w = z := Subtype.ext (hB _ (hw.trans hz.symm))
    subst w
    exact ⟨z, hγ, hγ'⟩
  funext i
  have hspan : Submodule.span (Coeff n M) {ω | P i ω} = ⊤ := by
    refine spanRepresentedForms hs P hf hd ?_ i
    rintro j b hb ω ⟨x, hx, hx'⟩
    obtain ⟨y, hy, hy'⟩ := hf b hb
    have hw : IsWedge n M R (i := j) (j := 0) ω (functionForm n M R b) (b • ω) :=
      wedgeFunction b ω
    obtain ⟨z, hz, hγ⟩ := h.wedge j 0 x y _ _ _ hx hy hw
    obtain ⟨w, hw', hγ'⟩ := h'.wedge j 0 x y _ _ _ hx' hy' hw
    have : w = z := Subtype.ext (cochainValue_injective B _ (hw'.trans hz.symm))
    subst w
    exact ⟨z, hγ, hγ'⟩
  refine LinearMap.ext_on hspan ?_
  rintro ω ⟨x, hx, hx'⟩
  exact hx.trans hx'.symm

section

open AllOrders MvPolynomial

-- The orbit condition also gives the divisibility in the direction needed
-- to turn the Frobenius image of a fraction into the next fraction.
private theorem nextDenominator (p : Nat.Primes) (a : ℕ) :
    N.d (p.val ^ (a + 2)) ∣ G.psi p.val p.property.ne_zero (N.d (p.val ^ (a + 1))) := by
  have hJ : G.J (p.val ^ (a + 2)) =
      (G.J (p.val ^ (a + 1))).map (G.psi p.val p.property.ne_zero) := by
    rw [G.orbit p a, G.orbit p (a + 1), Ideal.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, Prism.psi, G.special.coe_adamsRingHom, G.special.coe_adamsRingHom,
      G.special.coe_adamsRingHom, G.special.adams_adams, pow_succ']
  rw [← Ideal.mem_span_singleton, N.generates _ (Nat.one_lt_pow (Nat.succ_ne_zero _) p.property.one_lt),
    hJ, ← N.generates _ (Nat.one_lt_pow (Nat.succ_ne_zero _) p.property.one_lt)]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)

variable {σ : Type} (p : Nat.Primes)
local notation "P" => MvPolynomial σ A
local notation "Lp" => Localization (Algebra.algebraMapSubmonoid P (N.primeDenoms p))

private theorem primePowerDifference {K : Ideal P} {i j : σ} (h : X i - X j ∈ K) (a : ℕ) :
    ∃ z ∈ primeFractions N σ p K,
      algebraMap P Lp (algebraMap A P (N.d (p.val ^ (a + 1)))) * z =
        algebraMap P Lp (X i ^ (p.val ^ (a + 1)) - X j ^ (p.val ^ (a + 1))) := by
  induction a with
  | zero =>
    rw [pow_one]
    refine ⟨primeFraction N σ p (X i - X j), Algebra.mem_sInf.mpr fun _ hb => hb.1 _ h, ?_⟩
    rw [mul_primeFraction, map_sub (polyPsi G σ _ _), polyPsi_X, polyPsi_X]
  | succ a ih =>
    obtain ⟨z, hz, he⟩ := ih
    obtain ⟨c, hc⟩ := nextDenominator N p a
    let F := primeFractions N σ p K
    have hd : primeDelta N σ p z ∈ F :=
      Algebra.mem_sInf.mpr fun T ht => ht.2 _ (Algebra.mem_sInf.mp hz T ht)
    have hφ : primePhi N σ p z ∈ F := by
      rw [primePhi_eq]
      exact F.add_mem (F.pow_mem hz _) (F.mul_mem (F.natCast_mem _) hd)
    refine ⟨algebraMap P Lp (algebraMap A P c) * primePhi N σ p z,
      F.mul_mem (F.algebraMap_mem _) hφ, ?_⟩
    have e := congrArg (primePhi N σ p) he
    rw [map_mul, primePhi_algebraMap, primePhi_algebraMap, polyPsi_C, hc,
      map_mul (algebraMap A P), map_mul (algebraMap P Lp), mul_assoc,
      map_sub (polyPsi G σ _ _), map_pow (polyPsi G σ _ _), map_pow (polyPsi G σ _ _),
      polyPsi_X, polyPsi_X, ← pow_mul, ← pow_mul, ← pow_succ'] at e
    exact e

private theorem adamsDifference {K : Ideal P} {i j : σ} (h : X i - X j ∈ K)
    {m : ℕ} (hm : 1 < m) (hk : k = .all ∨ m.Prime) :
    ∃ u : adams N σ k K, N.d m • u = algebraMap P (adams N σ k K) (X i ^ m - X j ^ m) := by
  by_cases hp : IsPrimePow m
  · obtain ⟨q, l, hq, hl, rfl⟩ := (isPrimePow_nat_iff m).mp hp
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    let p : Nat.Primes := ⟨q, hq⟩
    obtain ⟨z, hz, he⟩ := primePowerDifference N p h a
    have hle : fractions N σ K ≤ adams N σ k K := by
      cases k
      · exact le_rfl
      · exact MixedOrders.le_fractions _ _ _ _ _
    let f := primeInclude N σ p
    have hf : f z ∈ fractions N σ K :=
      Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨p, z, hz, rfl⟩)
    refine ⟨⟨f z, hle hf⟩, ?_⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A P (adams N σ k K)]
    have e := congrArg f he
    rw [map_mul, f.commutes, f.commutes] at e
    exact Subtype.ext e
  · have : k = .all := hk.resolve_right fun hq => hp hq.isPrimePow
    subst k
    let L := Localization (Algebra.algebraMapSubmonoid P N.denoms)
    let u := mixed_isUnit N σ m ⟨hm, hp⟩
    let z := ↑u.unit⁻¹ * algebraMap P L (psiNat G σ m (X i - X j))
    have hz : z ∈ adams N σ .all K :=
      Algebra.subset_adjoin (Or.inr ⟨m, ⟨hm, hp⟩, X i - X j, h, rfl⟩)
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    have e : N.d m • z = algebraMap P L (X i ^ m - X j ^ m) := by
      dsimp only [z]
      rw [Algebra.smul_def, ← mul_assoc, u.mul_val_inv, one_mul,
        psiNat_of_ne G σ (Nat.ne_zero_of_lt hm), map_sub (polyPsi G σ _ _), polyPsi_X, polyPsi_X]
    exact e

end

section

private theorem ofFraction_natural (C : Pair G) {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (x : AllOrders.adams N _ k (presentation C.alg C.V a).K) :
    (((fixedAlgebra N k).obj C).map θ).hom (ofFraction N k C a x) =
      ofFraction N k C b (N.adamsMap k (K := (presentation C.alg C.V a).K)
        (K' := (presentation C.alg C.V b).K) (Pair.substitute (𝟙 C) θ)
        (Pair.kernel_substitute (𝟙 C) θ) x) := by
  let : PreservesLimits (forget (CommAlgCat.{0} A)) :=
    inferInstanceAs (PreservesLimits ((commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
      Under.forget _ ⋙ forget CommRingCat))
  let F := Functor.curry.obj (Pair.levels N k)
  let α := F.map (X := (C, SimplexCategory.mk a)) (Y := (C, SimplexCategory.mk b)) (𝟙 C, θ)
  refine Concrete.limit_ext (F.obj (C, .mk b)) _ _ fun r => ?_
  refine (ConcreteCategory.congr_hom (limMap_π α r) (ofFraction N k C a x)).trans ?_
  refine (congrArg (α.app r).hom (ConcreteCategory.congr_hom (ofFraction_π N k C a r) x)).trans ?_
  refine (Pair.levelMap_mk N k (𝟙 C) θ (le_refl (OrderDual.ofDual r)) x).trans ?_
  exact (ConcreteCategory.congr_hom (ofFraction_π N k C b r) _).symm

private theorem polynomialFace (C : Pair G) {B : CosimplicialObject (CommAlgCat.{0} A)}
    (ι : (fixedAlgebra N k).obj C ⟶ B) (θ : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1)
    (v : C.V.val) (m : ℕ) :
    (B.map θ).hom ((ι.app (.mk 0)).hom
      (ofPolynomial N k C 0 (MvPolynomial.X (0, v) ^ m))) =
    (ι.app (.mk 1)).hom
      (ofPolynomial N k C 1 (MvPolynomial.X (θ.toOrderHom 0, v) ^ m)) := by
  let f : MvPolynomial (Fin 1 × C.V.val) A := MvPolynomial.X (0, v) ^ m
  refine (ConcreteCategory.congr_hom (ι.naturality θ) (ofPolynomial N k C 0 f)).symm.trans ?_
  apply congrArg (ι.app (.mk 1)).hom
  refine (ofFraction_natural N k C θ
    (algebraMap _ (AllOrders.adams N _ k (presentation C.alg C.V 0).K) f)).trans ?_
  refine congrArg (ofFraction N k C 1).hom (Subtype.ext ?_)
  refine (N.renameLocalization_algebraMap (Pair.substitute (𝟙 C) θ) f).trans ?_
  dsimp only [f]
  rw [map_pow (MvPolynomial.rename _), MvPolynomial.rename_X]
  rfl

-- A degree-one element killed by t has zero codegeneracy by regularity
-- in degree zero. Thus it lies in the normalized submodule.
private theorem degreeOneRegular (B : CosimplicialObject (CommAlgCat.{0} A)) (t : A)
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) t) :
    IsSMulRegular (B.obj (.mk 1)) t := by
  let Y := (underlyingModule A).obj B
  have aux (i : ℕ) (x : Y.obj (.mk i)) (hx : t • x = 0)
      (hn : x ∈ ADIII.cosimplicialNormSubmodule Y i) : x = 0 := by
    let e := ((cochainsNat A).obj B).extendXIso ComplexShape.embeddingUpNat
      (i := i) (i' := i) rfl
    let z : ADIII.cosimplicialNormSubmodule Y i := ⟨x, hn⟩
    have hz : t • z = 0 := Subtype.ext hx
    have hreg := IsSMulRegular.of_injective e.inv.hom e.toLinearEquiv.symm.injective (hB i)
    exact congrArg Subtype.val (hreg.right_eq_zero_of_smul hz)
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  apply aux 1 x hx
  refine (Foundations.ChartSite.mem_cosimplicialNormSubmodule_succ Y 0 x).mpr fun a => ?_
  let f := (Y.map (SimplexCategory.σ a)).hom
  exact aux 0 (f x) ((map_smul f t x).symm.trans ((congrArg f hx).trans (map_zero f))) trivial

private theorem cochainValue_d_zero (B : CosimplicialObject (CommAlgCat.{0} A))
    (x : ((cochains A).obj B).X 0) :
    cochainValue B 1 (((cochains A).obj B).d 0 1 x) =
      (B.map (SimplexCategory.δ (0 : Fin 2))).hom (cochainValue B 0 x) -
      (B.map (SimplexCategory.δ (1 : Fin 2))).hom (cochainValue B 0 x) := by
  let X := (cochainsNat A).obj B
  let e (i : ℕ) := X.extendXIso ComplexShape.embeddingUpNat (i := i) (i' := i) rfl
  have hd : ((cochains A).obj B).d 0 1 ≫ (e 1).hom = (e 0).hom ≫ X.d 0 1 := by
    erw [X.extend_d_eq ComplexShape.embeddingUpNat (i := 0) (j := 1) (i' := 0) (j' := 1) rfl rfl,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  refine (congrArg Subtype.val (ConcreteCategory.congr_hom hd x)).trans ?_
  refine (Chapter2.normalizedCochains_d (underlyingModule A) B 0 ((e 0).hom x)).trans ?_
  rw [ADIII.cosimplicialCofaceSum, LinearMap.sum_apply, Fin.sum_univ_two,
    LinearMap.smul_apply, LinearMap.smul_apply, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_smul, neg_smul, one_smul, sub_eq_add_neg]
  rfl

end

/-- Paper: Complete Equation (II.3.1.1.4), p. 173, and the display on p. 177. For a generator `v`
the class of `d(v ⊗ 1)` is represented by the fraction `(T_{1,v}ⁿ − T_{0,v}ⁿ)/t`, which lies in the
algebra of fractions *before* completion. For `F⁺` any `n > 1` is allowed. For `F` we assume `n`
prime, the case used on p. 173. This is sufficient but not necessary: iterating
`φ_p(z) = z^p + p δ_p(z)` also gives the fractions of prime-power order in `F`, up to a unit by the
orbit condition. -/
theorem generator_differential (hk : k = .all ∨ n.val.Prime) (R : SmoothAlg G)
    (V : GeneratingSet R) {B : CosimplicialObject (CommAlgCat.{0} A)}
    (ι : (fixedAlgebra N k).obj ⟨R, V⟩ ⟶ B)
    (hB : ∀ i, IsSMulRegular (((cochains A).obj B).X i) (N.d n.val))
    (γ : ∀ i : ℕ, ((forms n M).obj R).X i →ₗ[Coeff n M] (cohomology n M i).obj B)
    (h : RespectsClasses n M N k R V ι fun i ω c => γ i ω = c) (v : V.val) :
    ∃ (u : AllOrders.adams N _ k (presentation R V 1).K)
      (z : decalageCycles (N.d n.val) ((cochains A).obj B) ((1 : ℕ) : ℤ)),
      N.d n.val • u = algebraMap (MvPolynomial (Fin (1 + 1) × V.val) A)
        (AllOrders.adams N _ k (presentation R V 1).K)
        (MvPolynomial.X (1, v) ^ n.val - MvPolynomial.X (0, v) ^ n.val) ∧
      cochainValue B 1 z.val = (ι.app (.mk 1)).hom (ofFraction N k ⟨R, V⟩ 1 u) ∧
      γ 1 (((forms n M).obj R).d 0 1 (functionForm n M R (1 ⊗ₜ[A ⧸ G.I] v.val))) =
        cocycleClass n M N B 1 z := by
  let C : Pair G := ⟨R, V⟩
  let f : MvPolynomial (Fin 1 × V.val) A := MvPolynomial.X (0, v)
  obtain ⟨x, hx, hγ⟩ := h.function f
  have hf : (presentation R V 0).eval f = v.val := by
    exact (MvPolynomial.eval₂Hom_X' _ _ (0, v)).trans (presentation_gen R V 0 _)
  rw [hf] at hγ
  dsimp only [f] at hx
  rw [AllOrders.polyPsi_X] at hx
  obtain ⟨z, hz, hγz⟩ := h.differential 0 x _ hγ
  have hK : MvPolynomial.X (1, v) - MvPolynomial.X (0, v) ∈ (presentation R V 1).K := by
    rw [AllOrders.Presentation.K, RingHom.mem_ker, map_sub, AllOrders.Presentation.eval,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', presentation_gen, presentation_gen, sub_self]
  obtain ⟨u, hu⟩ := adamsDifference N k hK n.property hk
  refine ⟨u, z, hu, ?_, hγz⟩
  apply degreeOneRegular B (N.d n.val) hB
  refine (map_smul (cochainValue B 1) (N.d n.val) z.val).symm.trans ?_
  refine (congrArg (cochainValue B 1) hz).trans ((cochainValue_d_zero B x.val).trans ?_)
  rw [hx, polynomialFace, polynomialFace]
  let g := (ι.app (.mk 1)).hom.comp (ofFraction N k C 1).hom
  have he := congrArg g hu
  rw [map_smul, map_sub (algebraMap _ _), map_sub g] at he
  exact he.symm

end Comparison

end Masullo.PartII.Chapter3.UncompletedHodgeTate
