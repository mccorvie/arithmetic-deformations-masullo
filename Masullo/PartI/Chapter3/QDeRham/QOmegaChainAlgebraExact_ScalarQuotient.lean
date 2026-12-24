module

public import Masullo.PartI.Chapter1.TaylorModel.Weights.ChainAlgebras
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_ScalarQuotient_Imports

/-!
# Ordinary extension of scalars along a principal quotient

The ordinary reduction and the maps out of discrete algebras below adapt
the private constructions in QOmegaChainAlgebraExact_Quotients and
QOmegaChainAlgebraExact. Here we need a universal property over the
original coefficient ring and no completeness assumption.
-/

noncomputable section
namespace Masullo.ADII.Higher.ScalarQuotient
open CategoryTheory Limits HomologicalComplex

section Ordinary
variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

variable (r : R)

private def sub (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

private def reduce : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ sub r M)
  map {A B} f := ModuleCat.ofHom ((sub r A).mapQ (sub r B) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom r x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private instance ordinaryReduceAdditive : (reduce r).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private def q : 𝟭 (ModuleCat.{0} R) ⟶ reduce r where
  app M := ModuleCat.ofHom (sub r M).mkQ
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem q_zero (x : M) : (q r).app M x = 0 ↔ ∃ z : M, x = r • z :=
  (Submodule.Quotient.mk_eq_zero (sub r M)).trans (exists_congr fun _ => eq_comm)

private theorem q_surj (M : ModuleCat.{0} R) : Function.Surjective ((q r).app M) :=
  Submodule.Quotient.mk_surjective (sub r M)

variable {r}
private def modSequence (r : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K)
    (show K ⟶ ((reduce r).mapHomologicalComplex _).obj K from
      ((q r).mapHomologicalComplex _).app K) (by
      ext1 n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (q_zero r (r • x)).mpr ⟨x, rfl⟩)

private theorem mod_exact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (modSequence r K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (q_surj r (K.X n))
  intro x
  exact (q_zero r (M := K.X n) x).trans (exists_congr fun _ => eq_comm)

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "red(" t ")" => Functor.mapHomologicalComplex (reduce t) (ComplexShape.up ℤ)
local notation "Cx" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Cb" => ChainAlgebra (CommRingCat.of R)

variable (t : R)

private theorem mod_quasiIso {K L : Cx} (f : K ⟶ L)
    (hK : ∀ n, IsSMulRegular (K.X n) t) (hL : ∀ n, IsSMulRegular (L.X n) t)
    (hf : QuasiIso f) : QuasiIso (red(t).map f) := by
  let φ : modSequence t K ⟶ modSequence t L :=
    { τ₁ := f
      τ₂ := f
      τ₃ := red(t).map f
      comm₁₂ := by
        change f ≫ (t • 𝟙 L) = (t • 𝟙 K) ≫ f
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
      comm₂₃ := ((q t).mapHomologicalComplex _).naturality f }
  exact HomologySequence.quasiIso_τ₃ φ (mod_exact K hK) (mod_exact L hL) hf hf

-- Lift the external product in both variables after projecting its values.
private def mulQ {P : ModuleCat.{0} R} (b : M →ₗ[R] N →ₗ[R] P) :
    (reduce t).obj M →ₗ[R] (reduce t).obj N →ₗ[R] (reduce t).obj P := by
  refine (b.compr₂ ((q t).app P).hom).liftQ₂ (sub t M) (sub t N) ?_ ?_
  · rintro _ ⟨x, rfl⟩
    apply LinearMap.ext
    intro y
    apply (q_zero t (b (t • x) y)).mpr
    exact ⟨b x y, DFunLike.congr_fun (map_smul b t x) y⟩
  · rintro _ ⟨y, rfl⟩
    apply LinearMap.ext
    intro x
    exact (q_zero t (b x (t • y))).mpr ⟨b x y, map_smul (b x) t y⟩

variable (A : ChainAlgebra (CommRingCat.of R))

private def external
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : ExternalProduct (CommRingCat.of R) where
  level I := red(t).obj (A.level I)
  rename u := red(t).map (A.rename u)
  rename_id I := (congrArg red(t).map (A.rename_id I)).trans (red(t).map_id _)
  rename_comp u v := (congrArg red(t).map (A.rename_comp u v)).trans (red(t).map_comp _ _)
  positive u hI := mod_quasiIso t _ (ha _) (ha _) (A.positive u hI)
  unit := (q t).app ((A.level (FintypeCat.of (Fin 0))).X 0) A.unit
  mul I J p l := mulQ t (A.mul I J p l)

private theorem q_heq {I : FintypeCat.{0}} {p l : ℤ} (h : p = l)
    {x : (A.level I).X p} {y : (A.level I).X l} (e : HEq x y) :
    HEq ((q t).app ((A.level I).X p) x) ((q t).app ((A.level I).X l) y) := by
  subst l
  exact heq_of_eq (congrArg _ (eq_of_heq e))

private theorem degree_q (K : Cx) {p l : ℤ} (h : p = l) (x : K.X p) :
    ((red(t).obj K).XIsoOfEq h).hom ((q t).app (K.X p) x) =
      (q t).app (K.X l) ((K.XIsoOfEq h).hom x) := by subst l; rfl

private theorem laws
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : (external t A ha).Laws where
  unit_closed :=
    (congrArg ((q t).app ((A.level (FintypeCat.of (Fin 0))).X 1)) A.laws.unit_closed).trans (map_zero _)
  natural {I J K L} u v p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    exact congrArg ((q t).app ((A.level sumI(K,L)).X (p+l))) (A.laws.natural u v p l x y)
  left_unit I p x := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    exact q_heq t A (zero_add p) (A.laws.left_unit I p x)
  right_unit I p x := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    exact q_heq t A (add_zero p) (A.laws.right_unit I p x)
  assoc I J K p l r x y z := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    obtain ⟨z, rfl⟩ := q_surj t ((A.level K).X r) z
    exact q_heq t A (add_assoc p l r) (A.laws.assoc I J K p l r x y z)
  comm I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    have e := q_heq t A (add_comm p l) (A.laws.comm I J p l x y)
    rw [map_zsmul] at e
    exact e
  leibniz I J p l x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X p) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X l) y
    have e := congrArg ((q t).app ((A.level sumI(I,J)).X (p+l+1))) (A.laws.leibniz I J p l x y)
    rw [map_add, map_zsmul, ← degree_q, ← degree_q] at e
    exact e

private def algebra
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : (Cb) := ⟨external t A ha, laws t A ha⟩

private def project
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : A ⟶ algebra t A ha where
  app I := ((q t).mapHomologicalComplex _).app (A.level I)
  natural u := ((q t).mapHomologicalComplex _).naturality (A.rename u)
  unit := rfl
  mul _ _ _ _ _ _ := rfl

private theorem project_epi
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) : Epi (project t A ha) where
  left_cancellation _ _ e := by
    apply ChainAlgebra.Hom.ext
    funext I
    have : Epi ((project t A ha).app I) := HomologicalComplex.epi_of_epi_f _ fun n =>
      (ModuleCat.epi_iff_surjective _).mpr (q_surj t ((A.level I).X n))
    exact (cancel_epi ((project t A ha).app I)).mp (congrArg (fun f => f.app I) e)

private theorem annihilated (B : Cb) (h : t • B.unit = 0) (I : FintypeCat.{0})
    (n : ℤ) (x : (B.level I).X n) : t • x = 0 := by
  let E := FintypeCat.of (Fin 0)
  let f := B.rename (I := sumI(E,I)) (J := I) (Equiv.emptySum (Fin 0) I).toEmbedding
  have he (y : (B.level I).X n) : HEq (f.f _ (B.mul E I 0 n B.unit y)) y :=
    B.laws.left_unit I n y
  apply eq_of_heq
  refine (he (t • x)).symm.trans ((heq_of_eq ?_).trans (he 0))
  rw [map_smul, ← LinearMap.smul_apply, ← map_smul, h, map_zero, LinearMap.zero_apply, map_zero]
  rw [map_zero, map_zero]

private def liftTerm {X Y : ModuleCat.{0} R} (f : X ⟶ Y)
    (h : ∀ y : Y, t • y = 0) : (reduce t).obj X ⟶ Y :=
  ModuleCat.ofHom ((sub t X).liftQ f.hom (by
    rintro _ ⟨x, rfl⟩
    exact (map_smul f.hom t x).trans (h _)))

private def lift (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t)
    {B : Cb} (f : A ⟶ B) (h : t • B.unit = 0) : algebra t A ha ⟶ B where
  app I :=
    { f := fun n => liftTerm t ((f.app I).f n) (annihilated t B h I n)
      comm' := by
        intro i j _
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X i) x
        exact ConcreteCategory.congr_hom ((f.app I).comm i j) x }
  natural {I J} u := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X i) x
    exact ConcreteCategory.congr_hom (congrArg (fun g => HomologicalComplex.Hom.f g i) (f.natural u)) x
  unit := f.unit
  mul I J i j x y := by
    obtain ⟨x, rfl⟩ := q_surj t ((A.level I).X i) x
    obtain ⟨y, rfl⟩ := q_surj t ((A.level J).X j) y
    exact f.mul I J i j x y

end Ordinary

section Discrete
variable {R : Type} [CommRing R]
local notation "Cb" => ChainAlgebra (CommRingCat.of R)
local notation "∅ᵢ" => FintypeCat.of (Fin 0)

/-- The unique embedding out of the empty set. -/
@[expose] public def emptyIn (I : FintypeCat.{0}) : (Fin 0) ↪ I := ⟨Fin.elim0, fun i => Fin.elim0 i⟩

/-- The unit at any finite set. -/
@[expose] public def unitAt (B : Cb) (I : FintypeCat.{0}) : (B.level I).X 0 :=
  (B.rename (I := ∅ᵢ) (J := I) (emptyIn I)).f 0 B.unit

private theorem unitAt_empty (B : Cb) : unitAt B ∅ᵢ = B.unit := by
  have h : emptyIn ∅ᵢ = Function.Embedding.refl (Fin 0) :=
    Function.Embedding.ext fun i => Fin.elim0 i
  rw [unitAt, h, B.rename_id]
  rfl

private theorem unitAt_natural (B : Cb) {I J : FintypeCat.{0}} (u : I ↪ J) :
    (B.rename u).f 0 (unitAt B I) = unitAt B J := by
  have h : (emptyIn I).trans u = emptyIn J := Function.Embedding.ext fun i => Fin.elim0 i
  unfold unitAt
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← B.rename_comp, h]

private theorem unitAt_map {A B : Cb} (f : A ⟶ B) (I : FintypeCat.{0}) :
    (f.app I).f 0 (unitAt A I) = unitAt B I := by
  unfold unitAt
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, f.natural, HomologicalComplex.comp_f,
    ModuleCat.comp_apply, f.unit]

private theorem unitAt_mul (B : Cb) (I J : FintypeCat.{0}) :
    B.mul I J 0 0 (unitAt B I) (unitAt B J) = unitAt B (FintypeCat.of (I ⊕ J)) := by
  have he := eq_of_heq (B.laws.left_unit ∅ᵢ 0 B.unit)
  let v : (Fin 0 ⊕ Fin 0) ↪ I ⊕ J := (Equiv.emptySum (Fin 0) (Fin 0)).toEmbedding.trans
    (emptyIn (FintypeCat.of (I ⊕ J)))
  have hv : (emptyIn I).sumMap (emptyIn J) = v :=
    Function.Embedding.ext fun i => isEmptyElim i
  refine (B.laws.natural (I := ∅ᵢ) (J := ∅ᵢ) (K := I) (L := J) (emptyIn I) (emptyIn J)
    0 0 B.unit B.unit).symm.trans ?_
  rw [hv]
  dsimp only [v]
  rw [B.rename_comp (J := ∅ᵢ), HomologicalComplex.comp_f, ModuleCat.comp_apply, he]
  rfl

/-- The scalar object represents R/(t) in degree zero at every level,
with the multiple of the unit giving the identification. -/
@[expose] public def IsScalar (t : R) (B : Cb) : Prop :=
  (∀ I p, p ≠ 0 → IsZero ((B.level I).X p)) ∧
  ∀ I, (∀ x : (B.level I).X 0, ∃ r : R, x = r • unitAt B I) ∧
    ∀ r : R, r • unitAt B I = 0 ↔ t ∣ r

variable {t : R} {D : ChainAlgebra (CommRingCat.of R)}

private theorem uniqueMap (hD : IsScalar t D) {B : Cb}
    (f g : D ⟶ B) : f = g := by
  apply ChainAlgebra.Hom.ext
  funext I
  apply HomologicalComplex.hom_ext
  intro p
  by_cases hp : p = 0
  · subst p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := (hD.2 I).1 x
    erw [map_smul, map_smul, unitAt_map, unitAt_map]
  · exact (hD.1 I p hp).eq_of_src _ _

private theorem levelLift (hD : IsScalar t D) (B : Cb)
    (hk : ∀ r : R, t ∣ r → r • B.unit = 0) (I : FintypeCat.{0}) :
    ∃ l : D.level I ⟶ B.level I,
      l.f 0 (unitAt D I) = unitAt B I := by
  let u := LinearMap.toSpanSingleton R _ (unitAt D I)
  let v := LinearMap.toSpanSingleton R _ (unitAt B I)
  have hu : Function.Surjective u := fun x =>
    ((hD.2 I).1 x).imp fun _ e => e.symm
  have hv : LinearMap.ker u ≤ LinearMap.ker v := by
    intro r hr
    change r • unitAt D I = 0 at hr
    have er := ((hD.2 I).2 r).mp hr
    change r • unitAt B I = 0
    rw [unitAt, ← map_smul, hk _ er, map_zero]
  let f := ModuleCat.ofHom (u.liftOfSurjective hu ⟨v, hv⟩)
  have hf : f (unitAt D I) = unitAt B I := by
    have e : f (u 1) = v 1 := LinearMap.equivOfSurjective_apply hu hv
    simpa only [u, v, LinearMap.toSpanSingleton_apply_one] using e
  let m (p : ℤ) : (D.level I).X p ⟶ (B.level I).X p :=
    if hp : p = 0 then by subst p; exact f else 0
  refine ⟨{ f := m, comm' := ?_ }, hf⟩
  intro p q hpq
  by_cases hp : p = 0
  · subst p
    obtain rfl : q = 1 := by change (0 : ℤ) + 1 = q at hpq; omega
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := (hD.2 I).1 x
    change (f ≫ (B.level I).d 0 1) _ =
      ((D.level I).d 0 1 ≫ (0 : _ ⟶ (B.level I).X 1)) _
    rw [comp_zero, ModuleCat.comp_apply, map_smul, hf, map_smul, unitAt, ← ModuleCat.comp_apply,
      HomologicalComplex.Hom.comm, ModuleCat.comp_apply, B.laws.unit_closed, map_zero, smul_zero]
    rfl
  · exact (hD.1 I p hp).eq_of_src _ _

private theorem scalarLift (hD : IsScalar t D) (B : Cb)
    (hk : ∀ r : R, t ∣ r → r • B.unit = 0) :
    Nonempty (D ⟶ B) := by
  choose l hl using levelLift hD B hk
  refine ⟨{ app := l, natural := ?_, unit := ?_, mul := ?_ }⟩
  · intro I J u
    apply HomologicalComplex.hom_ext
    intro p
    by_cases hp : p = 0
    · subst p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨r, rfl⟩ := (hD.2 I).1 x
      change ((l J).f 0) ((D.rename u).f 0 (r • unitAt _ I)) =
        (B.rename u).f 0 (((l I).f 0) (r • unitAt _ I))
      rw [map_smul, map_smul, map_smul, map_smul, unitAt_natural, hl, hl, unitAt_natural]
    · exact (hD.1 I p hp).eq_of_src _ _
  · simpa only [unitAt_empty] using hl ∅ᵢ
  · intro I J p q x y
    by_cases hp : p = 0
    · subst p
      by_cases hq : q = 0
      · subst q
        obtain ⟨r, rfl⟩ := (hD.2 I).1 x
        obtain ⟨s, rfl⟩ := (hD.2 J).1 y
        simp only [map_smul, LinearMap.smul_apply, hl]
        erw [unitAt_mul, unitAt_mul B, hl]
      · have := ModuleCat.isZero_iff_subsingleton.mp (hD.1 J q hq)
        rw [Subsingleton.elim y 0]
        simp only [map_zero]
    · have := ModuleCat.isZero_iff_subsingleton.mp (hD.1 I p hp)
      rw [Subsingleton.elim x 0]
      simp only [map_zero, LinearMap.zero_apply]

/-- A quotient by t of a termwise regular input has the strict coproduct
property against any scalar object representing the same quotient. -/
public theorem coproduct (hD : IsScalar t D) (A : Cb)
    (ha : ∀ I n, IsSMulRegular ((A.level I).X n) t) :
    ∃ (B : Cb) (p : A ⟶ B) (s : D ⟶ B), Nonempty (IsColimit (BinaryCofan.mk p s)) ∧
      ∀ I n, let f := (p.app I).f n
             Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∃ z, x = t • z := by
  let p := project t A ha
  have h : t • (algebra t A ha).unit = 0 := by
    change t • (q t).app ((A.level ∅ᵢ).X 0) A.unit = 0
    rw [← map_smul]
    exact (q_zero _ _).mpr ⟨_, rfl⟩
  have ht : t • D.unit = 0 := by
    rw [← unitAt_empty D]
    exact ((hD.2 _).2 t).mpr (dvd_refl _)
  obtain ⟨s⟩ := scalarLift hD (algebra t A ha) (by
    rintro _ ⟨a, rfl⟩
    rw [mul_comm, mul_smul, h, smul_zero])
  have hk {Z : Cb} (g : D ⟶ Z) : t • Z.unit = 0 := by
    rw [← g.unit, ← map_smul, ht, map_zero]
  refine ⟨_, p, s, ⟨BinaryCofan.IsColimit.mk _ (fun f g => lift t A ha f (hk g))
    (fun _ _ => rfl) (fun _ _ => uniqueMap hD _ _) ?_⟩, ?_⟩
  · intro T f g m hm _
    have : Epi p := project_epi t A ha
    exact (cancel_epi p).mp hm
  · exact fun I n => ⟨q_surj t ((A.level I).X n), fun x => q_zero t x⟩

/-- Transport the description of a discrete quotient across an algebra isomorphism. -/
public theorem of_iso {B : Cb} (e : D ≅ B) (h : IsScalar t B) : IsScalar t D := by
  let k (I : FintypeCat.{0}) : D.level I ≅ B.level I :=
    ⟨e.hom.app I, e.inv.app I, congrArg (fun f => ChainAlgebra.Hom.app f I) e.hom_inv_id,
      congrArg (fun f => ChainAlgebra.Hom.app f I) e.inv_hom_id⟩
  refine ⟨fun I p hp => (h.1 I p hp).of_iso (HomologicalComplex.Hom.isoApp (k I) p), ?_⟩
  intro I
  have hi : Function.Injective ((e.hom.app I).f 0) :=
    (ConcreteCategory.bijective_of_isIso (HomologicalComplex.Hom.isoApp (k I) 0).hom).injective
  constructor
  · intro x
    obtain ⟨r, hr⟩ := (h.2 I).1 ((e.hom.app I).f 0 x)
    refine ⟨r, hi ?_⟩
    rwa [map_smul, unitAt_map]
  · intro r
    rw [← (show (e.hom.app I).f 0 (r • unitAt D I) = 0 ↔ r • unitAt D I = 0 from
      (map_eq_zero_iff ((e.hom.app I).f 0).hom hi)), map_smul, unitAt_map]
    exact (h.2 I).2 r

end Discrete

section Families

variable {C J : Type*} [Category* C] [Category* J] (A B : J ⥤ C)
    {Z : J → C} (p : ∀ j, A.obj j ⟶ Z j) (s : ∀ j, B.obj j ⟶ Z j)
    (h : ∀ j, IsColimit (BinaryCofan.mk (p j) (s j)))

private def family : J ⥤ C where
  obj := Z
  map {i j} f := BinaryCofan.IsColimit.desc (h i) (A.map f ≫ p j) (B.map f ≫ s j)
  map_id i := by
    apply BinaryCofan.IsColimit.hom_ext (h i)
    · erw [BinaryCofan.IsColimit.inl_desc, A.map_id, Category.id_comp, Category.comp_id]
      rfl
    · erw [BinaryCofan.IsColimit.inr_desc, B.map_id, Category.id_comp, Category.comp_id]
      rfl
  map_comp {i j k} f g := by
    apply BinaryCofan.IsColimit.hom_ext (h i)
    · erw [BinaryCofan.IsColimit.inl_desc, ← Category.assoc, BinaryCofan.IsColimit.inl_desc,
        Category.assoc, BinaryCofan.IsColimit.inl_desc (h j), A.map_comp, Category.assoc]
    · erw [BinaryCofan.IsColimit.inr_desc, ← Category.assoc, BinaryCofan.IsColimit.inr_desc,
        Category.assoc, BinaryCofan.IsColimit.inr_desc (h j), B.map_comp, Category.assoc]

private def left : A ⟶ family A B p s h where
  app := p
  naturality i j f := (BinaryCofan.IsColimit.inl_desc (h i) _ (B.map f ≫ s j)).symm

private def right : B ⟶ family A B p s h where
  app := s
  naturality i j f := (BinaryCofan.IsColimit.inr_desc (h i) (A.map f ≫ p j) _).symm

private def desc {T : J ⥤ C} (f : A ⟶ T) (g : B ⟶ T) : family A B p s h ⟶ T where
  app i := BinaryCofan.IsColimit.desc (h i) (f.app i) (g.app i)
  naturality i j u := by
    apply BinaryCofan.IsColimit.hom_ext (h i)
    · erw [← Category.assoc, BinaryCofan.IsColimit.inl_desc, Category.assoc,
        BinaryCofan.IsColimit.inl_desc (h j), ← Category.assoc, BinaryCofan.IsColimit.inl_desc]
      exact f.naturality _
    · erw [← Category.assoc, BinaryCofan.IsColimit.inr_desc, Category.assoc,
        BinaryCofan.IsColimit.inr_desc (h j), ← Category.assoc, BinaryCofan.IsColimit.inr_desc]
      exact g.naturality _

/-- Assemble ordinary coproducts and retain a pointwise property of the left leg. -/
public theorem of_pointwise (P : ∀ i : J, ∀ {T : C}, (A.obj i ⟶ T) → Prop)
    (hp : ∀ i, ∃ (T : C) (u : A.obj i ⟶ T) (v : B.obj i ⟶ T),
      Nonempty (IsColimit (BinaryCofan.mk u v)) ∧ P i u) :
    ∃ (D : J ⥤ C) (u : A ⟶ D) (v : B ⟶ D), Nonempty (IsColimit (BinaryCofan.mk u v)) ∧
      ∀ i, P i (u.app i) := by
  choose T u v h' hh using hp
  let l i := (h' i).some
  refine ⟨_, left A B u v l, right A B u v l, ⟨BinaryCofan.IsColimit.mk _
    (fun f g => desc A B u v l f g) ?_ ?_ ?_⟩, hh⟩
  · intro X f g
    exact NatTrans.ext (funext fun i => BinaryCofan.IsColimit.inl_desc (l i) _ _)
  · intro X f g
    exact NatTrans.ext (funext fun i => BinaryCofan.IsColimit.inr_desc (l i) _ _)
  · intro X f g m hm hn
    apply NatTrans.ext
    funext i
    apply BinaryCofan.IsColimit.hom_ext (l i)
    · exact (NatTrans.congr_app hm i).trans (BinaryCofan.IsColimit.inl_desc (l i) _ _).symm
    · exact (NatTrans.congr_app hn i).trans (BinaryCofan.IsColimit.inr_desc (l i) _ _).symm

end Families
end Masullo.ADII.Higher.ScalarQuotient
