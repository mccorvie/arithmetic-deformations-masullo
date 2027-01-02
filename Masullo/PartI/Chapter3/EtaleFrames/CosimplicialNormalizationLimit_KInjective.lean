module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Projection
public import TauCeti.Algebra.Homology.HomotopyCategory.KInjective
import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Exact

/-!
# K-injectivity of the total complex

Homomorphisms from a complex to the total complex of a coherent system form the total complex of
the coherent system of homomorphism complexes. Hence the total complex of a system of K-injective
complexes is K-injective.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

namespace System

/-- The value of a cochain at an element. -/
@[expose] def value {Y X : CochainComplex (ModuleCat.{0} R) ℤ} {a : ℤ} (y : Y.X a)
    (p b : ℤ) (h : a + p = b) :
    Cochain Y X p →ₗ[R] X.X b where
  toFun z := (z.v a b h).hom y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem value_apply {Y X : CochainComplex (ModuleCat.{0} R) ℤ} {a : ℤ} (y : Y.X a) (p b : ℤ)
    (h : a + p = b) (z : Cochain Y X p) : value y p b h z = (z.v a b h).hom y := rfl

theorem value_mk {Y X : CochainComplex (ModuleCat.{0} R) ℤ} {a : ℤ} (y : Y.X a) (p b : ℤ)
    (h : a + p = b) (z : ∀ (a b : ℤ), a + p = b → (Y.X a ⟶ X.X b)) :
    value y p b h (Cochain.mk z) = (z a b h).hom y := by
  rw [value_apply, Cochain.mk_v]

theorem value_ext {Y X : CochainComplex (ModuleCat.{0} R) ℤ} {p : ℤ} {z z' : Cochain Y X p}
    (h : ∀ (a b : ℤ) (hb : a + p = b) (y : Y.X a), value y p b hb z = value y p b hb z') :
    z = z' :=
  Cochain.ext _ _ fun a b hb ↦ by
    ext y
    exact h a b hb y

theorem value_δ {Y X : CochainComplex (ModuleCat.{0} R) ℤ} {a a' b b' p q : ℤ} (y : Y.X a)
    (z : Cochain Y X p) (hq : p + 1 = q) (h : a + q = b) (ha : a + 1 = a') (hb : b' + 1 = b) :
    value y q b h (δ p q z) = (X.d b' b).hom (value y p b' (by omega) z) +
      q.negOnePow • value ((Y.d a a').hom y) p b (by omega) z :=
  congrArg (fun f ↦ f.hom y) (δ_v p q hq z a b h b' a' (by omega) ha)

variable (Y : CochainComplex (ModuleCat.{0} R) ℤ) (P : System R J)

/-- Composition with the coherences. -/
@[expose] def homAct {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1)))
    (p q : ℤ) : Cochain Y (P.A (κ.obj i)) p →ₗ[R] Cochain Y (P.A (κ.obj j)) q where
  toFun z := Cochain.mk fun a b _ ↦
    ModuleCat.ofHom (P.act κ i j S (a + p) b ∘ₗ (z.v a (a + p) rfl).hom)
  map_add' z z' := value_ext fun a b h y ↦ by
    rw [map_add, value_mk, value_mk, value_mk]
    exact map_add (P.act κ i j S (a + p) b) _ _
  map_smul' r z := value_ext fun a b h y ↦ by
    rw [map_smul, value_mk, value_mk]
    exact map_smul (P.act κ i j S (a + p) b) _ _

theorem value_homAct {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (p q : ℤ) (z : Cochain Y (P.A (κ.obj i)) p) {a : ℤ} (y : Y.X a)
    (b r : ℤ) (h : a + q = b) (hr : a + p = r) :
    value y q b h (homAct Y P κ i j S p q z) = P.act κ i j S r b (value y p r hr z) := by
  subst hr
  exact value_mk _ _ _ _ _

/-- The coherent system of homomorphism complexes from a fixed complex. -/
@[expose] def homSystem : System R J where
  A j := linearHomComplex R Y (P.A j)
  act κ i j S p q := homAct Y P κ i j S p q
  act_self κ i p := by
    refine LinearMap.ext fun z ↦ value_ext fun a b h y ↦ ?_
    refine (value_homAct Y P κ i i ∅ p p z y b b h h).trans ?_
    rw [P.act_self]
    rfl
  act_d κ i j S hij hS p p' q q' hp hq h z := by
    refine value_ext (X := P.A (κ.obj j)) fun a b hb y ↦ ?_
    have e := P.act_d κ i j S hij hS (a + p) (a + p') b (b - 1) (by omega) (by omega) (by omega)
      (value y p (a + p) rfl z)
    have e₁ : value y q b hb (δ q' q (homAct Y P κ i j S p q' z)) = _ :=
      value_δ y _ hq hb rfl (Int.sub_add_cancel b 1)
    have e₂ : value y p' (a + p') rfl (δ p p' z) = _ :=
      value_δ y z hp rfl rfl (b' := a + p) (by omega)
    have e₃ := value_homAct Y P κ i j S p q' z y (b - 1) (a + p) (by omega) rfl
    have e₄ := value_homAct Y P κ i j S p q' z ((Y.d a (a + 1)).hom y) b (a + p') (by omega)
      (by omega)
    have e₅ := (value_homAct Y P κ i j S p' q (δ p p' z) y b (a + p') hb rfl).trans
      (congrArg _ e₂)
    refine ((value y q b hb).map_add _ _).trans ?_
    rw [map_sum]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun t ht ↦ ?_))
    · refine (congrArg₂ (· + ·) (e₁.trans (congrArg₂ (fun u v ↦ _ + _ • v) e₃ e₄))
        ((map_zsmul_unit (value y q b hb) _ _).trans (congrArg _ e₅))).trans ?_
      have hs : (#S + 1 : ℤ).negOnePow * p'.negOnePow = -q.negOnePow := by
        rw [← Int.negOnePow_add, ← Int.negOnePow_succ, Int.negOnePow_eq_iff]
        exact ⟨#S, by omega⟩
      rw [map_add, smul_add, map_zsmul_unit, smul_smul, hs, Units.neg_smul, ← e₃]
      abel
    · have ht' := Finset.card_filter_lt_add_card_filter_gt_add_one ht
      refine Eq.symm ((map_zsmul_unit (value y q b hb) _ _).trans (congrArg _
        (((value y q b hb).map_sub _ _).trans (congrArg₂ (· - ·) ?_ ?_))))
      · exact value_homAct Y P κ i j (S.erase t) p q z y b (a + p) hb rfl
      · refine (value_homAct Y P κ t j _ _ q _ y b (a + p - #{s ∈ S | s < t}) hb
          (by omega)).trans (congrArg _ ?_)
        exact value_homAct Y P κ i t _ p _ z y _ (a + p) (by omega) rfl
  act_pull κ α i j S hij hS p q h := by
    refine LinearMap.ext fun z ↦ value_ext fun a b hb y ↦ ?_
    refine (value_homAct Y P (pull κ α) i j S p q z y b (a + p) hb rfl).trans ?_
    rw [P.act_pull κ α i j S hij hS _ _ (by omega)]
    split_ifs
    · exact (value_homAct Y P κ (α i) (α j) (S.image α) p q z y b (a + p) hb rfl).symm
    · rfl

/-- A component of a family, as a linear map. -/
@[expose] def component {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (m q : ℤ) : P.total m →ₗ[R] (P.A (κ.obj j)).X q where
  toFun c := c.val k κ j S q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The components of a cochain to the total complex. -/
@[expose] def cochainFamily {m : ℤ} (z : Cochain Y P.lim m) : (homSystem Y P).Family :=
  fun _ κ j S d ↦ (Cochain.mk fun a b _ ↦
    ModuleCat.ofHom (P.component κ j S (a + m) b ∘ₗ (z.v a (a + m) rfl).hom) :
      Cochain Y (P.A (κ.obj j)) d)

theorem value_cochainFamily {m : ℤ} (z : Cochain Y P.lim m) {k : ℕ} (κ : ComposableArrows J k)
    (j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) {a : ℤ} (y : Y.X a) (b r : ℤ)
    (h : a + d = b) (hr : a + m = r) :
    value y d b h (cochainFamily Y P z k κ j S d) =
      (value y m r hr z : P.total r).val k κ j S b := by
  subst hr
  exact value_mk _ _ _ _ _

theorem cochainFamily_mem {m : ℤ} (z : Cochain Y P.lim m) :
    cochainFamily Y P z ∈ (homSystem Y P).total m := by
  refine ⟨fun κ j S d h ↦ value_ext fun a b hb y ↦ ?_, fun κ α j S d hS ↦
    value_ext fun a b hb y ↦ ?_⟩
  · refine (value_cochainFamily Y P z κ j S d y b (a + m) hb rfl).trans ?_
    exact (value y m (a + m) rfl z : P.total (a + m)).property.support κ j S b
      fun h' ↦ h ⟨h'.1, by omega⟩
  · refine (value_cochainFamily Y P z (pull κ α) j S d y b (a + m) hb rfl).trans ?_
    refine ((value y m (a + m) rfl z : P.total (a + m)).property.natural κ α j S b hS).trans ?_
    split_ifs
    · exact (value_cochainFamily Y P z κ (α j) (S.image α) d y b (a + m) hb rfl).symm
    · rfl

/-- The value at an element of a family of cochains. -/
@[expose] def familyValue (c : (homSystem Y P).Family) {a : ℤ} (y : Y.X a) : P.Family :=
  fun k κ j S d ↦ value (X := P.A (κ.obj j)) y (d - a) d (by omega) (c k κ j S (d - a))

theorem familyValue_mem {m : ℤ} {c : (homSystem Y P).Family} (hc : c ∈ (homSystem Y P).total m)
    {a r : ℤ} (hr : a + m = r) (y : Y.X a) : familyValue Y P c y ∈ P.total r := by
  refine ⟨fun κ j S d h ↦ ?_, fun κ α j S d hS ↦ ?_⟩
  · have := hc.support κ j S (d - a) fun h' ↦ h ⟨h'.1, by omega⟩
    exact congrArg (value (X := P.A (κ.obj j)) y (d - a) d (by omega)) this
  · refine (congrArg (value (X := P.A (κ.obj (α j))) y (d - a) d (by omega))
      (hc.natural κ α j S (d - a) hS)).trans ?_
    split_ifs <;> rfl

/-- The cochain to the total complex with given components. -/
def ofComponents {m : ℤ} (c : (homSystem Y P).total m) : Cochain Y P.lim m :=
  Cochain.mk fun a b h ↦ ModuleCat.ofHom (Y := P.total b)
    { toFun := fun y ↦ ⟨familyValue Y P c.val y, familyValue_mem Y P c.property h y⟩
      map_add' := fun y y' ↦ Subtype.ext <| by
        funext k κ j S d
        exact map_add ((c.val k κ j S (d - a) : Cochain Y (P.A (κ.obj j)) (d - a)).v a d
          (by omega)).hom y y'
      map_smul' := fun r y ↦ Subtype.ext <| by
        funext k κ j S d
        exact map_smul ((c.val k κ j S (d - a) : Cochain Y (P.A (κ.obj j)) (d - a)).v a d
          (by omega)).hom r y }

theorem value_ofComponents {m : ℤ} (c : (homSystem Y P).total m) {a : ℤ} (y : Y.X a) (b : ℤ)
    (h : a + m = b) {k : ℕ} (κ : ComposableArrows J k) (j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (q d : ℤ) (hd : a + d = q) :
    (value y m b h (ofComponents Y P c) : P.total b).val k κ j S q =
      value (X := P.A (κ.obj j)) y d q hd (c.val k κ j S d) := by
  obtain rfl : d = q - a := by omega
  exact congrArg (fun w : P.total b ↦ w.val k κ j S q) (value_mk (X := P.lim) y m b h
    fun a b h ↦ ModuleCat.ofHom (Y := P.total b) _)

theorem cochainFamily_δ {m m' : ℤ} (hm : m + 1 = m') (z : Cochain Y P.lim m) :
    cochainFamily Y P (δ m m' z) = (homSystem Y P).diff m (cochainFamily Y P z) := by
  subst hm
  have h₁ : (⟨_, cochainFamily_mem Y P (δ m (m + 1) z)⟩ : (homSystem Y P).total (m + 1)) =
      ⟨_, (homSystem Y P).diff_mem (cochainFamily_mem Y P z)⟩ := by
    refine total_ext _ fun k κ j S q hS hq ↦ value_ext (X := P.A (κ.obj j)) fun a b hb y ↦ ?_
    refine (value_cochainFamily Y P _ κ j S q y b (a + m + 1) hb (by omega)).trans ?_
    have e₁ := value_δ y z rfl (a' := a + 1) (b' := a + m) (b := a + m + 1) (by omega) rfl rfl
    refine (congrArg (fun w : P.total (a + m + 1) ↦ w.val k κ j S b) e₁).trans ?_
    refine (congrArg₂ (· + (m + 1).negOnePow • ·)
      (P.lim_d_apply (a + m) (value y m (a + m) rfl z) κ j S b hS (by omega))
      (value_cochainFamily Y P z κ j S (q - 1) ((Y.d a (a + 1)).hom y) b (a + m + 1) (by omega)
        (by omega)).symm).trans ?_
    refine Eq.symm ((congrArg _ ((homSystem Y P).diff_apply m _ κ j S q hS hq)).trans ?_)
    have e₂ := value_δ (X := P.A (κ.obj j)) y (cochainFamily Y P z k κ j S (q - 1))
      (Int.sub_add_cancel q 1) hb rfl (Int.sub_add_cancel b 1)
    have e₃ := value_cochainFamily Y P z κ j S (q - 1) y (b - 1) (a + m) (by omega) rfl
    refine (map_zsmul_unit (value (X := P.A (κ.obj j)) y q b hb) _ _).trans ?_
    refine (congrArg _ (map_sub (value (X := P.A (κ.obj j)) y q b hb) _ _)).trans ?_
    have e₄ : value (X := P.A (κ.obj j)) y q b hb (∑ t ∈ S, sg S t •
        (cochainFamily Y P z k κ j (S.erase t) q -
          (homSystem Y P).act κ t j {s ∈ S | t < s} (m - #{s ∈ S | s < t}) q
            (cochainFamily Y P z k κ t {s ∈ S | s < t} (m - #{s ∈ S | s < t})))) =
        ∑ t ∈ S, sg S t • ((value y m (a + m) rfl z : P.total (a + m)).val k κ j (S.erase t) b -
          P.act κ t j {s ∈ S | t < s} (a + m - #{s ∈ S | s < t}) b
            ((value y m (a + m) rfl z : P.total (a + m)).val k κ t {s ∈ S | s < t}
              (a + m - #{s ∈ S | s < t}))) := by
      refine (map_sum (value (X := P.A (κ.obj j)) y q b hb) _ _).trans
        (sum_congr rfl fun t ht ↦ ?_)
      refine (map_zsmul_unit (value (X := P.A (κ.obj j)) y q b hb) _ _).trans (congrArg _
        ((map_sub (value (X := P.A (κ.obj j)) y q b hb) _ _).trans (congrArg₂ (· - ·) ?_ ?_)))
      · exact value_cochainFamily Y P z κ j (S.erase t) q y b (a + m) hb rfl
      · refine (value_homAct Y P κ t j _ _ q _ y b (a + m - #{s ∈ S | s < t}) hb
          (by omega)).trans (congrArg _ ?_)
        exact value_cochainFamily Y P z κ t _ _ y _ (a + m) (by omega) rfl
    refine (congrArg _ (congrArg₂ (· - ·) (e₂.trans (congrArg (fun w ↦
      ((P.A (κ.obj j)).d (b - 1) b).hom w + _) e₃)) e₄)).trans ?_
    have hs : (#S : ℤ).negOnePow * q.negOnePow = (m + 1).negOnePow := by
      rw [← Int.negOnePow_add, add_comm, hq]
    rw [diffAt, ← hs, mul_smul, ← smul_add]
    congr 1
    abel
  exact congrArg Subtype.val h₁

/-- Homomorphisms to the total complex are the total complex of homomorphisms. -/
def homLimIso : linearHomComplex R Y P.lim ≅ (homSystem Y P).lim :=
  HomologicalComplex.Hom.isoOfComponents (fun m ↦
    LinearEquiv.toModuleIso (X₁ := Cochain Y P.lim m) (X₂ := (homSystem Y P).total m)
    { toFun := fun z ↦ ⟨cochainFamily Y P z, cochainFamily_mem Y P z⟩
      map_add' := fun z z' ↦ total_ext _ fun k κ j S q hS hq ↦
        value_ext (X := P.A (κ.obj j)) fun a b hb y ↦ by
          refine (value_cochainFamily Y P (z + z') κ j S q y b (a + m) hb rfl).trans ?_
          exact (congrArg₂ (· + ·) (value_cochainFamily Y P z κ j S q y b (a + m) hb rfl)
            (value_cochainFamily Y P z' κ j S q y b (a + m) hb rfl)).symm
      map_smul' := fun r z ↦ total_ext _ fun k κ j S q hS hq ↦
        value_ext (X := P.A (κ.obj j)) fun a b hb y ↦ by
          refine (value_cochainFamily Y P (r • z) κ j S q y b (a + m) hb rfl).trans ?_
          exact (congrArg (r • ·) (value_cochainFamily Y P z κ j S q y b (a + m) hb rfl)).symm
      invFun := fun c ↦ ofComponents Y P c
      left_inv := fun z ↦ value_ext (X := P.lim) fun a b hb y ↦
        P.total_ext fun k κ j S q hS hq ↦
          (value_ofComponents Y P _ y b hb κ j S q (q - a) (by omega)).trans
            (value_cochainFamily Y P z κ j S (q - a) y q b (by omega) hb)
      right_inv := fun c ↦ total_ext _ fun k κ j S q hS hq ↦
        value_ext (X := P.A (κ.obj j)) fun a b hb y ↦
          (value_cochainFamily Y P _ κ j S q y b (a + m) hb rfl).trans
            (value_ofComponents Y P c y (a + m) rfl κ j S b q hb) }) fun m n h ↦ by
    obtain rfl : m + 1 = n := h
    rw [lim_d]
    ext z
    exact Subtype.ext (cochainFamily_δ Y P rfl z).symm

/-- The total complex of a coherent system of K-injective complexes is K-injective. -/
theorem isKInjective_lim (h : ∀ j, (P.A j).IsKInjective) : P.lim.IsKInjective := by
  rw [TauCeti.isKInjective_iff_acyclic_linearHomComplex R]
  intro Y hY
  have := (homSystem Y P).lim_acyclic fun j ↦
    have := h j
    TauCeti.acyclic_linearHomComplex_of_isKInjective R hY
  exact fun i ↦ (this i).of_iso (homLimIso Y P).symm

end System

/-- The total complex of a coherent diagram is K-injective. -/
theorem Diagram.isKInjective_lim (D : Diagram R J) : D.system.lim.IsKInjective :=
  D.system.isKInjective_lim fun j ↦ (D.X j).property

end Masullo.Complete.EInfinity.Holim
