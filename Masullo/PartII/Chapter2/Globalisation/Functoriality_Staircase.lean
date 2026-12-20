module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The connecting maps for the rows of a first-quadrant double complex.
Adapted from CrystallinePoincare.Staircase, with modules in the universe
of crystalline cochains. We allow any sequence of representatives of the
connecting classes. In particular, a closed cochain gives representatives
by evaluating on a mixture of arbitrary lifts and chosen lifts. -/

noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve
open CategoryTheory HomologicalComplex

universe u
variable {S : Type u} [CommRing S]

private theorem short_test {K L : ShortComplex (ModuleCat.{u+1} S)} (f : K ⟶ L) :
    ShortComplex.QuasiIso f ↔
    (∀ x, K.g x = 0 → f.τ₂ x ∈ LinearMap.range L.f.hom → x ∈ LinearMap.range K.f.hom) ∧
    ∀ y, L.g y = 0 → ∃ x, K.g x = 0 ∧ y - f.τ₂ x ∈ LinearMap.range L.f.hom := by
  let a := ShortComplex.homologyMap f
  have lift (T : ShortComplex (ModuleCat.{u+1} S)) (x : T.X₂) (hx : T.g x = 0) :
      ∃ z, T.iCycles z = x := by
    refine ⟨T.moduleCatCyclesIso.inv ⟨x, hx⟩, ?_⟩
    rw [← ModuleCat.comp_apply, ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  have rep (T : ShortComplex (ModuleCat.{u+1} S)) (z : T.cycles) :
      T.homologyι (T.homologyπ z) = T.pOpcycles (T.iCycles z) :=
    ConcreteCategory.congr_hom T.homology_π_ι z
  have cyc (T : ShortComplex (ModuleCat.{u+1} S)) (z : T.cycles) :
      T.g (T.iCycles z) = 0 := ConcreteCategory.congr_hom T.iCycles_g z
  have act (z : K.cycles) :
      L.homologyι (a (K.homologyπ z)) = L.pOpcycles (f.τ₂ (K.iCycles z)) :=
    ConcreteCategory.congr_hom (ShortComplex.π_homologyMap_ι f) z
  have im (z : K.cycles) : f.τ₂ (K.iCycles z) ∈ LinearMap.range L.f.hom ↔
      a (K.homologyπ z) = 0 := by
    rw [← L.moduleCat_pOpcycles_eq_zero_iff, ← act, map_eq_zero_iff _
      ((ModuleCat.mono_iff_injective _).mp inferInstance)]
  have ker (z : K.cycles) : K.iCycles z ∈ LinearMap.range K.f.hom ↔ K.homologyπ z = 0 := by
    rw [← K.moduleCat_pOpcycles_eq_zero_iff, ← rep, map_eq_zero_iff _
      ((ModuleCat.mono_iff_injective _).mp inferInstance)]
  have eq (z : K.cycles) (w : L.cycles) :
      L.iCycles w - f.τ₂ (K.iCycles z) ∈ LinearMap.range L.f.hom ↔
        a (K.homologyπ z) = L.homologyπ w := by
    rw [← L.moduleCat_pOpcycles_eq_iff, ← act, ← rep,
      ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono L.homologyι)).eq_iff, eq_comm]
  rw [ShortComplex.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro x hx
      obtain ⟨z,rfl⟩ := lift K x hx
      rw [im, ker]
      exact fun h => hi (h.trans (map_zero a.hom).symm)
    · intro y hy
      obtain ⟨w,rfl⟩ := lift L y hy
      obtain ⟨x,hx⟩ := hs (L.homologyπ w)
      obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective K.homologyπ).mp inferInstance x
      exact ⟨_, cyc K z, (eq z w).mpr hx⟩
  · rintro ⟨hi,hs⟩
    constructor
    · apply (injective_iff_map_eq_zero a.hom).mpr
      intro x hx
      obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective K.homologyπ).mp inferInstance x
      exact (ker z).mp (hi _ (cyc K z) ((im z).mpr hx))
    · intro y
      obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective L.homologyπ).mp inferInstance y
      obtain ⟨x,hx,he⟩ := hs _ (cyc L w)
      obtain ⟨z,rfl⟩ := lift K x hx
      exact ⟨_, (eq z w).mp he⟩

variable {K Y : CochainComplex (ModuleCat.{u+1} S) ℕ}
local notation:max "B" T:arg i:arg => LinearMap.range (ModuleCat.Hom.hom (HomologicalComplex.d T (i-1) i))

private theorem test (g : K ⟶ Y) (i : ℕ) :
    QuasiIsoAt g i ↔
    (∀ x, K.d i (i+1) x = 0 → g.f i x ∈ B Y i → x ∈ B K i) ∧
    ∀ y, Y.d i (i+1) y = 0 → ∃ x, K.d i (i+1) x = 0 ∧ y - g.f i x ∈ B Y i := by
  rw [quasiIsoAt_iff' g (i-1) i (i+1) (by
    cases i with
    | zero => exact (ComplexShape.up ℕ).prev_eq_self' 0 (fun _ => Nat.succ_ne_zero _)
    | succ i =>
      exact (ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel i (i+1) from rfl)) (by simp)]
  exact short_test _

variable (M : ℕ → CochainComplex (ModuleCat.{u+1} S) ℕ)
    (h : ∀ n q, (M (n+1)).X q →ₗ[S] (M n).X q) (a : M 0 ⟶ Y)
local notation:max "v" n:arg q:arg => ModuleCat.Hom.hom (HomologicalComplex.d (M n) q (q+1))

/-- Iterate a chosen horizontal contracting map after vertical differentiation. -/
private def staircase (t : ℕ) :
    ∀ (n q : ℕ), q+n = t → (M n).X q →ₗ[S] Y.X t
  | 0, q, e => by subst t; exact (a.f q).hom
  | n+1, q, e => (staircase t n (q+1) (by omega)).comp
      ((h n (q+1)).comp (v (n+1) q))

variable (H : (n q : ℕ) → (M n).X q →ₗ[S] (M (n+1)).X q)

private theorem sq (n q : ℕ) (x : (M n).X q) : v n (q+1) (v n q x) = 0 :=
  ConcreteCategory.congr_hom ((M n).d_comp_d _ _ _) x

local notation "F" => staircase M h a

-- In positive degree the image is a boundary exactly when x can be
-- replaced by a vertical boundary with the same horizontal differential.
private theorem detect
    (hc : ∀ n q x, ((M (n+1)).d q (q+1)).hom (H n q x) = H n (q+1) (((M n).d q (q+1)).hom x))
    (hs : ∀ n q x, H (n+1) q (H n q x) = 0)
    (hr : ∀ n q x, H (n+1) q x = 0 → H n q (h n q x) = x)
    (hi : ∀ q, Function.Injective (H 0 q))
    (hp : ∀ n q x, (M (n+1)).d (q+1) (q+2) x = 0 → ∃ y, (M (n+1)).d q (q+1) y = x)
    (ha : QuasiIso a)
    (t n q : ℕ) (e : q+n = t) (hq : 0 < q) (x : (M n).X q)
    (hx : H n (q+1) (v n q x) = 0) :
    F t n q e x ∈ B Y t ↔ ∃ y, H n q y = H n q x ∧ y ∈ B (M n) q := by
  induction n generalizing q with
  | zero =>
    subst t
    have hz := hi _ (hx.trans (map_zero _).symm)
    rw [staircase]
    constructor
    · exact fun h' => ⟨_, rfl, ((test a q).mp ((quasiIso_iff a).mp ha q)).1 x hz h'⟩
    · rintro ⟨y,hy,z,hz'⟩
      obtain rfl := hi _ hy
      refine ⟨a.f _ z, ?_⟩
      exact (ConcreteCategory.congr_hom (a.comm _ _) z).trans (congrArg (a.f q) hz')
  | succ n ih =>
    have he := hr n (q+1) _ hx
    rw [staircase, LinearMap.comp_apply, LinearMap.comp_apply, ih _ _ (Nat.succ_pos _) _ (by
      rw [← hc, he, sq])]
    constructor
    · rintro ⟨y,hy,z,hz⟩
      rw [he] at hy
      change v n q z = y at hz
      refine ⟨x - H n q z, by rw [map_sub, hs, sub_zero], ?_⟩
      have hk : v (n+1) q (x - H n q z) = 0 := by rw [map_sub, hc, hz, hy, sub_self]
      cases q with
      | zero => exact (Nat.lt_irrefl 0 hq).elim
      | succ q => exact hp n q _ hk
    · rintro ⟨y,hy,z,hz⟩
      have hv : v (n+1) q y = 0 := by
        rw [← hz]
        exact ConcreteCategory.congr_hom ((M (n+1)).d_comp_d _ _ _) z
      have l := hr n q (x-y) (by rw [map_sub, hy, sub_self])
      refine ⟨v n q (h n q (x-y)), ?_, h n q (x-y), rfl⟩
      rw [← hc, l, map_sub, hv, sub_zero, he]

-- At the bottom of the staircase the replacement need only be closed.
private theorem step_test
    (hc : ∀ n q x, ((M (n+1)).d q (q+1)).hom (H n q x) = H n (q+1) (((M n).d q (q+1)).hom x))
    (hs : ∀ n q x, H (n+1) q (H n q x) = 0)
    (hr : ∀ n q x, H (n+1) q x = 0 → H n q (h n q x) = x)
    (hi : ∀ q, Function.Injective (H 0 q))
    (hp : ∀ n q x, (M (n+1)).d (q+1) (q+2) x = 0 → ∃ y, (M (n+1)).d q (q+1) y = x)
    (ha : QuasiIso a)
    (t n q : ℕ) (e : q+(n+1) = t) (x : (M (n+1)).X q)
    (hx : H (n+1) (q+1) (v (n+1) q x) = 0) :
    F t (n+1) q e x ∈ B Y t ↔ ∃ y, H (n+1) q y = H (n+1) q x ∧ v (n+1) q y = 0 := by
  have he := hr n (q+1) _ hx
  rw [staircase, LinearMap.comp_apply, LinearMap.comp_apply,
    detect M h a H hc hs hr hi hp ha _ _ _ _ (Nat.succ_pos _) _ (by rw [← hc, he, sq])]
  constructor
  · rintro ⟨y,hy,z,hz⟩
    rw [he] at hy
    change v n q z = y at hz
    exact ⟨x - H n q z, by rw [map_sub, hs, sub_zero],
      by rw [map_sub, hc, hz, hy, sub_self]⟩
  · rintro ⟨y,hy,hv⟩
    have l := hr n q (x-y) (by rw [map_sub, hy, sub_self])
    refine ⟨v n q (h n q (x-y)), ?_, h n q (x-y), rfl⟩
    rw [← hc, l, map_sub, hv, sub_zero, he]

-- Moving in the reverse direction uses positive vertical exactness to
-- lift a representative of a given cohomology class one column at a time.
private theorem reach
    (hc : ∀ n q x, ((M (n+1)).d q (q+1)).hom (H n q x) = H n (q+1) (((M n).d q (q+1)).hom x))
    (hs : ∀ n q x, H (n+1) q (H n q x) = 0)
    (hr : ∀ n q x, H (n+1) q x = 0 → H n q (h n q x) = x)
    (hi : ∀ q, Function.Injective (H 0 q))
    (hp : ∀ n q x, (M (n+1)).d (q+1) (q+2) x = 0 → ∃ y, (M (n+1)).d q (q+1) y = x)
    (ha : QuasiIso a)
    (t n q : ℕ) (e : q+n = t) (y : Y.X t) (hy : Y.d t (t+1) y = 0) :
    ∃ x, H n (q+1) (v n q x) = 0 ∧ y - F t n q e x ∈ B Y t := by
  induction n generalizing q with
  | zero =>
    subst t
    obtain ⟨x,hx,he⟩ := ((test a q).mp ((quasiIso_iff a).mp ha q)).2 y hy
    refine ⟨x, ?_, ?_⟩
    · change v 0 q x = 0 at hx
      rw [hx, map_zero]
    · rw [staircase]; exact he
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih (q+1) (by omega)
    obtain ⟨x,hx⟩ := hp n q (H n (q+1) z) ((hc n _ z).trans hz)
    change v (n+1) q x = _ at hx
    refine ⟨x, by rw [hx, hs], ?_⟩
    rw [staircase, LinearMap.comp_apply, LinearMap.comp_apply, hx]
    have hk : H n (q+1) (z - h n (q+1) (H n (q+1) z)) = 0 := by
      rw [map_sub, hr _ _ _ (hs _ _ _), sub_self]
    rw [← sub_add_sub_cancel y (F t n (q+1) (by omega) z)]
    apply Submodule.add_mem _ he
    rw [← map_sub]
    apply (detect M h a H hc hs hr hi hp ha _ _ _ _ (Nat.succ_pos _) _ (by
      rw [← hc, hk, map_zero])).mpr
    exact ⟨0, (map_zero _).trans hk.symm, Submodule.zero_mem _⟩

private theorem sign_cancel {T : Type*} [AddCommGroup T] (n : ℕ) (x : T) :
    (-1 : ℤ)^n • (-1 : ℤ)^n • x = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- A connecting map can use any choice of successive preimages. -/
public theorem staircase_quasi
    (hc : ∀ n q x, ((M (n+1)).d q (q+1)).hom (H n q x) = H n (q+1) (((M n).d q (q+1)).hom x))
    (hs : ∀ n q x, H (n+1) q (H n q x) = 0)
    (hr : ∀ n q x, H (n+1) q x = 0 → H n q (h n q x) = x)
    (hi : ∀ q, Function.Injective (H 0 q))
    (hp : ∀ n q x, (M (n+1)).d (q+1) (q+2) x = 0 → ∃ y, (M (n+1)).d q (q+1) y = x)
    (ha : QuasiIso a)
    (g : K ⟶ Y)
    (J : ∀ n, K.X n →ₗ[S] (M (n+1)).X 0)
    (hj : ∀ n, Function.Injective (J n))
    (hz : ∀ n x, v (n+1) 0 x = 0 ↔ ∃ y, J n y = x)
    (hd : ∀ n x, H (n+1) 0 (J n x) = (-1 : ℤ)^(n+1) • J (n+1) (K.d n (n+1) x))
    (path : ∀ t (x : K.X t), K.d t (t+1) x = 0 →
      ∃ z : ∀ n q, q+n = t → (M n).X q,
        H t 0 (z t 0 (Nat.zero_add t)) = J t x ∧
        (∀ n q (e : q+(n+1) = t), H n (q+1) (z n (q+1) (by omega)) =
          v (n+1) q (z (n+1) q e)) ∧
        a.f t (z 0 t rfl) = g.f t x) : QuasiIso g := by
  rw [quasiIso_iff]
  intro n
  rw [test]
  have closed (n : ℕ) (x : K.X n) (hx : H (n+1) 0 (J n x) = 0) :
      K.d n (n+1) x = 0 := by
    apply hj (n+1)
    rw [hd] at hx
    rw [← sign_cancel (n+1) (J (n+1) _), hx, map_zero, smul_zero]
  have diff (r q : ℕ) (e : q+r = n) (x y : (M r).X q)
      (eq : H r q x = H r q y) :
      F n r q e x - F n r q e y ∈ B Y n := by
    rw [← map_sub]
    have hw : H r q (x-y) = 0 := by rw [map_sub, eq, sub_self]
    cases r with
    | zero =>
      rw [hi _ (hw.trans (map_zero _).symm), map_zero]
      exact Submodule.zero_mem _
    | succ r =>
      exact (step_test M h a H hc hs hr hi hp ha _ _ _ _ _ (by
        rw [← hc, hw, map_zero])).mpr ⟨0, (map_zero _).trans hw.symm, map_zero _⟩
  have compare (x : K.X n) (hx : K.d n (n+1) x = 0) :
      ∃ b : (M n).X 0, H n 0 b = J n x ∧
        F n n 0 (Nat.zero_add n) b - g.f n x ∈ B Y n := by
    obtain ⟨z, he, hz, hg⟩ := path _ x hx
    refine ⟨_, he, ?_⟩
    suffices ∀ r q (e : q+r = n), F n r q e (z r q e) - g.f n x ∈ B Y n from this _ _ _
    intro r
    induction r with
    | zero =>
      intro q e
      change q = n at e
      subst q
      rw [staircase, ← hg]
      change a.f n _ - a.f n _ ∈ _
      rw [sub_self]
      exact Submodule.zero_mem _
    | succ r ih =>
      intro q e
      have eq := hz r q e
      rw [staircase, LinearMap.comp_apply, LinearMap.comp_apply]
      have hv : H (r+1) (q+1) (v (r+1) q (z (r+1) q e)) = 0 := by rw [← eq, hs]
      have hl := diff r (q+1) (by omega) _ _ ((hr r _ _ hv).trans eq.symm)
      have hmem := Submodule.add_mem _ hl (ih (q+1) (by omega))
      rw [sub_add_sub_cancel] at hmem
      exact hmem
  constructor
  · intro x hx hgx
    obtain ⟨b,he,hb⟩ := compare x hx
    have hv : H n 1 (v n 0 b) = 0 := by
      rw [← hc, he]
      exact (hz _ _).mpr ⟨_,rfl⟩
    have hg' := Submodule.add_mem _ hb hgx
    rw [sub_add_cancel] at hg'
    cases n with
    | zero =>
      rw [staircase] at hg'
      have h0 := hi _ (hv.trans (map_zero _).symm)
      obtain ⟨z,hz'⟩ := ((test a 0).mp ((quasiIso_iff a).mp ha 0)).1 _ h0 hg'
      have hix : b = 0 := hz'.symm.trans
        (ConcreteCategory.congr_hom ((M 0).shape 0 0 (by simp)) z)
      have hx0 := he
      rw [hix, map_zero] at hx0
      rw [hj 0 (hx0.symm.trans (map_zero _).symm)]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨y,hy,hy'⟩ := (step_test M h a H hc hs hr hi hp ha _ _ _ _ _ hv).mp hg'
      obtain ⟨b',rfl⟩ := (hz n _).mp hy'
      rw [hd, he] at hy
      refine ⟨(-1 : ℤ)^(n+1) • b', hj (n+1) ?_⟩
      rw [map_zsmul, map_zsmul]
      exact hy
  · intro y hy
    obtain ⟨z,hz',hr'⟩ := reach M h a H hc hs hr hi hp ha n n 0 (Nat.zero_add n) y hy
    obtain ⟨x,hx⟩ := (hz n (H n 0 z)).mp ((hc n 0 z).trans hz')
    have hk := closed _ x (by rw [hx, hs])
    refine ⟨x,hk,?_⟩
    obtain ⟨b,he,hb⟩ := compare x hk
    rw [← sub_add_sub_cancel y (F n n 0 (Nat.zero_add n) z)]
    apply Submodule.add_mem _ hr'
    rw [← sub_add_sub_cancel _ (F n n 0 (Nat.zero_add n) b)]
    exact Submodule.add_mem _ (diff _ _ _ _ _ (hx.symm.trans he.symm)) hb

end Masullo.PartII.Chapter2.FactorialNerve
