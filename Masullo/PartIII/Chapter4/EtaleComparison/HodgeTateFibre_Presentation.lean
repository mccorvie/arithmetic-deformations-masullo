module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Descent
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Presentation_Imports

/-! # From the conormal equations to the integral chart bar

Complete III.4.4.1.1, pp. 336–337. For a single additional vertex the equation
on a divided difference prescribes its restriction to the conormal module.
The étale frame determines a unique solution. It suffices to test the resulting
coproduct on algebras where the scale acts regularly, since both the explicit
tensor product and the given simplex are such algebras.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open CategoryTheory Limits SimplexCategory
open scoped TensorProduct Simplicial

variable {O T ι : Type} [CommRing O] [CommRing T] [Algebra O T] {l : ℕ}

section Conormal

open KaehlerDifferential

private theorem frameBasis (fr : MvPolynomial (Fin l) O →ₐ[O] T) (he : fr.toRingHom.Etale) :
    Algebra.FormallySmooth O T ∧ Module.Flat O T ∧
    ∃ b : Module.Basis (Fin l) T (Ω[T⁄O]), ∀ i, b i = D O T (fr (MvPolynomial.X i)) := by
  let A := MvPolynomial (Fin l) O
  let : Algebra A T := fr.toRingHom.toAlgebra
  have : IsScalarTower O A T := .of_algebraMap_eq fun a => (fr.commutes a).symm
  have : Algebra.Etale A T := he
  have : Module.Flat A T :=
    RingHom.flat_algebraMap_iff.mp (RingHom.Etale.iff_flat_and_formallyUnramified.mp he).1
  refine ⟨Algebra.FormallySmooth.comp O A T, Module.Flat.trans O A T,
    ((mvPolynomialBasis O (Fin l)).baseChange T).map (tensorKaehlerEquivOfFormallyEtale O A T),
    fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  apply (tensorKaehlerEquivOfFormallyEtale O A T).eq_symm_apply.mp
  exact (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap O A T _).symm

private theorem solveLinear {K E D' L : Type} [AddCommGroup K] [AddCommGroup E]
    [AddCommGroup D'] [AddCommGroup L] [Module T K] [Module T E] [Module T D'] [Module T L]
    (i : K →ₗ[T] E) (p : E →ₗ[T] D') (ex : Function.Exact i p)
    (r : E →ₗ[T] K) (hr : r.comp i = LinearMap.id)
    (d : Fin l → E) (b : Module.Basis (Fin l) T D') (hb : ∀ j, p (d j) = b j)
    (Δ : K →ₗ[T] L) (x : Fin l → L) :
    ∃! u : E →ₗ[T] L, u.comp i = Δ ∧ ∀ j, u (d j) = x j := by
  let v := Δ.comp r
  let u := v + (b.constr T (fun j => x j - v (d j))).comp p
  have hu : u.comp i = Δ := by
    ext k
    have hi := (ex (i k)).mpr ⟨k, rfl⟩
    have hk : r (i k) = k := LinearMap.congr_fun hr k
    simp only [u, LinearMap.comp_apply, LinearMap.add_apply, hi, map_zero, add_zero, v, hk]
  have hd (j) : u (d j) = x j := by
    simp only [u, LinearMap.add_apply, LinearMap.comp_apply, hb, Module.Basis.constr_basis]
    exact add_sub_cancel _ _
  refine ⟨u, ⟨hu, hd⟩, ?_⟩
  rintro w ⟨hwi, hwd⟩
  let s := b.constr T d
  have hs : p.comp s = LinearMap.id := b.ext fun j => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, hb, LinearMap.id_apply]
  have hws : w.comp s = u.comp s := b.ext fun j => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.Basis.constr_basis, hwd, hd]
  ext y
  have hy : p (y - s (p y)) = 0 := by
    rw [map_sub, show p (s (p y)) = p y from LinearMap.congr_fun hs _, sub_self]
  obtain ⟨k, hk⟩ := (ex _).mp hy
  have h : w (i k) = u (i k) := LinearMap.congr_fun (hwi.trans hu.symm) k
  rw [hk, map_sub, map_sub, show w (s (p y)) = u (s (p y)) from LinearMap.congr_fun hws _] at h
  exact sub_left_inj.mp h

private theorem solveConormal (P : Algebra.Generators O T ι) (a : Fin l → ι)
    (fr : MvPolynomial (Fin l) O →ₐ[O] T) (he : fr.toRingHom.Etale)
    (ha : ∀ j, fr (MvPolynomial.X j) = P.val (a j))
    {L : Type} [AddCommGroup L] [Module T L] (Δ : P.toExtension.Cotangent →ₗ[T] L)
    (x : Fin l → L) :
    ∃! u : P.toExtension.CotangentSpace →ₗ[T] L, u.comp P.toExtension.cotangentComplex = Δ ∧
      ∀ j, u (P.cotangentSpaceBasis (a j)) = x j := by
  obtain ⟨hs, -, b, hb⟩ := frameBasis fr he
  have : Algebra.FormallySmooth O P.toExtension.Ring :=
    inferInstanceAs (Algebra.FormallySmooth O (MvPolynomial ι O))
  obtain ⟨r, hr⟩ := P.toExtension.formallySmooth_iff_split_injection.mp hs
  refine solveLinear P.toExtension.cotangentComplex P.toExtension.toKaehler
    P.toExtension.exact_cotangentComplex_toKaehler r hr _ b (fun j => ?_) Δ x
  rw [Algebra.Generators.toKaehler_cotangentSpaceBasis, hb, ha]

end Conormal

section EdgeEquations

variable (π : O) (d : ℕ → ℕ)

/-- A possible first coordinate of a divided group point on a regular test algebra.
The scale here already denotes the image of the chosen scalar in the test algebra. -/
@[expose] def Divided {C : Type} [CommRing C] (q : C) (d : ℕ → ℕ) (x : C) : Prop :=
  ∀ k, q ^ d k ∣ x ^ k

/-- A simplex map selecting the old vertices on adjoining a last vertex. -/
@[expose] def initial (n : ℕ) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.mkHom ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr h⟩

/-- The coordinate of a successive edge, indexed by its starting vertex. -/
@[expose] def edge (Y : SimplexCategory ⥤ CommAlgCat.{0} T) (z : ι → Y.obj ⦋1⦌)
    {n : ℕ} (j : Fin n) (x : ι) : Y.obj ⦋n⦌ :=
  (Y.map (mkOfSucc j)).hom (z x)

/-- Paper: Complete III.4.4.1.1, p. 337. The single-step equations before choosing
a frame. Over a fixed old simplex and new vertex the changes of relation lifts
give a divided functional Δ on the conormal module. The last divided edge W
must restrict to Δ under the Jacobian, and these are all the equations.
Only test rings with injective multiplication by the scale are used. -/
@[expose] def EdgeEquations (P : Algebra.Generators O T ι)
    (Y : SimplexCategory ⥤ CommAlgCat.{0} T) (z : ι → Y.obj ⦋1⦌) (n : ℕ) : Prop :=
  ∀ (C : CommAlgCat.{0} T), IsSMulRegular C (algebraMap O T π) →
    ∀ (a : Y.obj ⦋n⦌ ⟶ C) (b : Y.obj ⦋0⦌ ⟶ C),
    let q := algebraMap T C (algebraMap O T π)
    let u := Y.map (initial n)
    let v := Y.map (const ⦋0⦌ ⦋n+1⦌ (Fin.last _))
    let w := edge Y z (Fin.last n)
    ∃ Δ : P.toExtension.Cotangent →ₗ[T] C,
      (∀ f, Divided q d (Δ f)) ∧
      (∀ φ : Y.obj ⦋n+1⦌ ⟶ C, u ≫ φ = a → v ≫ φ = b →
        (∀ x, Divided q d (φ.hom (w x))) ∧
        (P.cotangentSpaceBasis.constr T (φ.hom ∘ w)).comp P.toExtension.cotangentComplex = Δ) ∧
      ∀ W : ι → C, (∀ x, Divided q d (W x)) →
        (P.cotangentSpaceBasis.constr T W).comp P.toExtension.cotangentComplex = Δ →
        ∃! φ : Y.obj ⦋n+1⦌ ⟶ C, u ≫ φ = a ∧ v ≫ φ = b ∧ ∀ x, φ.hom (w x) = W x

private theorem dividedSubmodule (hd : d 0 = 0)
    (hc : ∀ m n, ∃ k, d (m+n) = d m + d n + k ∧ π ^ k ∣ ((m+n).choose m : O))
    (C : CommAlgCat.{0} T) :
    let q := algebraMap T C (algebraMap O T π)
    ∃ I : Submodule T C, ∀ x : C, x ∈ I ↔ Divided q d x := by
  intro q
  let I : Submodule T C := {
    carrier := {x | Divided q d x}
    zero_mem' := by
      intro n
      cases n with
      | zero => rw [hd, pow_zero]; exact one_dvd _
      | succ n => rw [zero_pow (Nat.succ_ne_zero _)]; exact dvd_zero _
    smul_mem' := by
      intro a x hx n
      rw [Algebra.smul_def, mul_pow]
      exact dvd_mul_of_dvd_right (hx n) _
    add_mem' := by
      intro x y hx hy n
      rw [add_pow]
      refine Finset.dvd_sum fun m hm => ?_
      obtain ⟨k, hk, hπ⟩ := hc m (n-m)
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hm))] at hk hπ
      have h := map_dvd ((algebraMap T C).comp (algebraMap O T)) hπ
      rw [map_pow, map_natCast] at h
      rw [hk, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (hx m) (hy _)) h }
  exact ⟨I, fun _ => Iff.rfl⟩

private theorem solveDivided (P : Algebra.Generators O T ι) (a : Fin l → ι)
    (fr : MvPolynomial (Fin l) O →ₐ[O] T) (he : fr.toRingHom.Etale)
    (ha : ∀ j, fr (MvPolynomial.X j) = P.val (a j))
    {C : CommAlgCat.{0} T} (I : Submodule T C) (Δ : P.toExtension.Cotangent →ₗ[T] C)
    (hΔ : ∀ f, Δ f ∈ I) (x : Fin l → C) (hx : ∀ j, x j ∈ I) :
    ∃! W : ι → C, (∀ i, W i ∈ I) ∧
      (P.cotangentSpaceBasis.constr T W).comp P.toExtension.cotangentComplex = Δ ∧
      ∀ j, W (a j) = x j := by
  obtain ⟨u, ⟨hu, hv⟩, -⟩ := solveConormal P a fr he ha (Δ.codRestrict I hΔ)
    (fun j => (⟨x j, hx j⟩ : I))
  let w := I.subtype.comp u
  let W := fun i => w (P.cotangentSpaceBasis i)
  have hw : w.comp P.toExtension.cotangentComplex = Δ := by
    ext f
    exact congrArg Subtype.val (LinearMap.congr_fun hu f)
  have hW : P.cotangentSpaceBasis.constr T W = w :=
    P.cotangentSpaceBasis.ext fun i => Module.Basis.constr_basis _ _ _ i
  have hwa : ∀ j, W (a j) = x j := fun j => congrArg Subtype.val (hv j)
  refine ⟨W, ⟨fun i => (u _).property, hW.symm ▸ hw, hwa⟩, ?_⟩
  rintro W' ⟨-, hW', he'⟩
  have h := solveConormal P a fr he ha Δ x
  have e : P.cotangentSpaceBasis.constr T W' = w := h.unique
    ⟨hW', fun j => (Module.Basis.constr_basis _ _ _ _).trans (he' j)⟩ ⟨hw, hwa⟩
  exact (P.cotangentSpaceBasis.constr T).injective (e.trans hW.symm)

variable {π d} (P : Algebra.Generators O T ι)
    (Y : SimplexCategory ⥤ CommAlgCat.{0} T) (z : ι → Y.obj ⦋1⦌)
    (a : Fin l → ι) (fr : MvPolynomial (Fin l) O →ₐ[O] T)

private theorem lastEdge (he : fr.toRingHom.Etale) (ha : ∀ j, fr (MvPolynomial.X j) = P.val (a j))
    (hd : d 0 = 0)
    (hc : ∀ m n, ∃ k, d (m+n) = d m + d n + k ∧ π ^ k ∣ ((m+n).choose m : O))
    {n : ℕ} (h : EdgeEquations π d P Y z n)
    (C : CommAlgCat.{0} T) (hC : IsSMulRegular C (algebraMap O T π))
    (f : Y.obj ⦋n⦌ ⟶ C) (g : Y.obj ⦋0⦌ ⟶ C)
    (x : Fin l → C) (hx : ∀ i, Divided (algebraMap T C (algebraMap O T π)) d (x i)) :
    ∃! φ : Y.obj ⦋n+1⦌ ⟶ C, Y.map (initial n) ≫ φ = f ∧
      Y.map (const ⦋0⦌ ⦋n+1⦌ (Fin.last _)) ≫ φ = g ∧
      ∀ j, φ.hom (edge Y z (Fin.last n) (a j)) = x j := by
  obtain ⟨I, hI⟩ := dividedSubmodule π d hd hc C
  obtain ⟨Δ, hΔ, hres, hlift⟩ := h C hC f g
  obtain ⟨W, ⟨hW, hr, hw⟩, hu⟩ := solveDivided P a fr he ha I Δ
    (fun t => (hI _).mpr (hΔ t)) x (fun j => (hI _).mpr (hx j))
  obtain ⟨φ, ⟨hf, hg, hφ⟩, huniq⟩ := hlift W (fun i => (hI _).mp (hW i)) hr
  refine ⟨φ, ⟨hf, hg, fun j => (hφ _).trans (hw j)⟩, ?_⟩
  rintro ψ ⟨hf', hg', hψ⟩
  obtain ⟨hd', hr'⟩ := hres ψ hf' hg'
  have h' := hu (ψ.hom ∘ edge Y z (Fin.last n))
    ⟨fun i => (hI _).mpr (hd' i), hr', hψ⟩
  exact huniq ψ ⟨hf', hg', congrFun h'⟩

/-- The copies of the degree-zero algebra at each vertex. -/
@[expose] def vertex (n : SimplexCategory) (k : Fin (n.len+1)) : Y.obj ⦋0⦌ ⟶ Y.obj n :=
  Y.map (const _ _ k)

private theorem previousEdge {n : ℕ} (j : Fin n) (i : ι) :
    (Y.map (initial n)).hom (edge Y z j i) = edge Y z j.castSucc i := by
  have e : mkOfSucc j ≫ initial n = mkOfSucc j.castSucc := Hom.ext_one_left _ _ rfl rfl
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    ((Y.map_comp (mkOfSucc j) (initial n)).symm.trans (congrArg Y.map e))) (z i)

private theorem previousVertex {n : ℕ} (j : Fin (n+1)) :
    vertex Y ⦋n⦌ j ≫ Y.map (initial n) = vertex Y ⦋n+1⦌ j.castSucc :=
  (Y.map_comp _ _).symm

private theorem framedPoints (he : fr.toRingHom.Etale)
    (ha : ∀ j, fr (MvPolynomial.X j) = P.val (a j)) (hd : d 0 = 0)
    (hc : ∀ m n, ∃ k, d (m+n) = d m + d n + k ∧ π ^ k ∣ ((m+n).choose m : O))
    (h : ∀ n, EdgeEquations π d P Y z n)
    (C : CommAlgCat.{0} T) (hC : IsSMulRegular C (algebraMap O T π))
    (n : ℕ) (f : Fin (n+1) → (Y.obj ⦋0⦌ ⟶ C)) (x : Fin n → Fin l → C)
    (hx : ∀ j i, Divided (algebraMap T C (algebraMap O T π)) d (x j i)) :
    ∃! φ : Y.obj ⦋n⦌ ⟶ C, (∀ k, vertex Y ⦋n⦌ k ≫ φ = f k) ∧
      ∀ j i, φ.hom (edge Y z j (a i)) = x j i := by
  induction n with
  | zero =>
    have e : vertex Y ⦋0⦌ 0 = 𝟙 _ := by rw [vertex, const_eq_id, Y.map_id]
    refine ⟨f 0, ⟨fun k => ?_, fun j => Fin.elim0 j⟩, fun ψ hψ => ?_⟩
    · rw [Fin.eq_zero k, e, Category.id_comp]
    · simpa only [e, Category.id_comp] using hψ.1 0
  | succ n ih =>
    obtain ⟨u, ⟨hf, hu⟩, uu⟩ := ih (fun k => f k.castSucc) (fun j => x j.castSucc)
      (fun j => hx j.castSucc)
    obtain ⟨φ, ⟨hp, hv, hw⟩, up⟩ := lastEdge P Y z a fr he ha hd hc (h n) C hC u
      (f (Fin.last _)) (x (Fin.last _)) (hx _)
    refine ⟨φ, ⟨fun k => ?_, fun j i => ?_⟩, ?_⟩
    · cases k using Fin.lastCases with
      | last => exact hv
      | cast k => rw [← previousVertex, Category.assoc, hp, hf]
    · cases j using Fin.lastCases with
      | last => exact hw i
      | cast j =>
        rw [← previousEdge]
        exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hp) _).trans (hu j i)
    · rintro ψ ⟨hf', hw'⟩
      refine up ψ ⟨uu _ ⟨fun k => ?_, fun j i => ?_⟩, hf' _, hw' _⟩
      · rw [← Category.assoc, previousVertex, hf']
      · change ψ.hom ((Y.map (initial n)).hom _) = _
        rw [previousEdge, hw']

/-- Points of the chart in frame coordinates, tested only on algebras where
the scale acts regularly. All the vertex maps and divided coordinates are
prescribed independently. -/
@[expose] def Framed (π : O) (d : ℕ → ℕ) (Y : SimplexCategory ⥤ CommAlgCat.{0} T)
    (w : Fin l → Y.obj ⦋1⦌) : Prop :=
  ∀ (C : CommAlgCat.{0} T), IsSMulRegular C (algebraMap O T π) →
    (∀ (φ : Y.obj ⦋1⦌ ⟶ C) i, Divided (algebraMap T C (algebraMap O T π)) d (φ.hom (w i))) ∧
    ∀ (n : ℕ) (f : Fin (n+1) → (Y.obj ⦋0⦌ ⟶ C)) (x : Fin n → Fin l → C),
      (∀ j i, Divided (algebraMap T C (algebraMap O T π)) d (x j i)) →
      ∃! φ : Y.obj ⦋n⦌ ⟶ C, (∀ k, vertex Y ⦋n⦌ k ≫ φ = f k) ∧
        ∀ j i, φ.hom (edge Y w j i) = x j i

/-- Paper: Complete III.4.4.1.1, p. 337. Solve the conormal equations over
the divided submodule of the test algebra using the étale frame. -/
theorem framedOfEquations (he : fr.toRingHom.Etale)
    (ha : ∀ j, fr (MvPolynomial.X j) = P.val (a j)) (hd : d 0 = 0)
    (hc : ∀ m n, ∃ k, d (m+n) = d m + d n + k ∧ π ^ k ∣ ((m+n).choose m : O))
    (h : ∀ n, EdgeEquations π d P Y z n) :
    Framed π d Y (fun i => z (a i)) := by
  intro C hC
  refine ⟨fun φ i => ?_, framedPoints P Y z a fr he ha hd hc h C hC⟩
  obtain ⟨_, -, he', -⟩ := h 0 C hC (Y.map (initial 0) ≫ φ)
    (Y.map (const _ _ (Fin.last _)) ≫ φ)
  have hx := (he' φ rfl rfl).1 (a i)
  rw [edge, show Fin.last 0 = (0 : Fin 1) from rfl, mkOfSucc_eq_id, Y.map_id] at hx
  exact hx

end EdgeEquations

section DividedCoordinates

open MvPolynomial

variable {π : O} {d : ℕ → ℕ} {A B : Type} [CommRing A] [Algebra O A]
    [CommRing B] [Algebra O B]

private def scaled (π : O) (d : ℕ → ℕ) (i : ι) (n : ℕ) :
    MvPolynomial ι (Localization.Away π) :=
  C (IsLocalization.Away.invSelf π ^ d n) * X i ^ n

private theorem clearScaled (π : O) (d : ℕ → ℕ) (i : ι) (n : ℕ) :
    algebraMap O _ π ^ d n * scaled π d i n = X i ^ n := by
  rw [scaled, ← mul_assoc, MvPolynomial.algebraMap_apply, ← map_pow, ← map_mul,
    ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, map_one, one_mul]

variable (e : A →ₐ[O] MvPolynomial ι (Localization.Away π))

private theorem clearLift (hi : Function.Injective e) (w : ι → A) (hw : ∀ i, e (w i) = X i)
    (i : ι) (n : ℕ) (y : A) (hy : e y = scaled π d i n) :
    algebraMap O A π ^ d n * y = w i ^ n := by
  apply hi
  rw [map_mul, map_pow, AlgHom.commutes, hy, map_pow, hw, clearScaled]

private theorem imageDivided (hi : Function.Injective e)
    (hl : e.range = Algebra.adjoin O {p | ∃ (i : ι) (n : ℕ), p = scaled π d i n})
    (w : ι → A) (hw : ∀ i, e (w i) = X i)
    (g : A →ₐ[O] B) (i : ι) :
    Divided (algebraMap O B π) d (g (w i)) := by
  intro n
  have h : scaled π d i n ∈ e.range := by rw [hl]; exact Algebra.subset_adjoin ⟨i, n, rfl⟩
  obtain ⟨y, hy⟩ := h
  refine ⟨g y, ?_⟩
  rw [← map_pow, ← clearLift e hi w hw i n y hy, map_mul, map_pow, AlgHom.commutes]

private theorem latticeExt (hi : Function.Injective e)
    (hl : e.range = Algebra.adjoin O {p | ∃ (i : ι) (n : ℕ), p = scaled π d i n})
    (w : ι → A) (hw : ∀ i, e (w i) = X i)
    (hB : IsSMulRegular B π) (f g : A →ₐ[O] B)
    (h : ∀ i, f (w i) = g (w i)) : f = g := by
  have hr : e.range ≤ (f.equalizer g).map e := by
    rw [hl]
    apply Algebra.adjoin_le
    rintro _ ⟨i, n, rfl⟩
    have hy : scaled π d i n ∈ e.range := by rw [hl]; exact Algebra.subset_adjoin ⟨i, n, rfl⟩
    obtain ⟨y, hy⟩ := hy
    refine ⟨y, (AlgHom.mem_equalizer _ _ _).mpr ?_, hy⟩
    apply IsSMulRegular.pow (d n) hB
    dsimp only
    rw [Algebra.smul_def, Algebra.smul_def, ← f.commutes, ← map_mul,
      f.commutes, ← g.commutes, ← map_mul, map_pow, clearLift e hi w hw i n y hy,
      map_pow, map_pow, h]
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, hy, he⟩ := hr (show e x ∈ e.range from ⟨x, rfl⟩)
  exact hi he ▸ (AlgHom.mem_equalizer f g y).mp hy

private theorem locInjective (π : O) (hB : IsSMulRegular B π) :
    Function.Injective (algebraMap B (Localization.Away (algebraMap O B π))) := by
  have h : IsLeftRegular (algebraMap O B π) := by
    intro x y h
    exact hB (by dsimp only; rw [Algebra.smul_def, Algebra.smul_def]; exact h)
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr
    (isRegular_iff_mem_nonZeroDivisors.mp ⟨h, fun x y e =>
      h (by dsimp only; rw [mul_comm _ x, mul_comm _ y]; exact e)⟩))

private theorem latticeLift
    (hl : e.range = Algebra.adjoin O {p | ∃ (i : ι) (n : ℕ), p = scaled π d i n})
    (w : ι → A) (hw : ∀ i, e (w i) = X i)
    (hB : IsSMulRegular B π) (x : ι → B)
    (hx : ∀ i, Divided (algebraMap O B π) d (x i)) :
    ∃ f : A →ₐ[O] B, ∀ i, f (w i) = x i := by
  let q := algebraMap O B π
  let L := Localization.Away q
  let j := IsScalarTower.toAlgHom O B L
  have hj : Function.Injective j := locInjective π hB
  have hu : IsUnit (algebraMap O L π) := by
    rw [IsScalarTower.algebraMap_apply O B L]
    exact IsLocalization.Away.algebraMap_isUnit q
  let t : MvPolynomial ι (Localization.Away π) →ₐ[O] L :=
    { __ := eval₂Hom (IsLocalization.Away.lift π hu) (j ∘ x)
      commutes' := fun a => by
        change eval₂Hom (IsLocalization.Away.lift π hu) (j ∘ x)
          (algebraMap O (MvPolynomial ι (Localization.Away π)) a) = _
        rw [MvPolynomial.algebraMap_apply, eval₂Hom_C, IsLocalization.Away.lift_eq] }
  have ht (i) : t (X i) = j (x i) := by
    dsimp only [t]
    exact eval₂Hom_X' _ _ _
  have hr : e.range ≤ j.range.comap t := by
    rw [hl]
    apply Algebra.adjoin_le
    rintro _ ⟨i, n, rfl⟩
    obtain ⟨b, hb⟩ := hx i n
    refine ⟨b, (hu.pow (d n)).mul_left_cancel ?_⟩
    have h := congrArg t (clearScaled π d i n)
    rw [map_mul, map_pow, t.commutes, map_pow, ht, ← map_pow j, hb,
      map_mul, map_pow, j.commutes] at h
    exact h.symm
  let g := (t.comp e).codRestrict j.range (fun a => hr (show e a ∈ e.range from ⟨a, rfl⟩))
  refine ⟨(AlgEquiv.ofInjective j hj).symm.toAlgHom.comp g, fun i => ?_⟩
  apply (AlgEquiv.ofInjective j hj).injective
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
  exact Subtype.ext ((congrArg t (hw i)).trans (ht i))

end DividedCoordinates

section TensorProducts

variable (r : T) (A V : CommAlgCat.{0} T)

-- A finite tensor product remains regular, so the extension property restricted to
-- regular test rings detects an actual coproduct, including its maps to rings with torsion.
private theorem regularTensor (hr : IsSMulRegular A r) (hv : Module.Flat T V) (n : ℕ) :
    ∃ (B : CommAlgCat.{0} T) (i : A ⟶ B) (v : Fin n → (V ⟶ B)),
      IsSMulRegular B r ∧ ∀ (C : CommAlgCat.{0} T) (f : A ⟶ C) (g : Fin n → (V ⟶ C)),
        ∃! φ : B ⟶ C, i ≫ φ = f ∧ ∀ k, v k ≫ φ = g k := by
  induction n with
  | zero =>
    refine ⟨A, 𝟙 _, Fin.elim0, hr, fun C f g =>
      ⟨f, ⟨Category.id_comp _, fun k => Fin.elim0 k⟩, fun φ h => ?_⟩⟩
    exact (Category.id_comp _).symm.trans h.1
  | succ n ih =>
    obtain ⟨B, i, v, hb, hB⟩ := ih
    let D := CommAlgCat.of T (B ⊗[T] V)
    let l : B ⟶ D := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
    let j : V ⟶ D := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
    refine ⟨D, i ≫ l, Fin.cons j (fun k => v k ≫ l), hb.rTensor V, ?_⟩
    intro C f g
    obtain ⟨u, ⟨hf, hg⟩, hu⟩ := hB C f (fun k => g k.succ)
    let φ : D ⟶ C := CommAlgCat.ofHom
      (Algebra.TensorProduct.lift u.hom (g 0).hom (fun _ _ => Commute.all _ _))
    have hl : l ≫ φ = u := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
      exact (Algebra.TensorProduct.lift_tmul u.hom (g 0).hom (fun _ _ => Commute.all _ _) x 1).trans
        (by rw [map_one, mul_one])
    have hj : j ≫ φ = g 0 := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
      exact (Algebra.TensorProduct.lift_tmul u.hom (g 0).hom (fun _ _ => Commute.all _ _) 1 x).trans
        (by rw [map_one, one_mul])
    refine ⟨φ, ⟨by rw [Category.assoc, hl, hf], fun k => ?_⟩, ?_⟩
    · cases k using Fin.cases with
      | zero => exact hj
      | succ k => rw [Fin.cons_succ, Category.assoc, hl, hg]
    · rintro ψ ⟨h₁, h₂⟩
      have h₃ : l ≫ ψ = u := hu _ ⟨(Category.assoc _ _ _).symm.trans h₁, fun k => by
        simpa only [Fin.cons_succ, Category.assoc] using h₂ k.succ⟩
      apply CommAlgCat.hom_ext
      exact Algebra.TensorProduct.ext (congrArg CommAlgCat.Hom.hom (h₃.trans hl.symm))
        (congrArg CommAlgCat.Hom.hom ((show j ≫ ψ = g 0 from h₂ 0).trans hj.symm))

private theorem detectCofan {n : ℕ} (ha : IsSMulRegular A r) (hv : Module.Flat T V)
    (Y : CommAlgCat.{0} T) (hr : IsSMulRegular Y r) (i : A ⟶ Y) (v : Fin n → (V ⟶ Y))
    (h : ∀ (C : CommAlgCat.{0} T), IsSMulRegular C r → ∀ (f : A ⟶ C) (g : Fin n → (V ⟶ C)),
        ∃! φ : Y ⟶ C, i ≫ φ = f ∧ ∀ k, v k ≫ φ = g k) :
    ∀ (C : CommAlgCat.{0} T) (f : A ⟶ C) (g : Fin n → (V ⟶ C)),
        ∃! φ : Y ⟶ C, i ≫ φ = f ∧ ∀ k, v k ≫ φ = g k := by
  obtain ⟨B, j, w, hb, hB⟩ := regularTensor r A V ha hv n
  obtain ⟨u, ⟨hi, hw⟩, -⟩ := h B hb j w
  obtain ⟨t, ⟨hj, ht⟩, -⟩ := hB Y i v
  have e : u ≫ t = 𝟙 Y := (h Y hr i v).unique
    ⟨by rw [← Category.assoc, hi, hj], fun k => by rw [← Category.assoc, hw, ht]⟩
    ⟨Category.comp_id _, fun _ => Category.comp_id _⟩
  intro C f g
  obtain ⟨d, ⟨hf, hg⟩, hd⟩ := hB C f g
  refine ⟨u ≫ d, ⟨by rw [← Category.assoc, hi, hf], fun k => by rw [← Category.assoc, hw, hg]⟩, ?_⟩
  rintro φ ⟨h₁, h₂⟩
  have p : t ≫ φ = d := hd _
    ⟨by rw [← Category.assoc, hj, h₁], fun k => by rw [← Category.assoc, ht, h₂]⟩
  rw [← p, ← Category.assoc, e, Category.id_comp]

end TensorProducts

section ChartCoordinates

open MvPolynomial

variable {π : O} {d : ℕ → ℕ} (A : CommAlgCat.{0} O)
    (e : A →ₐ[O] MvPolynomial ι (Localization.Away π))

private theorem regularLattice (hi : Function.Injective e) [Module.Flat O T] :
    IsSMulRegular ((htAlgebraBaseChange O T).obj A) (algebraMap O T π) := by
  have h : IsSMulRegular A π := by
    apply IsSMulRegular.of_injective e hi
    intro x y h
    dsimp only at h
    rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_apply] at h
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away π) π).map
      (C (σ := ι))).mul_left_cancel h
  change IsSMulRegular (T ⊗[O] A) (algebraMap O T π)
  intro x y he
  apply h.lTensor T
  exact (show π • x = π • y by
    rw [← IsScalarTower.algebraMap_smul T π x, ← IsScalarTower.algebraMap_smul T π y]
    exact he)

private theorem chartCoordinates (hi : Function.Injective e)
    (hl : e.range = Algebra.adjoin O {p | ∃ (i : ι) (n : ℕ), p = scaled π d i n})
    (w : ι → A) (hw : ∀ i, e (w i) = X i) (B : CommAlgCat.{0} T)
    (hB : IsSMulRegular B (algebraMap O T π)) :
    let q := algebraMap T B (algebraMap O T π)
    let E := (htAlgebraBaseChange O T).obj A
    let z := fun i => (1 : T) ⊗ₜ[O] w i
    (∀ f : E ⟶ B, ∀ i, Divided q d (f.hom (z i))) ∧
    (∀ f g : E ⟶ B, (∀ i, f.hom (z i) = g.hom (z i)) → f = g) ∧
    ∀ x : ι → B, (∀ i, Divided q d (x i)) → ∃ f : E ⟶ B, ∀ i, f.hom (z i) = x i := by
  intro q E z
  let : Algebra O B := Algebra.compHom B (algebraMap O T)
  have : IsScalarTower O T B := .of_algebraMap_eq' rfl
  have hb : IsSMulRegular B π := hB
  let t (f : E ⟶ B) : T ⊗[O] A →ₐ[T] B := f.hom
  let r (f : E ⟶ B) : A →ₐ[O] B :=
    ((t f).restrictScalars O).comp Algebra.TensorProduct.includeRight
  refine ⟨fun f i => imageDivided e hi hl w hw (r f) i, ?_, ?_⟩
  · intro f g h
    refine CommAlgCat.hom_ext (Algebra.TensorProduct.ext (f := t f) (g := t g) ?_ (latticeExt e hi hl w hw hb
      (r f) (r g) h))
    exact AlgHom.ext fun t => (f.hom.commutes t).trans (g.hom.commutes t).symm
  · intro x hx
    obtain ⟨g, hg⟩ := latticeLift e hl w hw hb x hx
    let a := Algebra.ofId T (↥B)
    refine ⟨CommAlgCat.ofHom (Algebra.TensorProduct.lift a g
      (fun _ _ => Commute.all _ _)), fun i => ?_⟩
    exact (Algebra.TensorProduct.lift_tmul a g (fun _ _ => Commute.all _ _) 1 (w i)).trans
      (by rw [map_one, one_mul, hg])

end ChartCoordinates

section Bar

open MvPolynomial

variable {π : O} {d : ℕ → ℕ}
    (Y : SimplexCategory ⥤ CommAlgCat.{0} T) (z : Fin l → Y.obj ⦋1⦌)

private theorem edgeDivided (h : Framed π d Y z)
    (hr : IsSMulRegular (Y.obj ⦋1⦌) (algebraMap O T π)) {n : ℕ} (j : Fin n) (i : Fin l) :
    Divided (algebraMap T (Y.obj ⦋n⦌) (algebraMap O T π)) d (edge Y z j i) := by
  have h₀ : Divided (algebraMap T (Y.obj ⦋1⦌) (algebraMap O T π)) d (z i) :=
    (h _ hr).1 (𝟙 _) i
  intro k
  have h' := map_dvd (Y.map (mkOfSucc j)).hom (h₀ k)
  rw [map_pow, AlgHom.commutes, map_pow] at h'
  exact h'

private theorem coproduct (fr : MvPolynomial (Fin l) O →ₐ[O] T) (he : fr.toRingHom.Etale)
    (hr : ∀ n, IsSMulRegular (Y.obj ⦋n⦌) (algebraMap O T π))
    (hv : Module.Flat T (Y.obj ⦋0⦌)) (h : Framed π d Y z)
    (U : SimplexCategory ⥤ CommAlgCat.{0} O)
    (η : U ⋙ htAlgebraBaseChange O T ⟶ Y) (n : ℕ)
    (e : U.obj ⦋n⦌ →ₐ[O] MvPolynomial (Fin n × Fin l) (Localization.Away π))
    (hi : Function.Injective e)
    (hl : e.range = Algebra.adjoin O {p | ∃ (i : Fin n × Fin l) (k : ℕ), p = scaled π d i k})
    (w : Fin n × Fin l → U.obj ⦋n⦌) (hw : ∀ i, e (w i) = X i)
    (hη : ∀ i, (η.app ⦋n⦌).hom ((1 : T) ⊗ₜ[O] w i) = edge Y z i.1 i.2) :
    Nonempty (IsColimit (htVertexCofan η (Y.obj ⦋0⦌) (vertex Y) ⦋n⦌)) := by
  have : Module.Flat O T := (frameBasis fr he).2.1
  have h₀ := regularLattice (T := T) _ e hi
  have H := detectCofan _ _ _ h₀ hv _ (hr n) (η.app ⦋n⦌) (vertex Y ⦋n⦌)
  have hp : ∀ (B : CommAlgCat.{0} T) (f : (U ⋙ htAlgebraBaseChange O T).obj ⦋n⦌ ⟶ B)
      (g : Fin (n+1) → (Y.obj ⦋0⦌ ⟶ B)), ∃! φ : Y.obj ⦋n⦌ ⟶ B,
        η.app ⦋n⦌ ≫ φ = f ∧ ∀ k, vertex Y ⦋n⦌ k ≫ φ = g k := by
    apply H
    intro B hB f g
    obtain ⟨hx, hu, -⟩ := chartCoordinates _ e hi hl w hw B hB
    obtain ⟨φ, ⟨hg, hw'⟩, unique⟩ := (h B hB).2 n g
      (fun j i => f.hom ((1 : T) ⊗ₜ[O] w (j,i))) (fun j i => hx f (j,i))
    refine ⟨φ, ⟨hu _ _ (fun i => ?_), hg⟩, ?_⟩
    · exact (congrArg φ.hom (hη i)).trans (hw' i.1 i.2)
    · rintro ψ ⟨hf, hg'⟩
      refine unique ψ ⟨hg', fun j i => ?_⟩
      rw [← hη (j,i), ← hf]
      rfl
  let c := htVertexCofan η (Y.obj ⦋0⦌) (vertex Y) ⦋n⦌
  refine ⟨Cofan.IsColimit.mk c (fun s => (hp s.pt (s.inj none) (fun k => s.inj (some k))).exists.choose)
    (fun s i => ?_) (fun s m hm => ?_)⟩
  · have hs := (hp s.pt (s.inj none) (fun k => s.inj (some k))).exists.choose_spec
    cases i with
    | none => exact hs.1
    | some k => exact hs.2 k
  · exact (hp s.pt (s.inj none) (fun k => s.inj (some k))).unique
      ⟨hm none, fun k => hm (some k)⟩ (hp s.pt (s.inj none) (fun k => s.inj (some k))).exists.choose_spec

private theorem primitiveMap
    (U : SimplexCategory ⥤ CommAlgCat.{0} O)
    (e : ∀ n, U.obj n →ₐ[O] MvPolynomial (Fin n.len × Fin l) (Localization.Away π))
    (hi : ∀ n, Function.Injective (e n))
    (w : ∀ n, Fin n.len × Fin l → U.obj n) (hw : ∀ n i, e n (w n i) = X i)
    {n m : SimplexCategory} (θ : n ⟶ m) (i : Fin n.len × Fin l)
    (hs : ∀ u : U.obj n, e m (U.map θ u) =
      aeval (fun i : Fin n.len × Fin l => ∑ j : Fin m.len,
        if θ.toOrderHom i.1.castSucc ≤ j.castSucc ∧ j.castSucc < θ.toOrderHom i.1.succ
        then X (j,i.2) else 0) (e n u)) :
    (U.map θ).hom (w n i) = ∑ j : Fin m.len,
      if θ.toOrderHom i.1.castSucc ≤ j.castSucc ∧ j.castSucc < θ.toOrderHom i.1.succ
      then w m (j,i.2) else 0 := by
  apply hi m
  refine (hs _).trans ?_
  rw [hw, aeval_X, map_sum]
  exact Finset.sum_congr rfl fun j _ => by split <;> [rw [hw]; rw [map_zero]]

/-- Paper: Complete III.4.4.1.1, p. 337. The conormal equations and the
étale splitting give the tensor product of one vertex algebra per vertex and
the divided frame coordinates on the successive edges. The identification is
cosimplicial and carries each primitive to the specified divided edge. -/
theorem presentation (fr : MvPolynomial (Fin l) O →ₐ[O] T) (he : fr.toRingHom.Etale)
    (hd₁ : d 1 = 0)
    (hr : ∀ n, IsSMulRegular (Y.obj ⦋n⦌) (algebraMap O T π))
    (hv : Module.Flat T (Y.obj ⦋0⦌)) (h : Framed π d Y z)
    (hz : ∀ {n m : SimplexCategory} (θ : n ⟶ m) (j : Fin n.len) (x : Fin l),
      (Y.map θ).hom (edge Y z j x) = ∑ k : Fin m.len,
        if θ.toOrderHom j.castSucc ≤ k.castSucc ∧ k.castSucc < θ.toOrderHom j.succ
        then edge Y z k x else 0)
    (U : SimplexCategory ⥤ CommAlgCat.{0} O)
    (e : ∀ n, U.obj n →ₐ[O] MvPolynomial (Fin n.len × Fin l) (Localization.Away π))
    (hi : ∀ n, Function.Injective (e n))
    (hl : ∀ n, (e n).range = Algebra.adjoin O {p | ∃ (i : Fin n.len × Fin l) (k : ℕ),
      p = C (IsLocalization.Away.invSelf π ^ d k) * X i ^ k})
    (hs : ∀ {n m : SimplexCategory} (θ : n ⟶ m) (u : U.obj n),
      e m (U.map θ u) = aeval (fun i : Fin n.len × Fin l => ∑ j : Fin m.len,
        if θ.toOrderHom i.1.castSucc ≤ j.castSucc ∧ j.castSucc < θ.toOrderHom i.1.succ
        then X (j,i.2) else 0) (e n u)) :
    ∃ η : U ⋙ htAlgebraBaseChange O T ⟶ Y,
      (∀ n, Nonempty (IsColimit (htVertexCofan η (Y.obj ⦋0⦌) (vertex Y) n))) ∧
      ∀ (i : Fin l) (u : U.obj ⦋1⦌), e ⦋1⦌ u = X (0,i) →
        (η.app ⦋1⦌).hom ((1 : T) ⊗ₜ[O] u) = z i := by
  have hw' (n : SimplexCategory) (i : Fin n.len × Fin l) : X i ∈ (e n).range := by
    rw [hl]
    exact Algebra.subset_adjoin ⟨i, 1, by rw [hd₁, pow_zero, map_one, one_mul, pow_one]⟩
  choose w hw using hw'
  have hp (n : SimplexCategory) := chartCoordinates (U.obj n) (e n) (hi n) (d := d) (hl n)
    (w n) (hw n) (Y.obj n) (hr n.len)
  choose f hf using fun n => (hp n).2.2 (fun i => edge Y z i.1 i.2)
    (fun i => edgeDivided Y z h (hr 1) i.1 i.2)
  have hn {n m : SimplexCategory} (θ : n ⟶ m) :
      (U ⋙ htAlgebraBaseChange O T).map θ ≫ f m = f n ≫ Y.map θ := by
    have p := chartCoordinates (U.obj n) (e n) (hi n) (d := d) (hl n)
      (w n) (hw n) (Y.obj m) (hr m.len)
    refine p.2.1 _ _ fun i => ?_
    let g : T ⊗[O] U.obj m →ₐ[T] Y.obj m := (f m).hom
    change g ((1 : T) ⊗ₜ[O] (U.map θ).hom (w n i)) =
      (Y.map θ).hom ((f n).hom ((1 : T) ⊗ₜ[O] w n i))
    rw [hf, hz, primitiveMap U e hi w hw θ i (hs θ), TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · exact hf m (j,i.2)
    · rw [TensorProduct.tmul_zero, map_zero]
  let η : U ⋙ htAlgebraBaseChange O T ⟶ Y := { app := f, naturality := fun _ _ => hn }
  refine ⟨η, fun n => coproduct Y z fr he hr hv h U η n.len
    (e n) (hi n) (hl n) (w n) (hw n) (hf n), fun i u hu => ?_⟩
  have hu' : u = w ⦋1⦌ (0,i) := hi _ (hu.trans (hw _ _).symm)
  rw [hu']
  refine (hf ⦋1⦌ (0,i)).trans ?_
  rw [edge, mkOfSucc_eq_id, Y.map_id]
  rfl

end Bar

end Masullo.ADIII.HTPresentation
