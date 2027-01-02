module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.TensorModel
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete II.3.8.2.5, p. 208. The closed fibre of a Čech–Alexander complex
whose terms and cokernels are flat over the residue ring. The condition does
not depend on the chosen generators. It is what makes the ordinary closed fibre
compute derived base change over an arbitrary residue ring. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.FlatCokernels

open CategoryTheory TauCeti EtaleModel
open Masullo.ADIV.Interpolation.CrystallinePullback
open scoped Simplicial TensorProduct

universe u

open AlgebraicTopology

variable {T : Type u} [CommRing T] (H : Ideal T)

/-- The closed fibre, as a functor to modules over the residue ring. -/
@[expose] def fibre : CommAlgCat.{u} T ⥤ ModuleCat.{u} (T ⧸ H) where
  obj C := ModuleCat.of (T ⧸ H) (Fibre H C)
  map f := ModuleCat.ofHom
    { fibreMap H f with
      map_smul' := fun a x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨x, rfl⟩ := proj_surjective _ x
        exact congrArg (proj H _) (map_smul f.hom a x) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := proj_surjective _ x
    rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := proj_surjective _ x
    rfl)

theorem fibre_map {C D : CommAlgCat.{u} T} (f : C ⟶ D) (x : Fibre H C) :
    ((fibre H).map f).hom x = fibreMap H f x := rfl

/-- The alternating complex of closed fibres of a cosimplicial algebra. -/
@[expose] def fibreComplex (L : CosimplicialObject (CommAlgCat.{u} T)) :
    CochainComplex (ModuleCat.{u} (T ⧸ H)) ℕ :=
  (alternatingCofaceMapComplex _).obj (L ⋙ fibre H)

/-- The terms and the cokernels of the differentials are flat over the residue
ring. -/
@[expose] def Flat (L : CosimplicialObject (CommAlgCat.{u} T)) : Prop :=
  (∀ n, Module.Flat (T ⧸ H) ((fibreComplex H L).X n)) ∧
    ∀ n, Module.Flat (T ⧸ H) ((fibreComplex H L).X (n+1) ⧸
      LinearMap.range ((fibreComplex H L).d n (n+1)).hom)

private theorem coface_apply {A : Type u} [CommRing A] (X : CosimplicialObject (ModuleCat.{u} A))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.map (SimplexCategory.δ i)).hom x := by
  refine (ConcreteCategory.congr_hom
    (Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d X n) x).trans ?_
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

theorem fibreComplex_d (L : CosimplicialObject (CommAlgCat.{u} T)) (n : ℕ)
    (x : Fibre H (L.obj ⦋n⦌)) : ((fibreComplex H L).d n (n+1)).hom x =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • fibreMap H (L.map (SimplexCategory.δ i)) x :=
  coface_apply (L ⋙ fibre H) n x

private theorem lift_boundary {A : Type u} [CommRing A] {K L : CochainComplex (ModuleCat.{u} A) ℕ}
    (φ : K ⟶ L) [QuasiIso φ] (n : ℕ) (x : K.X (n+1)) (hx : (K.d (n+1) (n+2)).hom x = 0)
    (y : L.X n) (hy : (φ.f (n+1)).hom x = (L.d n (n+1)).hom y) :
    ∃ z, (K.d n (n+1)).hom z = x := by
  let a : ModuleCat.of A A ⟶ K.X (n+1) := ModuleCat.ofHom (LinearMap.toSpanSingleton A _ x)
  have ha : a ≫ K.d (n+1) (n+2) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa [a] using hx
  let b : ModuleCat.of A A ⟶ L.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton A _ y)
  have hb : a ≫ φ.f (n+1) = b ≫ L.d n (n+1) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa [a, b] using hy
  let c := K.liftCycles a (n+2) (by simp) ha
  have h₁ : (c ≫ K.homologyπ (n+1)) ≫ HomologicalComplex.homologyMap φ (n+1) = 0 := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap]
    exact L.liftCycles_homologyπ_eq_zero_of_boundary _ (n+2) (by simp) b hb
  have h₂ : c ≫ K.homologyπ (n+1) = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap φ (n+1)), h₁, Limits.zero_comp]
  let S := ShortComplex.mk (K.toCycles n (n+1)) (K.homologyπ (n+1)) (K.toCycles_comp_homologyπ _ _)
  have hS : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel n (n+1) (by simp))
  obtain ⟨z, hz⟩ := (S.moduleCat_exact_iff.mp hS) (c.hom (1 : A))
    (congrArg (fun g => g.hom (1 : A)) h₂)
  refine ⟨z, ?_⟩
  have h₃ : (K.iCycles (n+1)).hom (c.hom (1 : A)) = x := by
    have h := congrArg (fun g => g.hom (1 : A)) (K.liftCycles_i a (n+2) (by simp) ha)
    refine h.trans ?_
    simp [a]
  rw [← h₃, ← hz]
  exact (congrArg (fun g => g.hom z) (K.toCycles_i n (n+1))).symm

section Independence

variable (J : ModuleCat.{u} (T ⧸ H))

private theorem lTensor_alternating {A M N Q : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup Q] [Module A Q] (n : ℕ) (f : Fin n → M →ₗ[A] N)
    (g : M →ₗ[A] N) (hg : ∀ x, g x = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • f i x) (x : Q ⊗[A] M) :
    g.lTensor Q x = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • (f i).lTensor Q x := by
  have h : g = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • f i := by
    ext x
    rw [hg, LinearMap.sum_apply]
    rfl
  have h₂ : g.lTensor Q = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • (f i).lTensor Q := by
    rw [h]
    refine (map_sum (LinearMap.lTensorHom Q) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact map_zsmul (LinearMap.lTensorHom Q) _ _
  rw [h₂, LinearMap.sum_apply]
  rfl

private theorem tensor_d (L : CosimplicialObject (CommAlgCat.{u} T)) (n : ℕ)
    (x : J ⊗[T ⧸ H] (fibreComplex H L).X n) :
    (((alternatingCofaceMapComplex _).obj (L ⋙ fibre H ⋙ MonoidalCategory.tensorLeft J)).d
      n (n+1)).hom x = ((fibreComplex H L).d n (n+1)).hom.lTensor J x :=
  (coface_apply (L ⋙ fibre H ⋙ MonoidalCategory.tensorLeft J) n x).trans
    (lTensor_alternating (n+2) (fun i => ((fibre H).map (L.map (SimplexCategory.δ i))).hom)
      ((fibreComplex H L).d n (n+1)).hom (fibreComplex_d H L n) x).symm

variable {p : Nat.Primes} [Fact p.val.Prime] [DeltaRing p.val T] {H}
    {R : CommAlgCat.{u} (T ⧸ H)} {I I' : Type u} {v : I → R} {w : I' → R}

/-- Flatness of the cokernels does not depend on the family of coordinates.
Compare the complexes after tensoring with an ideal of the residue ring. -/
theorem flat_of_family (D : Family p v) (E : Family p w)
    (hD : ∀ a, Module.Flat (T ⧸ H) (Fibre H (D.rings.obj a))) (hE : Flat H E.rings) :
    Flat H D.rings := by
  refine ⟨fun n => hD ⦋n⦌, fun n => ?_⟩
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  let X := fibreComplex H D.rings
  let Y := fibreComplex H E.rings
  let j := J.subtype
  let q := (LinearMap.range (X.d n (n+1)).hom).mkQ
  let q' := (LinearMap.range (Y.d n (n+1)).hom).mkQ
  have hq : Function.Exact (X.d n (n+1)).hom q := LinearMap.exact_map_mkQ_range _
  have hq' : Function.Exact (Y.d n (n+1)).hom q' := LinearMap.exact_map_mkQ_range _
  let W := fibre H ⋙ MonoidalCategory.tensorLeft (ModuleCat.of (T ⧸ H) J)
  obtain ⟨f, _, hf⟩ := D.comparison_map E W
  let φ := (alternatingCofaceMapComplex _).map (Functor.whiskerRight f W)
  let g (m : ℕ) : X.X m →ₗ[T ⧸ H] Y.X m := ((fibre H).map (f.app ⦋m⦌)).hom
  have hg (m) (x : J ⊗[T ⧸ H] X.X m) : (φ.f m).hom x = (g m).lTensor J x := rfl
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective J (Submodule.mkQ_surjective _) x
  -- The differential of x in the unrestricted complex is a boundary.
  have h₁ : q.lTensor (T ⧸ H) (j.rTensor _ x) = 0 := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
    exact hx
  obtain ⟨y, hy⟩ := (lTensor_exact (T ⧸ H) hq (Submodule.mkQ_surjective _) _).mp h₁
  have hdd (y : X.X n) : (X.d (n+1) (n+2)).hom ((X.d n (n+1)).hom y) = 0 :=
    congrArg (fun k => k.hom y) (X.d_comp_d n (n+1) (n+2))
  have h₂ : (X.d (n+1) (n+2)).hom.lTensor J x = 0 := by
    have : Module.Flat (T ⧸ H) (X.X (n+2)) := hD ⦋n+2⦌
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := X.X (n+2)) j J.subtype_injective
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, show (X.d (n+1) (n+2)).hom ∘ₗ (X.d n (n+1)).hom = 0 from
        LinearMap.ext hdd, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hgd (y : X.X n) : (g (n+1)) ((X.d n (n+1)).hom y) = (Y.d n (n+1)).hom (g n y) :=
    congrArg (fun k => k.hom y) (((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight f (fibre H))).comm n (n+1)).symm
  -- The image in the other complex is a boundary with coefficients in J.
  have h₃ : q'.lTensor J ((g (n+1)).lTensor J x) = 0 := by
    have := hE.2 n
    apply Module.Flat.rTensor_preserves_injective_linearMap
      (M := Y.X (n+1) ⧸ LinearMap.range (Y.d n (n+1)).hom) j J.subtype_injective
    rw [map_zero, ← LinearMap.comp_apply (q'.lTensor J), ← LinearMap.lTensor_comp,
      ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, ← hy,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have h : (q' ∘ₗ g (n+1)) ∘ₗ (X.d n (n+1)).hom = 0 := by
      apply LinearMap.ext
      intro z
      refine (congrArg q' (hgd z)).trans ?_
      exact (hq' _).mpr ⟨_, rfl⟩
    rw [h, LinearMap.lTensor_zero, LinearMap.zero_apply]
  obtain ⟨y', hy'⟩ := (lTensor_exact J hq' (Submodule.mkQ_surjective _) _).mp h₃
  obtain ⟨z, hz⟩ := lift_boundary φ n x
    ((tensor_d H (ModuleCat.of (T ⧸ H) J) D.rings (n+1) x).trans h₂) y'
    (((hg (n+1) x).trans hy'.symm).trans
      (tensor_d H (ModuleCat.of (T ⧸ H) J) E.rings n y').symm)
  have h₄ : (X.d n (n+1)).hom.lTensor J z = x :=
    (tensor_d H (ModuleCat.of (T ⧸ H) J) D.rings n z).symm.trans hz
  rw [← h₄]
  exact (lTensor_exact J hq (Submodule.mkQ_surjective _) _).mpr ⟨z, rfl⟩

end Independence

end Masullo.ADIV.PrimeComparison.FlatCokernels
