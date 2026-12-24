module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Reduction
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Lattice

/-!
# From completed basis expansions to completed tensor products
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic


namespace FrameLift

section

variable {k M S W J : Type} [CommRing k] [CommRing M] [CommRing S] [CommRing W]
  [Algebra k M] [Algebra k S] [Algebra M S] [IsScalarTower k M S] [Algebra k W]
  {I : Ideal k} [IsAdicComplete I W]
local notation "C" => AdicCompletion I (J →₀ M)
local notation "K" => I.map (algebraMap k S)
local notation "Y" => AdicCompletion K S

private theorem completeBasis (fg : I.FG) (a : Module.Basis J M S) (g : S →ₐ[k] W)
    (E : C ≃ₗ[k] W) (he : ∀ z x, E (AdicCompletion.of I _ (Finsupp.single z x)) =
      g (x • a z)) : ∃ φ : Y ≃ₐ[k] W, ∀ x, φ (algebraMap S Y x) = g x := by
  have hw := (IsAdicComplete.map_algebraMap_iff (S := W) I W).mpr ‹IsAdicComplete I W›
  have hg : (K).map g.toRingHom ≤ I.map (algebraMap k W) := by
    rw [Ideal.map_map,show g.toRingHom.comp (algebraMap k S) = algebraMap k W from RingHom.ext g.commutes]
  let t := AdicCompletion.liftOfComplete _ hg
  have ht (x : S) : t (algebraMap S Y x) = g x :=
    AdicCompletion.liftOfComplete_algebraMap _ hg _
  have ha (x) : t (algebraMap k Y x) = algebraMap k W x := by
    rw [IsScalarTower.algebraMap_apply k S Y,ht,g.commutes]
  let f : Y →ₐ[k] W := { t with commutes' := ha }
  have hf (x : S) : f (algebraMap S Y x) = g x := ht x
  have hc : IsAdicComplete I Y := (IsAdicComplete.map_algebraMap_iff (S := S) I Y).mp
    (AdicCompletion.isAdicComplete (fg.map _))
  let v : (J →₀ M) →ₗ[k] Y := ((AdicCompletion.of K S).restrictScalars k).comp
    (a.repr.symm.toLinearMap.restrictScalars k)
  let u := prolong I v
  have hu (x : J →₀ M) : u (AdicCompletion.of I _ x) = algebraMap S Y (a.repr.symm x) :=
    prolong_of v x
  have h : f.toLinearMap.comp u = E.toLinearMap := by
    apply prolong_ext fg
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | single z x =>
      change f (u _) = E _
      rw [hu,hf,Module.Basis.repr_symm_single,he]
  have he' (x : C) : f (u x) = E x := DFunLike.congr_fun h x
  let L := (u.comp E.symm.toLinearMap).comp f.toLinearMap
  have hv (x : S) : L (algebraMap S Y x) = algebraMap S Y x := by
    obtain ⟨x,rfl⟩ := a.repr.symm.surjective x
    rw [← hu]
    change u (E.symm (f (u _))) = _
    rw [he',LinearEquiv.symm_apply_apply]
  have hi : Function.LeftInverse (u ∘ E.symm) f := by
    intro x
    apply sub_eq_zero.mp
    have hd : IsDerivedComplete I Y := .of_isAdicComplete
    refine dense_zero fg hd hd (L - LinearMap.id) ?_ x
    intro y
    obtain ⟨z,hz⟩ := FrameLift.approx (fg.map (algebraMap k S)) 1 y
    refine ⟨algebraMap S Y z,?_,sub_eq_zero.mpr (hv z)⟩
    rw [pow_one,Ideal.smul_top_eq_map,Ideal.map_map,← IsScalarTower.algebraMap_eq] at hz
    rw [Ideal.smul_top_eq_map]
    exact hz
  have hs : Function.RightInverse (u ∘ E.symm) f :=
    fun x => (he' _).trans (E.apply_symm_apply x)
  exact ⟨AlgEquiv.ofBijective f ⟨hi.injective,hs.surjective⟩,hf⟩

end

section
variable {k M D V W J : Type} [CommRing k] [CommRing M] [CommRing D] [CommRing V]
  [CommRing W] [Algebra k M] [Algebra k W] (u : D →+* M) (v : D →+* V)
  {I : Ideal k} [IsAdicComplete I W]

/-- Given the ordinary monomial basis and its completed expansion, the
map on the completed tensor product is an algebra equivalence. -/
theorem completeTensor (fg : I.FG) (l : M →ₐ[k] W) (r : V →+* W)
    (h : ∀ x, l (u x) = r (v x)) (b : J → V)
    (hb : letI := v.toAlgebra
          ∃ a : Module.Basis J D V, ∀ i, a i = b i)
    (E : AdicCompletion I (J →₀ M) ≃ₗ[k] W)
    (he : ∀ i x, E (AdicCompletion.of I _ (Finsupp.single i x)) = l x * r (b i)) :
    letI := u.toAlgebra
    letI := v.toAlgebra
    let S := M ⊗[D] V
    let Y := AdicCompletion (I.map (algebraMap k S)) S
    ∃ φ : Y ≃ₐ[k] W, ∀ x y, φ (algebraMap S Y (x ⊗ₜ[D] y)) = l x * r y := by
  let := u.toAlgebra
  let := v.toAlgebra
  let S := M ⊗[D] V
  have := zero_complete W
  obtain ⟨g,hl,hr⟩ := (Square.tensor 0 D M V).lift l.toRingHom r h
  have hkg (x) : g (algebraMap k S x) = algebraMap k W x := by
    rw [IsScalarTower.algebraMap_apply k M S]
    exact (hl _).trans (l.commutes x)
  let f : S →ₐ[k] W := { g with commutes' := hkg }
  have hf (x : M) (y : V) : f (x ⊗ₜ[D] y) = l x * r y := by
    have ht : x ⊗ₜ[D] y = (x ⊗ₜ[D] (1 : V)) * ((1 : M) ⊗ₜ[D] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [ht,map_mul]
    exact congrArg₂ (· * ·) (hl x) (hr y)
  obtain ⟨a,ha⟩ := hb
  have he' (i x) : E (AdicCompletion.of I _ (Finsupp.single i x)) =
      f (x • a.baseChange M i) := by
    rw [he,Module.Basis.baseChange_apply,ha,TensorProduct.smul_tmul',smul_eq_mul,mul_one,hf]
  obtain ⟨φ,hφ⟩ := completeBasis fg (a.baseChange M) f E he'
  exact ⟨φ,fun x y => (hφ _).trans (hf x y)⟩

end
end FrameLift

end Masullo.Foundations.PrismaticSite.AOmega
