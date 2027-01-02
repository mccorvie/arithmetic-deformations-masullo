module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateUniversalLog
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateDiagonalUnits_Chart
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateBoundedLine

/-!
# The integral logarithm on the Adams terms

Complete II.3.8.1.2, p. 207. The scalar from universal evaluation is
multiplied by the image of the auxiliary lift. Changing that lift or
changing the orientation cancels in the tensor product over B.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateAdamsLog

open HodgeTateCup
open CategoryTheory TauCeti Prismatic TatePrismaticLog TateUniversalLog
open TateDiagonalUnits TateBoundedLine TateTwist
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped Simplicial TensorProduct

attribute [local instance] instTermDelta HasDerivedCategory.standard
universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {N : Normalization G} {p : Nat.Primes} [Fact p.val.Prime]
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
  (D : MarkedDiagram N V p)

local notation "Pₚ" => completedBP p N
local notation "B" => CompletedBase G p
local notation "E" a:arg => D.algebras.obj a
local notation "U" a:arg => rankOneUnits (Marking.prism (D.point a))

/-- The structural map from the completed prism supplied by the marking. -/
@[expose] def structureMap (a : SimplexCategory) : (Pₚ).obj.prism.Hom (D.point a).prism where
  toRingHom := algebraMap B (E a)
  isDeltaMap := ⟨fun x => (congrArg (algebraMap B (E a))
    ((completedBase_delta N p).choose_spec x)).trans ((D.point a).base_delta x).symm⟩
  map_ideal_le := (D.point a).ideal_eq.ge

section Operation

variable {S : Type u} [CommRing S] [DeltaRing p.val S] [IsNoetherianRing S]
  {P : Prism p.val S} (g : P.Hom (completedBP p N).obj.prism)

local instance instLogLine {h : P.IsTransversal} : Module B (Line g h) :=
  inferInstanceAs (Module (Pₚ).obj.carrier (Line g h))

private theorem scalar_one {h : P.IsTransversal} (F : Frame h) (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    coeff F ((structureMap D a).comp g) (D.point a).bounded (regular D hD a) 1 = 0 := by
  have H := coeff_mul F ((structureMap D a).comp g) (D.point a).bounded (regular D hD a)
    1 1
  rw [one_mul] at H
  exact (add_left_cancel (H.symm.trans (add_zero _).symm))

/-- Paper: BL Proposition 2.5.16, p. 30. The homomorphism on every
term, including the degeneracies of a marked Adams diagram. -/
def operation {h : P.IsTransversal} (F : Frame h) (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    U a →* Multiplicative (E a ⊗[B] (ModuleCat.of B (Line g h))) where
  toFun v := Multiplicative.ofAdd
    (coeff F ((structureMap D a).comp g) (D.point a).bounded (regular D hD a) v ⊗ₜ[B]
      tmul g h 1 F.e)
  map_one' := by rw [scalar_one D g F hD, TensorProduct.zero_tmul]; rfl
  map_mul' v w := by rw [coeff_mul, TensorProduct.add_tmul]; rfl

theorem operation_apply {h : P.IsTransversal} (F : Frame h) (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (v : U a) :
    (operation D g F hD a v).toAdd =
      coeff F ((structureMap D a).comp g) (D.point a).bounded (regular D hD a) v ⊗ₜ[B]
        tmul g h 1 F.e := by rfl

section Maps

/-- Paper: BL Remark 2.5.17, p. 30. Naturality along an arbitrary
δ-compatible algebra map over the completed prism. -/
theorem operation_map {h : P.IsTransversal} (F : Frame h)
    {T : Type u} [CommRing T] [Algebra (A ⧸ G.I) T] {W : Chart G T}
    (D₂ : MarkedDiagram N W p) (hD : D.IsAdamsDiagonal) (h₂ : D₂.IsAdamsDiagonal)
    {a b : SimplexCategory} (f : E a ⟶ D₂.algebras.obj b)
    (hf : ∀ s, f.hom ((D.point a).delta.delta s) = (D₂.point b).delta.delta (f.hom s))
    (v : U a) :
    TensorProduct.map f.hom.toLinearMap LinearMap.id (operation D g F hD a v).toAdd =
      (operation D₂ g F h₂ b (mapRankOneUnits (termMap D D₂ f hf) v)).toAdd := by
  let j := termMap D D₂ f hf
  have w : j.comp (structureMap D a) = structureMap D₂ b :=
    Prism.Hom.ext ((Prism.Hom.comp_toRingHom _ _).trans f.hom.comp_algebraMap)
  have e := coeff_map F ((structureMap D a).comp g) (D.point a).bounded (regular D hD a)
    j (D₂.point b).bounded (regular D₂ h₂ b) v
  rw [← Prism.Hom.comp_assoc, w] at e
  rw [operation_apply, operation_apply, TensorProduct.map_tmul, e]
  rfl

end Maps

/-- The actual simplex operators satisfy the naturality needed for the signed cocycle. -/
theorem natural {h : P.IsTransversal} (F : Frame h) [Module.Invertible B (ModuleCat.of B (Line g h))] (hD : D.IsAdamsDiagonal) :
    Natural D (ModuleCat.of B (Line g h)) (operation D g F hD) :=
  fun θ v => operation_map D g F D hD hD (D.algebras.map θ) (D.compatible θ).1 v

section Reduction

/-- Paper: BL Proposition 2.5.19, p. 31. Reduction in the actual conormal
generator, expressed before pairing with the negative line. -/
theorem conormal {h : P.IsTransversal} (F : Frame h)
    {X : CommAlgCat.{u} (A ⧸ G.I)} (M : Presentation N p X) [Module.Invertible B (ModuleCat.of B (Line g h))] (hd : g F.d.gen = algebraMap A B (N.d p)) :
    ConormalRule M (ModuleCat.of B (Line g h)) (operation M.D g F M.hD) (tmul g h 1 F.e) := by
  intro v t ht
  let j := structureMap M.D ⦋1⦌
  let d := algebraMap A B (N.d p)
  have hgen : (j.comp g) F.d.gen = algebraMap B (M.D.algebras.obj ⦋1⦌) d := by
    rw [Prism.Hom.comp_apply, hd]
    rfl
  have he := coeff_mod F (j.comp g) (M.D.point ⦋1⦌).bounded (regular M.D M.hD ⦋1⦌)
    v t (by rw [hgen]; exact ht)
  rw [(TateTransversalComplete.transportOrientation (j.comp g) F.d).ideal_eq,
    TateTransversalComplete.transportOrientation_gen, hgen, Ideal.mem_span_singleton] at he
  obtain ⟨z, hz⟩ := he
  refine ⟨z ⊗ₜ[B] tmul g h 1 F.e, ?_⟩
  rw [operation_apply, TensorProduct.smul_tmul' d z (tmul g h 1 F.e), ← TensorProduct.add_tmul]
  exact congrArg (fun y => y ⊗ₜ[B] tmul g h 1 F.e)
    ((sub_eq_iff_eq_add.mp hz).trans (by rw [Algebra.smul_def, add_comm]))

end Reduction

section Change

private theorem tmul_scale {T : Type u} [CommRing T] [DeltaRing p.val T] [IsNoetherianRing T]
    {Q : Prism p.val T} (j : Q.Hom (completedBP p N).obj.prism)
    {c : Q.IsTransversal} (t : T) (x : c.twist) :
    tmul j c 1 (t • x) = (j t : B) • tmul j c 1 x := by
  let alg := j.toRingHom.toAlgebra
  rw [smul_tmul, tmul_def, tmul_def]
  exact (TensorProduct.smul_tmul (R := T) t (1 : (Pₚ).obj.carrier) x).symm

/-- Integral transport. The line map is specified just on the pure tensors
with first factor one, as in the formula for the completed change of presentation. -/
theorem operation_change {h : P.IsTransversal} (F : Frame h)
    {T : Type u} [CommRing T] [DeltaRing p.val T] [IsNoetherianRing T]
    {Q : Prism p.val T} (j : Q.Hom (completedBP p N).obj.prism)
    {c : Q.IsTransversal} (Y : Frame c) (k : P.Hom Q) (w : j.comp k = g)
    (d : (ModuleCat.of B (Line g h)) ≃ₗ[B] (ModuleCat.of B (Line j c)))
    (hd : ∀ x, d (tmul g h 1 x) = tmul j c 1 (TateTransversalLine.twistMap k h c x))
    (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (v : U a) :
    TensorProduct.map LinearMap.id d.toLinearMap (operation D g F hD a v).toAdd =
      (operation D j Y hD a v).toAdd := by
  obtain ⟨r, hr⟩ := frame_unit F k Y
  have hw : ((structureMap D a).comp j).comp k = (structureMap D a).comp g := by
    rw [Prism.Hom.comp_assoc, w]
  have e := coeff_change F k Y _ _ hw (D.point a).bounded (regular D hD a) r hr v
  rw [operation_apply, operation_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_toLinearMap, hd, e, ← hr, tmul_scale]
  let s : B := j r
  let z := coeff Y ((structureMap D a).comp j) (D.point a).bounded (regular D hD a) v
  have eq : ((structureMap D a).comp j) r * z = s • z := by
    rw [Prism.Hom.comp_apply, Algebra.smul_def]; rfl
  rw [eq]
  exact TensorProduct.smul_tmul (R := B) s z (tmul j c 1 (TateTransversalLine.twistMap k h c F.e))

/-- The operation is independent of the orientation and of the chosen
lift, with no congruence condition on the ratio of generators. -/
theorem operation_independent {h : P.IsTransversal} (F : Frame h) (X : Frame h) (hD : D.IsAdamsDiagonal) :
    operation D g F hD = operation D g X hD := by
  funext a
  apply MonoidHom.ext
  intro v
  have he := operation_change D g F g X (Prism.Hom.id P) (Prism.Hom.comp_id g)
    (LinearEquiv.refl B _) (fun x => by rw [TateTransversalLine.twistMap_id]; rfl) hD a v
  change TensorProduct.map LinearMap.id LinearMap.id _ = _ at he
  rw [TensorProduct.map_id, LinearMap.id_apply] at he
  exact congrArg Multiplicative.ofAdd he

end Change
end Operation

end Masullo.ADIV.PrimeComparison.TateAdamsLog
