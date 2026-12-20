module

public import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Forms
import Masullo.AppendixA.AffineDiagram.MixedEvaluation_Restrictions_Imports

/-! Complete, Lemma A.4.2.21, pp. 523–524.

Pass the polynomial comparison to the two restrictions. On the chosen
side use density and torsion-freeness, and on the graph side use uniqueness of the
continuous evaluation.
-/

noncomputable section
namespace Masullo.ADI.AffineDiagram.MixedProof
open CategoryTheory Limits
open Masullo.ADII (h qInt)
open Masullo.ADI.Primewise
open scoped TensorProduct ChangeOfRings
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

section
variable (m : ℕ) (p : Nat.Primes)
local notation "pI" => Ideal.span {(p.val : Sm m)}

private theorem vanish_pow {R B : Type} [CommRing R] [AddCommGroup B] [Module R B]
    (a : ℕ) (x : AdicCompletion (Ideal.span {(p.val : R)}) B) :
    ((p.val ^ a) • x).val a = 0 := by
  let I := Ideal.span {(p.val : R)}
  change AdicCompletion.eval I B a (p.val ^ a • x) = 0
  rw [← LinearMap.mem_ker]
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)]
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span rfl) _) Submodule.mem_top

private theorem complete_ext {B C : Type} [AddCommGroup B] [AddCommGroup C]
    [Module (Sm m) B] [Module (Sm m) C] (f g : AdicCompletion pI B →ₗ[Sm m] AdicCompletion pI C)
    (h : ∀ x, f (AdicCompletion.of pI B x) = g (AdicCompletion.of pI B x)) :
    f = g := by
  refine LinearMap.ext fun x ↦ AdicCompletion.ext fun a ↦ ?_
  obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective _ (x.val a)
  let y := AdicCompletion.of pI B b
  have hy : x-y ∈ (pI ^ a • ⊤ : Submodule (Sm m) (AdicCompletion pI B)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
      map_sub, sub_eq_zero]
    exact hb.symm
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hy
  obtain ⟨z,hz⟩ := hy
  have hx : x = p.val ^ a • z + y := (sub_eq_iff_eq_add.mp hz.symm)
  let ev := AdicCompletion.eval pI C a
  change ev (f x) = ev (g x)
  rw [hx,map_add f,map_add g,map_nsmul f,map_nsmul g,map_add,map_add, show f y = g y from h b]
  exact congrArg (· + ev (g y)) ((vanish_pow p a (f z)).trans (vanish_pow p a (g z)).symm)

/-- An equality of integral maps to the completed target can be checked before
completing the source. -/
private theorem complete_extC (B C : CochainComplex (ModuleCat.{0} (Sm m)) ℕ)
    (f g : ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj B ⟶
      ((pCompletion m p).mapHomologicalComplex (.up ℕ)).obj C)
    (h : pUnitC m p B ≫ f = pUnitC m p B ≫ g) : f = g := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext ?_
  exact complete_ext m p («B» := ↥(B.X r)) («C» := ↥(C.X r)) (f.f r).hom (g.f r).hom
    (fun x ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.congr_hom h r)) x)

public theorem rect_split {R B : Type} [CommRing R] [Algebra S R] [AddCommGroup B]
    [Module R B] (a : ℕ) (x : B)
    (hx : x ∈ rectIdeal p R a m • (⊤ : Submodule R B)) :
    ∃ y z : B, x = (p.val ^ a) • y + algebraMap S R (h^m) • z := by
  rw [rectIdeal, Ideal.span_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
    Submodule.ideal_span_singleton_smul] at hx
  obtain ⟨t,ht,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ht
  obtain ⟨z,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  exact ⟨y,z,by rw [map_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]⟩

public theorem vanish_h {B : Type} [AddCommGroup B] [Module (Sm m) B] :
    ∀ x : B, algebraMap S (Sm m) (h^m) • x = 0 := by
  intro x
  have hz : algebraMap S (Sm m) (h^m) = 0 := by
    rw [← RingHom.mem_ker, ker_algebraMap_Sm]
    exact Ideal.subset_span rfl
  rw [hz,zero_smul]
end
section
variable (Ch : Choices) (Y : AffObj) (m : ℕ) (U : FramedPresentation (Ch.chart Y))
local notation "D" => dComplex m Y.ring
local notation "M" => Functor.obj (toSmC m) U.complex
local notation "A" => P[U.vars]
local notation "g" => Graph.identityChart U.vars

variable (p : Nat.Primes)
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "pI" => Ideal.span {(p.val : Sm m)}
local notation "Z" => U.data.completedModule
local notation "Q" a => (rectIdeal p A a m) • (⊤ : Submodule A Z)

private theorem chosen_vanish {B : Type} [AddCommGroup B] [Module (Sm m) B]
    (r : ℕ) (F : ((Fin r ↪o Fin U.vars) → Z) →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI B)
    (hv : ∀ I b, F (single I (U.coeff b)) = 0)
    [Module.IsTorsionFree ℤ (AdicCompletion pI B)] (x : (Fin r ↪o Fin U.vars) → Z) :
    F x = 0 := by
  classical
  have hh (I : Fin r ↪o Fin U.vars) (z : Z) :
      F (single I (algebraMap S A (h^m) • z)) = 0 := by
    rw [algebraMap_smul]
    exact (congrArg F (single_smul I (h^m) z)).trans
      ((map_smulₛₗ F _ _).trans (vanish_h m _))
  refine dense_zero pI F.toAddMonoidHom (fun a v ↦ v ∈ Q a) (fun a ↦ (Q a).zero_mem) ?_ ?_ x
  · intro a y hy
    change AdicCompletion.eval pI B a (F y) = 0
    rw [expand y, map_sum, map_sum]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    obtain ⟨w,z,he⟩ := rect_split m p a (y I) (hy I)
    have hs (u v : Z) : single I (u+v) = single I u + single I v := by
      funext j
      rw [Pi.add_apply, single_apply, single_apply, single_apply]
      split <;> simp only [add_zero]
    rw [he,hs,map_add,hh,add_zero]
    exact (congrArg (AdicCompletion.eval pI B a)
      ((congrArg F (single_smul I (p.val ^ a) w)).trans
        (map_nsmul F _ _))).trans (vanish_pow p a _)
  · intro a v
    obtain ⟨b,hb⟩ := chosen_dense U.data p m a v
    obtain ⟨l,c,hl,y,hy⟩ := chosen_clear U.data b m
    refine ⟨_,hb,fun I ↦ ⟨l,hl,?_⟩⟩
    have hs (u v : Z) : single I (u+v) = single I u + single I v := by
      funext j
      rw [Pi.add_apply, single_apply, single_apply, single_apply]
      split <;> simp only [add_zero]
    change F (single I (l • U.data.toCompleted b)) = 0
    rw [← map_zsmul,hy,map_add,map_smul _ (_^m),← map_pow,hs,map_add,hh,add_zero]
    exact hv I c

private theorem chosen_ext (f g' : M ⟶ Dp)
    (he : ∀ r I b, f.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)]
      (single I (U.coeff b) : U.complex.X r)) = g'.f r
        ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X r))) :
    f = g' := by
  refine HomologicalComplex.hom_ext _ _ fun r ↦ ?_
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  let L := ((toSmUnitC m U.complex ≫ (resC m).map (f-g')).f r).hom
  let F : ((Fin r ↪o Fin U.vars) → Z) →ₛₗ[algebraMap S (Sm m)] AdicCompletion pI ((D).X r) :=
    { toFun := L
      map_add' := map_add L
      map_smul' := map_smul L }
  have := dp_torsionFree m p Y r
  exact sub_eq_zero.mp (chosen_vanish Ch Y m U p r F (fun I b ↦ sub_eq_zero.mpr (he r I b)) x)
end
section
variable (Ch : Choices) (Y : AffObj) (m : ℕ) (U : FramedPresentation (Ch.chart Y))
local notation "D" => dComplex m Y.ring
local notation "M" => Functor.obj (toSmC m) U.complex
local notation "ε" => U.data.ε

variable (p : Nat.Primes)
local notation "Dp" => Functor.obj (dpFunctor m p) Y
local notation "pc" => Functor.mapHomologicalComplex (pCompletion m p) (ComplexShape.up ℕ)

private theorem rat_eq {r : ℕ} (x y : (Dp).X r)
    (h : (ratUnit m).app ((Dp).X r) x = (ratUnit m).app ((Dp).X r) y) : x = y := by
  have : Module.IsTorsionFree ℤ ((Dp).X r) := dp_torsionFree m p Y r
  exact sub_eq_zero.mp (rat_unit_injective m _ _ ((map_sub ((ratUnit m).app ((Dp).X r)).hom x y).trans
    (sub_eq_zero.mpr h)))

private theorem swap_nat {B : Type} [AddCommGroup B] (l k : ℕ) (v : B) :
    (l : ℤ) • (k : ℤ) • v = (k : ℤ) • l • v := by
  rw [← natCast_zsmul, smul_comm]

/-- Verify the marked restriction on single polynomial forms, then pass by
continuity to arbitrary coefficients and to the completion of the source. -/
public theorem restrict_chosen
    (C : MarkedCoeffComparison (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U)
    (e : (locCC m).obj M ⟶ (locCC m).obj D)
    (he : isEvaluation (Y := ⟨Y.ring, Ch.dim Y, Ch.chart Y⟩) m U C e)
    (k : ℕ) (eM : M ⟶ D) (hk : (locCC m).map eM = ((m.factorial ^ k : ℕ) : ℤ) • e)
    (G : (pc).obj M ⟶ (ratCC m).obj Dp)
    (n : ℕ) (u : (pc).obj M ⟶ Dp)
    (hu : ((p.val ^ n : ℕ) : ℤ) • G = u ≫ ratUnitC m _)
    (hv : ∀ r I b, (pUnitC m p M ≫ G).f r
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X r)) =
        polyValue m p Y ε I b) :
    ((m.factorial ^ k : ℕ) : ℤ) • G = (pc).map eM ≫ ratUnitC m _ := by
  let l := m.factorial^k
  let t := p.val^n
  let F : (pc).obj M ⟶ Dp := (pc).map eM
  have hnat : pUnitC m p M ≫ F = eM ≫ pUnitC m p D :=
    HomologicalComplex.hom_ext _ _ fun _ ↦ rfl
  have ht : (t : ℤ) • (pUnitC m p M ≫ G) =
      (pUnitC m p M ≫ u) ≫ ratUnitC m _ := by
    rw [Category.assoc, ← hu, Preadditive.comp_zsmul]
  have heq : (l : ℤ) • u = (t : ℤ) • F := by
    apply complete_extC m p M D
    erw [Preadditive.comp_zsmul, Preadditive.comp_zsmul,hnat]
    apply chosen_ext Ch Y m U p
    intro r I b
    let x : (M).X r := (1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (single I (U.coeff b) : U.complex.X r)
    apply rat_eq Y m p
    let L := ((ratUnit m).app ((Dp).X r)).hom
    have hu' : L ((pUnitC m p M ≫ u).f r x) = (t : ℤ) • polyValue m p Y ε I b :=
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom ht r)) x).symm.trans
        (congrArg ((t : ℤ) • ·) (hv r I b))
    have hM : L ((eM ≫ pUnitC m p D).f r x) = l • polyValue m p Y ε I b :=
      marked_rat Ch Y m U C e he k eM hk p r I b
    exact (map_zsmul L (l : ℤ) _).trans ((congrArg ((l : ℤ) • ·) hu').trans
      ((swap_nat _ _ _).trans (((congrArg ((t : ℤ) • ·) hM).symm).trans
        (map_zsmul L _ _).symm)))
  have h : (t : ℤ) • ((l : ℤ) • G) = (t : ℤ) • (F ≫ ratUnitC m _) := by
    rw [smul_comm,hu,← Preadditive.zsmul_comp,heq,Preadditive.zsmul_comp]
  exact HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    tensor_zsmul_injective ((Dp).X r) (pow_pos p.property.pos n)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom h r)) x))
end

section
variable (Ch : Choices) (p : Nat.Primes) (m : ℕ) (σ : Str)
local notation "Y" => last.obj σ
local notation "Dp" => Functor.obj (dpFunctor m p) Y

/-- The graph evaluation is characterized by continuity and polynomial values. -/
public theorem restrict_graph (hσ : SpecialNonempty (last.obj σ)) (G : (toSmC m).obj (primeComplex Ch p m σ hσ) ⟶ (ratCC m).obj Dp)
    (n : ℕ) (u : (toSmC m).obj (primeComplex Ch p m σ hσ) ⟶ Dp)
    (hn : m < p.val → n = 0) (hu : ((p.val^n : ℕ) : ℤ) • G = u ≫ ratUnitC m _)
    (hc : IsContinuousEval Ch p m σ hσ (toSmUnitC m (primeComplex Ch p m σ hσ) ≫ (resC m).map u))
    (hv : ∀ r I b, G.f r ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] (polyForm Ch p m σ hσ b I)) =
      polyValue m p Y (aug Ch σ hσ) I b) :
    G = evalSm m Ch p σ hσ := by
  apply (exists_evalSm m Ch p σ hσ).unique _ (evalSm_spec m Ch p σ hσ)
  apply (exists_evalP Ch p m σ hσ).unique _ (evalP_spec Ch p m σ hσ)
  refine ⟨fun r b I z hz ↦ (hv r I b).trans
    ((evalP_poly Ch p m σ hσ r I b).symm.trans ((evalP_spec Ch p m σ hσ).1 r b I z hz)),
    n,hn,_,?_,hc⟩
  exact HomologicalComplex.hom_ext _ _ fun r ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.congr_hom hu r))
      ((1 : Sm m) ⊗ₜ[S, algebraMap S (Sm m)] x))
end
end Masullo.ADI.AffineDiagram.MixedProof
