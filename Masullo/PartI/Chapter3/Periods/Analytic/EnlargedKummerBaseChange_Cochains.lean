module

public import Masullo.PartI.Chapter3.Periods.Analytic.EnlargedKummerBaseChange_Witt

/-!
# Pullback on continuous cochains for Kummer morphisms

Paper: Complete I.3.5.3.1–2, pp. 102–104. Witt-vector functoriality
and projection of the roots-of-unity coordinates give one pullback
of the entire cochain complex.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EnlargedKummer

open CategoryTheory Ideal KummerTorus EtaleKummerTower TauCeti TauCeti.Perfectoid TauCeti.Huber
open AOmega
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] {c : Cyclo p}

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Γ" k:max => gamma q k O

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [IsAdicComplete (span {(p.val : A)}) A] [IsAdicComplete (span {(p.val : B)}) B]
  [IsAdicComplete (span {(p.val : C)}) C]
  {b : 𝒪[c.C] →+* A} {b' : 𝒪[c.C] →+* B} {b'' : 𝒪[c.C] →+* C} {d e l : ℕ}
  {U : Fin d → Aˣ} {V : Fin e → Bˣ} {W : Fin l → Cˣ}

namespace Change

variable (f : Change c b b' U V) (g : Change c b' b'' V W)

local notation "D" => Completed c b U
local notation "D'" => Completed c b' V
local notation "D''" => Completed c b'' W
local notation "Ainf₀" => WittVector q (PreTilt O q)
local notation "J" => WittVector q (PreTilt D q)
local notation "J'" => WittVector q (PreTilt D' q)
local notation "H" => kummerRepresentation c b U
local notation "H'" => kummerRepresentation c b' V
local notation "H''" => kummerRepresentation c b'' W


attribute [local instance] scalarTopology scalarDiscrete
variable [Fact ¬IsUnit (p.val : Completed c b U)] [Fact ¬IsUnit (p.val : Completed c b' V)]
  [Fact ¬IsUnit (p.val : Completed c b'' W)]

private def asLinear : (H).V →ₗ[Ainf₀] (H').V where
  toFun := f.witt
  map_add' := map_add _
  map_smul' a x := by
    change f.witt (towerScalars c b U a * (show J from x)) =
      towerScalars c b' V a * f.witt x
    rw [map_mul, witt_scalars]

private theorem continuous_linear : Continuous (asLinear f) := by
  let : TopologicalSpace (ModP (Completed c b U) q) := ⊥
  let : DiscreteTopology (ModP (Completed c b U) q) := ⟨rfl⟩
  let : TopologicalSpace (ModP (Completed c b' V) q) := ⊥
  let : DiscreteTopology (ModP (Completed c b' V) q) := ⟨rfl⟩
  let R := fun x : J => fun i l => PreTilt.coeff l (x.coeff i)
  have hr : Continuous (show (H).V → _ from R) := continuous_induced_dom
  have eq : f.witt = WittVector.map (PreTilt.map q f.completed) := by
    apply WittVector.ringHom_ext_teichmuller
    intro x
    rw [witt, periodMap_teich, WittVector.map_teichmuller]
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun l => ?_
  change Continuous (fun x : (H).V => PreTilt.coeff l ((f.witt x).coeff i))
  have he (x : J) : PreTilt.coeff l ((f.witt x).coeff i) =
      ModP.map q f.completed (R x i l) := by
    rw [eq, WittVector.map_coeff, PreTilt.coeff_map]
  refine Continuous.congr (g := fun x : (H).V => PreTilt.coeff l ((f.witt x).coeff i))
    ((show Continuous (ModP.map q f.completed) from
       continuous_of_discreteTopology).comp ((continuous_apply l).comp
         ((continuous_apply i).comp hr))) (fun x => (he x).symm)

/-- The pullback on the continuous cochains themselves. -/
def cochains : continuousCochains c b U ⟶ continuousCochains c b' V :=
  equivariantPullback H H' (jointAction c b U) (jointAction c b' V)
    (project c f.index) (asLinear f) (continuous_project c _) (continuous_linear f)
      (fun t x => witt_action f t x)

theorem cochains_apply (n : ℕ) (x : C(Fin n → Γ d, (H).V)) (u : Fin n → Γ e) :
    (show C(Fin n → Γ e, (H').V) from (f.cochains.f n).hom x) u =
      f.witt (x (project c f.index ∘ u)) :=
  equivariantPullback_apply H H' (jointAction c b U) (jointAction c b' V)
    (project c f.index) (asLinear f) (continuous_project c _) (continuous_linear f)
      (fun t x => witt_action f t x) n x u

theorem cochains_id : (identity c b U).cochains = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
  refine (cochains_apply (identity c b U) n x u).trans ?_
  rw [witt_id]
  refine congrArg (fun z => (show C(Fin n → Γ d, (H).V) from x) z) ?_
  funext i
  apply Subtype.ext
  funext m j
  exact project_apply c _ _ (u i) j

theorem cochains_comp : f.cochains ≫ g.cochains = (f.comp g).cochains := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
  refine (cochains_apply g n ((f.cochains.f n).hom x) u).trans ?_
  refine (congrArg g.witt (cochains_apply f n x (project c g.index ∘ u))).trans ?_
  refine Eq.trans ?_ (cochains_apply (f.comp g) n x u).symm
  erw [witt_comp, RingHom.comp_apply]
  apply congrArg g.witt
  apply congrArg f.witt
  apply congrArg (fun z => (show C(Fin n → Γ d, (H).V) from x) z)
  funext i
  apply Subtype.ext
  funext m j
  simp only [Function.comp_apply, project_apply]
  rfl

end Change
end Masullo.Foundations.PrismaticSite.EnlargedKummer
