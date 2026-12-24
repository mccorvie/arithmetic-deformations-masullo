module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameAinfExpansion_Expansion

/-!
# Evaluation of the Laurent rings on the lift and the Witt tower
-/
public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega
open Ideal TauCeti EtaleKummerTower KummerTorus
open scoped TensorProduct NormedField Valued nonZeroDivisors

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open EnlargedKummer TauCeti.Perfectoid FrameLift

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Q" => WittVector.teichmuller q (Cyclo.ε c)
local notation "μ" => Q - 1
local notation "I" => Ideal.span {(q : W₀), Cyclo.ξ c}
local notation "B" => W₀ ⊗[ℤ] R
local notation "M" => AdicCompletion (Ideal.map (algebraMap W₀ B) I) B
local notation "j" => FrameLift.functionsIn I R
local notation "X" i:max => FrameLift.functionsIn I R (VerySmallFrame.x F (MvPolynomial.X i))
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "T" => Completed c b U
local notation "W" => WittVector q (PreTilt T q)
local notation "A" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "L" => Limit(q, c, VerySmallFrame.d F, VerySmallFrame.torus F)
local notation "j₀" => functions q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "t₀" => toric q (stageMap c (VerySmallFrame.d F) 0) (VerySmallFrame.torus F)
local notation "i₀" => intoLimit c (VerySmallFrame.d F) (VerySmallFrame.torus F) 0
local notation "w" => towerScalars c b U
local notation "θ" => WittVector.fontaineTheta T q
local notation "θ₀" => WittVector.fontaineTheta O q
local notation "e" => frameNormalization c F
local notation "J" => Subtype (fun z => z ∈ FrameLift.box q (VerySmallFrame.d F))
local notation "l" => lattice q (VerySmallFrame.d F)
local notation "τ" => toric q (limitMap c (VerySmallFrame.d F)) (VerySmallFrame.torus F)
local notation "D" => Torus(q, O, l)
local notation "σ" i:max => wittAction c b U (direction c (VerySmallFrame.d F) i)
variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

open AddMonoidAlgebra Multiplicative
local notation "H" => stage q (VerySmallFrame.d F) 0
local notation "N" => numerators q (VerySmallFrame.d F) 0
local notation "D₀" => AddMonoidAlgebra W₀ H
local notation "V" => AddMonoidAlgebra W₀ l
local notation "ι" => mapDomainRingHom W₀ (into q (VerySmallFrame.d F) 0)

local instance laurentScalars : Algebra W₀ W := (w).toAlgebra

private def frameUnit (i : Fin F.d) : Mˣ :=
  Units.map (j).toMonoidHom (F.coord_mem i).choose

private def unitPowers : Multiplicative H →* M :=
  (Units.coeHom M).comp (MonoidHom.mk'
    (fun z : Multiplicative H => ∏ i, frameUnit c F i ^ ((N).symm z.toAdd i))
    (fun x y => by simp only [toAdd_mul, map_add, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib]))

/-- The Ainf Laurent algebra acts through the units of the original frame. -/
def frameLaurent : D₀ →ₐ[W₀] M := AddMonoidAlgebra.lift W₀ M H (unitPowers c F)

theorem frameLaurent_coord (i : Fin F.d) :
    frameLaurent c F (single (N (Pi.single i 1)) 1) = X i := by
  rw [frameLaurent,lift_single,one_smul]
  change (↑(∏ t, frameUnit c F t ^ ((N).symm (N (Pi.single i 1)) t)) : M) = _
  rw [AddEquiv.symm_apply_apply,
    Finset.prod_eq_single i (fun t _ h => by simp [Pi.single_eq_of_ne h]) (by simp),
    Pi.single_eq_same,zpow_one]
  exact congrArg (j) (F.coord_mem i).choose_spec.2

local notation "a" => timesPrime q (VerySmallFrame.d F)

private def divideBy : ℕ → (l →+ l)
  | 0 => AddMonoidHom.id _
  | n+1 => (a).symm.toAddMonoidHom.comp (divideBy n)

private theorem divide_succ (z : l) (n : ℕ) :
    q • divideBy (p := p) F (n+1) z = divideBy (p := p) F n z := by
  rw [← timesPrime_apply,divideBy]
  exact (a).apply_symm_apply _

private theorem divide_frac (s n : ℕ) (z : Fin F.d → ℤ) :
    divideBy (p := p) F n (frac q F.d s z) = frac q F.d (s+n) z := by
  induction n with
  | zero => rw [divideBy,add_zero]; rfl
  | succ n ih =>
    apply (a).injective
    rw [timesPrime_apply,divide_succ,ih,timesPrime_apply,← add_assoc,frac_succ]

private def value (z : l) : T :=
  e (τ (algebraMap (AddMonoidAlgebra O l) D (single z 1)))

private theorem value_add (z y : l) : value c F (z+y) = value c F z * value c F y := by
  simp only [value,← map_mul,single_mul_single,one_mul]

private theorem value_pow (z : l) (n : ℕ) :
    value c F (divideBy (p := p) F (n+1) z) ^ q = value c F (divideBy (p := p) F n z) := by
  simp only [value,← map_pow,single_pow,divide_succ,one_pow]

private def roots : Multiplicative l →* PreTilt T q where
  toFun z := PreTilt.ofRoots (fun n => value c F (divideBy (p := p) F n z.toAdd)) (value_pow c F z.toAdd)
  map_one' := by
    apply PreTilt.ext
    intro n
    rw [PreTilt.coeff_ofRoots]
    simp only [toAdd_one,map_zero,value,← AddMonoidAlgebra.one_def,map_one]
  map_mul' x y := by
    apply PreTilt.ext
    intro n
    rw [map_mul (PreTilt.coeff n),PreTilt.coeff_ofRoots,PreTilt.coeff_ofRoots,
      PreTilt.coeff_ofRoots,toAdd_mul,map_add,value_add,map_mul]

private theorem roots_frac (s : ℕ) (i : Fin F.d) :
    roots c F (ofAdd (frac q F.d s (Pi.single i 1))) = frameShift c F i s := by
  apply PreTilt.ext
  intro n
  change PreTilt.coeff n (PreTilt.ofRoots _ _) = _
  rw [PreTilt.coeff_ofRoots,frameShift,PreTilt.coeff_ofRoots]
  simp only [toAdd_ofAdd,divide_frac,value,← u_eq,u_def,← intoLimit_toric,
    frameNormalization_apply,frameComparison_stage,frameEquiv_factor,← unitRoot_def,normalizedRoot]

/-- The fractional Laurent ring is evaluated on the Teichmüller roots in the tower. -/
def frameFractional : V →ₐ[W₀] W :=
  AddMonoidAlgebra.lift W₀ W l ((WittVector.teichmuller q).comp (roots c F))

theorem frameFractional_coord (i : Fin F.d) (s : ℕ) :
    frameFractional c F (single (frac q F.d s (Pi.single i 1)) 1) =
      WittVector.teichmuller q (frameShift c F i s) := by
  rw [frameFractional,lift_single,one_smul,MonoidHom.comp_apply,roots_frac]

theorem frameFractional_theta (z : l) : θ (frameFractional c F (single z 1)) =
    e (τ (algebraMap (AddMonoidAlgebra O l) D (single z 1))) := by
  rw [frameFractional,lift_single,one_smul,MonoidHom.comp_apply,
    WittVector.fontaineTheta_teichmuller]
  change PreTilt.untilt (PreTilt.ofRoots _ _) = _
  rw [PreTilt.untilt_ofRoots]
  rfl

theorem frameFractional_box (z : J) :
    frameFractional c F (single z.val 1) = frameMonomial c F z := by
  rw [frameMonomial]
  simp only [← frameFractional_coord,← map_pow,← map_prod,single_pow,one_pow,
    prod_single,Finset.prod_const_one,boxSum]

variable [PeriodPair c]

private theorem laurent_coord (i : Fin F.d) :
    frameToWitt c F (frameLaurent c F (single (N (Pi.single i 1)) 1)) =
      frameFractional c F (ι (single (N (Pi.single i 1)) 1)) := by
  rw [frameLaurent_coord,frameToWitt_coord]
  change _ = frameFractional c F (mapDomain _ _)
  rw [mapDomain_single]
  change _ = frameFractional c F (single (frac q F.d 0 (Pi.single i 1)) 1)
  rw [frameFractional_coord,towerTeich_ofRoots,frameShift]
  congr 1
  apply PreTilt.ext
  intro n
  rw [PreTilt.coeff_ofRoots,PreTilt.coeff_ofRoots,zero_add]
  rfl

theorem frameLaurent_compat (x : D₀) :
    frameToWitt c F (frameLaurent c F x) = frameFractional c F (ι x) := by
  let f := (frameToWitt c F).comp (frameLaurent c F)
  let g := (frameFractional c F).toRingHom.comp ι
  let m := fun z : Fin F.d → ℤ => (single (N z) 1 : D₀)
  have hm (x y) : m (x+y) = m x * m y := by
    simp only [m,map_add,single_mul_single,one_mul]
  have h0 : m 0 = 1 := by simp only [m,map_zero,← AddMonoidAlgebra.one_def]
  let K : AddSubgroup (Fin F.d → ℤ) := {
    carrier := {z | f (m z) = g (m z)}
    zero_mem' := by simp only [Set.mem_ofPred_eq,h0,map_one]
    add_mem' := by
      intro x y hx hy
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [hm,map_mul,map_mul,hx,hy]
    neg_mem' := by
      intro z hz
      simp only [Set.mem_ofPred_eq] at hz ⊢
      have h : m (-z) * m z = 1 := by rw [← hm,neg_add_cancel,h0]
      have hu := isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_one : IsUnit (m (-z) * m z))
      apply (hu.map g).mul_left_inj.mp
      rw [← map_mul,← hz,← map_mul,h,map_one,map_one] }
  have ha (z) : z ∈ K := by
    rw [pi_eq_sum_univ' z]
    exact K.sum_mem fun i _ => K.zsmul_mem (laurent_coord c F i) _
  change f x = g x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single z r =>
    obtain ⟨y,rfl⟩ := (N).surjective z
    change f (single (N y) r) = frameFractional c F (mapDomain (into q F.d 0) (single (N y) r))
    have h : f (single (N y) 1) = frameFractional c F
        (mapDomain (into q F.d 0) (single (N y) 1)) := ha y
    rw [mapDomain_single] at h ⊢
    have hs (x : H) : (single x r : D₀) = r • single x (1 : W₀) := by
      rw [smul_single,smul_eq_mul,mul_one]
    rw [hs,map_smul,h,← map_smul,smul_single,smul_eq_mul,mul_one]

end Masullo.Foundations.PrismaticSite.AOmega
