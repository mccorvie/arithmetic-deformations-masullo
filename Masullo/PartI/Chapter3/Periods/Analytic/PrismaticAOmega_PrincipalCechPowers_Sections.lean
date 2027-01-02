module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Level
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Twist

/-!
# Integral sections on the localized Čech powers

Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5 and Proposition 9.14. Let `f` be an arbitrary
element of `𝒪_C ⊗ E` and let `Γ` be the limit of the Kummer groups. The integral presheaf, before
completion, takes the Čech power with `k + 1` factors of the localized tower to the ring of locally
constant functions on `Γᵏ` with values in the sections on the localized tower. The function of a
section `x` takes the tuple `g` to the pullback of `x` along the map `cechPoint c F f g`.

* `finiteTuple_partialProd`, `cechPointStages_app`: the maps `cechPoint` on the finite levels.
* `cechIntegral`, `cechIntegral_apply`: the identification.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Ideal Topology
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open KummerTorus EtaleKummerTower EnlargedKummer LocalizedTower AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

section Bounded

private theorem boundedLevel {T : Type} [TopologicalSpace T] [CompactSpace T]
    {Z : ℕ → Type} [∀ n, TopologicalSpace (Z n)] [∀ n, T2Space (Z n)]
    (a : ∀ n, T → Z n) (hc : ∀ n, Continuous (a n))
    (hr : ∀ n x y, a (n+1) x = a (n+1) y → a n x = a n y)
    (he : ∀ x y, (∀ n, a n x = a n y) → x = y)
    {Y : Type} (f : LocallyConstant T Y) : ∃ n, ∀ x y, a n x = a n y → f x = f y := by
  let : TopologicalSpace Y := ⊥
  let : DiscreteTopology Y := ⟨rfl⟩
  let D (n : ℕ) : Set (T × T) := {z | a n z.1 = a n z.2} ∩ {z | f z.1 ≠ f z.2}
  have closed (n : ℕ) : IsClosed (D n) :=
    (isClosed_eq ((hc n).comp continuous_fst) ((hc n).comp continuous_snd)).inter
      ((isOpen_discrete {z : Y × Y | z.1 = z.2}).preimage
        ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))).isClosed_compl
  by_contra! h
  have hd (n : ℕ) : (D n).Nonempty := by
    obtain ⟨x, y, e, r⟩ := h n
    exact ⟨(x, y), e, r⟩
  obtain ⟨⟨x, y⟩, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
    (fun n z h => ⟨hr n _ _ h.1, h.2⟩) hd (closed 0).isCompact closed
  have hz := Set.mem_iInter.mp hx
  exact (hz 0).2 (congrArg f (he x y fun n => (hz n).1))

end Bounded

section Step

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Y : (objects S).FullSubcategory} (A : Stages Y.obj ℕᵒᵖ) (Γ : Cᵒᵖ ⥤ CommRingCat.{0})

/-- The sections from the stages are compatible with the transition maps. -/
theorem sectionLeg_step {m n : ℕ} (a : m ⟶ n) :
    Γ.map (A.F.map a.op).op ≫ sectionLeg A Γ n = sectionLeg A Γ m := by
  let G := Pro.extend Γ.rightOp
  let e := (Pro.extendConst Γ.rightOp).hom
  rw [sectionLeg_def, sectionLeg_def]
  apply Quiver.Hom.op_inj
  change (G.map (A.π.app (op n)) ≫ e.app _) ≫ Γ.rightOp.map (A.F.map a.op) =
    G.map (A.π.app (op m)) ≫ e.app _
  have h := (Cone.mk _ A.π).w a.op
  rw [Category.assoc]
  refine (congrArg (_ ≫ ·) (e.naturality (A.F.map a.op)).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.app _) ?_)
  exact (G.map_comp _ _).symm.trans (congrArg G.map h)

end Step

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]

section Tuples

variable {d k : ℕ}

theorem finiteTuple_partialProd (g : Fin k → gamma q d O) (n : ℕ) (t : Fin (k+1)) :
    Fin.partialProd (finiteTuple c k n g) t = (Fin.partialProd g t).val n := by
  induction t using Fin.induction with
  | zero => rw [Fin.partialProd_zero, Fin.partialProd_zero]; rfl
  | succ i e => rw [Fin.partialProd_succ, Fin.partialProd_succ, e]; rfl

/-- A locally constant function on tuples of elements of the Kummer group only depends on some finite
level. -/
theorem tuples_bounded {Y : Type} (φ : LocallyConstant (Fin k → gamma q d O) Y) :
    ∃ n, ∀ x y, finiteTuple c k n x = finiteTuple c k n y → φ x = φ y := by
  have := compactGroup c d
  exact boundedLevel (fun n => finiteTuple c (d := d) k n) (finiteTuple_continuous c k)
    (fun n => finiteTuple_refines c n.le_succ)
    (fun x y e => funext fun i => Subtype.ext (funext fun n => congrFun (e n) i)) φ

end Tuples

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) (k : ℕ)

local notation "Γ" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "J" k:max n:max => (Fin k → (Fin (VerySmallFrame.d F) → rootsOfUnity (q ^ n) O))
local notation "Xₐ" => affineGeneric c E
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Int" => integralPresheaf (ProEtale.analyticData (affineGeneric c E) hX) Γₓ

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance sectionLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Leg

/-- The integral sections on the localized pro-object coming from the level `n`. -/
@[expose] def overLeg (n : ℕ) :
    (Γₓ).obj (op (localOver c F f n)) →+* (Int).obj (op (overObject c F f)) :=
  (sectionLeg (S := Dₓ) (Y := overObject c F f) (sequenceStages (overTower c F f)) Γₓ n).hom

theorem overLeg_step {m n : ℕ} (a : m ⟶ n) (x : (Γₓ).obj (op (localOver c F f m))) :
    overLeg c F f n ((Γₓ).map ((overTower c F f).map a.op).op x) = overLeg c F f m x := by
  exact ConcreteCategory.congr_hom (sectionLeg_step (S := Dₓ) (Y := overObject c F f)
    (sequenceStages (overTower c F f)) Γₓ a) x

theorem overLeg_injective (n : ℕ) : Function.Injective (overLeg c F f n) := fun x y h =>
  (overStageMaps c F f).injective n
    (((overStageMaps c F f).onColimit_leg n x).symm.trans
      ((congrArg (overStageMaps c F f).onColimit h).trans ((overStageMaps c F f).onColimit_leg n y)))

theorem overLeg_surjective (x : (Int).obj (op (overObject c F f))) : ∃ n y, overLeg c F f n y = x :=
  (overStageMaps c F f).leg_surjective x

end Leg

section Points

variable {k} in
/-- On the finite level `n` the map given by a tuple `g` is the map given by the image of `g` in the
Kummer group of level `n`. -/
theorem cechPointStages_app (g : Fin k → Γ) (n : ℕ) : (cechPointStages c F f g).app (op n) =
    levelPoint c F f k n (finiteTuple c k n g) :=
  ((overPowers c F f k).finitePower (op n)).ext fun t => by
    refine (intoStage_leg _ _ _ (op n) t).trans (Eq.trans ?_ (levelPoint_leg c F f k n _ t).symm)
    exact congrArg (stageTwist c F f) (finiteTuple_partialProd c g n t).symm

/-- The integral sections on the Čech power coming from the level `n`. -/
@[expose] def cechLeg (n : ℕ) :
    (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op n))) →+* (Int).obj (op (cechObject c F f k)) :=
  (sectionLeg (S := Dₓ) (Y := cechObject c F f k) (overPowers c F f k).W Γₓ n).hom

variable {k} in
/-- Evaluation of a section on the Čech power along the map given by a tuple. -/
theorem cechLeg_point (g : Fin k → Γ) (n : ℕ)
    (x : (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op n)))) :
    (Int).map (cechPoint c F f g).op (cechLeg c F f k n x) =
      overLeg c F f n ((Γₓ).map (levelPoint c F f k n (finiteTuple c k n g)).op x) := by
  refine (ConcreteCategory.congr_hom (sectionLeg_nat (S := Dₓ) (Y := cechObject c F f k)
    (Z := overObject c F f) (overPowers c F f k).W (sequenceStages (overTower c F f)) Γₓ
      (cechPoint c F f g) (cechPointStages c F f g) (cechPoint_represents c F f g) n) x).trans ?_
  exact congrArg (fun u => overLeg c F f n ((Γₓ).map (Quiver.Hom.op u) x))
    (cechPointStages_app c F f g n)

private def stageEval (n : ℕ) (h : J k n) : (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op n))) →+*
    (Int).obj (op (overObject c F f)) :=
  (overLeg c F f n).comp ((Γₓ).map (levelPoint c F f k n h).op).hom

private def stageValues (n : ℕ) : (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op n))) →+*
    LocallyConstant (Fin k → Γ) ((Int).obj (op (overObject c F f))) where
  toFun x := ⟨fun g => stageEval c F f k n (finiteTuple c k n g) x,
    ((IsLocallyConstant.iff_continuous _).mpr (finiteTuple_continuous c k n)).comp
      fun h => stageEval c F f k n h x⟩
  map_one' := LocallyConstant.ext fun _ => map_one (stageEval c F f k n _)
  map_mul' _ _ := LocallyConstant.ext fun _ => map_mul (stageEval c F f k n _) _ _
  map_zero' := LocallyConstant.ext fun _ => map_zero (stageEval c F f k n _)
  map_add' _ _ := LocallyConstant.ext fun _ => map_add (stageEval c F f k n _) _ _

private theorem stageValues_val (n : ℕ) (x : (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op n))))
    (g : Fin k → Γ) : stageValues c F f k n x g =
      overLeg c F f n ((Γₓ).map (levelPoint c F f k n (finiteTuple c k n g)).op x) := by rfl

private theorem stageValues_apply (n : ℕ) (x : (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op n))))
    (g : Fin k → Γ) : stageValues c F f k n x g =
      (Int).map (cechPoint c F f g).op (cechLeg c F f k n x) :=
  (stageValues_val c F f k n x g).trans (cechLeg_point c F f g n x).symm

private theorem stageValues_step {m n : ℕ} (a : m ⟶ n)
    (x : (Γₓ).obj (op ((overPowers c F f k).W.F.obj (op m)))) :
    stageValues c F f k n ((Γₓ).map ((overPowers c F f k).W.F.map a.op).op x) =
      stageValues c F f k m x := LocallyConstant.ext fun g => by
  rw [stageValues_apply, stageValues_apply]
  exact congrArg ((Int).map (cechPoint c F f g).op) (ConcreteCategory.congr_hom
    (sectionLeg_step (S := Dₓ) (Y := cechObject c F f k) (overPowers c F f k).W Γₓ a) x)

private theorem stageValues_injective (n : ℕ) : Function.Injective (stageValues c F f k n) :=
  fun x y h => (levelPoint_bijective c F f k n).injective (funext fun a => by
    obtain ⟨g, rfl⟩ := finiteTuple_surjective c k n a
    exact overLeg_injective c F f n ((stageValues_val c F f k n x g).symm.trans
      ((DFunLike.congr_fun h g).trans (stageValues_val c F f k n y g))))

private theorem stageValues_exhaust
    (φ : LocallyConstant (Fin k → Γ) ((Int).obj (op (overObject c F f)))) :
    ∃ n x, stageValues c F f k n x = φ := by
  have := compactGroup c F.d
  obtain ⟨m, hm⟩ := tuples_bounded c φ
  choose l y hy using overLeg_surjective c F f
  obtain ⟨n, hn⟩ := (φ.range_finite.image l).bddAbove
  let N := max m n
  let r := Function.surjInv (finiteTuple_surjective c (d := F.d) k N)
  have hl (g) : l (φ g) ≤ N := (hn ⟨_, ⟨g, rfl⟩, rfl⟩).trans (le_max_right m n)
  obtain ⟨x, hx⟩ := (levelPoint_bijective c F f k N).surjective fun a =>
    (Γₓ).map ((overTower c F f).map (homOfLE (hl (r a))).op).op (y (φ (r a)))
  refine ⟨N, x, LocallyConstant.ext fun g => ?_⟩
  refine (stageValues_val c F f k N x g).trans ?_
  refine (congrArg (overLeg c F f N) (congrFun hx (finiteTuple c k N g))).trans ?_
  refine (overLeg_step c F f (homOfLE (hl _)) _).trans ((hy _).trans ?_)
  exact hm _ _ (finiteTuple_refines c (le_max_left m n) _ _
    (Function.surjInv_eq (finiteTuple_surjective c k N) _))

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS §5 and Proposition 9.14. The integral presheaf,
before completion, on the Čech power with `k + 1` factors of the localized tower at an arbitrary `f`
is the ring of locally constant functions on the `k`-tuples of elements of the Kummer group with
values in the integral sections on the localized tower. -/
def cechIntegral : (Int).obj (op (cechObject c F f k)) ≃+*
    LocallyConstant (Fin k → Γ) ((Int).obj (op (overObject c F f))) :=
  unionSections (S := Dₓ) (Y := cechObject c F f k) (overPowers c F f k).W Γₓ (stageValues c F f k)
    (stageValues_step c F f k) (stageValues_injective c F f k) (stageValues_exhaust c F f k)

/-- The function of a section `x` takes the tuple `g` to the pullback of `x` along the map
`cechPoint c F f g`. -/
theorem cechIntegral_apply (x : (Int).obj (op (cechObject c F f k))) (g : Fin k → Γ) :
    cechIntegral c F f k x g = (Int).map (cechPoint c F f g).op x := by
  have h (n) (y) : cechIntegral c F f k (cechLeg c F f k n y) = stageValues c F f k n y :=
    unionSections_leg (S := Dₓ) (Y := cechObject c F f k) (overPowers c F f k).W Γₓ
      (stageValues c F f k) (stageValues_step c F f k) (stageValues_injective c F f k)
        (stageValues_exhaust c F f k) n y
  obtain ⟨n, y, e⟩ := stageValues_exhaust c F f k (cechIntegral c F f k x)
  obtain rfl : cechLeg c F f k n y = x := (cechIntegral c F f k).injective ((h n y).trans e)
  rw [h, stageValues_apply]

end Points

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
