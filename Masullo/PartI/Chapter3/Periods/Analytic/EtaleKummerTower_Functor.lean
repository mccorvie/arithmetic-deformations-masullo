module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Action

/-!
# Change of framed algebra and principal restriction

The comparison is made for an arbitrary fixed map from the Laurent
ring into a torus level. It applies uniformly to all stages and the limit.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Functor

variable {D A R R' R'' : Type} [CommRing D] [CommRing A] [CommRing R]
  [CommRing R'] [CommRing R''] (p : ℕ) (f : D →+* A)
  {g : D →+* R} {g' : D →+* R'} {g'' : D →+* R''}
  (v : R →+* R')

/-- Apply a coordinate-preserving morphism to the framed factor. -/
def mapChart (h : v.comp g = g') : ChartRing p f g →+* ChartRing p f g' :=
  change (RingHom.id A) v p (fun _ => rfl) (DFunLike.congr_fun h)

theorem mapChart_toric (h : v.comp g = g') (a : A) :
    mapChart p f v h (toric p f g a) = toric p f g' a :=
  change_toric (p := p) (f := f) (f' := f) (g := g) (g' := g') (RingHom.id A) v (fun _ => rfl) (DFunLike.congr_fun h) a

theorem mapChart_functions (h : v.comp g = g') (a : R) :
    mapChart p f v h (functions p f g a) = functions p f g' (v a) :=
  change_functions (p := p) (f := f) (f' := f) (g := g) (g' := g') (RingHom.id A) v (fun _ => rfl) (DFunLike.congr_fun h) a

theorem mapChart_id (g : D →+* R) :
    mapChart p f (RingHom.id R) (g := g) (g' := g) rfl = RingHom.id _ :=
  (chart p f g).ext (mapChart_toric p f _ rfl) (mapChart_functions p f _ rfl)

theorem mapChart_comp (w : R' →+* R'') (h : v.comp g = g') (k : w.comp g' = g'') :
    (mapChart p f w k).comp (mapChart p f v h) =
      mapChart p f (w.comp v) (g := g) (g' := g'') (by rw [RingHom.comp_assoc, h, k]) := by
  apply (chart p f g).ext
  · intro a
    simp only [RingHom.comp_apply, mapChart_toric]
  · intro a
    simp only [RingHom.comp_apply, mapChart_functions]

/-- Base change in the framed factor is a completed pushout. -/
theorem mapChart_square (h : v.comp g = g') :
    Square p v (functions p f g) (functions p f g') (mapChart p f v h) :=
  (chart p f g).flip.cancel (i := v) (a := functions p f g') (b := toric p f g')
    (by rw [h]; exact (chart p f g').flip) (mapChart_functions p f v h) (mapChart_toric p f v h)

end Functor

section Localization

variable {A R : Type} [CommRing A] [CommRing R] (p : ℕ) (u : R →+* A) (z : R)
local notation "L" => Localization.Away (u z)
local notation "D" => Localization.Away z
local notation "i" => algebraMap A L

private def awayMap : D →+* L :=
  IsLocalization.Away.lift z (g := (i).comp u) (IsLocalization.Away.algebraMap_isUnit (u z))

private theorem awayMap_apply (x : R) :
    awayMap u z (algebraMap R D x) = (i) (u x) := IsLocalization.Away.lift_eq _ _ _

private theorem awaySquare : Square p (algebraMap R D) u (awayMap u z) i where
  comm := awayMap_apply u z
  lift := by
    intro T _ _ a b h
    have hb : IsUnit (b (u z)) := (h z) ▸ (IsLocalization.Away.algebraMap_isUnit z).map a
    let w : L →+* T := IsLocalization.Away.lift (u z) hb
    have hw (x) : w ((i) x) = b x := IsLocalization.Away.lift_eq _ _ _
    refine ⟨w, ?_, hw⟩
    suffices w.comp (awayMap u z) = a from DFunLike.congr_fun this
    apply IsLocalization.ringHom_ext (.powers z)
    exact RingHom.ext fun x => by simp only [RingHom.comp_apply, awayMap_apply, hw, h]
  ext _ hv := IsLocalization.ringHom_ext (.powers (u z)) (RingHom.ext hv)

end Localization

section Restrict

variable {D A R : Type} [CommRing D] [CommRing A] [CommRing R]
  (p : ℕ) (f : D →+* A) (g : D →+* R) (z : R)

local notation "V" => ChartRing p f g
local notation "W" => Localization.Away (functions p f g z)
local notation "j" => algebraMap R (Localization.Away z)
local notation "gz" => RingHom.comp j g

/-- Principal restriction is completed localization at every stage and at infinity. -/
def restrictionEquiv : PComp(p, W) ≃+* ChartRing p f gz :=
  letI := complete p W
  (awaySquare p (functions p f g) z).completed.equiv
    (mapChart_square p f j (g := g) (g' := gz) rfl)

theorem restrictionEquiv_apply (x : V) :
    restrictionEquiv p f g z (algebraMap W _ (algebraMap V W x)) =
      mapChart p f j (g := g) (g' := gz) rfl x := by
  have := complete p W
  exact (awaySquare p (functions p f g) z).completed.equiv_right
    (mapChart_square p f j (g := g) (g' := gz) rfl) x

end Restrict

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "B" => Torus(q, O, lattice q d)
local notation "S" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)

variable {R' : Type} [CommRing R'] {g' : Laurent(d) →+* R'} (v : R →+* R')

theorem mapChart_step (h : v.comp g = g') {m n : ℕ} (i : m ≤ n) :
    (mapChart q (stageMap c d n) v h).comp (step c d g i) =
      (step c d g' i).comp (mapChart q (stageMap c d m) v h) := by
  apply (chart q _ _).ext
  · intro a
    simp only [RingHom.comp_apply, step_toric, mapChart_toric]
  · intro a
    simp only [RingHom.comp_apply, step_functions, mapChart_functions]

theorem mapChart_intoLimit (h : v.comp g = g') (n : ℕ) :
    (mapChart q (limitMap c d) v h).comp (intoLimit c d g n) =
      (intoLimit c d g' n).comp (mapChart q (stageMap c d n) v h) := by
  apply (chart q _ _).ext
  · intro a
    simp only [RingHom.comp_apply, intoLimit_toric, mapChart_toric]
  · intro a
    simp only [RingHom.comp_apply, intoLimit_functions, mapChart_functions]

theorem mapChart_action (h : v.comp g = g') (t : gamma q d O) :
    (mapChart q (limitMap c d) v h).comp (onLimit c d g t).toAlgHom.toRingHom =
      (onLimit c d g' t).toAlgHom.toRingHom.comp (mapChart q (limitMap c d) v h) := by
  apply (chart q _ _).ext
  · intro a
    change mapChart q (limitMap c d) v h (onLimit c d g t (toric q _ _ a)) =
      onLimit c d g' t (mapChart q (limitMap c d) v h (toric q _ _ a))
    rw [onLimit_toric, mapChart_toric, mapChart_toric, onLimit_toric]
  · intro a
    change mapChart q (limitMap c d) v h (onLimit c d g t (functions q _ _ a)) =
      onLimit c d g' t (mapChart q (limitMap c d) v h (functions q _ _ a))
    rw [onLimit_functions, mapChart_functions, onLimit_functions]

theorem mapChart_finiteAction (h : v.comp g = g') (n : ℕ)
    (t : Fin d → rootsOfUnity (q ^ n) O) :
    (mapChart q (stageMap c d n) v h).comp (atStage c d g n t).toAlgHom.toRingHom =
      (atStage c d g' n t).toAlgHom.toRingHom.comp (mapChart q (stageMap c d n) v h) := by
  apply (stageSquare c d g n).ext
  · intro a
    change mapChart q (stageMap c d n) v h (atStage c d g n t (step c d g _ a)) =
      atStage c d g' n t (mapChart q (stageMap c d n) v h (step c d g _ a))
    have e := DFunLike.congr_fun (mapChart_step c d g v h (Nat.zero_le n)) a
    simp only [RingHom.comp_apply] at e
    rw [atStage_base, e, atStage_base]
  · intro a
    change mapChart q (stageMap c d n) v h (atStage c d g n t (toric q _ _ a)) =
      atStage c d g' n t (mapChart q (stageMap c d n) v h (toric q _ _ a))
    rw [atStage_toric, mapChart_toric, mapChart_toric, atStage_toric]

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
