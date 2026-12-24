module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Levels

/-!
# Actions and the generic Kummer torsor

The finite torsor square is obtained by inverting p in the integral
pushout. The limit action is jointly continuous for the adic topology.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Action

variable {D A R B G V : Type} [CommRing D] [CommRing A] [CommRing R] [CommRing B]
  [Group G] [CommRing V] [Algebra V R]
  {p : ℕ} {f : D →+* A} {g : D →+* R} {l : A →+* B} {r : R →+* B}
  [IsAdicComplete (span {(p : B)}) B]

namespace Square

private def twistMap (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) (t : G) : B →+* B :=
  s.desc l (r.comp (ρ t).toRingEquiv.toRingHom) (fun x => (s.comm x).trans
    (congrArg r (h t x).symm))

private theorem twistMap_left (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) (t : G) (x : A) :
    s.twistMap ρ h t (l x) = l x := s.left _ _ _ _

private theorem twistMap_right (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) (t : G) (x : R) :
    s.twistMap ρ h t (r x) = r (ρ t x) := s.right _ _ _ _

private theorem twistMap_one (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) :
    s.twistMap ρ h 1 = RingHom.id B := by
  apply s.ext (s.twistMap_left ρ h 1)
  intro x
  rw [twistMap_right, map_one]
  rfl

private theorem twistMap_mul (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) (t u : G) :
    s.twistMap ρ h (t*u) = (s.twistMap ρ h t).comp (s.twistMap ρ h u) := by
  apply s.ext
  · intro x
    rw [RingHom.comp_apply, twistMap_left, twistMap_left, twistMap_left]
  · intro x
    rw [RingHom.comp_apply, twistMap_right, twistMap_right, twistMap_right, map_mul]
    rfl

/-- Transport the action on one tensor factor, fixing the other factor. -/
def induced (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) : G →* (B ≃ₐ[ℤ] B) where
  toFun t := (RingEquiv.ofRingHom (s.twistMap ρ h t) (s.twistMap ρ h t⁻¹)
    (by rw [← twistMap_mul, mul_inv_cancel, twistMap_one])
    (by rw [← twistMap_mul, inv_mul_cancel, twistMap_one])).toIntAlgEquiv
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (s.twistMap_one ρ h) x
  map_mul' t u := AlgEquiv.ext fun x => DFunLike.congr_fun (s.twistMap_mul ρ h t u) x

theorem induced_left (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) (t : G) (x : A) :
    s.induced ρ h t (l x) = l x := s.twistMap_left ρ h t x

theorem induced_right (s : Square p f g l r) (ρ : G →* (R ≃ₐ[V] R))
    (h : ∀ t x, ρ t (g x) = g x) (t : G) (x : R) :
    s.induced ρ h t (r x) = r (ρ t x) := s.twistMap_right ρ h t x

end Square

end Action

section Generic

variable {D A R B : Type} [CommRing D] [CommRing A] [CommRing R] [CommRing B]
  {f : D →+* A} {g : D →+* R} {l : A →+* B} {r : R →+* B}
  (p : ℕ)

local notation "L" X:max => GenericRing p X
local notation "ι" X:max => algebraMap X (L X)

private theorem generic_ext {T : Type} [CommRing T] {u v : L A →+* T}
    (h : ∀ a, u ((ι A) a) = v ((ι A) a)) : u = v :=
  IsLocalization.ringHom_ext (.powers (p : A)) (RingHom.ext h)

theorem Square.generic (s : Square 0 f g l r) : Square 0 (localMap p (L D) (L A) f) (localMap p (L D) (L R) g)
    (localMap p (L A) (L B) l) (localMap p (L R) (L B) r) := by
  constructor
  · intro x
    have h : (localMap p (L A) (L B) l).comp (localMap p (L D) (L A) f) =
        (localMap p (L R) (L B) r).comp (localMap p (L D) (L R) g) := by
      apply generic_ext p
      intro a
      simp only [RingHom.comp_apply, localMap_apply, s.comm]
    exact DFunLike.congr_fun h x
  · intro T _ _ u v h
    obtain ⟨w, hw, hw'⟩ := s.lift (u.comp (ι A)) (v.comp (ι R))
      (fun x => by simpa only [RingHom.comp_apply, localMap_apply] using h ((ι D) x))
    have hp : IsUnit (w (p : B)) := by
      rw [map_natCast, ← map_natCast u, ← map_natCast (ι A)]
      exact (IsLocalization.Away.algebraMap_isUnit (p : A)).map u
    let z : L B →+* T := IsLocalization.Away.lift (p : B) hp
    have hz (b) : z ((ι B) b) = w b := IsLocalization.Away.lift_eq _ _ _
    refine ⟨z, fun a => DFunLike.congr_fun (show z.comp (localMap p (L A) (L B) l) = u from
      generic_ext p ?_) a, fun b => DFunLike.congr_fun
      (show z.comp (localMap p (L R) (L B) r) = v from generic_ext p ?_) b⟩
    · intro a
      rw [RingHom.comp_apply, localMap_apply, hz, hw, RingHom.comp_apply]
    · intro b
      rw [RingHom.comp_apply, localMap_apply, hz, hw', RingHom.comp_apply]
  · intro T _ _ u v hu hv
    apply generic_ext p
    have e : u.comp (ι B) = v.comp (ι B) :=
      s.ext (fun a => by simpa only [RingHom.comp_apply, localMap_apply] using hu ((ι A) a))
        (fun b => by simpa only [RingHom.comp_apply, localMap_apply] using hv ((ι R) b))
    exact DFunLike.congr_fun e

variable {G V : Type} [Group G] [Finite G] [CommRing V] [Algebra V R]
  (ρ : G →* (R ≃ₐ[V] R)) (σ : G →* (B ≃ₐ[ℤ] B))

private theorem away_equivariant (he : ∀ t a, σ t (r a) = r (ρ t a)) :
    letI := awayAction p (L R) ρ
    letI := awayAction p (L B) σ
    ∀ (t : G) (a : L R), t • localMap p (L R) (L B) r a = localMap p (L R) (L B) r (t • a) := by
  let := awayAction p (L R) ρ
  let := awayAction p (L B) σ
  intro t a
  let i := localMap p (L R) (L B) r
  have h : (MulSemiringAction.toRingHom G (L B) t).comp i =
      i.comp (MulSemiringAction.toRingHom G (L R) t) := by
    apply generic_ext p
    intro z
    change t • localMap p (L R) (L B) r ((ι R) z) =
      localMap p (L R) (L B) r (t • (ι R) z)
    rw [localMap_apply, awayAction_apply p (L B) σ, awayAction_apply p (L R) ρ,
      localMap_apply, he]
  exact DFunLike.congr_fun h a

open TauCeti.Algebra in
theorem Square.torsor (s : Square 0 f g l r)
    (hρ : ∀ t x, ρ t (g x) = g x) (hσ : ∀ t x, σ t (l x) = l x)
    (he : ∀ t a, σ t (r a) = r (ρ t a))
    (ht : letI := awayAlgebra p (L D) (L R) g
          letI := awayAction p (L R) ρ
          letI := awayComm p (L D) (L R) g ρ hρ
          IsFiniteEtaleTorsor G (L D) (L R)) :
    letI := awayAlgebra p (L A) (L B) l
    letI := awayAction p (L B) σ
    letI := awayComm p (L A) (L B) l σ hσ
    IsFiniteEtaleTorsor G (L A) (L B) := by
  let := awayAlgebra p (L D) (L R) g
  let := awayAction p (L R) ρ
  let := awayComm p (L D) (L R) g ρ hρ
  let := awayAlgebra p (L A) (L B) l
  let := awayAction p (L B) σ
  let := awayComm p (L A) (L B) l σ hσ
  let := awayAlgebra p (L D) (L A) f
  let := awayAlgebra p (L R) (L B) r
  let := Algebra.restrictScalars (L D) (L A) (L B)
  have : IsScalarTower (L D) (L A) (L B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (L D) (L R) (L B) := IsScalarTower.of_algebraMap_eq (s.generic p).comm
  have : Algebra.IsPushout (L D) (L A) (L R) (L B) :=
    Square.isPushout (L D) (L A) (L R) (s.generic p)
  have : IsFiniteEtaleTorsor G (L D) (L R) := ht
  exact IsFiniteEtaleTorsor.of_isPushout (A := L D) (B := L R) (away_equivariant p ρ σ he)

end Generic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "B" => Torus(q, O, lattice q d)
local notation "S" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)

local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)
local notation "Γ" => gamma q d O

def atStage (n : ℕ) : μ n →* (S n ≃ₐ[ℤ] S n) :=
  (stageSquare c d g n).induced (finiteAction q n) (fixes_base q d n)

theorem atStage_base (n : ℕ) (t : μ n) (x : S 0) :
    atStage c d g n t (step c d g (Nat.zero_le n) x) = step c d g (Nat.zero_le n) x :=
  (stageSquare c d g n).induced_left (finiteAction q n) (fixes_base q d n) t x

theorem atStage_toric (n : ℕ) (t : μ n) (x : A n) :
    atStage c d g n t (toric q _ _ x) = toric q _ _ (finiteAction q n t x) :=
  (stageSquare c d g n).induced_right (finiteAction q n) (fixes_base q d n) t x

/-- Paper: BS Theorem 17.2, p. 118. The finite étale torsor on generic rings. -/
theorem genericTorsor (n : ℕ) :
    letI : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    letI := awayAlgebra q (GenericRing q (S 0)) (GenericRing q (S n))
      (step c d g (Nat.zero_le n))
    letI := awayAction q (GenericRing q (S n)) (atStage c d g n)
    letI := awayComm q (GenericRing q (S 0)) (GenericRing q (S n))
      (step c d g (Nat.zero_le n)) (atStage c d g n) (atStage_base c d g n)
    TauCeti.Algebra.IsFiniteEtaleTorsor (μ n) (GenericRing q (S 0)) (GenericRing q (S n)) := by
  let : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (finiteSquare c d g n).torsor q (finiteAction q n) (atStage c d g n)
    (fixes_base q d n) (atStage_base c d g n) (atStage_toric c d g n) (cycloTorsor c d n)

private theorem fixes_zero (t : Γ) (x : A 0) :
    action q t (toLimit q d O 0 x) = toLimit q d O 0 x := by
  rw [action_toLimit]
  have h := fixes_base q d 0 (t.val 0) x
  rw [transition_id] at h
  rw [h]

/-- The product of Tate modules acts by ring automorphisms. -/
def onLimit : Γ →* (U ≃ₐ[ℤ] U) :=
  (limitSquare c d g).induced (action q) (fixes_zero c d)

theorem onLimit_base (t : Γ) (x : S 0) :
    onLimit c d g t (intoLimit c d g 0 x) = intoLimit c d g 0 x :=
  (limitSquare c d g).induced_left (action q) (fixes_zero c d) t x

theorem onLimit_toric (t : Γ) (x : B) :
    onLimit c d g t (toric q _ _ x) = toric q _ _ (action q t x) :=
  (limitSquare c d g).induced_right (action q) (fixes_zero c d) t x

theorem onLimit_functions (t : Γ) (x : R) :
    onLimit c d g t (functions q _ _ x) = functions q _ _ x := by
  rw [← intoLimit_functions c d g 0, onLimit_base]

theorem onLimit_stage (t : Γ) (n : ℕ) (x : S n) :
    onLimit c d g t (intoLimit c d g n x) =
      intoLimit c d g n (atStage c d g n (t.val n) x) := by
  have h : (onLimit c d g t).toAlgHom.toRingHom.comp (intoLimit c d g n) =
      (intoLimit c d g n).comp (atStage c d g n (t.val n)).toAlgHom.toRingHom := by
    apply (stageSquare c d g n).ext
    · intro a
      change onLimit c d g t ((intoLimit c d g n).comp (step c d g (Nat.zero_le n)) a) =
        intoLimit c d g n (atStage c d g n _ (step c d g _ a))
      rw [atStage_base, ← RingHom.comp_apply, intoLimit_step, onLimit_base]
    · intro a
      change onLimit c d g t (intoLimit c d g n (toric q _ _ a)) =
        intoLimit c d g n (atStage c d g n _ (toric q _ _ a))
      rw [intoLimit_toric, onLimit_toric, action_toLimit, atStage_toric, intoLimit_toric]
  exact DFunLike.congr_fun h x

section Continuity

open Filter Topology

private theorem toric_orbit (a : B) (t : Γ) (k : ℕ) :
    ∀ᶠ v in 𝓝 t, (q : B) ^ k ∣ action q v a - action q t a := by
  let := (span {(q : B)}).adicTopology
  have had : IsAdic (span {(q : B)}) := rfl
  have hc : Continuous (fun v : Γ => action q v a) :=
    (cycloContinuous c d).comp (continuous_id.prodMk continuous_const)
  have h := (hc.tendsto t).eventually
    ((had.hasBasis_nhds (action q t a)).eventually_iff.mpr ⟨k, trivial, fun _ h => h⟩)
  filter_upwards [h] with v hv
  obtain ⟨z,hz,he⟩ := hv
  change action q t a + z = action q v a at he
  rw [← he, add_sub_cancel_left]
  rwa [SetLike.mem_coe, span_singleton_pow, mem_span_singleton] at hz

private theorem orbit (t : Γ) (k : ℕ) (x : U) :
    ∀ᶠ v in 𝓝 t, (q : U) ^ k ∣ onLimit c d g v x - onLimit c d g t x := by
  induction x using chart_induction q (limitMap c d) g k with
  | add x y hx hy =>
    filter_upwards [hx, hy] with v hv hw
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hv hw
  | mul a r =>
    filter_upwards [toric_orbit c d a t k] with v hv
    rw [map_mul, map_mul, onLimit_toric, onLimit_toric, onLimit_functions, onLimit_functions,
      ← sub_mul, ← map_sub]
    exact dvd_mul_of_dvd_left (by
      simpa only [map_pow, map_natCast] using map_dvd (toric q (limitMap c d) g) hv) _
  | close x y h hy =>
    filter_upwards [hy] with v hv
    have h' (u : Γ) : (q : U) ^ k ∣ onLimit c d g u x - onLimit c d g u y := by
      simpa only [map_pow, map_natCast, map_sub] using map_dvd (onLimit c d g u) h
    have e := dvd_sub (dvd_add (h' v) hv) (h' t)
    rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at e

/-- Joint continuity in the inverse limit group and the completed algebra. -/
theorem continuousLimit :
    letI := (span {(q : U)}).adicTopology
    Continuous (fun z : Γ × U => onLimit c d g z.1 z.2) := by
  let := (span {(q : U)}).adicTopology
  have had : IsAdic (span {(q : U)}) := rfl
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  apply (had.hasBasis_nhds _).tendsto_right_iff.mpr
  intro k _
  have ht := (continuous_fst.tendsto (t,x)).eventually (orbit c d g t k x)
  have hx := (continuous_snd.tendsto (t,x)).eventually
    ((had.hasBasis_nhds x).eventually_iff.mpr ⟨k, trivial, fun _ h => h⟩)
  filter_upwards [ht,hx] with z hz hu
  obtain ⟨y,hy,he⟩ := hu
  change x + y = z.2 at he
  refine ⟨onLimit c d g z.1 z.2 - onLimit c d g t x, ?_, add_sub_cancel _ _⟩
  rw [SetLike.mem_coe, span_singleton_pow, mem_span_singleton] at hy ⊢
  rw [← he, map_add, add_sub_right_comm]
  exact dvd_add hz (by simpa only [map_pow, map_natCast] using map_dvd (onLimit c d g z.1) hy)

end Continuity

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
