module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Continuous

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Cech
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Integral

/-!
# Integral Kummer cochains at finite levels

Paper: Complete I.3.5.3.1, p. 102, via BMS §§5, 9.
We use the finite Galois map in vertex coordinates, normalizing in the
generic algebra. The diagonal sequence suffices for both finite parameters
and finite values of a locally constant function.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Union

variable {R : Type} [CommRing R] (L : ℕ → Subring R)

/-- Increasing subrings with their specified inclusions. -/
@[expose] def subringSequence (h : Monotone L) : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (L n)
  map f := CommRingCat.ofHom (Subring.inclusion (h (leOfHom f)))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => Subtype.ext rfl)

private def seqCocone (h : Monotone L) : Cocone (subringSequence L h) where
  pt := CommRingCat.of R
  ι := { app := fun n => CommRingCat.ofHom (L n).subtype
         naturality := fun _ _ _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl) }

private def seqColimit (h : Monotone L) (ex : ∀ x, ∃ n, x ∈ L n) :
    IsColimit (seqCocone L h) := by
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf
  · intro x
    obtain ⟨n, hx⟩ := ex x
    exact ⟨n, ⟨x, hx⟩, rfl⟩
  · intro i j x y h
    exact ⟨max i j, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), Subtype.ext h⟩

end Union

section Stages

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" => gamma q d O
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "W" => WittVector q (PreTilt B q)
local notation "H" k:max => (Fin k → G)
local notation "N" k:max => PComp(q, LocallyConstant (H k) ↥P)

local notation "K" n:max => Kn(q, c, b, U, n)
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)
local notation "J" k:max n:max => (Fin k → μ n)

/-- Intersection of the normalized union with the nth generic stage. -/
@[expose] def normalizedStage (n : ℕ) : Subring P :=
  (intoK c b U n).range.comap (P).val.toRingHom

theorem normalizedStage_mono : Monotone (normalizedStage c b U) := by
  rintro m n h x ⟨y, hy⟩
  exact ⟨transitionK c b U m n h y, (intoK_transition c b U h y).trans hy⟩

/-- Explicit form of the diagram of integral subrings. -/
@[expose] def normalizedDiagram : ℕ ⥤ CommRingCat.{0} :=
  subringSequence _ (normalizedStage_mono c b U)

/-- Identification of the colimit using the actual inclusions into the integral closure. -/
def normalizedColimitIso : colimit (normalizedDiagram c b U) ≅ CommRingCat.of P :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (seqColimit _ (normalizedStage_mono c b U) (fun x => exists_stage c b U x.val))

local instance nonzeroKummerPower (n : ℕ) : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- Projection of a tuple of compatible systems to a finite tuple. -/
@[expose] def finiteTuple (k n : ℕ) (g : H k) : J k n := fun i => (g i).val n

theorem finiteTuple_surjective (k n : ℕ) : Function.Surjective (finiteTuple c (d := d) k n) := by
  have hs (g : μ n) : ∃ t : G, t.val n = g := by
    have h (i : Fin d) : ∃ a : ℕ, root c.ε c.roots.1 n ^ a = g i := by
      obtain ⟨a, _, ha⟩ := (primitive c n).eq_pow_of_pow_eq_one
        ((mem_rootsOfUnity' _ _).mp (g i).property)
      refine ⟨a, Subtype.ext (Units.ext ?_)⟩
      rwa [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    choose a ha using h
    refine ⟨∏ i, direction c d i ^ a i, ?_⟩
    funext j
    let ev : G →* rootsOfUnity (q ^ n) O :=
      { toFun := fun t => t.val n j
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    change ev _ = _
    rw [map_prod, Finset.prod_eq_single j]
    · rw [map_pow, show ev (direction c d j) = _ from direction_apply c d j j n,
        ite_eq_left rfl, ha]
    · intro i _ hi
      rw [map_pow, show ev (direction c d i) = _ from direction_apply c d i j n,
        ite_eq_right (Ne.symm hi), one_pow]
    · simp
  intro g
  choose t ht using fun i => hs (g i)
  exact ⟨t, funext ht⟩

theorem finiteTuple_continuous (k n : ℕ) : Continuous (finiteTuple c (d := d) k n) :=
  continuous_pi fun i => (continuous_apply n).comp
    (continuous_subtypeVal.comp (continuous_apply i))

theorem finiteTuple_refines {k m n : ℕ} (h : m ≤ n) (g t : H k)
    (e : finiteTuple c (d := d) k n g = finiteTuple c (d := d) k n t) :
    finiteTuple c (d := d) k m g = finiteTuple c (d := d) k m t := by
  induction h with
  | refl => exact e
  | @step n _ ih =>
    apply ih
    funext i j
    apply Subtype.ext
    exact ((g i).property n j).symm.trans
      ((congrArg (fun x : rootsOfUnity (q ^ (n+1)) O => x.val ^ q)
        (congrFun (congrFun e i) j)).trans ((t i).property n j))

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
    obtain ⟨x,y,e,r⟩ := h n
    exact ⟨(x,y),e,r⟩
  obtain ⟨⟨x,y⟩,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
    (fun n z h => ⟨hr n _ _ h.1, h.2⟩) hd (closed 0).isCompact closed
  have hz := Set.mem_iInter.mp hx
  exact (hz 0).2 (congrArg f (he x y fun n => (hz n).1))

/-- Pull a finite table of normalized values back to the full group. -/
def tableMap (k n : ℕ) :
    (J k n → ↥(normalizedStage c b U n)) →+* LocallyConstant (H k) ↥P where
  toFun f :=
    ⟨fun g => (f (finiteTuple c k n g)).val,
      ((IsLocallyConstant.iff_continuous _).mpr (finiteTuple_continuous c k n)).comp
        (fun z => (f z).val)⟩
  map_one' := LocallyConstant.ext fun _ => rfl
  map_mul' _ _ := LocallyConstant.ext fun _ => rfl
  map_zero' := LocallyConstant.ext fun _ => rfl
  map_add' _ _ := LocallyConstant.ext fun _ => rfl

theorem tableMap_apply {k n : ℕ} (f : J k n → ↥(normalizedStage c b U n)) (g : H k) :
    tableMap c b U k n f g = (f (finiteTuple c k n g)).val := by rfl

theorem tableMap_injective (k n : ℕ) : Function.Injective (tableMap c b U k n) := by
  intro f g e
  funext y
  obtain ⟨x, rfl⟩ := finiteTuple_surjective c k n y
  exact Subtype.ext (DFunLike.congr_fun e x)

theorem tableMap_range (k n : ℕ) (f : LocallyConstant (H k) ↥P) :
    f ∈ (tableMap c b U k n).range ↔
      (∀ x y, finiteTuple c k n x = finiteTuple c k n y → f x = f y) ∧
      (∀ x, f x ∈ normalizedStage c b U n) := by
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨fun x y e => ?_, fun x => (t _).property⟩
    rw [tableMap_apply, tableMap_apply, e]
  · rintro ⟨h, hf⟩
    let z := Function.surjInv (finiteTuple_surjective c (d := d) k n)
    refine ⟨fun i => ⟨f (z i), hf _⟩, LocallyConstant.ext fun x => ?_⟩
    exact h _ _ (Function.surjInv_eq (finiteTuple_surjective c k n) _)

theorem tableMap_mono (k : ℕ) : Monotone (fun n => (tableMap c b U k n).range) := by
  intro m n h f hf
  obtain ⟨h₁,h₂⟩ := (tableMap_range c b U k m f).mp hf
  exact (tableMap_range c b U k n f).mpr
    ⟨fun x y e => h₁ _ _ (finiteTuple_refines c h x y e), fun x =>
      normalizedStage_mono c b U h (h₂ x)⟩

/-- A single level suffices both for the finite values and for the
partition on which the function is constant. -/
theorem exists_table (k : ℕ) (f : LocallyConstant (H k) ↥P) :
    ∃ n, f ∈ (tableMap c b U k n).range := by
  have := compactGroup c d
  obtain ⟨m, hm⟩ := boundedLevel (fun n => finiteTuple c (d := d) k n)
    (finiteTuple_continuous c k) (fun n => finiteTuple_refines c n.le_succ)
    (fun x y e => funext fun i => Subtype.ext (funext fun n => congrFun (e n) i)) f
  choose l hl using fun x : P => show ∃ n, x ∈ normalizedStage c b U n from
    exists_stage c b U x.val
  obtain ⟨n, hn⟩ := (f.range_finite.image l).bddAbove
  refine ⟨max m n, (tableMap_range c b U _ _ f).mpr ⟨fun x y e => ?_, fun x => ?_⟩⟩
  · exact hm _ _ (finiteTuple_refines c (le_max_left m n) x y e)
  · exact normalizedStage_mono c b U (le_trans (hn ⟨_, ⟨x,rfl⟩,rfl⟩) (le_max_right m n)) (hl _)

/-- The normalized finite tables with the actual joint transition of
values and parameters, realized as subrings. -/
@[expose] def tableDiagram (k : ℕ) : ℕ ⥤ CommRingCat.{0} :=
  subringSequence _ (tableMap_mono c b U k)

/-- Integral table colimit in all degrees. -/
def tableColimitIso (k : ℕ) :
    colimit (tableDiagram c b U k) ≅ CommRingCat.of (LocallyConstant (H k) ↥P) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (seqColimit _ (tableMap_mono c b U k) (exists_table c b U k))

open scoped TensorProduct

local instance cechAlgebra (n : ℕ) : Algebra (GenericRing q A) (K n) :=
  awayAlgebra q (GenericRing q A) (K n) (base c b U n)

local notation "R" => GenericRing q A
local notation "Cₙ" k:max n:max => (⨂[R] _ : Fin (k+1), K n)

/-- Integral functions in the finite generic Čech ring. The criterion
is imposed in every factor of the split algebra. -/
def integralTensor (k n : ℕ) : Subring (Cₙ k n) :=
  ⨅ g : J k n, (P).toSubring.comap ((intoK c b U n).comp
    ((Pi.evalRingHom _ g).comp (finiteCech c b U n k).toRingEquiv.toRingHom))

theorem mem_integralTensor {k n : ℕ} (x : Cₙ k n) :
    x ∈ integralTensor c b U k n ↔ ∀ g, IsIntegral A
      (intoK c b U n (finiteCech c b U n k x g)) := by
  exact Subring.mem_iInf (x := x) (S := fun g : J k n => (P).toSubring.comap
    ((intoK c b U n).comp ((Pi.evalRingHom _ g).comp
      (finiteCech c b U n k).toRingEquiv.toRingHom)))

private def splitTable (k n : ℕ) :
    ↥(integralTensor c b U k n) →+* (J k n → ↥(normalizedStage c b U n)) where
  toFun x g := ⟨⟨_, (mem_integralTensor c b U x.val).mp x.property g⟩,
    finiteCech c b U n k x.val g, rfl⟩
  map_one' := by
    ext g
    change intoK c b U n (finiteCech c b U n k 1 g) = 1
    rw [map_one, Pi.one_apply, map_one]
  map_mul' x y := by
    ext g
    change intoK c b U n (finiteCech c b U n k (x.val * y.val) g) =
      intoK c b U n (finiteCech c b U n k x.val g) * intoK c b U n (finiteCech c b U n k y.val g)
    rw [map_mul, Pi.mul_apply, map_mul]
  map_zero' := by
    ext g
    change intoK c b U n (finiteCech c b U n k 0 g) = 0
    rw [map_zero, Pi.zero_apply, map_zero]
  map_add' x y := by
    ext g
    change intoK c b U n (finiteCech c b U n k (x.val + y.val) g) =
      intoK c b U n (finiteCech c b U n k x.val g) + intoK c b U n (finiteCech c b U n k y.val g)
    rw [map_add, Pi.add_apply, map_add]

/-- Restriction of the finite Galois equivalence to the integral subrings. -/
def finiteCechIntegral (k n : ℕ) :
    ↥(integralTensor c b U k n) ≃+* (J k n → ↥(normalizedStage c b U n)) := by
  apply RingEquiv.ofBijective (splitTable c b U k n)
  constructor
  · intro x y h
    apply Subtype.ext
    apply (finiteCech c b U n k).injective
    funext g
    apply intoK_injective c b U n
    exact congrArg (fun z : normalizedStage c b U n => z.val.val) (congrFun h g)
  · intro y
    choose f hf using fun g => show ∃ z, intoK c b U n z = (y g).val.val from (y g).property
    obtain ⟨x, rfl⟩ := (finiteCech c b U n k).surjective f
    have hx := (mem_integralTensor c b U x).mpr (fun g => (hf g).symm ▸ (y g).val.property)
    exact ⟨⟨x, hx⟩, funext fun g => Subtype.ext (Subtype.ext (hf g))⟩

theorem finiteCechIntegral_apply (k n : ℕ) (x : integralTensor c b U k n) (g : J k n) :
    (finiteCechIntegral c b U k n x g).val.val =
      intoK c b U n (finiteCech c b U n k x.val g) := by rfl

/-- Each stage of the table diagram is the integral subring of the
corresponding finite generic Čech algebra under the torsor splitting. -/
def tensorStageIso (k n : ℕ) : CommRingCat.of (integralTensor c b U k n) ≅
    (tableDiagram c b U k).obj n :=
  ((finiteCechIntegral c b U k n).trans
    (RingEquiv.ofBijective (tableMap c b U k n).rangeRestrict
      ⟨fun _ _ h => tableMap_injective c b U k n (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩)).toCommRingCatIso

end Stages

end Masullo.Foundations.PrismaticSite.AOmega
