module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineLevels.Transitions
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineTower

/-!
ADIV v1, Theorem 5.3.1, pp. 30–31, equation (5.3.1).
Complete, Theorem II.3.8.2.1, p. 208, equations (II.3.8.2.2)–(II.3.8.2.3).

Compare the lifted direct extensions of global prismatic sections to the
finite small crystalline sites. The compatibility square is in D(S), with
both horizontal maps specified independently of the proposed comparisons.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)
attribute [local instance] HasDerivedCategory.standard products HasExt.standard

universe u

section Milnor

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasProductsOfShape ℕ D]
  {U V : ℕ → D} {L M : D}

-- Transport the triangle, including its first map. This also handles a
-- change of the isomorphisms from the strict quotients to the same levels.
private theorem transport_milnor
    (s : ∀ n, U (n+1) ⟶ U n) (t : ∀ n, V (n+1) ⟶ V n)
    (a : ∀ n, L ⟶ U n) (b : ∀ n, L ⟶ V n)
    (r : ∀ n, U n ≅ V n) (ha : ∀ n, a n ≫ (r n).hom = b n)
    (hr : ∀ n, s n ≫ (r n).hom = (r (n+1)).hom ≫ t n)
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap U s) δ ∈ distTriang D) :
    ∃ δ, Triangle.mk (Pi.lift b) (milnorMap V t) δ ∈ distTriang D := by
  obtain ⟨δ, hδ⟩ := h
  let R := Pi.mapIso r
  refine ⟨R.inv ≫ δ, isomorphic_distinguished _ hδ _
    (Iso.symm (Triangle.isoMk _ _ (Iso.refl L) R R ?_ ?_ ?_))⟩
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₁, R, Category.assoc, Pi.mapIso_hom_π, Pi.lift_comp_π_assoc,
      Iso.refl_hom, Pi.lift_comp_π, ha]
    exact (Category.id_comp _).symm
  · apply Pi.hom_ext
    intro n
    simp only [Triangle.mk_mor₂, R, Category.assoc, Pi.mapIso_hom_π, milnorMap_π,
      reassoc_of% milnorMap_π, Preadditive.comp_sub, Preadditive.sub_comp, Pi.mapIso_hom_π_assoc, hr]
  · simp only [Triangle.mk_mor₃, Iso.refl_hom, Iso.hom_inv_id_assoc]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem compare_milnor
    (s : ∀ n, U (n+1) ⟶ U n) (t : ∀ n, V (n+1) ⟶ V n)
    (a : ∀ n, L ⟶ U n) (b : ∀ n, M ⟶ V n)
    (r : ∀ n, U n ≅ V n)
    (hr : ∀ n, s n ≫ (r n).hom = (r (n+1)).hom ≫ t n)
    (h : ∃ δ, Triangle.mk (Pi.lift a) (milnorMap U s) δ ∈ distTriang D)
    (k : ∃ δ, Triangle.mk (Pi.lift b) (milnorMap V t) δ ∈ distTriang D) :
    ∃ e : L ≅ M, ∀ n, e.hom ≫ b n = a n ≫ (r n).hom := by
  obtain ⟨_, hδ⟩ := transport_milnor s t a (fun n => a n ≫ (r n).hom) r (fun _ => rfl) hr h
  obtain ⟨_, hε⟩ := k
  have hc := (Category.comp_id (milnorMap V t)).trans (Category.id_comp _).symm
  obtain ⟨u, hu, hv⟩ := complete_distinguished_triangle_morphism₁ _ _ hδ hε (𝟙 _) (𝟙 _) hc
  have : IsIso u := isIso₁_of_isIso₂₃ (Triangle.homMk _ _ u _ _ hu hc hv)
    hδ hε (Iso.refl _).isIso_hom (Iso.refl _).isIso_hom
  refine ⟨asIso u, fun n => ?_⟩
  have he := congrArg (· ≫ Pi.π V n) hu.symm
  simpa only [Triangle.mk_mor₁, Category.comp_id, Category.assoc, Pi.lift_comp_π] using! he

-- The Milnor presentation may use an arbitrary family i compatible with
-- the legs. Conjugate by i⁻¹j, where j also identifies the transitions.
private theorem replace_transitions {C : Type*} [Category* C] (F : C ⥤ D)
    {X : C} {H Z : ℕ → C} (d : ∀ n, H (n+1) ⟶ H n) (t : ∀ n, Z (n+1) ⟶ Z n)
    (a : ∀ n, X ⟶ H n) (b : ∀ n, X ⟶ Z n)
    (i j : ∀ n, H n ≅ Z n)
    (hi : ∀ n, a n ≫ (i n).hom = b n) (hj : ∀ n, a n ≫ (j n).hom = b n)
    (ht : ∀ n, d n ≫ (j n).hom = (j (n+1)).hom ≫ t n)
    (h : ∃ δ, Triangle.mk (Pi.lift (fun n => F.map (b n)))
      (milnorMap (fun n => F.obj (Z n)) (fun n => F.map
        ((i (n+1)).inv ≫ d n ≫ (i n).hom))) δ ∈ distTriang D) :
    ∃ δ, Triangle.mk (Pi.lift (fun n => F.map (b n)))
      (milnorMap (fun n => F.obj (Z n)) (fun n => F.map (t n))) δ ∈ distTriang D := by
  refine transport_milnor (U := fun n => F.obj (Z n)) (V := fun n => F.obj (Z n))
    _ _ _ _ (fun n => F.mapIso ((i n).symm ≪≫ j n)) ?_ ?_ h
  · intro n
    rw [Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, ← Functor.map_comp,
      ← hi n, Category.assoc, Iso.hom_inv_id_assoc, hj, hi]
  · intro n
    rw [Functor.mapIso_hom, Functor.mapIso_hom, Iso.trans_hom, Iso.trans_hom,
      Iso.symm_hom, Iso.symm_hom, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, ht, Category.assoc]

end Milnor

section Lift

variable {T V : Type u} [CommRing T] [CommRing V]

/-- The two ways of lifting the universe and restricting scalars agree.
Degreewise these are the same functor on modules. -/
public def liftRestrictIso (q : T →+* V) :
    (ModuleCat.restrictScalars.{u} q).mapDerivedCategory ⋙
      (ModuleCat.uliftFunctor.{u+1,u} T).mapDerivedCategory ≅
    (ModuleCat.uliftFunctor.{u+1,u} V).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{u+1} q).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u} q)
      (ModuleCat.uliftFunctor.{u+1,u} T) ≪≫
    (Functor.mapDerivedCategoryCompIso (ModuleCat.uliftFunctor.{u+1,u} V)
      (ModuleCat.restrictScalars.{u+1} q)).symm

/-- The lift and restriction square uses the two composition isomorphisms. -/
public theorem liftRestrictIso_def (q : T →+* V) :
    liftRestrictIso q =
      Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{u} q)
        (ModuleCat.uliftFunctor.{u+1,u} T) ≪≫
      (Functor.mapDerivedCategoryCompIso (ModuleCat.uliftFunctor.{u+1,u} V)
        (ModuleCat.restrictScalars.{u+1} q)).symm := by rfl

end Lift

variable {A : Type u} [CommRing A] (p : Nat.Primes)

local notation:max "pIdeal" T:arg => Ideal.span {(p.val : T)}
local notation:max "res" q:arg => Functor.mapDerivedCategory (ModuleCat.restrictScalars q)

section Direct

variable {T : Type u} [CommRing T] (a : A →+* T) (C : DerivedCategory (ModuleCat.{u} A))
local notation:max "red" n:arg => Ideal.Quotient.mk (pIdeal T ^ (n+1))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Direct extension of the original complex
to the quotient at precision pⁿ⁺¹, lifted to the small site's universe. -/
@[expose] public def directLevel (n : ℕ) :
    DerivedCategory (ModuleCat.{u+1} (T ⧸ pIdeal T ^ (n+1))) :=
  (ModuleCat.uliftFunctor.{u+1,u} _).mapDerivedCategory.obj
    ((scalarExtension ((red n).comp a)).obj C)

/-- The transition from pⁿ⁺² to pⁿ⁺¹ over T. It uses the derived unit
for the factor map between quotients, applied to the direct extension
from A, and the canonical composition isomorphisms. -/
@[expose] public def directTransition (n : ℕ) :
    (res (red (n+1))).obj (directLevel p a C (n+1)) ⟶
      (res (red n)).obj (directLevel p a C n) :=
  let s := Ideal.Quotient.factorPow (pIdeal T) (Nat.le_succ (n+1))
  let step := extensionStep ((red (n+1)).comp a) s C
  (liftRestrictIso (red (n+1))).inv.app _ ≫
    (ModuleCat.uliftFunctor.{u+1,u} T).mapDerivedCategory.map
      (restrictStep (red (n+1)) s step) ≫
    (liftRestrictIso (red n)).hom.app _

end Direct

section Source

variable {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G)

local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "π" => Ideal.Quotient.mk IB
local notation "aS" => RingHom.comp π aB
local notation:max "red" n:arg => Ideal.Quotient.mk (pIdeal S ^ (n+1))
local notation:max "step" n:arg => Ideal.Quotient.factorPow (pIdeal S) (Nat.le_succ (n+1))
local notation:max "aRed" n:arg => RingHom.comp (red n) aS
local notation "C₀" => PrismaticOpen.RGamma f N
local notation "K₀" => Functor.obj
  (completionFunctor (pIdeal B) (Submodule.fg_span_singleton _))
  (Functor.obj (scalarExtension aB) C₀)
local notation "Y₀" => Functor.obj (scalarExtension π) K₀

-- First use the small coefficient universe for restriction, so that
-- the transition formula for crystallineSourceModIso applies verbatim.
private theorem finite_square (n : ℕ) :
    restrictStep (red (n+1)) (step n) (extensionStep (red (n+1)) (step n) Y₀) ≫
        (res (red n)).map (crystallineSourceRGammaModIso p f N (n+1)).hom =
      (res (red (n+1))).map (crystallineSourceRGammaModIso p f N (n+1+1)).hom ≫
        restrictStep (red (n+1)) (step n) (extensionStep (aRed (n+1)) (step n) C₀) :=
  restrictStep_comm (red (n+1)) (step n) _ _ _ _
    (extensionStep_comm (red (n+1)) (aRed (n+1)) (step n) Y₀ C₀
      (crystallineSourceRGammaModIso p f N (n+1+1)).hom
      (crystallineSourceRGammaModIso p f N (n+1)).hom
      (crystallineSourceModIso_transition p N (Nat.le_succ (n+1)) C₀))

private theorem direct_milnor_aux :
    let L := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
    let R := fun n : ℕ => (ModuleCat.restrictScalars.{u} (red n)).mapDerivedCategory
    let Z := fun n : ℕ => (R n).obj ((scalarExtension (aRed n)).obj C₀)
    let b := fun n : ℕ => (totalDerivedExtensionScalars.{u,u,0} (red n)).adjunction.unit.app Y₀ ≫
      (R n).map (crystallineSourceRGammaModIso p f N (n+1)).hom
    let t := fun n : ℕ => restrictStep (red (n+1)) (step n)
      (extensionStep (aRed (n+1)) (step n) C₀)
    ∃ δ, Triangle.mk (Pi.lift (fun n => L.map (b n)))
      (milnorMap (fun n => L.obj (Z n)) (fun n => L.map (t n))) δ ∈
        distTriang (DerivedCategory (ModuleCat.{u+1} S)) := by
  intro L R Z b t
  obtain ⟨P, e, hp, hP, i, hi, hm⟩ := crystallineSourceRGamma_milnor p f N
  obtain ⟨j, hj, ht⟩ := powerReduction_units (p.val : S) P
    (isLeftRegular_iff_isRegular.mp (crystallineBase_regular p N)) hp hP e
  let F := powerReductionTower (p.val : S) P
  let a := fun n : ℕ => e.hom ≫ Q.map ((powerReductionProjection (p.val : S) P).app ⟨n⟩)
  let k : ∀ n : ℕ, Q.obj (F.obj ⟨n⟩) ≅ Z n := fun n =>
    j n ≪≫ (R n).mapIso (crystallineSourceRGammaModIso p f N (n+1))
  refine replace_transitions L (H := fun n => Q.obj (F.obj ⟨n⟩)) (Z := Z)
    (fun n => Q.map (F.map (homOfLE (Nat.le_succ n)).op)) t a b i k hi ?_ ?_ hm
  · intro n
    erw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, hj]
    rfl
  · intro n
    erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
      ← Category.assoc, ht, Category.assoc, finite_square, Category.assoc]
    rfl

/-- The projection from the specialized global source is the reduction unit,
followed by the finite coefficient comparison and change of universe. -/
@[expose] public def directLeg (n : ℕ) :
    source p f N ⟶ (res (red n)).obj (directLevel p aS C₀ n) :=
  (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.map
    ((totalDerivedExtensionScalars.{u,u,0} (red n)).adjunction.unit.app Y₀ ≫
      (res (red n)).map (crystallineSourceRGammaModIso p f N (n+1)).hom) ≫
    (liftRestrictIso (red n)).hom.app _

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. A Milnor triangle for the actual global
source with the direct extensions A → S/pⁿ⁺¹, the derived unit projections
and the canonical quotient transitions. No resolution occurs in the statement. -/
public theorem direct_milnor :
    let U := fun n : ℕ => (ModuleCat.restrictScalars.{u+1} (red n)).mapDerivedCategory.obj
      (directLevel p aS C₀ n)
    ∃ δ, Triangle.mk (Pi.lift (directLeg p f N)) (milnorMap U (directTransition p aS C₀)) δ ∈
      distTriang (DerivedCategory (ModuleCat.{u+1} S)) := by
  intro U
  let L := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
  let Z := fun n : ℕ => (ModuleCat.restrictScalars.{u} (red n)).mapDerivedCategory.obj
    ((scalarExtension (aRed n)).obj C₀)
  let r : ∀ n : ℕ, L.obj (Z n) ≅ U n := fun n => (liftRestrictIso (red n)).app _
  refine transport_milnor (U := fun n => L.obj (Z n)) (V := U) _ _ _ _ r
    (fun _ => rfl) ?_ (direct_milnor_aux p f N)
  intro n
  erw [directTransition, Iso.app_hom, Iso.app_hom, Iso.hom_inv_id_app_assoc]
  rfl

end Source

attribute [local instance] crystallineBaseFactPrime

section Target

variable {T : Type u} [CommRing T] [Algebra (DividedPowers.IntegersAtPrime p.val) T]
  (γ : DividedPowers (Ideal.span {(p.val : T)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (T ⧸ Ideal.span {(p.val : T)})))

local notation:max "red" n:arg => Ideal.Quotient.mk (pIdeal T ^ (n+1))

/-- The small-site restriction from pⁿ⁺² to pⁿ⁺¹, expressed on the
quotient complexes after restriction of scalars to T. -/
@[expose] public def quotientTransition (n : ℕ) :
    (res (red (n+1))).obj (quotientLevel p γ g (n+1)) ⟶
      (res (red n)).obj (quotientLevel p γ g n) :=
  (levelIso p γ g (n+1)).inv ≫ transition p γ g n ≫ (levelIso p γ g n).hom

/-- Restriction from the full site to the quotient complex over T. -/
@[expose] public def quotientLeg (n : ℕ) :
    crystallineSections p γ g (Ideal.mem_span_singleton_self _) ⟶
      (res (red n)).obj (quotientLevel p γ g n) :=
  leg p γ g n ≫ (levelIso p γ g n).hom

/-- Paper: Complete §II.3.8.2. The triangle for the genuine small crystalline
sections, with its terms restricted from the quotient rings. -/
public theorem quotient_milnor :
    let V := fun n : ℕ => (ModuleCat.restrictScalars.{u+1} (red n)).mapDerivedCategory.obj
      (quotientLevel p γ g n)
    ∃ δ, Triangle.mk (Pi.lift (quotientLeg p γ g)) (milnorMap V (quotientTransition p γ g)) δ ∈
      distTriang (DerivedCategory (ModuleCat.{u+1} T)) := by
  intro V
  refine transport_milnor (U := level p γ g) (V := V) (transition p γ g) _ (leg p γ g) _
    (levelIso p γ g) (fun _ => rfl) ?_ (milnor p γ g)
  intro n
  rw [quotientTransition, Iso.hom_inv_id_assoc]

end Target

section Comparison

variable {G : GlobalPrism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalization G)

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "aB" => toCompletedBase G p
local notation "IB" => Ideal.map aB G.I
local notation "S" => B ⧸ IB
local notation "aS" => RingHom.comp (Ideal.Quotient.mk IB) aB
local notation "C₀" => PrismaticOpen.RGamma f N
local notation:max "red" n:arg => Ideal.Quotient.mk (pIdeal S ^ (n+1))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Compatible finite isomorphisms over
the quotient rings give an isomorphism over S inducing the prescribed
maps on every projection. The square is tested only after restriction
to S. The source transition uses the direct coefficient map from A. -/
public theorem comparison_of_quotientLevels
    [Algebra (DividedPowers.IntegersAtPrime p.val) S] (γ : DividedPowers (pIdeal S))
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (S ⧸ pIdeal S)))
    (i : ∀ n : ℕ, directLevel p aS C₀ n ≅ quotientLevel p γ g n)
    (hi : ∀ n, directTransition p aS C₀ n ≫ (res (red n)).map (i n).hom =
      (res (red (n+1))).map (i (n+1)).hom ≫ quotientTransition p γ g n) :
    ∃ e : source p f N ≅ crystallineSections p γ g (Ideal.mem_span_singleton_self _),
      ∀ n, e.hom ≫ quotientLeg p γ g n = directLeg p f N n ≫ (res (red n)).map (i n).hom :=
  compare_milnor
    (U := fun n => (res (red n)).obj (directLevel p aS C₀ n))
    (V := fun n => (res (red n)).obj (quotientLevel p γ g n))
    (directTransition p aS C₀) (quotientTransition p γ g)
    (directLeg p f N) (quotientLeg p γ g) (fun n => (res (red n)).mapIso (i n)) hi
    (direct_milnor p f N) (quotient_milnor p γ g)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The exact module conclusion of
`crystalline_comparison` follows from compatible finite comparisons on
the ordinary fibre. Each source is the lifted direct derived extension
of prismatic global sections along A → B → S → S/pⁿ⁺¹. -/
public theorem crystalline_comparison_of_quotientLevels :
    let ρ : A₀ →+* S := Ideal.quotientMap IB aB Ideal.le_comap_map
    let k := S ⧸ pIdeal S
    let κ : A₀ →+* k := (Ideal.Quotient.mk (pIdeal S)).comp ρ
    let fibre := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom κ))
    let K := (completionFunctor (pIdeal B) (Submodule.fg_span_singleton _)).obj
      ((scalarExtension aB).obj C₀)
    (letI := crystallineBaseAlgebra p N
     let γ := crystallineBasePowers p N
     ∃ i : ∀ n : ℕ, directLevel p aS C₀ n ≅ quotientLevel p γ fibre n,
       ∀ n, directTransition p aS C₀ n ≫ (res (red n)).map (i n).hom =
         (res (red (n+1))).map (i (n+1)).hom ≫ quotientTransition p γ fibre n) →
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    ∃ γ : DividedPowers (pIdeal S),
      (∀ (n : ℕ) (x : S), (n.factorial : S) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
        ((scalarExtension (Ideal.Quotient.mk IB)).obj K) ≅
        crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  intro ρ k κ fibre K h
  let := crystallineBaseAlgebra p N
  obtain ⟨i, hi⟩ := h
  obtain ⟨e, _⟩ := comparison_of_quotientLevels p f N (crystallineBasePowers p N) fibre i hi
  exact (crystalline_comparison_iff_canonical p f N).mpr ⟨e⟩

end Comparison

end Masullo.ADIV.PrimeComparison.CrystallineTower
