module

public import Masullo.PartI.Chapter3.Periods.Analytic.CompletedUnitsLaurentPresentation_Nerve
public import Masullo.Foundations.ChartSite.NormalizedLimit

/-!
# The homogeneous Witt cochains and the map on totalizations

Paper: BS Theorem 17.2, pp. 118–119, Complete I.3.5.3.1, p. 102.
These are algebraic cochains. No identification with continuous cohomology
or assertion of analytic descent is used.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory Opposite TauCeti TauCeti.Perfectoid
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued nonZeroDivisors Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  (s t : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "B" => QBase.period c
local notation "b" => coeff c F
local notation "U" x:max => periodUnits c F x
local notation "T" x:max => Completed c b (U x)
local notation "W" x:max => WittVector q (PreTilt (T x) q)
local notation "G" x:max => KummerTorus.gamma q (Finset.card (Subtype.val x)) O

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]

local notation "E" x:max => normalizedPoint c F x
local notation "P" => framePolynomial (QBase.period c) F

open Masullo.Foundations.ChartSite

attribute [local instance] HasDerivedCategory.standard

section Homogeneous

variable {K : Type} [CommRing K] {A : Type} [CommRing A] [Algebra K A]
  {H : Type} [Group H] (ρ : H → A →ₐ[K] A)

/-- Equivariant functions on homogeneous tuples of vertices. -/
@[expose] def homogeneous (m : SimplexCategory) :
    Subalgebra K ((Fin (m.len+1) → H) → A) where
  carrier := {f | ∀ (g : Fin (m.len + 1) → H) (u : H), f (fun i => u * g i) = ρ u (f g)}
  mul_mem' := by
    intro f f' hf hf' g u
    rw [Pi.mul_apply, hf, hf', Pi.mul_apply, map_mul]
  add_mem' := by
    intro f f' hf hf' g u
    rw [Pi.add_apply, hf, hf', Pi.add_apply, map_add]
  algebraMap_mem' := fun r _ u => (AlgHom.commutes (ρ u) r).symm

/-- The cosimplicial algebra of homogeneous cochains. -/
@[expose] def homogeneousNerve : SimplexCategory ⥤ CommAlgCat.{0} K where
  obj m := CommAlgCat.of K (homogeneous ρ m)
  map {m n} f := CommAlgCat.ofHom (X := CommAlgCat.of K (homogeneous ρ m))
    (Y := CommAlgCat.of K (homogeneous ρ n))
    { toFun x := ⟨fun g => x.val (g ∘ f.toOrderHom), fun _ u => x.property _ u⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => Subtype.ext rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => Subtype.ext rfl)

/-- Evaluation in a family of algebra maps satisfying equivariance. -/
@[expose] def homogeneousEval {D : Type} [CommRing D] [Algebra K D] (m : SimplexCategory)
    (a : (Fin (m.len+1) → H) → D →ₐ[K] A)
    (ha : ∀ g u x, a (fun i => u * g i) x = ρ u (a g x)) :
    D →ₐ[K] homogeneous ρ m :=
  (AlgHom.pi a).codRestrict (homogeneous ρ m) (fun x g u => ha g u x)

/-- Change coefficients and restrict the tuples along a group homomorphism. -/
@[expose] def homogeneousChange {A' : Type} [CommRing A'] [Algebra K A']
    {H' : Type} [Group H'] (ρ' : H' → A' →ₐ[K] A') (π : H' →* H)
    (f : A →ₐ[K] A') (hf : ∀ u x, f (ρ (π u) x) = ρ' u (f x)) :
    homogeneousNerve ρ ⟶ homogeneousNerve ρ' where
  app m := CommAlgCat.ofHom (X := CommAlgCat.of K (homogeneous ρ m))
    (Y := CommAlgCat.of K (homogeneous ρ' m))
    { toFun x := ⟨fun g => f (x.val (π ∘ g)), by
        intro g u
        have h : (π ∘ fun i => u * g i) = fun i => π u * π (g i) :=
          funext fun _ => map_mul π _ _
        exact (congrArg (fun z => f (x.val z)) h).trans
          ((congrArg f (x.property (π ∘ g) (π u))).trans (hf u _))⟩
      map_one' := Subtype.ext (funext fun _ => map_one f)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul f _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero f)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add f _ _)
      commutes' := fun r => Subtype.ext (funext fun _ => f.commutes r) }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => Subtype.ext rfl)

end Homogeneous

/-- Čech coefficients of the actual pointed Witt test with its Δ-action. -/
@[expose] def wittCech : SimplexCategory ⥤ CommAlgCat.{0} (B).ring :=
  homogeneousNerve (fun u : G s => onRings (normalizedAction c F s u))

local notation "jₛₜ(" h ")" => slots (s := s.val) (t := t.val) h

/-- The entire coefficient ring intertwines the two Kummer actions. -/
theorem normalizedMap_equivariant (h : s ≤ t) (g : G t) (x : W s) :
    onRings (normalizedMap c F s t h)
      (onRings (normalizedAction c F s (project c jₛₜ(h) g)) x) =
    onRings (normalizedAction c F t g) (onRings (normalizedMap c F s t h) x) := by
  let f := (normalizedChange c F s t h).completed
  let u := project c jₛₜ(h) g
  have he : f.comp (completedAction c b (U s) u).toAlgHom.toRingHom =
      (completedAction c b (U t) g).toAlgHom.toRingHom.comp f :=
    RingHom.ext fun y => (completedAction_reindex c b (U s) (U t) _
      (periodUnits_slots c F s t h) g y).symm
  have e := congrArg (periodMap q) he
  rw [periodMap_comp, periodMap_comp, ← wittAction_period, ← wittAction_period] at e
  refine (normalizedMap_apply c F s t h _).trans ?_
  refine (congrArg (periodMap q f) (normalizedAction_apply c F s u x)).trans ?_
  refine (DFunLike.congr_fun e x).trans ?_
  exact (congrArg (AOmega.wittAction c b (U t) g) (normalizedMap_apply c F s t h x).symm).trans
    (normalizedAction_apply c F t g _).symm

/-- The transition on cochains for enlargement of the list. -/
@[expose] def cechEnlargement (h : s ≤ t) : wittCech c F s ⟶ wittCech c F t :=
  homogeneousChange (fun u : G s => onRings (normalizedAction c F s u))
    (fun u : G t => onRings (normalizedAction c F t u)) (project c jₛₜ(h))
    (onRings (normalizedMap c F s t h)) (normalizedMap_equivariant c F s t h)

section

variable [d : SmallEnvelopes (.period c) R (framePolynomial (.period c) F)]

/-- Evaluation of a small envelope element on all homogeneous tuples. -/
@[expose] def cechComponent (m : SimplexCategory) :
    (smallNerve B R P).obj m ⟶ (wittCech c F s).obj m :=
  ConcreteCategory.ofHom (C := CommAlgCat (B).ring)
    (homogeneousEval (D := PeriodChart.algebra (d.env m).test)
      (fun u : G s => onRings (normalizedAction c F s u)) m
      (fun g => onRings (smallWitt c F s (d.env m) g)) (by
        intro g u x
        exact (congrArg (fun f => onRings f x) (smallWitt_translate c F s (d.env m) g u).symm).trans
          (onRings_comp_apply _ _ _)))

/-- A morphism of cosimplicial period algebras. -/
@[expose] def cechComparison : smallNerve B R P ⟶ wittCech c F s where
  app := cechComponent c F s
  naturality m n f := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    funext g
    exact (onRings_comp_apply (SmallEnvelopes.operator B R P f)
      (smallWitt c F s (d.env n) g) x).symm.trans
        (congrArg (fun u => onRings u x) (smallWitt_simplex c F s f g))

/-- Restrict the canonical sections cone and apply the comparison on
the right derived limit of the actual algebra diagram. -/
@[expose] def qToWittCech : (qSections B).obj R ⟶ nerveTotal (wittCech c F s) :=
  smallRes B R P ≫ nerveTotalMap (cechComparison c F s)

/-- Compatibility as morphisms of cosimplicial algebras. -/
theorem cechComparison_enlarge (h : s ≤ t) :
    cechComparison c F s ≫ cechEnlargement c F s t h = cechComparison c F t := by
  apply NatTrans.ext
  funext m
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  apply Subtype.ext
  funext g
  exact (onRings_comp_apply
    (smallWitt c F s (d.env m) (fun i => project c jₛₜ(h) (g i)))
    (normalizedMap c F s t h) x).symm.trans
      (congrArg (fun u => onRings u x) (smallWitt_enlarge c F s t h (d.env m) g))

/-- The arrow on derived q-sections is compatible with enlargement. -/
theorem qToWittCech_enlarge (h : s ≤ t) :
    qToWittCech c F s ≫ nerveTotalMap (cechEnlargement c F s t h) = qToWittCech c F t := by
  let f := nerveTotalFunctor (B).ring
  have e := (f.map_comp (cechComparison c F s) (cechEnlargement c F s t h)).symm.trans
    (congrArg f.map (cechComparison_enlarge c F s t h))
  exact (Category.assoc (smallRes B R P) _ _).trans (congrArg (fun u => smallRes B R P ≫ u) e)

end

end Masullo.Foundations.PrismaticSite.AOmega
