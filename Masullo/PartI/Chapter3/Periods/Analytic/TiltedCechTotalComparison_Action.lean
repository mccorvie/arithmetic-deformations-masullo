module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Double
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite

/-!
# Removing the filtration exponent by perfection

For a fixed total degree lift a sufficiently deep Frobenius root of the
scalar to the common resolution. Iterating this lift gives a lift of the
original scalar acting by zero on cohomology of the total quotient.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial

section

variable {A B : Type*} [Category* A] [Category* B]

private theorem power_natural {X Y : A} (f : X ⟶ X) (g : Y ⟶ Y)
    (a : X ⟶ Y) (h : f ≫ a = a ≫ g) (n : ℕ) :
    (End.of f ^ n).asHom ≫ a = a ≫ (End.of g ^ n).asHom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, Category.assoc, ih, ← Category.assoc]
    change (f ≫ a) ≫ _ = a ≫ g ≫ _
    rw [h, Category.assoc]

private theorem power_map (L : A ⥤ B) {X : A} (f : X ⟶ X) (n : ℕ) :
    L.map (End.of f ^ n).asHom = (End.of (L.map f) ^ n).asHom := by
  induction n with
  | zero => exact L.map_id _
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, L.map_comp, ih]

end

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
  (U : SimplexCategory ⥤ Dᵒᵖ) {F : Sheaf J CommRingCat.{1}}
  {R : Type} [CommRing R] (a : (Functor.const Dᵒᵖ).obj (CommRingCat.of (ULift.{1} R)) ⟶ F.obj)

local notation "Γ" k:max => (sheafToPresheaf J AddCommGrpCat ⋙
  Functor.obj (evaluation _ _) (U.obj ⦋k⦌))

private theorem scalar_power (x : R) (n : ℕ) :
    (End.of (scalarAction (F := F) a x) ^ n).asHom = scalarAction (F := F) a (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, End.one_asHom, pow_zero]
    ext V y
    change F.obj.obj V at y
    change y = (a.app V).hom 1 * y
    rw [map_one, one_mul]
  | succ n ih =>
    rw [pow_succ, End.mul_asHom, ih, pow_succ]
    ext V y
    change F.obj.obj V at y
    change (a.app V).hom (ULift.up (x ^ n)) * ((a.app V).hom (ULift.up x) * y) =
      (a.app V).hom (ULift.up (x ^ n) * ULift.up x) * y
    rw [map_mul, mul_assoc]

variable [HasSheafify J AddCommGrpCat.{1}] (I : InjectiveResolution (additiveSheaf F))

/-- A scalar has a lift to the injective resolution inducing zero on
degree n cohomology of the total quotient. Both commuting squares use the
actual Čech augmentation. -/
@[expose] def KillsTotal (x : R) (n : ℤ) : Prop :=
  ∃ (v : I.cocomplex ⟶ I.cocomplex)
    (w : cokernel (augmentation J U I) ⟶ cokernel (augmentation J U I)),
    I.ι ≫ v = (CochainComplex.single₀ _).map (scalarAction (F := F) a x) ≫ I.ι ∧
    (double J U).map v ≫ cokernel.π (augmentation J U I) = cokernel.π _ ≫ w ∧
    homologyMap (totalize.map w) n = 0

/-- Paper: BMS §9. The exponent from the first-quadrant filtration is
removed using surjectivity of the iterated Frobenius on the scalar ring. -/
theorem killsTotal_of_higher [EnoughInjectives (Sheaf J AddCommGrpCat.{1})]
    (p : ℕ) [hp : Fact p.Prime] [CharP R p] [PerfectRing R p]
    (h : ∀ (k i : ℕ), 0 < i → ∀ y : R, ¬ IsUnit y →
      ((sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj (U.obj ⦋k⦌)).rightDerived i).map (scalarAction (F := F) a y) = 0)
    (x : R) (hx : ¬IsUnit x) (n : ℤ) : KillsTotal U a I x n := by
  let r := p ^ n.toNat
  have hr : n < r := by
    have : n.toNat < p ^ n.toNat := Nat.lt_pow_self hp.out.one_lt
    unfold r
    omega
  obtain ⟨y,hy⟩ := (bijective_iterateFrobenius R p n.toNat).surjective x
  change y ^ r = x at hy
  have hn : ¬IsUnit y := fun u => hx (hy ▸ u.pow r)
  let u := scalarAction (F := F) a y
  let v := InjectiveResolution.desc u I I
  let w := quotientAction J U I u
  have e : (End.of u ^ r).asHom = scalarAction (F := F) a x :=
    (scalar_power a y r).trans (congrArg (scalarAction (F := F) a) hy)
  refine ⟨(End.of v ^ r).asHom, (End.of w ^ r).asHom, ?_, ?_, ?_⟩
  · rw [← e, power_map]
    exact (power_natural _ v _ (InjectiveResolution.desc_commutes u I I).symm r).symm
  · rw [power_map]
    exact power_natural _ w _ (quotientAction_commutes J U I u) r
  · change (totalize ⋙ homologyFunctor _ _ n).map (End.of w ^ r).asHom = 0
    rw [power_map]
    exact total_quotient J U I u (fun k i hi => h k i hi y hn) n r hr

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
