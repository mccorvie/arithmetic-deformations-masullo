module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LaurentStages
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Cartan
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_WholeBinary

/-!
# Passing from a binary residue row to a covering sieve

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10. The scalar
map on each section group is the component of the presheaf endomorphism
used in the definition of modular exactness.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity Stacks.CechSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

variable {D : Type 1} [Category.{0} D] {U L R T : D}

private def pairFamily (f : L ⟶ U) (g : R ⟶ U) : PreZeroHypercover.{1} U where
  I₀ := ULift.{1} Bool
  X i := Bool.rec L R i.down
  f i := Bool.rec (motive := fun j ↦ Bool.rec L R j ⟶ U) f g i.down

private def pairModel {f : L ⟶ U} {g : R ⟶ U} {l : T ⟶ L} {r : T ⟶ R}
    (sq : IsPullback l r f g) [Mono f] [Mono g] :
    BinaryModel (pairFamily f g) (Over.mk (l ≫ f)) where
  a := ⟨false⟩
  b := ⟨true⟩
  ne := by intro h; cases h
  cases := by rintro ⟨_ | _⟩; exact .inl rfl; exact .inr rfl
  mono := by rintro ⟨_ | _⟩; exact ‹Mono f›; exact ‹Mono g›
  monoMeet := by
    have hl := sq.mono_fst_of_mono
    exact inferInstanceAs (Mono (l ≫ f))
  leg := by
    rintro ⟨_ | _⟩
    · exact Over.homMk l rfl
    · exact Over.homMk r sq.w.symm
  lift W a b :=
    let e : a.left ≫ f = b.left ≫ g := (Over.w a).trans (Over.w b).symm
    Over.homMk (sq.lift _ _ e) (by
      change _ ≫ l ≫ f = W.hom
      erw [← Category.assoc, sq.lift_fst]
      exact Over.w a)

end

namespace BinaryStages

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {S : Data C}
  {Γ : Cᵒᵖ ⥤ CommRingCat.{0}} {U : (objects S).FullSubcategory}
  {I : Type} [SmallCategory I] [IsCofiltered I]
  {p : Nat.Primes} [Fact p.val.Prime] {B : Stages U.obj I} {i : I}
  {L R : C} {d : L ⟶ B.F.obj i} {e : R ⟶ B.F.obj i} (Q : BinaryStages S B i d e)

private theorem covers (G : Geometry S) :
    (pairFamily Q.f Q.g).sieve₀ ∈ ProEtaleSite S U := by
  let W : Bool → C := Bool.rec L R
  let a : ∀ j, W j ⟶ B.F.obj i := Bool.rec d e
  have hcov (x : (ProEtale.points S).obj (B.F.obj i)) :
      ∃ j, x ∈ Set.range ((ProEtale.points S).map (a j)) := by
    rcases Q.cover x with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  apply (refinement S G.products _).mpr
  intro z
  obtain ⟨V, t, ⟨j, u, hu⟩, ht, hz⟩ := relative_stagePull S G (leg S B i) a hcov z
  refine ⟨V, t, ?_, of_relative S ht, hz⟩
  cases j
  · have eq := Q.openLeft.lift_snd u t hu
    exact eq ▸ (pairFamily Q.f Q.g).sieve₀.downward_closed
      ((pairFamily Q.f Q.g).sieve₀_f ⟨false⟩) (Q.openLeft.lift u t hu)
  · have eq := Q.openRight.lift_snd u t hu
    exact eq ▸ (pairFamily Q.f Q.g).sieve₀.downward_closed
      ((pairFamily Q.f Q.g).sieve₀_f ⟨true⟩) (Q.openRight.lift u t hu)

/-- Paper: Complete I.3.5.3.1, pp. 102–103. A Laurent pair of subobjects
with the residue middle and difference assertions reaches any sieve
containing the two actual restrictions. -/
theorem reached_of_row [Mono d] [Mono e] (G : Geometry S)
    (c : Cyclo p) (b : 𝒪[c.C] →+* Γ.obj (op (⊤_ C)))
    {A : Set (objects S).FullSubcategory} (stable : TowerStable S A)
    (hl : Q.left ∈ A) (hr : Q.right ∈ A) (ht : Q.meet ∈ A)
    (mid : Q.Middle c b) (diff : Difference c S Γ b Q.l Q.r)
    {P : ∀ V, Set (CartanCover (ProEtaleSite S) A V)}
    (accept : ∀ E : CartanCover (ProEtaleSite S) A U,
      (∀ x : 𝒪[c.C], ¬ IsUnit x → ModExact S Γ c b E.family x) → E ∈ P U)
    {R₀ : Sieve U} (hf : R₀ Q.f) (hg : R₀ Q.g) : Reached P U R₀ := by
  have mf := Q.openLeft.mono_snd_of_mono
  have mg := Q.openRight.mono_snd_of_mono
  let E := pairFamily Q.f Q.g
  let H := pairModel Q.overlap
  have prod : ∀ n (k : Fin (n+1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (k j))) :=
    H.products
  have mem : ∀ j, E.X j ∈ A := by rintro ⟨_ | _⟩; exact hl; exact hr
  have iso {V W : (objects S).FullSubcategory} (s : V ≅ W) (h : V ∈ A) : W ∈ A :=
    stable s.inv (tower_iso S _ (inferInstanceAs (IsIso ((objects S).ι.map s.inv)))) h
  let F : CartanCover (ProEtaleSite S) A U :=
    ⟨E, prod, Q.covers G, mem, H.product_mem A iso mem ht⟩
  refine Reached.step F (accept F ?_) ?_
  · intro x hx
    let φ := presheafAction (residueScalars S Γ c b) x
    exact ⟨H.kills φ (diff x hx), H.lift_zero φ (mid x hx)⟩
  · intro j
    have h : R₀ (F.family.f j) := by rcases j with ⟨_ | _⟩; exact hf; exact hg
    rw [Sieve.pullback_eq_top_of_mem _ h]
    exact .top _

end BinaryStages

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
