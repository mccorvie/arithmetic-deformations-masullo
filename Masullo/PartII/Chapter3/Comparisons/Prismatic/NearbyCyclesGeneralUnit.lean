module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTransport
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSieve
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedUniversal

/-!
# The fixed unit in the punctured arc topology

Complete II.3.8.4.1, p. 211. We check the actual fixed unit on soluble
perfect residue affines. Both tests use the original covering sieves,
including the empty sieve.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

namespace Marked

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
variable (x : target P R ⟶ X) {U Y : (Reflection.tests p R).FullSubcategory} (f : U ⟶ Y)

open ArcTopology LiftConstants NearbyCriterion DerivedCategory
local notation "H" => DerivedCategory.homologyFunctor
local notation "V" => affineModel x

private theorem cover_family (hm : Function.Bijective U.obj.point.mark)
    {ι : Type} [Finite ι] (Z : ι → 𝒫) (k : ∀ i, U ⟶ Z i)
    (hk : JointArc p.val fun i => ((perfectResidue p R).map (k i)).hom)
    (S : Sieve (V)) (hs : ∀ i, S (arrow x (Z i))) : S ∈ nearbyArc X (V) := by
  let T : AffineTests X := op ((testPoints X).elementsMk R x)
  have ha : JointArc p.val (fun _ : Unit => ((perfectMarking p R).app U).hom) :=
    (jointArc_single _).mpr (IsArcAt.equiv _ (RingEquiv.ofBijective _ hm))
  have hb := ha.bind (κ := fun _ => ι) (g := fun _ i => ((perfectResidue p R).map (k i)).hom)
    (fun _ => hk)
  refine covering_of_family X T S (T := fun i => residueAlg (Z i))
    (fun i => marking (Z i)) (hb.of_factor ?_) hs
  intro i
  exact ⟨i.2, RingHom.id _, congrArg CommRingCat.Hom.hom (MarkedCover.mark (k i.2)).symm⟩

private theorem cover_empty (hm : Function.Bijective U.obj.point.mark)
    (he : JointArc p.val (fun _ : Empty => RingHom.id ((perfectResidue p R).obj U))) :
    (⊥ : Sieve (V)) ∈ nearbyArc X (V) := by
  let T : AffineTests X := op ((testPoints X).elementsMk R x)
  refine (bot_mem_nearbyArc_iff X T).mpr ?_
  intro B _ _ _ _ hn hu
  have h := jointArc_empty_iff.mp he B hn hu
  exact ⟨fun t => h.false (t.comp (RingEquiv.ofBijective U.obj.point.mark hm).symm.toRingHom)⟩

variable (o : P.obj.prism.Orientation)

private theorem unit_injective (hp : DeltaRing.IsPerfect p.val A)
    (hm : Function.Bijective U.obj.point.mark)
    (he : (residueSequence p (laurentRing o.gen U)).ShortExact)
    (r : ℕ+) [NeZero (p.val ^ r.val)] (n : ℤ) :
    Function.Injective (((H _ n).map (fixedUnit P X r)).app (op V)) ∨
      (⊥ : Sieve (V)) ∈ nearbyArc X (V) := by
  rcases ClosedFibre.local_injective P.obj.prism o.ideal_eq U he r.val n with h|h
  · exact Or.inl (injective_of_square _ _ (unit_square x o U.obj.point hp U.property hm r n) h)
  · exact Or.inr (cover_empty x hm h)

private theorem unit_surjective (hp : DeltaRing.IsPerfect p.val A)
    (hm : Function.Bijective U.obj.point.mark)
    (he : (residueSequence p (laurentRing o.gen U)).ShortExact)
    (r : ℕ+) [NeZero (p.val ^ r.val)] (n : ℤ)
    (y : ((H _ n).obj (Q.obj (fixedPresheaf P X r))).obj (op V)) :
    Presheaf.imageSieve ((H _ n).map (fixedUnit P X r)) y ∈ nearbyArc X (V) := by
  let a := targetIso x o U.obj.point hp U.property hm r n
  obtain ⟨ι, hι, Z, k, hk, h⟩ := ClosedFibre.local_surjective P.obj.prism o.ideal_eq
    hp.bijective U he r.val n (a.hom y)
  refine cover_family x hm Z k hk _ (fun i => ?_)
  obtain ⟨z, hz⟩ := h i
  exact lift_of_squares _ _ a
    (unit_square (pull x (Z i)) o (residueMark (Z i)) hp (Z i).property Function.bijective_id r n)
    (targetIso_natural x (k i) o hp hm r n) y z hz

end Marked

open NearbyCriterion Masullo.ADIV.Interpolation.NearbyCycles.Descent

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete II.3.8.4.1, p. 211. The canonical scalar section
is an equivalence after derived sheafification in the punctured arc
topology, for arbitrary formal targets over the perfect prism. -/
theorem fixedUnit_arc (X : PadicFormalTarget P) (o : P.obj.prism.Orientation)
    (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+) :
    IsIso ((presheafToSheaf (nearbyArc X) AddCommGrpCat.{u+1}).mapDerivedCategory.map
      (fixedUnit P X r)) := by
  rw [derived_sheafify_isIso_iff (solubleAffine_dense o X hp)]
  intro n
  constructor
  · rintro _ ⟨R, x, ⟨Z⟩, rfl⟩ y hy
    let U : (Reflection.tests p R).FullSubcategory := ⟨⟨Z.ring, Z.point⟩, Z.perfect⟩
    rcases Marked.unit_injective (U := U) x o hp Z.bijective Z.exact r n with h|h
    · have hz := h (hy.trans (map_zero _).symm)
      exact ⟨⊤, (nearbyArc X).top_mem _, fun _ _ _ => by rw [hz]; exact map_zero _⟩
    · exact ⟨⊥, h, fun _ _ h₀ => False.elim h₀⟩
  · rintro _ ⟨R, x, ⟨Z⟩, rfl⟩ y
    let U : (Reflection.tests p R).FullSubcategory := ⟨⟨Z.ring, Z.point⟩, Z.perfect⟩
    exact ⟨_, Marked.unit_surjective (U := U) x o hp Z.bijective Z.exact r n y,
      fun _ _ h => h⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly
