module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaSplitEnvelope_Projection

/-!
# The exact envelope of the unpadded presentation

Paper: Complete I.3.5.3.1–2, pp. 102–104. Split the δ-idempotent in the pointed category. Its image has the full universal property on the original coordinates and its residue map is bijective.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope

open scoped Classical

open CategoryTheory Opposite TauCeti DeltaRing QCrys
variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}

local notation "Pts" E:max => Functor.Elements (CategoryTheory.Functor.obj (qPoints b) (op E))
variable {E : smoothZ.FullSubcategory} {T U V : ((qPoints b).obj (op E)).Elements}
    {P Q : QPresentation b E} {m : SimplexCategory}

namespace Padding
variable (w : Padding P Q) (A : SmallEnvelope b E Q m)

include w in
theorem envelope_nonempty (h : Supports A.test.obj) : Nonempty (SmallEnvelope b E P m) := by
  obtain ⟨T,g,s,hs,he⟩ := splitPointed A.test h (w.fold A) (w.idempotent A)
  exact ⟨⟨T, residue_split g s hs A.residue, liftMap g (w.trim A.lift),
    fun _ => w.universal_split A g s hs he⟩⟩

end Padding

end Masullo.Foundations.PrismaticSite.AOmega.SplitEnvelope
