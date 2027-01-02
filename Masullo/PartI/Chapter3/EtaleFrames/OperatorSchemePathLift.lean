module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemePath

/-!
# Change of coefficient universe on a fraction

Paper: Complete I.3.5.3.1, pp. 102–103. Both paths through the
divided bar are strict quasi-isomorphisms, so the factor for the
localization functor transports the whole fraction.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory DerivedCategory Masullo.Complete.EInfinity Masullo.ADII.Higher
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  SplitEnvelope.frameEnvelopes

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

section

theorem liftFraction {C E H : Type*} [Category* C] [Category* E] [Category* H]
    (q : C ⥤ E) (d : E ⥤ H) (r : C ⥤ H) (t : q ⋙ d ≅ r)
    {a b x y z : C} (l : b ⟶ a) (f : b ⟶ x) (g : x ⟶ y) (k : z ⟶ y)
    [IsIso (q.map l)] [IsIso (q.map k)] (u : r.obj a ⟶ r.obj b) (v : r.obj y ⟶ r.obj z)
    (hu : r.map l ≫ u = 𝟙 _) (hv : r.map k ≫ v = 𝟙 _) :
    t.hom.app a ≫ u ≫ r.map f ≫ r.map g ≫ v =
      d.map ((inv (q.map l) ≫ q.map f) ≫ q.map g ≫ inv (q.map k)) ≫ t.hom.app z := by
  have ht {i j : C} (w : i ⟶ j) :
      d.map (q.map w) ≫ t.hom.app j = t.hom.app i ≫ r.map w := t.hom.naturality w
  have hi {i j : C} (w : i ⟶ j) [IsIso (q.map w)] (u : r.obj j ⟶ r.obj i)
      (h : r.map w ≫ u = 𝟙 _) : d.map (inv (q.map w)) ≫ t.hom.app i = t.hom.app j ≫ u := by
    apply (cancel_epi (d.map (q.map w))).mp
    rw [← Category.assoc, ← d.map_comp, IsIso.hom_inv_id, d.map_id, Category.id_comp,
      ← Category.assoc, ht, Category.assoc, h, Category.comp_id]
  rw [d.map_comp, d.map_comp, d.map_comp, Category.assoc, Category.assoc, Category.assoc,
    hi k v hv, ← Category.assoc (d.map (q.map g)), ht, Category.assoc,
    ← Category.assoc (d.map (q.map f)), ht, Category.assoc, ← Category.assoc (d.map (inv _)),
    hi l u hu, Category.assoc]

end

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
