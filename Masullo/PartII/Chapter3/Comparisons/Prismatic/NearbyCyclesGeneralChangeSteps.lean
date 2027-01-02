module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeUnits

/-!
# Naturality of the vertical maps in the precision tower
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open TauCeti CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P Q : BP.{u} p.val} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

open DerivedCategory NearbyCriterion NearbyCoverage AdicConstants
attribute [local instance] HasDerivedCategory.standard

local notation "T" => restriction a g

variable (o : P.obj.prism.Orientation) (v : Q.obj.prism.Orientation)
local notation "B" => P.obj.carrier
local notation "D" => Q.obj.carrier
local notation:max "m" r:arg => (Subtype.val p) ^ (PNat.val r)
local notation:max "KX" r:arg => Functor.obj DerivedCategory.Q (fixedPresheaf P X r)
local notation:max "KY" r:arg => Functor.obj DerivedCategory.Q (fixedPresheaf Q Y r)
local notation "FX" => Functor.mapDerivedCategory (formalSheaf X)
local notation "FY" => Functor.mapDerivedCategory (formalSheaf Y)
local notation "W" => push a g

section Abstract

variable {I J : Type*} [Category* I] [Category* J] (N : J ⥤ I)
    {c d e f : I} {x y z w : J}

private theorem fixed {i : c ≅ d} {j : e ≅ f} {l : x ≅ y} {k : z ≅ w}
    {s : c ⟶ e} {t : d ⟶ f} {u : x ⟶ z} {v : y ⟶ w}
    {a : c ⟶ N.obj x} {b : d ⟶ N.obj y} {r : e ⟶ N.obj z} {q : f ⟶ N.obj w}
    (h : t ≫ q = b ≫ N.map v)
    (h₀ : i.hom ≫ t = s ≫ j.hom) (h₁ : l.hom ≫ v = u ≫ k.hom)
    (h₂ : a ≫ N.map l.hom = i.hom ≫ b) (h₃ : r ≫ N.map k.hom = j.hom ≫ q) :
    s ≫ r = a ≫ N.map u := by
  apply (cancel_mono (N.map k.hom)).mp
  rw [assoc, h₃, ← assoc, ← h₀, assoc, h, assoc, ← N.map_comp, ← h₁, N.map_comp,
    ← assoc a, h₂, assoc]

private theorem generic {i : c ≅ d} {j : e ≅ f} {l : x ≅ y} {k : z ≅ w}
    {s : c ⟶ e} {t : d ⟶ f} {u : x ⟶ z} {v : y ⟶ w}
    {a : c ⟶ N.obj x} {b : e ⟶ N.obj z}
    (h : s ≫ b = a ≫ N.map u)
    (h₀ : s ≫ j.hom = i.hom ≫ t) (h₁ : u ≫ k.hom = l.hom ≫ v) :
    t ≫ j.inv ≫ b ≫ N.map k.hom = (i.inv ≫ a ≫ N.map l.hom) ≫ N.map v := by
  apply (cancel_epi i.hom).mp
  rw [← assoc, ← h₀, assoc, j.hom_inv_id_assoc, ← assoc, h, assoc, ← N.map_comp, h₁,
    N.map_comp, assoc, assoc, i.hom_inv_id_assoc]

end Abstract

theorem fixedChange_step (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    fixedStep P X hs r o ≫ fixedChange a g o v hp hq hs ht r =
      fixedChange a g o v hp hq hs ht (r+1) ≫ (W).map (fixedStep Q Y ht r v) :=
  fixed (W) (arcChange_step a g r) (fixedArc_step X o hp hs r) (fixedArc_step Y v hq ht r)
    (fixedChange_arc a g o v hp hq hs ht (r+1)) (fixedChange_arc a g o v hp hq hs ht r)

theorem genericChange_step (hp : DeltaRing.IsPerfect p.val B) (hq : DeltaRing.IsPerfect p.val D)
    (hs : SmoothPadic P X) (ht : SmoothPadic Q Y) (r : ℕ+) :
    RpsiStep P hp X hs r ≫ genericChange a g o v hp hq hs ht r =
      genericChange a g o v hp hq hs ht (r+1) ≫ (W).map (RpsiStep Q hq Y ht r) :=
  generic (W) (arcChange_step a g r) (arcNearby_step X o hp hs r) (arcNearby_step Y v hq ht r)

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
