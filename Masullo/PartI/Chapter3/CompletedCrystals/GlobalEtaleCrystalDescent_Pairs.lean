module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Atlas
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Transport
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_TripleOpen

/-! # Simultaneous descent on a cover of tests with local evaluations -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

local notation "Labels" Y:arg => Label (etaleRings Y)
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y
local notation "objAt" M:arg L:arg => Functor.obj (atRow (labelLevels _) L) M
variable {M : Cart (overLabels Y)} {L N J' : Labels Y}

variable {r t v : U.pres.ring.obj}

/-- An object with compatible evaluations, on a principal open of a test. -/
structure PieceSystem (M : Cart (overLabels Y)) (U : Test Y) (r : U.pres.ring.obj) where
  V : Test Y
  f : U ⟶ V
  hl : IsPrincipal r f
  P : Profile M V

namespace PieceSystem
variable (D : PieceSystem M U r) (E : PieceSystem M U t) (F : PieceSystem M U v)

@[expose] def entry : Entry U r := ⟨D.V,D.f,D.hl,D.P.X⟩

@[expose] def edge (p : D.V ⟶ E.V) (w : D.f ≫ p = E.f) : D.entry.Edge E.entry :=
  ⟨p,w,D.P.transport E.P p⟩

theorem double :
    ∃ (T : PieceSystem M U (r*t)) (p : D.V ⟶ T.V) (q : E.V ⟶ T.V),
      D.f ≫ p = T.f ∧ E.f ≫ q = T.f := by
  obtain ⟨V,p,q,w,h⟩ := double_open D.hl E.hl
  let a := Move.unit (exists_extension (applyTest p)).some D.P.X
  exact ⟨⟨V,_,h,D.P.extend p a⟩,p,q,rfl,w.symm⟩

theorem paths {u : U.pres.ring.obj} (G : PieceSystem M U u)
    (a : D.V ⟶ E.V) (b : E.V ⟶ G.V) (c : D.V ⟶ F.V) (d : F.V ⟶ G.V)
    (ha : D.f ≫ a = E.f) (hb : E.f ≫ b = G.f)
    (hc : D.f ≫ c = F.f) (hd : F.f ≫ d = G.f) (i x) :
    (E.P.transport G.P b).app i ((D.P.transport E.P a).app i x) =
      (F.P.transport G.P d).app i ((D.P.transport F.P c).app i x) := by
  have w : a ≫ b = c ≫ d := principal_ext D.hl _ _
    (by rw [← Category.assoc,ha,hb,← Category.assoc,hc,hd])
  exact (D.P.transport_comp E.P G.P a b w i x).trans
    (D.P.transport_comp F.P G.P c d rfl i x).symm

variable {s : Finset U.pres.ring.obj} (P : (i : s) → PieceSystem M U i.val)

/-- A simultaneous choice of systems on the double opens. -/
structure Pairs where
  Q (i j : s) : PieceSystem M U (i.val*j.val)
  p (i j : s) : (P i).V ⟶ (Q i j).V
  q (i j : s) : (P j).V ⟶ (Q i j).V
  hp (i j) : (P i).f ≫ p i j = (Q i j).f
  hq (i j) : (P j).f ≫ q i j = (Q i j).f

theorem pairs : Nonempty (Pairs P) := by
  choose Q p q hp hq using fun i j => (P i).double (P j)
  exact ⟨⟨Q,p,q,hp,hq⟩⟩

namespace Pairs
variable {P} (H : Pairs P)

@[expose] def atlas : Atlas U s :=
  ⟨fun i => (P i).entry,fun i j => (H.Q i j).entry,
    fun i j => (P i).edge (H.Q i j) (H.p i j) (H.hp i j),
    fun i j => (P j).edge (H.Q i j) (H.q i j) (H.hq i j)⟩

theorem diagonal (i : s) (m x) :
    (H.atlas.left i i).move.app m x = (H.atlas.right i i).move.app m x := by
  have w := principal_ext (P i).hl _ _ ((H.hp i i).trans (H.hq i i).symm)
  exact congrArg (fun p => ((P i).P.transport (H.Q i i).P p).app m x) w

theorem cone (i j k : s) : Nonempty (H.atlas.Cone i j k) := by
  obtain ⟨T,u,hu,a,b,c,ha,hb,hc⟩ :=
    triple_open (H.Q i j).hl (H.Q i k).hl (H.Q j k).hl
  let z := Move.unit (exists_extension (applyTest a)).some (H.Q i j).P.X
  let G : PieceSystem M U (i.val*(j.val*k.val)) := ⟨T,u,hu,(H.Q i j).P.extend a z⟩
  exact ⟨⟨G.entry,(H.Q i j).edge G a ha,(H.Q i k).edge G b hb,(H.Q j k).edge G c hc,
    (P i).paths (H.Q i j) (H.Q i k) G (H.p i j) a (H.p i k) b (H.hp i j) ha (H.hp i k) hb,
    (P j).paths (H.Q i j) (H.Q j k) G (H.q i j) a (H.p j k) c (H.hq i j) ha (H.hp j k) hc,
    (P k).paths (H.Q i k) (H.Q j k) G (H.q i k) b (H.q j k) c (H.hq i k) hb (H.hq j k) hc⟩⟩

end Pairs
end PieceSystem
end Rows
end Masullo.Complete.Crystals.EtaleDescent
