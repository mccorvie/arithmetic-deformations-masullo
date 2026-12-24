module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Match

/-! # Passing from framed presentations to arbitrary tests -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

namespace Partial
variable {r t v : U.pres.ring.obj}

/-- An object with compatible evaluations, on a principal open of a test. -/
structure OpenPiece (D : Partial Y) (U : Test Y) (r : U.pres.ring.obj) where
  V : Test Y
  f : U ⟶ V
  hl : IsPrincipal r f
  P : D.Solution V

namespace OpenPiece
variable {R : Partial Y}
variable (D : OpenPiece R U r) (E : OpenPiece R U t) (F : OpenPiece R U v)

@[expose] def entry : Entry U r := ⟨D.V,D.f,D.hl,D.P.X⟩

@[expose] def edge (p : D.V ⟶ E.V) (w : D.f ≫ p = E.f) : D.entry.Edge E.entry :=
  ⟨p,w,D.P.transport E.P p⟩

theorem double :
    ∃ (T : OpenPiece R U (r*t)) (p : D.V ⟶ T.V) (q : E.V ⟶ T.V),
      D.f ≫ p = T.f ∧ E.f ≫ q = T.f := by
  obtain ⟨V,p,q,w,h⟩ := double_open D.hl E.hl
  obtain ⟨A⟩ := D.P.extend p
  exact ⟨⟨V,_,h,A⟩,p,q,rfl,w.symm⟩

theorem paths {u : U.pres.ring.obj} (G : OpenPiece R U u)
    (a : D.V ⟶ E.V) (b : E.V ⟶ G.V) (c : D.V ⟶ F.V) (d : F.V ⟶ G.V)
    (ha : D.f ≫ a = E.f) (hb : E.f ≫ b = G.f)
    (hc : D.f ≫ c = F.f) (hd : F.f ≫ d = G.f) (i x) :
    (E.P.transport G.P b).app i ((D.P.transport E.P a).app i x) =
      (F.P.transport G.P d).app i ((D.P.transport F.P c).app i x) := by
  have w : a ≫ b = c ≫ d := principal_ext D.hl _ _
    (by rw [← Category.assoc,ha,hb,← Category.assoc,hc,hd])
  exact (D.P.comp E.P G.P a b w i x).trans
    (D.P.comp F.P G.P c d rfl i x).symm

variable {s : Finset U.pres.ring.obj} (P : (i : s) → OpenPiece R U i.val)

/-- A simultaneous choice of systems on the double opens. -/
structure Pairs where
  Q (i j : s) : OpenPiece R U (i.val*j.val)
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
  obtain ⟨Z⟩ := (H.Q i j).P.extend a
  let G : OpenPiece R U (i.val*(j.val*k.val)) := ⟨T,u,hu,Z⟩
  exact ⟨⟨G.entry,(H.Q i j).edge G a ha,(H.Q i k).edge G b hb,(H.Q j k).edge G c hc,
    (P i).paths (H.Q i j) (H.Q i k) G (H.p i j) a (H.p i k) b (H.hp i j) ha (H.hp i k) hb,
    (P j).paths (H.Q i j) (H.Q j k) G (H.q i j) a (H.p j k) c (H.hq i j) ha (H.hp j k) hc,
    (P k).paths (H.Q i k) (H.Q j k) G (H.q i k) b (H.q j k) c (H.hq i k) hb (H.hq j k) hc⟩⟩

end Pairs

include P in
theorem solveOpen (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤) :
    Nonempty (R.Solution U) := by
  obtain ⟨H⟩ := pairs P
  obtain ⟨X,_,_,a,h⟩ := H.atlas.descend hs H.diagonal H.cone
  refine solve (f := fun i => (P i).f) (A := X) (fun i => (P i).P) a
    (principal_covers hs _ fun i => (P i).hl) ?_
  intro i j V g k w hv
  have hu : IsUnit (((P i).f ≫ g).val.base.hom (i.val*j.val)) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · exact (principal_unit (P i).hl (dvd_refl _)).map g.val.base.hom.hom
    · rw [w]
      exact (principal_unit (P j).hl (dvd_refl _)).map k.val.base.hom.hom
  obtain ⟨W,u,v,huv,he,_⟩ := receive_more (H.Q i j).hl _ hu
  have e₁ : H.p i j ≫ u = g ≫ v := principal_ext (P i).hl _ _
    (by rw [← Category.assoc,H.hp,huv,Category.assoc])
  have e₂ : H.q i j ≫ u = k ≫ v := principal_ext (P j).hl _ _
    (by rw [← Category.assoc,H.hq,huv,w,Category.assoc])
  exact throughDouble (P i).P (P j).P (H.Q i j).P (a i) (a j)
    (H.p i j) (H.q i j) (h i j) g k w hv u v he e₁ e₂

end OpenPiece

/-- Reduction to framed affines, allowing different frames on intersecting opens. -/
theorem ofFramed (D : Partial Y) (h : ∀ V, Framed V → Nonempty (D.Solution V)) (U : Test Y) :
    Nonempty (D.Solution U) := by
  obtain ⟨s,hs,ht⟩ := principal_frames U
  have get (i : s) : Nonempty (OpenPiece D U i.val) := by
    obtain ⟨V,f,hf,hv⟩ := ht i
    exact ⟨⟨V,f,hf,(h V hv).some⟩⟩
  exact OpenPiece.solveOpen (fun i => (get i).some) hs
end Partial

end Masullo.Complete.Crystals.GlobalBasis
