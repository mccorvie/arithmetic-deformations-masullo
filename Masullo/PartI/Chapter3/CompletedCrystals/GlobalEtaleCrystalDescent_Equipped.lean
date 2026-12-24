module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Overlap

/-! # Compatible evaluations on the descended system -/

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

variable {s : Finset U.pres.ring.obj}

/-- An object identified over a principal cover with systems equipped
with evaluations. Agreement is checked on every common receiving test. -/
structure Equipped (P : (i : s) → PieceSystem M U i.val) (X : Cart (levelsAt U)) where
  a (i : s) : Move (applyTest (P i).f) X (P i).P.X
  agree (i j : s) {V : Test Y} {C : Cart (levelsAt V)} {L : Labels Y}
    (g : (P i).V ⟶ V) (k : (P j).V ⟶ V) (w : (P i).f ≫ g = (P j).f ≫ k)
    (c : Move (applyTest g) (P i).P.X C) (d : Move (applyTest k) (P j).P.X C)
    (hc : ∀ m x, c.app m ((a i).app m x) = d.app m ((a j).app m x)) (o : OpenAt L V) (m x) :
    ((P i).P.read g c o).app m x = ((P j).P.read k d o).app m x

theorem equipped (P : (i : s) → PieceSystem M U i.val)
    (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤) :
    ∃ X, Nonempty (Equipped P X) := by
  obtain ⟨H⟩ := PieceSystem.pairs P
  obtain ⟨X,_,_,a,h⟩ := H.atlas.descend hs H.diagonal H.cone
  exact ⟨X,⟨⟨a,fun i j _ _ _ g k w c d hc o =>
    (P i).overlap (P j) (H.Q i j) (H.p i j) (H.q i j) (a i) (a j)
      (H.hp i j) (H.hq i j) (h i j) g k w c d hc o⟩⟩⟩

namespace Equipped
variable {P : (i : s) → PieceSystem M U i.val} {X : Cart (levelsAt U)} (H : Equipped P X)
  {C : Cart (levelsAt V)} (f : U ⟶ V) (b : Move (applyTest f) X C)

/-- An extension on a receiving test which also comes from a piece. -/
structure Sample where
  i : s
  W : Test Y
  T : Cart (levelsAt W)
  u : V ⟶ W
  v : (P i).V ⟶ W
  eq : (P i).f ≫ v = f ≫ u
  c : Move (applyTest u) C T
  d : Move (applyTest v) (P i).P.X T
  match_gen (m x) : d.app m ((H.a i).app m x) = c.app m (b.app m x)

theorem cover (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤) :
    ∃ z : Finset V.pres.ring.obj, Ideal.span (z : Set V.pres.ring.obj) = ⊤ ∧
      ∀ y : z, ∃ A : H.Sample f b, IsPrincipal y.val A.u := by
  classical
  let p := f.val.base.hom.hom
  refine ⟨s.image p,by rw [Finset.coe_image,← Ideal.map_span,hs,Ideal.map_top],?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
  let i : s := ⟨r,hr⟩
  obtain ⟨W,v,u,w,hu⟩ := inverse_image (P i).hl f
  let c := Move.unit (exists_extension (applyTest u)).some C
  have e := (applyTest_comp (P i).f v).symm.trans
    ((congrArg applyTest w).trans (applyTest_comp f u))
  obtain ⟨d,hd⟩ := (H.a i).factor (b.comp c rfl) e
  exact ⟨⟨i,W,_,u,v,w,c,d,hd⟩,hu⟩

variable (o : OpenAt L V)

@[expose] def view (A : H.Sample f b) : View (leg o.arrow) (objAt M L) C :=
  ⟨A.W,A.u,A.T,changeMove ((P A.i).P.read A.v A.d (o.post A.u))
    (leg_post o.arrow A.u).symm,A.c⟩

theorem views_compatible (A B : H.Sample f b) :
    (H.view f b o A).Compatible (H.view f b o B) := by
  intro W u v w Z c d hc m x
  change A.W ⟶ W at u
  change B.W ⟶ W at v
  let l := A.d.comp c (applyTest_comp A.v u).symm
  let r := B.d.comp d (applyTest_comp B.v v).symm
  let t := (o.post A.u).post u
  have he : (P A.i).f ≫ A.v ≫ u = (P B.i).f ≫ B.v ≫ v := by
    change A.u ≫ u = B.u ≫ v at w
    rw [← Category.assoc,A.eq,← Category.assoc (P B.i).f,B.eq,Category.assoc,w,Category.assoc]
  have hz (k y) : l.app k ((H.a A.i).app k y) = r.app k ((H.a B.i).app k y) :=
    (congrArg (c.app k) (A.match_gen k y)).trans ((hc k _).trans
      (congrArg (d.app k) (B.match_gen k y).symm))
  have h₁ := (P A.i).P.same_chart A.v A.d (o.post A.u) _ l t u rfl c (fun _ _ => rfl)
  have h₂ := (P B.i).P.same_chart B.v B.d (o.post B.u) _ r t v rfl d (fun _ _ => rfl)
  exact (h₁ m x).trans ((H.agree _ _ _ _ he l r hz t m x).trans (h₂ m x).symm)

theorem read_exists (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤) :
    ∃ a : Move (leg o.arrow) (objAt M L) C, ∀ A : H.Sample f b, (H.view f b o A).Fits a := by
  obtain ⟨z,hz,h⟩ := H.cover f b hs
  choose A hA using h
  obtain ⟨a,ha⟩ := View.glue (fun i => H.view f b o (A i)) hz hA
    (fun i j => H.views_compatible f b o _ _)
  exact ⟨a,fun B => ha _ fun i => H.views_compatible f b o (A i) B⟩

def read (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤) :
    Move (leg o.arrow) (objAt M L) C := (H.read_exists f b o hs).choose

theorem read_apply (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    (A : H.Sample f b) (k x) :
    A.c.app k ((H.read f b o hs).app k x) =
      ((P A.i).P.read A.v A.d (o.post A.u)).app k x :=
  (H.read_exists f b o hs).choose_spec A k x

theorem law (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤)
    {D : Cart (levelsAt W)} (g : U ⟶ W) (c : Move (applyTest g) X D) (t : OpenAt N W)
    (u : V ⟶ W) (a : L ⟶ N) (w : f ≫ u = g) (z : Move (applyTest u) C D)
    (hz : ∀ i x, z.app i (b.app i x) = c.app i x) (i x) :
    z.app i ((H.read f b o hs).app i x) =
      (H.read g c t hs).app i ((step M a).app i x) := by
  have eq : (rows (labelLevels Y)).map a ≫ leg t.arrow = leg o.arrow ≫ applyTest u :=
    (leg_comp a t.arrow).trans ((congrArg leg (unique_from_open o.open_ _ _)).trans
      (leg_post o.arrow u).symm)
  obtain ⟨s',hs',h⟩ := H.cover g c hs
  refine detect_move ((H.read f b o hs).comp z rfl)
    ((step M a).comp (H.read g c t hs) eq) s' hs' ?_ i x
  intro r hr
  obtain ⟨A,hA⟩ := h ⟨r,hr⟩
  let B : H.Sample f b :=
    ⟨A.i,A.W,A.T,u ≫ A.u,A.v,A.eq.trans (by rw [← Category.assoc,w]),
      z.comp A.c (applyTest_comp u A.u).symm,A.d,
      fun k y => (A.match_gen k y).trans (congrArg (A.c.app k) (hz k y).symm)⟩
  refine ⟨_,_,hA,_,A.c,fun k y => ?_⟩
  have he := (P A.i).P.law A.v A.d (o.post (u ≫ A.u)) A.v A.d (t.post A.u)
    (𝟙 _) a (Category.comp_id _) (idle A.T) (fun _ _ => idle_app _ _ _) k y
  exact (H.read_apply f b o hs B k y).trans ((idle_app A.T k _).symm.trans
    (he.trans (H.read_apply g c t hs A k _).symm))

def profile (hs : Ideal.span (s : Set U.pres.ring.obj) = ⊤) : Profile M U where
  X := X
  read f b o := H.read f b o hs
  law f b o := H.law f b o hs

end Equipped
end Rows
end Masullo.Complete.Crystals.EtaleDescent
