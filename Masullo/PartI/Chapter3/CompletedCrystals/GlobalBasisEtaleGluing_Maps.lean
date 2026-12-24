module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_FramedMaps

/-! # The sheaf of morphisms on arbitrary affine tests -/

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

namespace Sample
variable (P Q : Sample A B) {A' B' : Cart (levelsAt V)} {g : U ⟶ V}
  (a : Move (applyTest g) A A') (b : Move (applyTest g) B B')

/-- Pull a sample back across a commutative square of test presentations. -/
structure Restriction (P : Sample A B) (a : Move (applyTest g) A A') (b : Move (applyTest g) B B') where
  D : Sample A' B'
  p : P.V ⟶ D.V
  eq : P.f ≫ p = g ≫ D.f
  c : Move (applyTest p) P.Z D.Z
  right (s y) : c.app s (P.b.app s y) = D.b.app s (b.app s y)
  left (s x) : c.app s (P.m.hom.app s (P.a.app s x)) = D.m.hom.app s (D.a.app s (a.app s x))

theorem restrictTo (p : P.V ⟶ W) (q : V ⟶ W) (w : P.f ≫ p = g ≫ q)
    (x : Spec V.pres.ring.obj) (he : q.val.base.hom.hom.Etale)
    (hx : x ∈ Set.range (Spec.map q.val.base.hom)) :
    ∃ R : Restriction P a b, R.D.f.val.base.hom.hom.Etale ∧
      x ∈ Set.range (Spec.map R.D.f.val.base.hom) := by
  let u := Move.unit (exists_extension (applyTest p)).some P.X
  let v := Move.unit (exists_extension (applyTest p)).some P.Z
  obtain ⟨l,hl⟩ := a.factor (P.a.comp u (square w)) (g := applyTest q) rfl
  obtain ⟨k,hk⟩ := b.factor (P.b.comp v (square w)) (g := applyTest q) rfl
  obtain ⟨m,hm⟩ := u.push v P.m
  exact ⟨⟨⟨W,q,_,_,l,k,m⟩,p,w,v,fun i y => (hk i y).symm,
    fun i x => (hm i _).symm.trans (congrArg (m.hom.app i) (hl i x).symm)⟩,he,hx⟩

variable {a b P Q}
theorem Restriction.compatible (R : Restriction P a b) (S : Restriction Q a b)
    (h : P.Compatible Q) : R.D.Compatible S.D := by
  intro T p q w C u v hu
  have eq : P.f ≫ R.p ≫ p = Q.f ≫ S.p ≫ q := by
    rw [← Category.assoc,R.eq,← Category.assoc Q.f,S.eq,Category.assoc,w,Category.assoc]
  let r := R.c.comp u (applyTest_comp R.p p).symm
  let t := S.c.comp v (applyTest_comp S.p q).symm
  have hh := h _ _ eq r t (fun i y =>
    (congrArg (u.app i) (R.right i y)).trans ((hu i _).trans (congrArg (v.app i) (S.right i y).symm)))

  let z := Move.unit (exists_extension (applyTest p)).some R.D.X
  obtain ⟨k,hk⟩ := S.D.a.factor (R.D.a.comp z rfl) (square w.symm)
  obtain ⟨m,hm⟩ := z.push u R.D.m
  obtain ⟨n,hn⟩ := k.push v S.D.m
  have h₁ (i x) : m.hom.app i (z.app i (R.D.a.app i x)) =
      u.app i (R.D.m.hom.app i (R.D.a.app i x)) := hm i _
  have h₂ (i x) : n.hom.app i (z.app i (R.D.a.app i x)) =
      v.app i (S.D.m.hom.app i (S.D.a.app i x)) :=
    (congrArg (n.hom.app i) (hk i x).symm).trans (hn i _)
  have e : m = n := (a.comp (R.D.a.comp z rfl) rfl).ext _ _ fun i x =>
    (h₁ i _).trans ((congrArg (u.app i) (R.left i x).symm).trans
      ((hh i x).trans ((congrArg (v.app i) (S.left i x)).trans (h₂ i _).symm)))
  subst n
  exact fun i x => (h₁ i x).symm.trans (h₂ i x)

variable {I : Type*} (D : I → Sample A B)

theorem refinements (hc : Covers (fun i => (D i).f))
    {A' B' : Cart (levelsAt V)} {g : U ⟶ V}
    (a : Move (applyTest g) A A') (b : Move (applyTest g) B B') :
    Covers (fun r : Σ i, Restriction (D i) a b => r.2.D.f) := by
  intro x
  obtain ⟨i,W,p,q,w,he,hx⟩ := hc.lift g x
  obtain ⟨R,e,t⟩ := (D i).restrictTo a b p q w x he hx
  exact ⟨⟨i,R⟩,e,t⟩

theorem detect (hc : Covers (fun i => (D i).f)) (l m : A ⟶ B)
    (h : ∀ i s x, (D i).b.app s (l.hom.app s x) = (D i).b.app s (m.hom.app s x)) : l = m := by
  obtain ⟨s,hs,ht⟩ := principal_frames U
  refine (levelThickening U.pres.ring U.pres.list).detect s hs l m fun r => ?_
  obtain ⟨V,g,hg,O,L,hL,v,rfl⟩ := ht r
  let H : BaseChart Y := ⟨O,L,hL,v⟩
  let u := Move.unit (exists_extension (applyTest g)).some A
  let z := Move.unit (exists_extension (applyTest g)).some B
  obtain ⟨k,hk⟩ := u.push z l
  obtain ⟨n,hn⟩ := u.push z m
  obtain ⟨t,j,he,hw⟩ := (refinements D hc u z).finite
  have eq : k = n := by
    refine BaseChart.separated (O := H) (fun i => (j i).2.D) he hw k n ?_
    intro i
    let R := (j i).2
    obtain ⟨a',ha⟩ := R.D.a.push R.D.b k
    obtain ⟨b',hb⟩ := R.D.a.push R.D.b n
    have e : a' = b' := (u.comp R.D.a rfl).ext _ _ fun d x =>
      (ha d _).trans ((congrArg (R.D.b.app d) (hk d x)).trans
        ((R.right d _).symm.trans ((congrArg (R.c.app d) (h (j i).1 d x)).trans
          ((R.right d _).trans ((congrArg (R.D.b.app d) (hn d x).symm).trans (hb d _).symm)))))
    subst b'
    exact fun d x => (ha d x).symm.trans (hb d x)
  subst n
  obtain ⟨p,hp,he⟩ := factor hg
  exact ⟨_,_,_,hp,he,_,_,u,z,fun i x => (hk i x).symm.trans (hn i x)⟩

end Sample

theorem separated {I : Type*} {T : I → Test Y} {f : ∀ i, U ⟶ T i} (hc : Covers f)
    {C : ∀ i, Cart (levelsAt (T i))} (b : ∀ i, Move (applyTest (f i)) B (C i))
    (l m : A ⟶ B) (h : ∀ i s x, (b i).app s (l.hom.app s x) =
      (b i).app s (m.hom.app s x)) : l = m := by
  let a (i) := Move.unit (exists_extension (applyTest (f i))).some A
  exact Sample.detect (fun i => ⟨_,f i,_,_,a i,b i,((a i).push (b i) l).choose⟩) hc l m h

theorem separatedMove {I : Type*} {T : I → Test Y} {f : ∀ i, U ⟶ T i} (hc : Covers f)
    {C : ∀ i, Cart (levelsAt (T i))} (b : ∀ i, Move (applyTest (f i)) B (C i))
    {R : Shapeᵒᵖᵒᵖ ⥤ CommRingCat.{0}} {M : Cart R} {p : R ⟶ levelsAt U} (a z : Move p M B)
    (h : ∀ i s x, (b i).app s (a.app s x) = (b i).app s (z.app s x)) (s x) :
    a.app s x = z.app s x := by
  obtain ⟨e,he⟩ := a.compare z
  have eq : e.hom = 𝟙 B := by
    refine separated hc b _ _ fun i => ?_
    obtain ⟨l,hl⟩ := (b i).push (b i) e.hom
    have el : l = 𝟙 _ := (a.comp (b i) rfl).ext _ _ fun j y =>
      (hl j _).trans ((congrArg ((b i).app j) (he j y)).trans (h i j y).symm)
    subst l
    exact fun j y => (hl j y).symm
  exact (congrArg (fun t => t.hom.app s (a.app s x)) eq.symm).trans (he s x)

namespace Sample
variable {I : Type*} (D : I → Sample A B)

theorem extendFits (hc : Covers (fun i => (D i).f)) (l : A ⟶ B)
    (hl : ∀ i, (D i).Fits l) (P : Sample A B) (h : ∀ i, (D i).Compatible P) : P.Fits l := by
  obtain ⟨k,hk⟩ := P.a.push P.b l
  have eq : k = P.m := by
    let E := fun r : Σ i, Restriction (D i) P.a P.b => r.2.D
    refine separated (refinements D hc P.a P.b) (fun r => (E r).b) _ _ fun r => ?_
    let R := r.2
    obtain ⟨m,hm⟩ := R.D.a.push R.D.b k
    obtain ⟨n,hn⟩ := R.D.a.push R.D.b P.m
    have e : m = n := (P.a.comp R.D.a rfl).ext _ _ fun s x =>
      (hm s _).trans ((congrArg (R.D.b.app s) (hk s x)).trans
        ((R.right s _).symm.trans ((congrArg (R.c.app s) (hl r.1 s x).symm).trans
          ((h r.1 _ _ R.eq R.c R.D.b R.right s x).trans (hn s _).symm))))
    subst n
    exact fun s x => (hm s x).symm.trans (hn s x)
  subst k
  exact hk

theorem framed (hc : Covers (fun i => (D i).f)) (h : ∀ i j, (D i).Compatible (D j))
    (hU : Framed U) : ∃ l : A ⟶ B, ∀ i, (D i).Fits l := by
  obtain ⟨F,L,hL,v,rfl⟩ := hU
  obtain ⟨s,j,he,ht⟩ := hc.finite
  obtain ⟨l,hl⟩ := BaseChart.glue (O := ⟨F,L,hL,v⟩) (fun i => D (j i)) he ht
    (fun i k => h _ _)
  exact ⟨l,fun i => extendFits (fun r => D (j r)) ht l hl _ (fun _ => h _ i)⟩
end Sample

namespace Sample
variable {I : Type*} (D : I → Sample A B) (P Q : Sample A B)

theorem agree (hc : Covers (fun i => (D i).f)) (hP : ∀ i, (D i).Compatible P)
    (hQ : ∀ i, (D i).Compatible Q) : P.Compatible Q := by
  intro T p q w C u v hu
  let a := Move.unit (exists_extension (applyTest p)).some P.X
  obtain ⟨a',ha'⟩ := Q.a.factor (P.a.comp a rfl) (square w.symm)
  obtain ⟨m,hm⟩ := a.push u P.m
  obtain ⟨n,hn⟩ := a'.push v Q.m
  let c := P.a.comp a (applyTest_comp P.f p).symm
  let b := P.b.comp u (applyTest_comp P.f p).symm
  have h₁ (i x) : m.hom.app i (c.app i x) = u.app i (P.m.hom.app i (P.a.app i x)) := hm i _
  have h₂ (i x) : n.hom.app i (c.app i x) = v.app i (Q.m.hom.app i (Q.a.app i x)) :=
    (congrArg (n.hom.app i) (ha' i x).symm).trans (hn i _)
  have eq : m = n := by
    refine separated (refinements D hc c b) (fun r => r.2.D.b) _ _ fun r => ?_
    let R := r.2
    obtain ⟨l,hl⟩ := R.D.a.push R.D.b m
    obtain ⟨k,hk⟩ := R.D.a.push R.D.b n
    have hh := hP r.1 R.p (p ≫ R.D.f) (R.eq.trans (Category.assoc _ _ _))
      R.c (u.comp R.D.b (applyTest_comp _ _).symm) R.right
    have hh' := hQ r.1 R.p (q ≫ R.D.f) (R.eq.trans
      ((congrArg (· ≫ R.D.f) w).trans (Category.assoc _ _ _))) R.c
      (v.comp R.D.b (applyTest_comp _ _).symm)
      (fun i y => (R.right i y).trans (congrArg (R.D.b.app i) (hu i y)))
    have e : l = k := (c.comp R.D.a rfl).ext _ _ fun i x =>
      (hl i _).trans ((congrArg (R.D.b.app i) (h₁ i x)).trans ((hh i x).symm.trans
        ((hh' i x).trans ((congrArg (R.D.b.app i) (h₂ i x).symm).trans (hk i _).symm))))
    subst k
    exact fun i x => (hl i x).symm.trans (hk i x)
  subst n
  exact fun i x => (h₁ i x).symm.trans (h₂ i x)

theorem localize (hc : Covers (fun i => (D i).f)) (h : ∀ i j, (D i).Compatible (D j))
    (f : U ⟶ V) (hv : Framed V) : ∃ P : Sample A B, (∀ i, (D i).Compatible P) ∧
      ∀ r, IsPrincipal r f → IsPrincipal r P.f := by
  let a := Move.unit (exists_extension (applyTest f)).some A
  let b := Move.unit (exists_extension (applyTest f)).some B
  obtain ⟨m,hm⟩ := framed (fun r : Σ i, Restriction (D i) a b => r.2.D)
    (refinements D hc a b) (fun i j => i.2.compatible j.2 (h i.1 j.1)) hv
  refine ⟨⟨_,f,_,_,a,b,m⟩,?_,fun _ e => e⟩
  intro i T p q w C u v he
  let c := Move.unit (exists_extension (applyTest p)).some (D i).X
  obtain ⟨z,hz⟩ := a.factor ((D i).a.comp c (square w)) (g := applyTest q) rfl
  obtain ⟨k,hk⟩ := c.push u (D i).m
  let R : Restriction (D i) a b :=
    ⟨⟨_,q,_,_,z,v,k⟩,p,w,u,he,fun j x =>
      (hk j _).symm.trans (congrArg (k.hom.app j) (hz j x).symm)⟩
  exact fun j x => (R.left j x).trans (hm ⟨i,R⟩ j _)

/-- Compatible maps on an arbitrary étale family of tests descend uniquely. -/
theorem glue (hc : Covers (fun i => (D i).f)) (h : ∀ i j, (D i).Compatible (D j)) :
    ∃! l : A ⟶ B, ∀ i, (D i).Fits l := by
  obtain ⟨s,hs,ht⟩ := principal_frames U
  have get (r : s) : ∃ P : Sample A B, IsPrincipal r.val P.f ∧ ∀ i, (D i).Compatible P := by
    obtain ⟨V,f,hf,hv⟩ := ht r
    obtain ⟨P,hP,e⟩ := localize D hc h f hv
    exact ⟨P,e _ hf,hP⟩
  choose P hp hP using get
  obtain ⟨l,hl⟩ := glueOpen hs P hp (fun r t => agree D _ _ hc (hP r) (hP t))
  have he (i) := extendFits P (principal_covers hs _ hp) l hl (D i)
    (fun r => agree D _ _ hc (hP r) (fun j => h j i))
  exact ⟨l,he,fun m hm => detect D hc _ _ fun i s x => (hm i s x).symm.trans (he i s x)⟩

end Sample

end Masullo.Complete.Crystals.GlobalBasis
