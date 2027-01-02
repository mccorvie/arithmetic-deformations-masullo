module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTilt_Ring
public import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Exact sequences of Witt vectors

Paper: BMS Proposition 9.14, pp. 77–80; Complete Theorem I.3.5.3.1, pp. 102–103. An exact sequence
`0 ⟶ B ⟶ C₁ × C₂ ⟶ C₃ ⟶ 0` of rings, where the last map is a difference of ring maps, stays
exact for Witt vectors of finite length and for all Witt vectors. The first three assertions hold in
each Witt coordinate. Surjectivity of the difference is not a coordinatewise statement. For finite
length it follows by induction from the Verschiebung `W_n ⟶ W_{n+1}`, whose image consists of the
vectors with first coordinate zero. For all Witt vectors we use that the restriction maps
`W_{n+1}(B) ⟶ W_n(B)` are surjective. No assumption on the characteristic is made.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory CategoryTheory.Limits Opposite

section Exact

variable {p : ℕ} [hp : Fact p.Prime] {B C₁ C₂ C₃ : Type} [CommRing B] [CommRing C₁] [CommRing C₂]
  [CommRing C₃] {r₁ : B →+* C₁} {r₂ : B →+* C₂} {s₁ : C₁ →+* C₃} {s₂ : C₂ →+* C₃}

private theorem verschiebung_of_zero {A : Type} [CommRing A] (n : ℕ)
    (x : TruncatedWittVector p (n + 1) A) (h : x.coeff 0 = 0) :
    ∃ y, TruncatedWittVector.verschiebung n y = x := by
  refine ⟨TruncatedWittVector.mk p fun i => x.coeff i.succ, TruncatedWittVector.ext fun i => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [TruncatedWittVector.verschiebung_coeff_zero, h]
  · rw [TruncatedWittVector.verschiebung_coeff_succ, TruncatedWittVector.coeff_mk]

private theorem truncated_split (h : PairExact r₁ r₂ s₁ s₂) (n : ℕ) :
    ∀ z : TruncatedWittVector p n C₃, ∃ x y,
      TruncatedWittVector.map n s₁ x - TruncatedWittVector.map n s₂ y = z := by
  induction n with
  | zero => exact fun z => ⟨0, 0, TruncatedWittVector.ext fun i => i.elim0⟩
  | succ n ih =>
    intro z
    obtain ⟨a, b, hab⟩ := h.split (z.coeff 0)
    let x : TruncatedWittVector p (n + 1) C₁ := WittVector.truncate _ (WittVector.teichmuller p a)
    let y : TruncatedWittVector p (n + 1) C₂ := WittVector.truncate _ (WittVector.teichmuller p b)
    have hx : TruncatedWittVector.constantCoeff x = a :=
      (TruncatedWittVector.constantCoeff_apply x).trans
        ((WittVector.coeff_truncate _ _).trans (WittVector.teichmuller_coeff_zero p a))
    have hy : TruncatedWittVector.constantCoeff y = b :=
      (TruncatedWittVector.constantCoeff_apply y).trans
        ((WittVector.coeff_truncate _ _).trans (WittVector.teichmuller_coeff_zero p b))
    obtain ⟨w, hw⟩ := verschiebung_of_zero n
      (z - (TruncatedWittVector.map _ s₁ x - TruncatedWittVector.map _ s₂ y)) (by
        rw [← TruncatedWittVector.constantCoeff_apply, map_sub, map_sub,
          TruncatedWittVector.constantCoeff_map, TruncatedWittVector.constantCoeff_map, hx, hy, hab,
          TruncatedWittVector.constantCoeff_apply, sub_self])
    obtain ⟨u, v, rfl⟩ := ih w
    refine ⟨x + TruncatedWittVector.verschiebung n u, y + TruncatedWittVector.verschiebung n v, ?_⟩
    rw [map_sub] at hw
    rw [map_add, map_add, TruncatedWittVector.map_verschiebung,
      TruncatedWittVector.map_verschiebung]
    linear_combination hw

/-- Paper: BMS Proposition 9.14, pp. 77–80. Exactness is inherited by the Witt vectors of every
finite length. -/
theorem PairExact.truncated (h : PairExact r₁ r₂ s₁ s₂) (n : ℕ) :
    PairExact (TruncatedWittVector.map (p := p) n r₁) (TruncatedWittVector.map n r₂)
      (TruncatedWittVector.map n s₁) (TruncatedWittVector.map n s₂) where
  comm b := TruncatedWittVector.ext fun i => by simp only [TruncatedWittVector.map_coeff, h.comm]
  injective b h₁ h₂ := TruncatedWittVector.ext fun i => by
    rw [TruncatedWittVector.coeff_zero]
    exact h.injective _
      (by rw [← TruncatedWittVector.map_coeff, h₁, TruncatedWittVector.coeff_zero])
      (by rw [← TruncatedWittVector.map_coeff, h₂, TruncatedWittVector.coeff_zero])
  glue x y e := by
    have hn (i : Fin n) : ∃ b, r₁ b = x.coeff i ∧ r₂ b = y.coeff i := h.glue _ _ (by
      rw [← TruncatedWittVector.map_coeff, ← TruncatedWittVector.map_coeff, e])
    choose b hb₁ hb₂ using hn
    exact ⟨TruncatedWittVector.mk p b,
      TruncatedWittVector.ext fun i => by
        rw [TruncatedWittVector.map_coeff, TruncatedWittVector.coeff_mk, hb₁],
      TruncatedWittVector.ext fun i => by
        rw [TruncatedWittVector.map_coeff, TruncatedWittVector.coeff_mk, hb₂]⟩
  split := truncated_split h n

private def glueWitt {A : Type} (x : ∀ n, TruncatedWittVector p n A) : WittVector p A :=
  WittVector.mk p fun i => (x (i + 1)).coeff (Fin.last i)

private theorem truncate_glueWitt {A : Type} [CommRing A] (x : ∀ n, TruncatedWittVector p n A)
    (h : ∀ n, TruncatedWittVector.truncate n.le_succ (x (n + 1)) = x n) (n : ℕ) :
    WittVector.truncate n (glueWitt x) = x n := by
  have ht {m k : ℕ} (hk : m ≤ k) : TruncatedWittVector.truncate hk (x k) = x m := by
    induction k, hk using Nat.le_induction with
    | base => rw [TruncatedWittVector.truncate_refl, RingHom.id_apply]
    | succ k hk ih => rw [← TruncatedWittVector.truncate_truncate hk k.le_succ, h, ih]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, glueWitt, WittVector.coeff_mk, ← ht (Nat.succ_le_of_lt i.isLt),
    TruncatedWittVector.coeff_truncate]
  rfl

private theorem witt_ext {A : Type} [CommRing A] {x y : WittVector p A}
    (h : ∀ n, WittVector.truncate n x = WittVector.truncate n y) : x = y :=
  WittVector.ext fun i => by
    have e := congrArg (TruncatedWittVector.coeff (Fin.last i)) (h (i + 1))
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at e

/-- Paper: BMS Proposition 9.14, pp. 77–80. Exactness is inherited by the ring of all Witt
vectors. -/
theorem PairExact.witt (h : PairExact r₁ r₂ s₁ s₂) :
    PairExact (WittVector.map (p := p) r₁) (WittVector.map r₂) (WittVector.map s₁)
      (WittVector.map s₂) where
  comm b := WittVector.ext fun i => by simp only [WittVector.map_coeff, h.comm]
  injective b h₁ h₂ := WittVector.ext fun i => by
    rw [WittVector.zero_coeff]
    exact h.injective _ (by rw [← WittVector.map_coeff, h₁, WittVector.zero_coeff])
      (by rw [← WittVector.map_coeff, h₂, WittVector.zero_coeff])
  glue x y e := by
    have hn (i : ℕ) : ∃ b, r₁ b = x.coeff i ∧ r₂ b = y.coeff i := h.glue _ _ (by
      rw [← WittVector.map_coeff, ← WittVector.map_coeff, e])
    choose b hb₁ hb₂ using hn
    exact ⟨WittVector.mk p b,
      WittVector.ext fun i => by rw [WittVector.map_coeff, WittVector.coeff_mk, hb₁],
      WittVector.ext fun i => by rw [WittVector.map_coeff, WittVector.coeff_mk, hb₂]⟩
  split z := by
    obtain ⟨x, y, hx, hy, hz⟩ := PairExact.tower_split (fun n => h.truncated (p := p) n)
      (fun n => TruncatedWittVector.truncate n.le_succ)
      (fun n => TruncatedWittVector.truncate n.le_succ)
      (fun n => TruncatedWittVector.truncate n.le_succ)
      (fun n => TruncatedWittVector.truncate n.le_succ)
      (fun n => TruncatedWittVector.truncate_surjective n.le_succ)
      (fun n _ => (TruncatedWittVector.map_truncate n.le_succ _ _).symm)
      (fun n _ => (TruncatedWittVector.map_truncate n.le_succ _ _).symm)
      (fun n _ => (TruncatedWittVector.map_truncate n.le_succ _ _).symm)
      (fun n _ => (TruncatedWittVector.map_truncate n.le_succ _ _).symm)
      (fun n => WittVector.truncate n z)
      (fun n => TruncatedWittVector.truncate_wittVector_truncate n.le_succ z)
    refine ⟨glueWitt x, glueWitt y, witt_ext fun n => ?_⟩
    rw [map_sub, ← TruncatedWittVector.map_wittVector_truncate,
      ← TruncatedWittVector.map_wittVector_truncate, truncate_glueWitt x hx,
      truncate_glueWitt y hy, hz]

end Exact

section Functors

variable (p : ℕ) [hp : Fact p.Prime]

/-- Witt vectors of length `n`, as a functor on all rings. -/
@[expose] def truncatedWitt (n : ℕ) : CommRingCat.{0} ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of (TruncatedWittVector p n R)
  map f := CommRingCat.ofHom (TruncatedWittVector.map n f.hom)
  map_id _ := CommRingCat.hom_ext (TruncatedWittVector.map_id n)
  map_comp f g := CommRingCat.hom_ext (TruncatedWittVector.map_comp n f.hom g.hom)

/-- All Witt vectors, as a functor on all rings. -/
@[expose] def fullWitt : CommRingCat.{0} ⥤ CommRingCat.{0} where
  obj R := CommRingCat.of (WittVector p R)
  map f := CommRingCat.ofHom (WittVector.map f.hom)
  map_id R := CommRingCat.hom_ext (WittVector.map_id R)
  map_comp f g := CommRingCat.hom_ext (WittVector.map_comp f.hom g.hom)

/-- The restriction maps between the Witt vectors of finite length. -/
@[expose] def wittRestriction {m n : ℕ} (h : m ≤ n) : truncatedWitt p n ⟶ truncatedWitt p m where
  app _ := CommRingCat.ofHom (TruncatedWittVector.truncate h)
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x =>
    (TruncatedWittVector.map_truncate h f.hom x).symm)

/-- The restriction from all Witt vectors to those of length `n`. -/
@[expose] def wittTruncation (n : ℕ) : fullWitt p ⟶ truncatedWitt p n where
  app _ := CommRingCat.ofHom (WittVector.truncate n)
  naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun x =>
    (TruncatedWittVector.map_wittVector_truncate n f.hom x).symm)

theorem wittTruncation_restriction {m n : ℕ} (h : m ≤ n) :
    wittTruncation p n ≫ wittRestriction p h = wittTruncation p m :=
  NatTrans.ext (funext fun _ => CommRingCat.hom_ext
    (TruncatedWittVector.truncate_comp_wittVector_truncate h))

/-- A natural family of maps to all Witt vectors is the same as a compatible family of maps to
the Witt vectors of finite length. -/
theorem fullWitt_lift {D : Type 1} [Category.{0} D] {F G : D ⥤ CommRingCat.{0}}
    (u : ∀ n, G ⟶ F ⋙ truncatedWitt p n)
    (h : ∀ {m n : ℕ} (i : m ≤ n), u n ≫ Functor.whiskerLeft F (wittRestriction p i) = u m) :
    ∃! v : G ⟶ F ⋙ fullWitt p, ∀ n, v ≫ Functor.whiskerLeft F (wittTruncation p n) = u n := by
  have hc (X : D) (m n : ℕ) (i : m ≤ n) :
      (TruncatedWittVector.truncate i).comp ((u n).app X).hom = ((u m).app X).hom :=
    congrArg CommRingCat.Hom.hom (NatTrans.congr_app (h i) X)
  let w (X : D) : G.obj X →+* WittVector p (F.obj X) := WittVector.lift _ (hc X)
  have hw (X : D) (n : ℕ) : (WittVector.truncate n).comp (w X) = ((u n).app X).hom :=
    WittVector.truncate_comp_lift n (hc X)
  refine ⟨{ app := fun X => CommRingCat.ofHom (w X), naturality := fun X Y f => ?_ }, ?_, ?_⟩
  · refine CommRingCat.hom_ext (WittVector.hom_ext _ _ fun n => RingHom.ext fun x => ?_)
    refine (DFunLike.congr_fun (hw Y n) _).trans
      ((ConcreteCategory.congr_hom ((u n).naturality f) x).trans ?_)
    refine (congrArg (TruncatedWittVector.map n (F.map f).hom)
      (DFunLike.congr_fun (hw X n) x).symm).trans ?_
    exact TruncatedWittVector.map_wittVector_truncate n (F.map f).hom (w X x)
  · exact fun n => NatTrans.ext (funext fun X => CommRingCat.hom_ext (hw X n))
  · intro v hv
    refine NatTrans.ext (funext fun X => CommRingCat.hom_ext (WittVector.hom_ext _ _ fun n => ?_))
    exact (congrArg CommRingCat.Hom.hom (NatTrans.congr_app (hv n) X)).trans (hw X n).symm

end Functors

end Masullo.Foundations.PrismaticSite.LocalizedTower
