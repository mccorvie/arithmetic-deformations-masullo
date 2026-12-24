module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Tuples

/-! # Localization of the module of compatible tuples -/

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

namespace Thickening
variable {K : Type} [SmallCategory K] {A : Kᵒᵖ ⥤ CommRingCat.{0}}
  {R : Type} [CommRing R] {d : Thickening A R} {s : Finset R}

namespace Parts
variable (D : Parts d s)

private theorem uniform {ι : Type} [Fintype ι] (P : ι → ℕ → Prop)
    (h : ∀ i, ∃ n, P i n) (step : ∀ i m n, P i n → P i (m+n)) :
    ∃ n, ∀ i, P i n := by
  choose n hn using h
  refine ⟨Finset.univ.sup n,fun i => ?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (s := Finset.univ)
    (f := n) (Finset.mem_univ i))
  rw [hm,Nat.add_comm]
  exact step i m _ (hn i)

section
variable (k : Kᵒᵖ) (i : s)
local notation "p" i:arg => CommRingCat.Hom.hom (NatTrans.app (localize d (Subtype.val i)) k)
local notation "xpow" i:arg n:arg => (Thickening.rep d k (Subtype.val i) ^ (n : ℕ))

private theorem power_kernel (x y : D.sections k) (h : D.proj k i x = D.proj k i y) :
    ∃ n : ℕ, xpow i n • x = xpow i n • y := by
  have e (j : s) : ∃ n : ℕ, (p j) (xpow i n) • D.proj k j x =
      (p j) (xpow i n) • D.proj k j y := by
    have hj : (D.right i j).app k (D.proj k j x) = (D.right i j).app k (D.proj k j y) :=
      (D.proj_match k i j x).symm.trans
        ((congrArg ((D.left i j).app k) h).trans (D.proj_match k i j y))
    obtain ⟨n,hn⟩ := Patch.kill ((D.right i j).base k) _ (D.loc i j k) _ _ hj
    exact ⟨n,by rw [map_pow]; exact hn⟩
  obtain ⟨n,hn⟩ := uniform (fun j n => (p j) (xpow i n) • D.proj k j x =
    (p j) (xpow i n) • D.proj k j y) e (fun j m n h => by
      rw [pow_add,map_mul,mul_smul,mul_smul,h])
  exact ⟨n,D.proj_ext _ _ hn⟩

@[expose] def Diagonal : Prop := ∀ k i x, D.Match k i i x x

private theorem extend_one (hd : D.Diagonal) (x : (D.X i).obj.obj k) (j : s) :
    ∃ n : ℕ, ∃ y, D.Match k i j ((p i) (xpow i n) • x) y ∧
      (j = i → HEq y ((p i) (xpow i n) • x)) := by
  by_cases e : j = i
  · subst j
    exact ⟨0,_,hd k i _,fun _ => HEq.rfl⟩
  obtain ⟨n,y,hy⟩ := Patch.clear ((D.right i j).base k) _ (D.loc i j k) ((D.left i j).app k x)
  refine ⟨n,y,?_,fun h => (e h).elim⟩
  unfold Match
  rw [D.mul_left,hy,← map_pow]
  exact congrArg (· • (D.left i j).app k x)
    (CategoryTheory.congr_fun (NatTrans.congr_app (D.right_eq i j) k) _).symm

private theorem extend_all (hd : D.Diagonal) (x : (D.X i).obj.obj k) :
    ∃ (n : ℕ) (y : ∀ j : s, (D.X j).obj.obj k),
      (∀ j, D.Match k i j ((p i) (xpow i n) • x) (y j)) ∧ y i = (p i) (xpow i n) • x := by
  have h := D.extend_one k i hd x
  obtain ⟨n,hn⟩ := uniform (fun j n => ∃ y, D.Match k i j ((p i) (xpow i n) • x) y ∧
      (j = i → HEq y ((p i) (xpow i n) • x))) h (by
    rintro j m n ⟨y,hy,e⟩
    rw [pow_add,map_mul,mul_smul]
    refine ⟨_,D.scale (xpow i m) hy,fun hj => ?_⟩
    subst j
    rw [eq_of_heq (e rfl)])
  choose y hy ey using hn
  exact ⟨n,y,hy,eq_of_heq (ey i rfl)⟩

private theorem power_surj (hd : D.Diagonal) (ht : D.Triple) (x : (D.X i).obj.obj k) :
    ∃ (n : ℕ) (u : D.sections k), D.proj k i u = (p i) (xpow i n) • x := by
  obtain ⟨n,y,h,e⟩ := D.extend_all k i hd x
  have w (j : s × s) := ht k i j.1 j.2 _ _ _ (h j.1) (h j.2)
  obtain ⟨m,hm⟩ := uniform (fun j : s × s => fun m => D.Match k j.1 j.2
    ((p j.1) (xpow i m) • y j.1) ((p j.2) (xpow i m) • y j.2)) w
    (fun j l m hl => by
      rw [pow_add,map_mul,map_mul,mul_smul,mul_smul]
      exact D.scale _ hl)
  let v (j : s) := (p j) (xpow i m) • y j
  refine ⟨m+n,D.assemble k v (fun j t => hm (j,t)),?_⟩
  rw [D.proj_assemble,pow_add,map_mul,mul_smul]
  exact congrArg ((p i) (xpow i m) • ·) e

/-- The comparison with the given module is ordinary localization
at each precision, including when the open is empty. -/
theorem proj_base (hd : D.Diagonal) (ht : D.Triple) :
    Base (p i) (D.proj k i) :=
  Patch.base_local (d.rep k i) (Patch.loc _) (fun _ _ => rfl) (fun _ _ => rfl)
    (D.power_surj k i hd ht) (D.power_kernel k i)

end

theorem finite (hd : D.Diagonal) (ht : D.Triple) (hs : Ideal.span (s : Set R) = ⊤) (k) :
    Step.FP (D.sections k) :=
  Patch.finite _ _ (d.span s hs k) (fun i => (d.openRings i).obj k)
    (fun i => ((d.localize i).app k).hom) (fun _ => Patch.loc _)
    (fun i => (D.X i).obj.obj k) (D.proj k) (fun i => D.proj_base k i hd ht)
    (fun i => (D.X i).property.2 k)

end Parts
end Thickening
end Masullo.Complete.Crystals.EtaleDescent
