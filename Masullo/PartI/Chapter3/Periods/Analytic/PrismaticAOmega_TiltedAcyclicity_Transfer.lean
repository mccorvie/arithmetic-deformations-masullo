module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Cartan
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Algebra

/-!
# Lifting annihilation of Čech cohomology along a topologically nilpotent operator

Paper: Complete, Theorem I.3.5.3.1, p. 102, via BMS, Lemma 5.6. Annihilation of
the positive Čech cohomology of a reduction gives annihilation for the complete
presheaf, by successive approximation.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

variable {D : Type 1} [Category.{0} D]

/-- The conditions on the sections over a fixed object under which the kernel of
`c` is the image of the regular operator `b e`, with `e` topologically nilpotent
and complete, and under which `c` and `i` have the same image, `i` being injective. -/
structure LiftConditions {F Q G : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (c : F ⟶ G) (i : Q ⟶ G)
    (b e : F ⟶ F) (V : Dᵒᵖ) : Prop where
  injective : Function.Injective (i.app V)
  image : ∀ y : F.obj V, ∃ q : Q.obj V, i.app V q = c.app V y
  lift : ∀ q : Q.obj V, ∃ y : F.obj V, c.app V y = i.app V q
  kernel : ∀ y : F.obj V, c.app V y = 0 → ∃ z : F.obj V, y = b.app V (e.app V z)
  regular : ∀ y : F.obj V, b.app V (e.app V y) = 0 → y = 0
  sums : ∀ w : ℕ → F.obj V, ∃ s : F.obj V, ∀ n, ∃ v : F.obj V,
    s = ∑ j ∈ Finset.range n, (e.app V)^[j] (w j) + (e.app V)^[n] v
  separated : ∀ y : F.obj V, (∀ n, ∃ v : F.obj V, y = (e.app V)^[n] v) → y = 0

variable {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

private theorem iterate_apply {F : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (e : F ⟶ F) (n : ℕ)
    (k : Fin (n + 1) → E.I₀) (m : ℕ) (x : (cechComplex E F).X n) :
    Pi.π (cochainFactor E F n) k ((cochainMap E e n)^[m] x) =
      (e.app _)^[m] (Pi.π (cochainFactor E F n) k x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cochainMap_apply]
    exact congrArg (e.app _) ih

private theorem commute {F G : Dᵒᵖ ⥤ AddCommGrpCat.{1}} {P : Dᵒᵖ ⥤ AddCommGrpCat.{1}}
    {Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} {f : F ⟶ G} {g : G ⟶ Q} {h : F ⟶ P} {l : P ⟶ Q}
    (H : f ≫ g = h ≫ l) (n : ℕ) (x : (cechComplex E F).X n) :
    cochainMap E g n (cochainMap E f n x) = cochainMap E l n (cochainMap E h n x) := by
  rw [← cochainMap_comp, ← cochainMap_comp, H]

/-- If an operator kills the positive Čech cohomology of a reduction, then the
corresponding operator kills the positive Čech cohomology of the complete presheaf. -/
theorem cechKills_transfer {F Q G : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (c : F ⟶ G) (i : Q ⟶ G)
    (x : Q ⟶ Q) (y : G ⟶ G) (b e : F ⟶ F) (hb : b ≫ c = c ≫ y) (hx : x ≫ i = i ≫ y)
    (hbe : e ≫ b = b ≫ e)
    (h : ∀ (n : ℕ) (k : Fin (n + 1) → E.I₀), LiftConditions c i b e
      (op (∏ᶜ (fun j ↦ Over.mk (E.f (k j))) : Over U).left))
    (hk : CechKills E x) : CechKills E b := by
  have hi (n : ℕ) : Function.Injective (cochainMap E i n) := by
    intro s t he
    apply cochain_ext
    intro k
    apply (h n k).injective
    refine (cochainMap_apply E i n k s).symm.trans (Eq.trans ?_ (cochainMap_apply E i n k t))
    exact congrArg _ he
  intro n z hz
  refine sum_approximation ((cechComplex E F).d n (n+1)).hom (cochainMap E e n).hom
    (cochainMap E e (n+1)).hom (cochainMap E b (n+1)).hom
    (cochainMap_d E e n (n+1))
    (fun t => (cechComplex E F).d (n+1) (n+2) t = 0) ?_ ?_ ?_ z hz
  · intro z hz
    obtain ⟨q, hq⟩ := cochain_lift E i (n+1) (cochainMap E c (n+1) z) (by
      intro k
      obtain ⟨q, hq⟩ := (h (n+1) k).image (Pi.π (cochainFactor E F (n+1)) k z)
      exact ⟨q, hq.trans (cochainMap_apply E c (n+1) k z).symm⟩)
    have hd : (cechComplex E Q).d (n+1) (n+2) q = 0 := by
      apply hi
      rw [← cochainMap_d, hq, cochainMap_d, hz, map_zero, map_zero]
    obtain ⟨w, hw⟩ := hk n q hd
    obtain ⟨v, hv⟩ := cochain_lift E c n (cochainMap E i n w) (by
      intro k
      obtain ⟨t, ht⟩ := (h n k).lift (Pi.π (cochainFactor E Q n) k w)
      exact ⟨t, ht.trans (cochainMap_apply E i n k w).symm⟩)
    have hz' : cochainMap E c (n+1)
        (cochainMap E b (n+1) z - (cechComplex E F).d n (n+1) v) = 0 := by
      rw [map_sub, commute E hb, ← cochainMap_d E c, hv, cochainMap_d E i, hw, commute E hx, hq,
        sub_self]
    obtain ⟨u, hu⟩ : ∃ u, cochainMap E b (n+1) (cochainMap E e (n+1) u) =
        cochainMap E b (n+1) z - (cechComplex E F).d n (n+1) v := by
      have hl (k) := (h (n+1) k).kernel
        (Pi.π (cochainFactor E F (n+1)) k (cochainMap E b (n+1) z - (cechComplex E F).d n (n+1) v))
        (by
          refine (cochainMap_apply E c (n+1) k _).symm.trans ?_
          exact (congrArg _ hz').trans (cochain_zero_apply E G (n+1) k))
      choose s hs using hl
      obtain ⟨u, hu⟩ := cochain_exists E F (n+1) s
      refine ⟨u, cochain_ext E fun k => ?_⟩
      rw [cochainMap_apply, cochainMap_apply, hu]
      exact (hs k).symm
    refine ⟨v, u, ?_, ?_⟩
    · have hzero : cochainMap E b (n+2) (cochainMap E e (n+2)
          ((cechComplex E F).d (n+1) (n+2) u)) = 0 := by
        rw [← cochainMap_d, ← cochainMap_d, hu, map_sub, cochainMap_d, hz, cochain_d_d,
          map_zero, sub_zero]
      apply cochain_ext
      intro k
      refine Eq.trans ((h (n+2) k).regular _ ?_) (cochain_zero_apply E F (n+2) k).symm
      have := congrArg (Pi.π (cochainFactor E F (n+2)) k) hzero
      rw [cochainMap_apply, cochainMap_apply] at this
      exact this.trans (cochain_zero_apply E F (n+2) k)
    · change cochainMap E b (n+1) z = (cechComplex E F).d n (n+1) v +
        cochainMap E e (n+1) (cochainMap E b (n+1) u)
      rw [← commute E hbe, hu]
      abel
  · intro w
    have hl (k) := (h n k).sums (fun j => Pi.π (cochainFactor E F n) k (w j))
    choose s hs using hl
    obtain ⟨t, ht⟩ := cochain_exists E F n s
    refine ⟨t, fun m => ?_⟩
    choose v hv using fun k => hs k m
    obtain ⟨r, hr⟩ := cochain_exists E F n v
    refine ⟨r, cochain_ext E fun k => ?_⟩
    rw [ht, hv, ← hr]
    refine Eq.symm ((map_add (Pi.π (cochainFactor E F n) k).hom _ _).trans ?_)
    refine congrArg₂ (· + ·) ((map_sum (Pi.π (cochainFactor E F n) k).hom _ _).trans ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => iterate_apply E e n k j (w j)
    · exact iterate_apply E e n k m r
  · intro t ht
    apply cochain_ext
    intro k
    refine Eq.trans ((h (n+1) k).separated _ fun m => ?_) (cochain_zero_apply E F (n+1) k).symm
    obtain ⟨v, hv⟩ := ht m
    exact ⟨Pi.π (cochainFactor E F (n+1)) k v,
      (congrArg _ hv).trans (iterate_apply E e (n+1) k m v)⟩

/-- An operator divisible by one which kills the Čech cohomology kills it as well. -/
theorem CechKills.comp {F : Dᵒᵖ ⥤ AddCommGrpCat.{1}} {b : F ⟶ F} (h : CechKills E b)
    (a : F ⟶ F) : CechKills E (b ≫ a) := by
  intro n z hz
  obtain ⟨y, hy⟩ := h n z hz
  exact ⟨cochainMap E a n y, by rw [cochainMap_d, hy, cochainMap_comp]⟩

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
