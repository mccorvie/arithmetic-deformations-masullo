module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Charts
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Cech
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Rings

/-!
# The rings `L/(n! J^{[n]} L + k! H^{[k]})` for a fixed order `n` of the base

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189: "The same argument with the base order `n` fixed
uses the tower with ideals `n! J^{[n]} L + k! H^{[k]}`. [...] In fact the diagonal `n = k` is cofinal, and
there the sum is `k! H^{[k]}`."

* `rowIdeal`, `rowLevels`: the ideals and the rings, as functors of the mixed chart, of both simplicial
  degrees and of the order `k`.
* `rowCone`: for a base chart `c` the structure maps from the ring `D_{c,n}` itself.
* `toRow`, `rowDown`: the maps from the special fibre `L/(k! H^{[k]})` to the rows, and between rows.
* `rows_isFamilyLimit`: on compatible families of elements the special fibre is the limit of the rows, and
  the transition maps of the rows are surjective.
* `rowChange`: the maps of the rows for `c → c'`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PerfectTower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open Masullo.Foundations.ChartSite (cechDiagram)
open SpecialDiagonal
open Masullo.ADIV.AllOrders (Substitution)
open scoped CategoryTheory.Prod

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

/-! ### The ideals of two orders -/

section Ideals

/-- The two descriptions of the map `D → L` agree. Both are maps of divided power rings with the same
values on the variables. -/
theorem specialMap_baseToMixed (i : (MixedChart g f × SimplexCategory) × SimplexCategory)
    (x : baseEnvelope i.1.1.base i.1.2.len) :
    specialMap ((baseToMixedSmooth g f).app i) x =
      (baseToMixedEnvelope i.1.1 i.1.2.len i.2.len).toRingHom x := by
  let s : Substitution (basePresentation i.1.1.base i.1.2.len)
      (i.1.1.presentation i.1.2.len i.2.len) := SmoothFrame.substitution ((baseToMixedSmooth g f).app i)
  have h : pdChange s = baseToMixedEnvelope i.1.1 i.1.2.len i.2.len :=
    envelope_hom_ext (basePresentation i.1.1.base i.1.2.len).pdEnvelope fun x =>
      (pdChange_algebraMap s (i.1.1.inBase i.1.2.len i.2.len) rfl x).trans
        (baseToMixedEnvelope_algebraMap i.1.1 i.1.2.len i.2.len x).symm
  exact congrArg (fun t : DPMorphism _ _ => t.toRingHom x) h

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ideal `n! J^{[n]} L + k! H^{[k]}` of a mixed
chart. -/
@[expose] def rowIdeal (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (n k : ℕ+) :
    Ideal (SpecialEnvelope ((mixedSmooth g f).obj i)) :=
  mixedOrderIdeal (baseToMixedEnvelope i.1.1 i.1.2.len i.2.len) n k

/-- All substitutions respect the ideals of two orders. -/
theorem rowIdeal_le_comap {i j : (MixedChart g f × SimplexCategory) × SimplexCategory} (s : i ⟶ j)
    {n n' k k' : ℕ+} (hn : n' ≤ n) (hk : k' ≤ k) :
    rowIdeal i n k ≤ (rowIdeal j n' k').comap (specialMap ((mixedSmooth g f).map s)) :=
  (chartChange s.1.1 s.1.2 s.2).mixedOrderIdeal_le hn hk

/-- The ideals of two orders decrease in both orders. -/
theorem rowIdeal_mono (i : (MixedChart g f × SimplexCategory) × SimplexCategory) {n n' k k' : ℕ+}
    (hn : n' ≤ n) (hk : k' ≤ k) : rowIdeal i n k ≤ rowIdeal i n' k' :=
  mixedOrderIdeal_mono _ hn hk

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "There the sum is `k! H^{[k]}`." -/
theorem rowIdeal_diagonal (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (k : ℕ+) :
    rowIdeal i k k = specialIdeal ((mixedSmooth g f).obj i) k :=
  mixedOrderIdeal_diagonal _ k

/-- The ideal `k! H^{[k]}` is contained in the ideal of the orders `(n, k)`. -/
theorem specialIdeal_le_rowIdeal (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (n k : ℕ+) :
    specialIdeal ((mixedSmooth g f).obj i) k ≤ rowIdeal i n k :=
  fun _ h => Ideal.mem_sup_right h

/-- The map `D → L` sends `n! J^{[n]}` into the ideal of the orders `(n, k)`. -/
theorem base_le_rowIdeal (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (n k : ℕ+) :
    specialIdeal ((baseSmooth g).obj ((baseIndex g f).obj i)) n ≤
      (rowIdeal i n k).comap (specialMap ((baseToMixedSmooth g f).app i)) := fun x hx => by
  refine Ideal.mem_comap.mpr ((congrArg (· ∈ rowIdeal i n k) (specialMap_baseToMixed i x)).mpr ?_)
  exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)

end Ideals

/-! ### The rows -/

section Rows

variable (g f) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The rings `L/(n! J^{[n]} L + k! H^{[k]})` for a
fixed order `n`, as a functor of the mixed chart, of both simplicial degrees and of the order `k`. -/
@[expose] def rowLevels (n : ℕ+) :
    ((MixedChart g f × SimplexCategory) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A where
  obj i := CommAlgCat.of A (SpecialEnvelope ((mixedSmooth g f).obj i.1) ⧸
    rowIdeal i.1 n (OrderDual.ofDual i.2))
  map {i j} s := CommAlgCat.ofHom (Ideal.quotientMapₐ (rowIdeal j.1 _ _)
    (specialMap ((mixedSmooth g f).map s.1)) (rowIdeal_le_comap s.1 le_rfl (leOfHom s.2)))
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (rowIdeal i.1 _ _)) ?_
    exact (congrArg (fun t => specialMap t x) ((mixedSmooth g f).map_id i.1)).trans
      (specialMap_id _ x))
  map_comp {i j l} s t := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (rowIdeal l.1 _ _)) ?_
    exact (congrArg (fun t => specialMap t x) ((mixedSmooth g f).map_comp s.1 t.1)).trans
      (specialMap_comp _ _ x))

/-- The structure map `D/(n! J^{[n]}) → L/(n! J^{[n]} L + k! H^{[k]})` of a mixed chart. -/
@[expose] def rowLevelStructure (n : ℕ+)
    (i : ((MixedChart g f × SimplexCategory) × SimplexCategory) × ℕ+ᵒᵈ) :
    SpecialLevel ((baseSmooth g).obj ((baseIndex g f).obj i.1)) n ⟶ (rowLevels g f n).obj i :=
  CommAlgCat.ofHom (X := SpecialLevel ((baseSmooth g).obj ((baseIndex g f).obj i.1)) n)
    (Ideal.quotientMapₐ (rowIdeal i.1 n (OrderDual.ofDual i.2))
      (specialMap ((baseToMixedSmooth g f).app i.1)) (base_le_rowIdeal i.1 _ _))

variable (g f) in
/-- The maps from the special fibre to the rows. -/
@[expose] def toRowLevels (n : ℕ+) : (specialSystem g f).total ⟶ rowLevels g f n where
  app i := CommAlgCat.ofHom (X := SpecialLevel ((mixedSmooth g f).obj i.1) (OrderDual.ofDual i.2))
    (Ideal.Quotient.factorₐ A (specialIdeal_le_rowIdeal i.1 n (OrderDual.ofDual i.2)))
  naturality i j s := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)

variable (g f) in
/-- The transition maps between the rows. -/
@[expose] def rowLevelsDown {q r : ℕ+} (h : r ≤ q) : rowLevels g f q ⟶ rowLevels g f r where
  app i := CommAlgCat.ofHom (Ideal.Quotient.factorₐ A (rowIdeal_mono i.1 h le_rfl))
  naturality i j s := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)

end Rows

/-! ### The rows over a fixed base chart -/

section Fixed

variable (f) (C : Chart g) (a : SimplexCategory) (n : ℕ+)

/-- The mixed charts over a fixed base chart, with both simplicial degrees. -/
@[expose] def fibrePairs : (Chart (fibreStructure f C) × SimplexCategory) ⥤
    (MixedChart g f × SimplexCategory) × SimplexCategory := Functor.prod (fibreIndex f C a) (𝟭 _)

/-- The rings `L/(n! J^{[n]} L + k! H^{[k]})` over a fixed base chart. -/
@[expose] def rowLevelsAt : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A :=
  Functor.prod (Functor.prod (fibreIndex f C a) (𝟭 _)) (𝟭 _) ⋙ rowLevels g f n

/-- The structure map `D_{c,n} → L/(n! J^{[n]} L + k! H^{[k]})`. -/
@[expose] def rowStructure (i : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ) :
    levelRing C a n ⟶ (rowLevelsAt f C a n).obj i :=
  rowLevelStructure n ((fibrePairs f C a).obj i.1, i.2)

/-- The maps `D → L` are invariant under the substitutions of the fibre chart. -/
theorem baseToMixed_invariant {i j : Chart (fibreStructure f C) × SimplexCategory} (s : i ⟶ j)
    (x : SpecialEnvelope ((baseSmooth g).obj (C, a))) :
    specialMap ((mixedSmooth g f).map ((fibrePairs f C a).map s))
        (specialMap ((baseToMixedSmooth g f).app ((fibrePairs f C a).obj i)) x) =
      specialMap ((baseToMixedSmooth g f).app ((fibrePairs f C a).obj j)) x := by
  refine (specialMap_comp _ _ x).symm.trans ((congrArg (fun t => specialMap t x)
    ((baseToMixedSmooth g f).naturality ((fibrePairs f C a).map s)).symm).trans ?_)
  refine (specialMap_comp _ _ x).trans (congrArg _ ?_)
  exact (congrArg (fun t => specialMap t x) ((baseSmooth g).map_id (C, a))).trans (specialMap_id _ x)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The structure maps of the row `n` from the ring
`D_{c,n}`. -/
@[expose] def rowCone : BaseCone (levelRing C a n) (rowLevelsAt f C a n) where
  app i := rowStructure f C a n i
  w {i j} s := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk (rowIdeal ((fibrePairs f C a).obj j.1) n
      (OrderDual.ofDual j.2))) (baseToMixed_invariant f C a s.1 x))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The diagram `(W, Q) ↦ Tot_b lim_k` of the rings
`L/(n! J^{[n]} L + k! H^{[k]})`. -/
@[expose] def rowTotalization :
    CochainComplex.Plus (Chart (fibreStructure f C) ⥤ ModuleCat.{u} (levelRing C a n)) :=
  cechDiagram (algebraOver (rowCone f C a n))

/-- The maps from the special fibre to the rows over a fixed base chart. -/
@[expose] def toRowAt : (specialSystem g f).levels C a ⟶ rowLevelsAt f C a n :=
  Functor.whiskerLeft _ (toRowLevels g f n)

/-- The transition maps between the rows over a fixed base chart. -/
@[expose] def rowDownAt {q r : ℕ+} (h : r ≤ q) : rowLevelsAt f C a q ⟶ rowLevelsAt f C a r :=
  Functor.whiskerLeft _ (rowLevelsDown g f h)

/-- The maps from the special fibre to the rows respect the structure maps. -/
theorem toRow_structure (i : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ) :
    ((specialSystem g f).cone C a).app i ≫ (toRowAt f C a n).app i =
      ringProjection f C a n ≫ (rowCone f C a n).app i := by
  let k := OrderDual.ofDual i.2
  let m := max n k
  have h₁ := (specialSystem g f).strMap_proj ⟨C, i.1.1⟩ a i.1.2 i.2
  have h₂ := ringProjection_map f C a (le_max_left n k)
  have h₃ := ringProjection_map f C a (le_max_right n k)
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((ringProjection f C a m).hom x)
  have hn : (ringProjection f C a n).hom x = Ideal.Quotient.mk _ y :=
    (ConcreteCategory.congr_hom h₂ x).symm.trans
      ((congrArg (levelMap C a (le_max_left n k)).hom hy.symm).trans (levelMap_mk C a _ y))
  have hk : (ringProjection f C a k).hom x = Ideal.Quotient.mk _ y :=
    (ConcreteCategory.congr_hom h₃ x).symm.trans
      ((congrArg (levelMap C a (le_max_right n k)).hom hy.symm).trans (levelMap_mk C a _ y))
  have h₄ : (((specialSystem g f).cone C a).app i).hom x =
      (((specialSystem g f).str.app (((⟨C, i.1.1⟩, a), i.1.2), i.2)).hom
        ((ringProjection f C a k).hom x)) := ConcreteCategory.congr_hom h₁ x
  refine (congrArg ((toRowAt f C a n).app i).hom h₄).trans ?_
  refine (congrArg (fun z => ((toRowAt f C a n).app i).hom
    (((specialSystem g f).str.app (((⟨C, i.1.1⟩, a), i.1.2), i.2)).hom z)) hk).trans ?_
  exact (congrArg ((rowCone f C a n).app i).hom hn).symm

/-- The transition maps between the rows respect the structure maps. -/
theorem rowDown_structure {q r : ℕ+} (h : r ≤ q)
    (i : (Chart (fibreStructure f C) × SimplexCategory) × ℕ+ᵒᵈ) :
    (rowCone f C a q).app i ≫ (rowDownAt f C a h).app i = levelMap C a h ≫ (rowCone f C a r).app i :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg ((rowCone f C a r).app i).hom (levelMap_mk C a h x).symm)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from the special fibre to the row `n`, over
the projection `D̂ → D_{c,n}`. -/
@[expose] def toRow : CechChange ((specialSystem g f).cone C a) (rowCone f C a n) :=
  overCharts _ _ (ringProjection f C a n) (toRowAt f C a n) (toRow_structure f C a n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from the row `q` to the row `r`, over the
map `D_{c,q} → D_{c,r}`. -/
@[expose] def rowDown {q r : ℕ+} (h : r ≤ q) : CechChange (rowCone f C a q) (rowCone f C a r) :=
  overCharts _ _ (levelMap C a h) (rowDownAt f C a h) (rowDown_structure f C a h)

end Fixed

/-! ### The limit of the rows -/

section Families

variable (C : Chart g) (a : SimplexCategory)

private theorem substitute_id (i : Chart (fibreStructure f C) × SimplexCategory)
    (x : SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i))) :
    specialMap ((mixedSmooth g f).map ((fibrePairs f C a).map (𝟙 i))) x = x :=
  (congrArg (fun t => specialMap t x) ((fibrePairs f C a ⋙ mixedSmooth g f).map_id i)).trans
    (specialMap_id _ x)

/-- The class of an element of `L` in the row `n` at the order `k`. -/
private def rowMk (i : Chart (fibreStructure f C) × SimplexCategory) (n k : ℕ+) :
    SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)) →+*
      (rowLevelsAt f C a n).obj (i, OrderDual.toDual k) :=
  Ideal.Quotient.mk (rowIdeal ((fibrePairs f C a).obj i) n k)

private theorem rowMk_surjective (i : Chart (fibreStructure f C) × SimplexCategory) (n k : ℕ+) :
    Function.Surjective (rowMk (f := f) C a i n k) := Ideal.Quotient.mk_surjective

private theorem rowMk_eq {i : Chart (fibreStructure f C) × SimplexCategory} {n k : ℕ+}
    {x y : SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i))} :
    rowMk C a i n k x = rowMk C a i n k y ↔ x - y ∈ rowIdeal ((fibrePairs f C a).obj i) n k :=
  Ideal.Quotient.eq

/-- The class of an element of `L` in the special fibre at the order `k`. -/
private def totalMk (i : Chart (fibreStructure f C) × SimplexCategory) (k : ℕ+) :
    SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)) →+*
      ((specialSystem g f).levels C a).obj (i, OrderDual.toDual k) :=
  Ideal.Quotient.mk (specialIdeal ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)) k)

private theorem totalMk_surjective (i : Chart (fibreStructure f C) × SimplexCategory) (k : ℕ+) :
    Function.Surjective (totalMk (f := f) C a i k) := Ideal.Quotient.mk_surjective

private theorem totalMk_eq {i : Chart (fibreStructure f C) × SimplexCategory} {k : ℕ+}
    {x y : SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i))} :
    totalMk C a i k x = totalMk C a i k y ↔
      x - y ∈ specialIdeal ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)) k :=
  Ideal.Quotient.eq

private theorem row_transition {i : Chart (fibreStructure f C) × SimplexCategory} (n : ℕ+) {k l : ℕ+ᵒᵈ}
    (s : l ⟶ k) (x : SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i))) :
    (((Functor.curry.obj (rowLevelsAt f C a n)).obj i).map s).hom
      (rowMk C a i n (OrderDual.ofDual l) x) = rowMk C a i n (OrderDual.ofDual k) x :=
  congrArg (rowMk C a i n (OrderDual.ofDual k)) (substitute_id C a i x)

private theorem total_transition {i : Chart (fibreStructure f C) × SimplexCategory} {k l : ℕ+ᵒᵈ}
    (s : l ⟶ k) (x : SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i))) :
    (((Functor.curry.obj ((specialSystem g f).levels C a)).obj i).map s).hom
      (totalMk C a i (OrderDual.ofDual l) x) = totalMk C a i (OrderDual.ofDual k) x :=
  congrArg (totalMk C a i (OrderDual.ofDual k)) (substitute_id C a i x)

private theorem row_representatives {i : Chart (fibreStructure f C) × SimplexCategory} (n : ℕ+)
    (y : ∀ r, (rowLevelsAt f C a n).obj (i, r))
    (hy : y ∈ Family ((Functor.curry.obj (rowLevelsAt f C a n)).obj i)) :
    ∃ v : ℕ+ → SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)),
      (∀ k, rowMk C a i n k (v k) = y (OrderDual.toDual k)) ∧
      ∀ k l, k ≤ l → v l - v k ∈ rowIdeal ((fibrePairs f C a).obj i) n k := by
  choose v hv using fun k : ℕ+ => rowMk_surjective (f := f) C a i n k (y (OrderDual.toDual k))
  refine ⟨v, hv, fun k l h => (rowMk_eq C a).mp ?_⟩
  let s : OrderDual.toDual l ⟶ OrderDual.toDual k := homOfLE h
  exact (row_transition C a n s (v l)).symm.trans ((congrArg _ (hv l)).trans ((hy s).trans (hv k).symm))

private theorem total_of_sequence {i : Chart (fibreStructure f C) × SimplexCategory}
    (v : ℕ+ → SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)))
    (hv : ∀ k l, k ≤ l → v l - v k ∈ specialIdeal ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)) k) :
    (fun k => totalMk C a i (OrderDual.ofDual k) (v (OrderDual.ofDual k))) ∈
      Family ((Functor.curry.obj ((specialSystem g f).levels C a)).obj i) := fun _ _ s =>
  (total_transition C a s _).trans ((totalMk_eq C a).mpr (hv _ _ (leOfHom s)))

private theorem row_of_sequence {i : Chart (fibreStructure f C) × SimplexCategory} (n : ℕ+)
    (v : ℕ+ → SpecialEnvelope ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)))
    (hv : ∀ k l, k ≤ l → v l - v k ∈ specialIdeal ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)) k) :
    (fun k => rowMk C a i n (OrderDual.ofDual k) (v (OrderDual.ofDual k))) ∈
      Family ((Functor.curry.obj (rowLevelsAt f C a n)).obj i) := fun _ _ s =>
  (row_transition C a n s _).trans ((rowMk_eq C a).mpr
    (specialIdeal_le_rowIdeal _ _ _ (hv _ _ (leOfHom s))))

/-- A sequence which is compatible modulo `J + O k` can be changed by elements of `J` so that it is
compatible modulo `O k`. -/
private theorem correct_sequence {L : Type*} [CommRing L] (J : Ideal L) (O : ℕ+ → Ideal L)
    (hO : Antitone O) (y : ℕ+ → L) (hy : ∀ k m, k ≤ m → y m - y k ∈ J ⊔ O k) :
    ∃ z : ℕ+ → L, (∀ k m, k ≤ m → z m - z k ∈ O k) ∧ ∀ k, z k - y k ∈ J := by
  have step (n : ℕ) : ∃ b ∈ J, y (n + 1).succPNat - y n.succPNat - b ∈ O n.succPNat := by
    obtain ⟨b, hb, c, hc, h⟩ := Submodule.mem_sup.mp
      (hy n.succPNat (n + 1).succPNat (Nat.succPNat_le_succPNat.mpr n.le_succ))
    exact ⟨b, hb, by rwa [← h, add_sub_cancel_left]⟩
  choose b hb hb' using step
  let z (n : ℕ) : L := y n.succPNat - ∑ j ∈ Finset.range n, b j
  have hz (n m : ℕ) (h : n ≤ m) : z m - z n ∈ O n.succPNat := by
    induction m, h using Nat.le_induction with
    | base => exact (sub_self (z n)).symm ▸ Ideal.zero_mem _
    | succ m h ih =>
      have h₁ : z (m + 1) - z m ∈ O n.succPNat := by
        refine hO (Nat.succPNat_le_succPNat.mpr h) ?_
        have e : z (m + 1) - z m = y (m + 1).succPNat - y m.succPNat - b m := by
          change y (m + 1).succPNat - ∑ j ∈ Finset.range (m + 1), b j -
            (y m.succPNat - ∑ j ∈ Finset.range m, b j) = _
          rw [Finset.sum_range_succ]
          ring
        exact e ▸ hb' m
      exact (sub_add_sub_cancel (z (m + 1)) (z m) (z n)) ▸ Ideal.add_mem _ h₁ ih
  refine ⟨fun k => z k.natPred, fun k m h => ?_, fun k => ?_⟩
  · have := hz k.natPred m.natPred (PNat.natPred_le_natPred.mpr h)
    rwa [PNat.succPNat_natPred] at this
  · have e : z k.natPred - y k = -∑ j ∈ Finset.range k.natPred, b j := by
      change y k.natPred.succPNat - _ - y k = _
      rw [PNat.succPNat_natPred, sub_sub_cancel_left]
    exact e ▸ neg_mem (Ideal.sum_mem _ fun j _ => hb j)

private theorem rows_lift {i : Chart (fibreStructure f C) × SimplexCategory}
    (y : ∀ (n : ℕ) r, (rowLevelsAt f C a n.succPNat).obj (i, r))
    (hy : ∀ n, y n ∈ Family ((Functor.curry.obj (rowLevelsAt f C a n.succPNat)).obj i))
    (hc : ∀ n r, ((rowDownAt f C a (succ_le (Nat.le_succ n))).app (i, r)).hom (y (n + 1) r) = y n r) :
    ∃ x ∈ Family ((Functor.curry.obj ((specialSystem g f).levels C a)).obj i),
      ∀ (n : ℕ) r, ((toRowAt f C a n.succPNat).app (i, r)).hom (x r) = y n r := by
  choose v hv hv' using fun n : ℕ => row_representatives C a n.succPNat (y n) (hy n)
  have step (n : ℕ) (k : ℕ+) :
      v (n + 1) k - v n k ∈ rowIdeal ((fibrePairs f C a).obj i) n.succPNat k :=
    (rowMk_eq C a).mp ((congrArg ((rowDownAt f C a (succ_le (Nat.le_succ n))).app
      (i, OrderDual.toDual k)).hom (hv (n + 1) k)).trans ((hc n (OrderDual.toDual k)).trans
        (hv n k).symm))
  have along {n m : ℕ} (h : n ≤ m) (k : ℕ+) :
      v m k - v n k ∈ rowIdeal ((fibrePairs f C a).obj i) n.succPNat k := by
    induction m, h using Nat.le_induction with
    | base => exact (sub_self (v n k)).symm ▸ Ideal.zero_mem _
    | succ m h ih =>
      exact (sub_add_sub_cancel (v (m + 1) k) (v m k) (v n k)) ▸
        Ideal.add_mem _ (rowIdeal_mono _ (succ_le h) le_rfl (step m k)) ih
  have diagonal (n : ℕ) (k : ℕ+) (h : k ≤ n.succPNat) :
      rowIdeal ((fibrePairs f C a).obj i) n.succPNat k ≤
        specialIdeal ((mixedSmooth g f).obj ((fibrePairs f C a).obj i)) k :=
    (rowIdeal_mono _ h le_rfl).trans (rowIdeal_diagonal _ k).le
  have self (k : ℕ+) : k ≤ k.natPred.succPNat := (PNat.succPNat_natPred k).ge
  refine ⟨_, total_of_sequence C a (fun k => v k.natPred k) fun k l h => ?_, fun n r => ?_⟩
  · refine (sub_add_sub_cancel (v l.natPred l) (v l.natPred k) (v k.natPred k)) ▸ Ideal.add_mem _ ?_ ?_
    · exact diagonal l.natPred k (h.trans (self l)) (hv' l.natPred k l h)
    · exact diagonal k.natPred k (self k) (along (PNat.natPred_le_natPred.mpr h) k)
  · let k : ℕ+ := OrderDual.ofDual r
    refine Eq.trans ((rowMk_eq C a).mpr ?_) (hv n k)
    change v k.natPred k - v n k ∈ rowIdeal ((fibrePairs f C a).obj i) n.succPNat k
    rcases le_total n k.natPred with h | h
    · exact along h k
    · have h₁ := specialIdeal_le_rowIdeal _ n.succPNat k (diagonal k.natPred k (self k) (along h k))
      exact (neg_sub (v n k) (v k.natPred k)) ▸ neg_mem h₁

private theorem rows_unique {i : Chart (fibreStructure f C) × SimplexCategory}
    (x x' : ∀ r, ((specialSystem g f).levels C a).obj (i, r))
    (h : ∀ (n : ℕ) r, ((toRowAt f C a n.succPNat).app (i, r)).hom (x r) =
      ((toRowAt f C a n.succPNat).app (i, r)).hom (x' r)) : x = x' := by
  funext r
  let k : ℕ+ := OrderDual.ofDual r
  obtain ⟨z, hz⟩ := totalMk_surjective C a i k (x r)
  obtain ⟨z', hz'⟩ := totalMk_surjective C a i k (x' r)
  have h₁ := h k.natPred r
  rw [← hz, ← hz'] at h₁
  refine hz.symm.trans (((totalMk_eq C a).mpr ?_).trans hz')
  have h₂ : z - z' ∈ rowIdeal ((fibrePairs f C a).obj i) k.natPred.succPNat k := (rowMk_eq C a).mp h₁
  exact (rowIdeal_mono _ (PNat.succPNat_natPred k).ge le_rfl).trans (rowIdeal_diagonal _ k).le h₂

private theorem rows_surjective {i : Chart (fibreStructure f C) × SimplexCategory} {q n : ℕ+}
    (h : n ≤ q) (y : ∀ r, (rowLevelsAt f C a n).obj (i, r))
    (hy : y ∈ Family ((Functor.curry.obj (rowLevelsAt f C a n)).obj i)) :
    ∃ x ∈ Family ((Functor.curry.obj (rowLevelsAt f C a q)).obj i),
      ∀ r, ((rowDownAt f C a h).app (i, r)).hom (x r) = y r := by
  obtain ⟨v, hv, hc⟩ := row_representatives C a n y hy
  let j := (fibrePairs f C a).obj i
  obtain ⟨z, hz, hz'⟩ := correct_sequence
    (SpecialDiagonal.baseIdeal (baseToMixedEnvelope j.1.1 j.1.2.len j.2.len) n)
    (specialIdeal ((mixedSmooth g f).obj j)) (fun _ _ h => specialIdeal_antitone _ h) v hc
  refine ⟨_, row_of_sequence C a q z hz, fun r => Eq.trans ?_ (hv (OrderDual.ofDual r))⟩
  exact (rowMk_eq C a).mpr (Ideal.mem_sup_left (hz' _))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189: "the diagonal `n = k` is cofinal". On compatible
families of elements the special fibre `L/(k! H^{[k]})` is the limit over `n` of the rows
`L/(n! J^{[n]} L + k! H^{[k]})`, and the transition maps in `n` are surjective. The index `n ≥ 0`
stands for the order `n + 1`. -/
theorem rows_isFamilyLimit : IsFamilyLimit (fun n : ℕ => toRowAt f C a n.succPNat)
    (fun n => rowDownAt f C a (succ_le (Nat.le_succ n))) where
  compat n := NatTrans.ext (funext fun i => CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl))
  lift _ y hy hc := rows_lift C a y hy hc
  unique _ x _ x' _ h := rows_unique C a x x' h
  surjective n _ y hy := rows_surjective C a (succ_le (Nat.le_succ n)) y hy

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. In every degree and at every fibre chart the
totalizations of the special fibre are the limit of those of the rows, with surjective transition
maps. -/
theorem rows_isTowerLimit :
    IsTowerLimit (K := Chart (fibreStructure f C))
      (σ := fun n : ℕ => (ringProjection f C a n.succPNat).hom.toRingHom)
      (τ := fun n : ℕ => (levelMap C a (succ_le (Nat.le_succ n))).hom.toRingHom)
      (L := specialTotalization f C a) (M := fun n => rowTotalization f C a n.succPNat)
      (fun n => (toRow f C a n.succPNat).cochains)
      (fun n => (rowDown f C a (succ_le (Nat.le_succ n))).cochains) :=
  (rows_isFamilyLimit C a).isTowerLimit _ _ _ _ _ _

end Families

/-! ### Change of the base chart -/

section Change

variable (f) {C D : Chart g} {a a' : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ a') (n : ℕ+)

/-- The map `D_{c,n} → D_{c',n}` for `c → c'`. -/
@[expose] def levelChange : levelRing C a n ⟶ levelRing D a' n :=
  specialLevelMap ((baseSmooth g).map (t ×ₘ θ)) le_rfl

/-- The projections `D̂ → D_{c,n}` are natural in `c`. -/
theorem ringProjection_change : (specialSystem g f).ringMap t θ ≫ ringProjection f D a' n =
    ringProjection f C a n ≫ levelChange t θ n :=
  limMap_π ((Functor.curry.obj (specialSystem g f).base).map (t ×ₘ θ)) (OrderDual.toDual n)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the rows for `c → c'`. A chart of `X_{U'}` is
regarded as a chart of `X_U` with the same list of generators. -/
@[expose] def rowChange : CechChange (rowCone f C a n) (rowCone f D a' n) where
  scalars := levelChange t θ n
  index := transport f t
  map :=
    { app := fun i => (rowLevels g f n).map
        ((((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)
      naturality := fun _ _ s => ((rowLevels g f n).map_comp _ _).symm.trans
        ((congrArg (rowLevels g f n).map (Prod.ext (Prod.ext (Prod.ext
          ((transportLift f t).naturality s.1.1)
          ((Category.id_comp θ).trans (Category.comp_id θ).symm))
          ((Category.comp_id s.1.2).trans (Category.id_comp s.1.2).symm))
          ((Category.comp_id s.2).trans (Category.id_comp s.2).symm))).trans
            ((rowLevels g f n).map_comp _ _)) }
  structure_map i := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (rowIdeal ((fibrePairs f D a').obj i.1) n
      (OrderDual.ofDual i.2))) ?_
    refine (specialMap_comp _ _ x).symm.trans (Eq.trans ?_ (specialMap_comp _ _ x))
    exact congrArg (fun t => specialMap t x) ((baseToMixedSmooth g f).naturality
      (((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2)).symm)

/-- The map from the special fibre for `c` to the row `n` for `c'`. -/
@[expose] def toRowChange : CechChange ((specialSystem g f).cone C a) (rowCone f D a' n) where
  scalars := (specialSystem g f).ringMap t θ ≫ ringProjection f D a' n
  index := transport f t
  map := ((specialSystem g f).baseChangeData t θ).map ≫ toRowAt f D a' n
  structure_map i := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (toRowAt f D a' n).app i)
    (((specialSystem g f).baseChangeData t θ).structure_map i)).trans ((Category.assoc _ _ _).trans
      ((congrArg ((specialSystem g f).ringMap t θ ≫ ·) (toRow_structure f D a' n i)).trans
        (Category.assoc _ _ _).symm)))

/-- On the rings, the maps from the special fibre to the rows are natural in `c`. -/
theorem toRow_change (i : (Chart (fibreStructure f D) × SimplexCategory) × ℕ+ᵒᵈ) :
    (toRowAt f C a n).app (((transport f t).obj i.1.1, i.1.2), i.2) ≫ (rowChange f t θ n).map.app i =
      (toRowChange f t θ n).map.app i :=
  ((toRowLevels g f n).naturality ((((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2)).symm

end Change

end Masullo.PartII.Chapter3.EtaleMixed.PerfectTower
