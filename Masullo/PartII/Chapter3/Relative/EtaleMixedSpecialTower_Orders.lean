module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Comparison
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Charts

/-!
# The two independent orders and the special system

Complete, Part II, proof of Theorem II.3.5.2.2, p. 189: "In fact the diagonal `n = k` is cofinal, and
there the sum is `k! H^{[k]}`." On the special fibre there are two functorial descriptions of the same
rings. The functor `chartTwoOrders` has the rings `L/(n! J^{[n]} L + k! H^{[k]})` for independent orders
`n` and `k`. The system `specialSystem` has the rings `D/(r! J^{[r]})` and `L/(r! H^{[r]})`. This file
identifies the second with the restriction of the first to the diagonal.

* `specialIdeal_base`, `specialIdeal_mixed`: the factorial ideals agree.
* `specialMap_base`, `specialMap_mixed`, `specialMap_baseToMixed`: the substitutions, the faces and the
  map `D → L` agree.
* `pairLevels`: the rings of two orders as `A`-algebras. The underlying rings are `chartTwoOrders`.
* `pairStructure`: the structure map `D/(n! J^{[n]}) → L/(n! J^{[n]} L + k! H^{[k]})`.
* `pairDiagonal`, `pairDiagonal_structure`: the isomorphism on the diagonal, for all data at
  once, and its compatibility with the structure maps.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2 (Chart)
open SpecialDiagonal
open Masullo.ADIV.AllOrders (Substitution)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} [Smooth g] [Smooth f]

/-! ### The two descriptions of the rings and of the maps -/

section Match

/-- Paper: Complete Equation (II.3.5.2.3), p. 188. The two descriptions of the ideal `r! J^{[r]}` of a base
chart agree. -/
theorem specialIdeal_base (i : Chart g × SimplexCategory) (r : ℕ+) :
    specialIdeal ((baseSmooth g).obj i) r = order (baseEnvelope i.1 i.2.len) r := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The two descriptions of the ideal `r! H^{[r]}` of a
mixed chart agree. -/
theorem specialIdeal_mixed (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (r : ℕ+) :
    specialIdeal ((mixedSmooth g f).obj i) r =
      order (mixedEnvelope i.1.1 i.1.2.len i.2.len) r := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 188. The two descriptions of the maps `D → D'` of the base
envelopes agree, for all arrows of charts and all maps of the simplicial degrees. -/
theorem specialMap_base {i j : (MixedChart g f × SimplexCategory) × SimplexCategory} (s : i ⟶ j)
    (x : baseEnvelope i.1.1.base i.1.2.len) :
    specialMap ((baseSmooth g).map ((baseIndex g f).map s)) x =
      (chartChange s.1.1 s.1.2 s.2).base.toRingHom x := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 188. The two descriptions of the maps `L → L'` of the mixed
envelopes agree, for all arrows of charts and all maps of both simplicial degrees. -/
theorem specialMap_mixed {i j : (MixedChart g f × SimplexCategory) × SimplexCategory} (s : i ⟶ j)
    (x : mixedEnvelope i.1.1 i.1.2.len i.2.len) :
    specialMap ((mixedSmooth g f).map s) x = (chartChange s.1.1 s.1.2 s.2).total.toRingHom x := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The two descriptions of the map `D → L` agree. Both
are maps of divided power rings with the same values on the variables `T_{i,v}`. -/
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

end Match

/-! ### The rings of two orders as algebras -/

section Functor

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The ideal `n! J^{[n]} L + k! H^{[k]}` of a mixed
chart. -/
@[expose] def pairIdeal (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (n k : ℕ+) :
    Ideal (SpecialEnvelope ((mixedSmooth g f).obj i)) :=
  mixedOrderIdeal (baseToMixedEnvelope i.1.1 i.1.2.len i.2.len) n k

/-- All substitutions respect the ideals of two orders, with independent decreases of both orders. -/
theorem pairIdeal_le_comap {i j : (MixedChart g f × SimplexCategory) × SimplexCategory} (s : i ⟶ j)
    {n n' k k' : ℕ+} (hn : n' ≤ n) (hk : k' ≤ k) :
    pairIdeal i n k ≤ (pairIdeal j n' k').comap (specialMap ((mixedSmooth g f).map s)) :=
  (chartChange s.1.1 s.1.2 s.2).mixedOrderIdeal_le hn hk

variable (g f) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The rings `L/(n! J^{[n]} L + k! H^{[k]})` as
`A`-algebras, as one functor of the mixed chart, both simplicial degrees and both orders. -/
@[expose] def pairLevels :
    ((MixedChart g f × SimplexCategory) × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ ⥤ CommAlgCat.{u} A where
  obj i := CommAlgCat.of A (SpecialEnvelope ((mixedSmooth g f).obj i.1) ⧸
    pairIdeal i.1 (OrderDual.ofDual i.2).1 (OrderDual.ofDual i.2).2)
  map {i j} s := CommAlgCat.ofHom (Ideal.quotientMapₐ (pairIdeal j.1 _ _)
    (specialMap ((mixedSmooth g f).map s.1))
      (pairIdeal_le_comap s.1 (leOfHom s.2).1 (leOfHom s.2).2))
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (pairIdeal i.1 _ _)) ?_
    exact (congrArg (fun t => specialMap t x) ((mixedSmooth g f).map_id i.1)).trans
      (specialMap_id _ x))
  map_comp {i j l} s t := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (pairIdeal l.1 _ _)) ?_
    exact (congrArg (fun t => specialMap t x) ((mixedSmooth g f).map_comp s.1 t.1)).trans
      (specialMap_comp _ _ x))

/-- The maps of `pairLevels` on classes. -/
theorem pairLevels_map_mk {i j : ((MixedChart g f × SimplexCategory) × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ}
    (s : i ⟶ j) (x : SpecialEnvelope ((mixedSmooth g f).obj i.1)) :
    ((pairLevels g f).map s).hom (Ideal.Quotient.mk (pairIdeal i.1 _ _) x) =
      Ideal.Quotient.mk (pairIdeal j.1 _ _) (specialMap ((mixedSmooth g f).map s.1) x) := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The underlying rings of `pairLevels`, with all
substitutions, all faces and all transition maps, are the functor `chartTwoOrders`. -/
@[expose] def pairLevelsRing :
    pairLevels g f ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ≅ chartTwoOrders g f :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => CommRingCat.hom_ext
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl))

/-- The first order of a pair, as a functor. -/
@[expose] def firstOrder : (ℕ+ × ℕ+)ᵒᵈ ⥤ ℕ+ᵒᵈ :=
  Monotone.functor (f := fun p : (ℕ+ × ℕ+)ᵒᵈ => OrderDual.toDual (OrderDual.ofDual p).1)
    fun _ _ h => h.1

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `D → L` carries `n! J^{[n]}` into
`n! J^{[n]} L + k! H^{[k]}`. -/
theorem specialIdeal_le_pairIdeal (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (n k : ℕ+) :
    specialIdeal ((baseSmooth g).obj ((baseIndex g f).obj i)) n ≤
      (pairIdeal i n k).comap (specialMap ((baseToMixedSmooth g f).app i)) := fun x hx => by
  refine Ideal.mem_comap.mpr ((congrArg (· ∈ pairIdeal i n k) (specialMap_baseToMixed i x)).mpr ?_)
  exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)

variable (g f) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The structure map
`D/(n! J^{[n]}) → L/(n! J^{[n]} L + k! H^{[k]})`, natural in all data. -/
@[expose] def pairStructure :
    Functor.prod (baseIndex g f) firstOrder ⋙ (specialSystem g f).base ⟶ pairLevels g f where
  app i := CommAlgCat.ofHom (X := SpecialLevel ((baseSmooth g).obj ((baseIndex g f).obj i.1))
      (OrderDual.ofDual i.2).1)
    (Ideal.quotientMapₐ (pairIdeal i.1 _ _) (specialMap ((baseToMixedSmooth g f).app i.1))
      (specialIdeal_le_pairIdeal i.1 _ _))
  naturality i j s := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (pairIdeal j.1 _ _)) ?_
    refine (specialMap_comp _ _ x).symm.trans (Eq.trans ?_ (specialMap_comp _ _ x))
    exact congrArg (fun t => specialMap t x) ((baseToMixedSmooth g f).naturality s.1))

/-- The structure map on classes. -/
theorem pairStructure_mk
    (i : ((MixedChart g f × SimplexCategory) × SimplexCategory) × (ℕ+ × ℕ+)ᵒᵈ)
    (x : baseEnvelope i.1.1.1.base i.1.1.2.len) :
    ((pairStructure g f).app i).hom (Ideal.Quotient.mk (order (baseEnvelope _ _) _) x) =
      Ideal.Quotient.mk (pairIdeal i.1 _ _)
        ((baseToMixedEnvelope i.1.1.1 i.1.1.2.len i.1.2.len).toRingHom x) :=
  congrArg (Ideal.Quotient.mk (pairIdeal i.1 _ _)) (specialMap_baseToMixed i.1 x)

end Functor

/-! ### The diagonal -/

section Diagonal

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "There the sum is `k! H^{[k]}`." -/
theorem pairIdeal_diagonal (i : (MixedChart g f × SimplexCategory) × SimplexCategory) (k : ℕ+) :
    pairIdeal i k k = specialIdeal ((mixedSmooth g f).obj i) k :=
  mixedOrderIdeal_diagonal _ k

variable (g f) in
/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On the diagonal `n = k` the rings of two orders are
the rings `L/(k! H^{[k]})` of `specialSystem`. The isomorphism is natural for the arrows of pairs of
charts, for the maps of both simplicial degrees and for the transition maps. -/
@[expose] def pairDiagonal :
    Functor.prod (𝟭 _) diagonal ⋙ pairLevels g f ≅ (specialSystem g f).total :=
  NatIso.ofComponents
    (fun i => CommAlgCat.isoMk (X := (pairLevels g f).obj (i.1, diagonal.obj i.2))
      (Y := SpecialLevel ((mixedSmooth g f).obj i.1) (OrderDual.ofDual i.2))
      (Ideal.quotientEquivAlgOfEq A (pairIdeal_diagonal i.1 (OrderDual.ofDual i.2))))
    fun s => CommAlgCat.hom_ext (AlgHom.ext fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

/-- The isomorphism on the diagonal on classes. -/
theorem pairDiagonal_mk (i : ((MixedChart g f × SimplexCategory) × SimplexCategory) × ℕ+ᵒᵈ)
    (x : SpecialEnvelope ((mixedSmooth g f).obj i.1)) :
    ((pairDiagonal g f).hom.app i).hom (Ideal.Quotient.mk (pairIdeal i.1 _ _) x) =
      Ideal.Quotient.mk (specialIdeal _ (OrderDual.ofDual i.2)) x := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On the diagonal the structure map of the rings of two
orders is the structure map `D/(k! J^{[k]}) → L/(k! H^{[k]})` of `specialSystem`. -/
theorem pairDiagonal_structure
    (i : ((MixedChart g f × SimplexCategory) × SimplexCategory) × ℕ+ᵒᵈ) :
    (pairStructure g f).app (i.1, diagonal.obj i.2) ≫ (pairDiagonal g f).hom.app i =
      (specialSystem g f).str.app i :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)

end Diagonal

end Masullo.PartII.Chapter3.EtaleMixed
