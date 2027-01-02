module

public import Masullo.PartII.Chapter2.UncompletedSite.Substitution
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Polynomial variables with an ideal, and two independent orders

Complete, Part II, Definition II.3.5.2.1, p. 187 (TeX 15536–15573), and the preceding example
(TeX 15495–15513).

The rings of the site depend on a set of variables `σ`, on an ideal `K` of `A[σ]` containing `I` and
on an order `r`. We record the pair `(σ, K)` as a `Frame` and the substitutions of variables which
preserve the ideals as its maps. The Adams algebra modulo `G_r` is then a functor
(`frameLevels`), so that every square of substitutions gives a commutative square of rings at every
order.

For a map of frames `s : E ⟶ F`, in the applications the inclusion of the base variables in the
mixed variables, we define the quotient `F_F/(G_r(F) + G_q(E) F_F)` for two independent orders: `q` for
the base and `r` for the fibre (`TwoOrder`). If `r ≤ q` this is `F_F/G_r`
(`twoOrderIdeal_of_le`). For a fixed `q`, e.g. `q = 1`, the quotients do not become constant in `r`;
`twoOrder_ne_zero` is a criterion for a polynomial to be nonzero in them.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]

/-- A set of variables `σ` with an ideal `K` of `A[σ]` containing `I`, as in
Complete Definition II.1.6.1.1, p. 155. -/
structure Frame (G : ADIV.AllOrders.Prism A) where
  σ : Type u
  K : Ideal (MvPolynomial σ A)
  le : G.I.map (algebraMap A (MvPolynomial σ A)) ≤ K

variable {G : ADIV.AllOrders.Prism A}

namespace Frame

/-- A substitution of variables which carries the first ideal into the second, as in
Complete §II.1.6.2, p. 155. -/
@[ext] structure Hom (E F : Frame G) where
  map : E.σ → F.σ
  kernel : E.K ≤ F.K.comap (MvPolynomial.rename (R := A) map)

/-- Composites of substitutions preserve the ideals. -/
theorem kernel_comp {E F H : Frame G} (s : Hom E F) (t : Hom F H) :
    E.K ≤ H.K.comap (MvPolynomial.rename (R := A) (t.map ∘ s.map)) := by
  intro x hx
  have h : MvPolynomial.rename t.map (MvPolynomial.rename s.map x) ∈ H.K := t.kernel (s.kernel hx)
  rwa [MvPolynomial.rename_rename] at h

/-- Frames and substitutions of variables form a category. -/
instance instCategoryFrame : Category (Frame G) where
  Hom := Hom
  id E := ⟨id, fun x hx => by
    change MvPolynomial.rename id x ∈ E.K
    rwa [MvPolynomial.rename_id_apply]⟩
  comp s t := ⟨t.map ∘ s.map, kernel_comp s t⟩

/-- Maps of frames agree if they agree on the variables. -/
theorem hom_ext {E F : Frame G} {s t : E ⟶ F} (h : s.map = t.map) : s = t := Hom.ext h

/-- The underlying map of a composite. -/
theorem comp_map {E F H : Frame G} (s : E ⟶ F) (t : F ⟶ H) : (s ≫ t).map = t.map ∘ s.map := by rfl

/-- The underlying map of an identity. -/
theorem id_map (E : Frame G) : Hom.map (𝟙 E) = id := by rfl

end Frame

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The Adams algebra of a frame, for the chosen fractions. -/
@[expose] def FrameAlgebra (E : Frame G) : Type u := ADIV.AllOrders.adams N E.σ k E.K

instance instCommRingFrameAlgebra (E : Frame G) : CommRing (FrameAlgebra N k E) :=
  inferInstanceAs (CommRing (ADIV.AllOrders.adams N E.σ k E.K))

instance instAlgebraFrameAlgebra (E : Frame G) : Algebra A (FrameAlgebra N k E) :=
  inferInstanceAs (Algebra A (ADIV.AllOrders.adams N E.σ k E.K))

/-- The polynomials in the Adams algebra of a frame. -/
@[expose] def framePolynomial (E : Frame G) : MvPolynomial E.σ A →ₐ[A] FrameAlgebra N k E :=
  IsScalarTower.toAlgHom A (MvPolynomial E.σ A) (ADIV.AllOrders.adams N E.σ k E.K)

/-- The ideal `G_r` of the Adams algebra of a frame. -/
@[expose] def frameIdeal (E : Frame G) (r : ℕ+) : Ideal (FrameAlgebra N k E) :=
  N.factorialLevel k E.le r

variable {E F H : Frame G}

/-- The map of Adams algebras given by a substitution of variables. -/
@[expose] def frameMap (s : E ⟶ F) : FrameAlgebra N k E →ₐ[A] FrameAlgebra N k F :=
  N.adamsMap k s.map s.kernel

/-- On polynomials the map of Adams algebras is the substitution. -/
theorem frameMap_polynomial (s : E ⟶ F) (x : MvPolynomial E.σ A) :
    frameMap N k s (framePolynomial N k E x) =
      framePolynomial N k F (MvPolynomial.rename s.map x) :=
  Subtype.ext (N.renameLocalization_algebraMap s.map x)

/-- The identity substitution acts as the identity. -/
theorem frameMap_id (E : Frame G) (x : FrameAlgebra N k E) : frameMap N k (𝟙 E) x = x :=
  Subtype.ext (RingHom.congr_fun (N.renameLocalization_id (σ := E.σ)) x.val)

/-- Substitutions compose strictly on the Adams algebras. -/
theorem frameMap_comp (s : E ⟶ F) (t : F ⟶ H) (x : FrameAlgebra N k E) :
    frameMap N k (s ≫ t) x = frameMap N k t (frameMap N k s x) :=
  Subtype.ext (RingHom.congr_fun (N.renameLocalization_comp s.map t.map) x.val)

/-- A ring map of Adams algebras is determined by its values on polynomials. In particular
`frameMap` is the only ring map extending the substitution. -/
theorem frameMap_unique (s : E ⟶ F) (φ : FrameAlgebra N k E →+* FrameAlgebra N k F)
    (h : ∀ x, φ (framePolynomial N k E x) =
      framePolynomial N k F (MvPolynomial.rename s.map x)) (x : FrameAlgebra N k E) :
    φ x = frameMap N k s x := by
  obtain ⟨⟨p, d⟩, hp⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid (MvPolynomial E.σ A) N.denoms) x.val
  have hx : x * framePolynomial N k E d.val = framePolynomial N k E p := Subtype.ext hp
  have h₁ : φ x * framePolynomial N k F (MvPolynomial.rename s.map d.val) =
      frameMap N k s x * framePolynomial N k F (MvPolynomial.rename s.map d.val) := by
    exact ((congrArg (φ x * ·) (h d.val).symm).trans ((map_mul φ _ _).symm.trans
      ((congrArg φ hx).trans (h p)))).trans (((congrArg (frameMap N k s x * ·)
        (frameMap_polynomial N k s d.val).symm).trans ((map_mul (frameMap N k s) _ _).symm.trans
          ((congrArg (frameMap N k s) hx).trans (frameMap_polynomial N k s p)))).symm)
  have hu : IsUnit (algebraMap (MvPolynomial F.σ A)
      (Localization (Algebra.algebraMapSubmonoid (MvPolynomial F.σ A) N.denoms))
        (MvPolynomial.rename s.map d.val)) :=
    IsLocalization.map_units _ (⟨_, N.denoms_le_comap s.map d.property⟩ :
      Algebra.algebraMapSubmonoid (MvPolynomial F.σ A) N.denoms)
  exact Subtype.ext (hu.mul_right_cancel (congrArg Subtype.val h₁))

/-- Substitutions carry `G_r` into `G_s` for `s ≤ r`. -/
theorem frameIdeal_le_comap (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) :
    frameIdeal N k E q ≤ (frameIdeal N k F r).comap (frameMap N k s) :=
  N.adamsMap_level k E.le F.le s.map s.kernel h

/-- The ring `F_E/G_r` of a frame, as an `A`-algebra. -/
@[expose] def FrameLevel (E : Frame G) (r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (FrameAlgebra N k E ⧸ frameIdeal N k E r)

/-- The map `F_E/G_q → F_F/G_r` of a substitution, for `r ≤ q`. -/
@[expose] def frameLevelMap (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) :
    FrameLevel N k E q ⟶ FrameLevel N k F r :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (frameMap N k s) (frameIdeal_le_comap N k s h))

/-- Characterizing lemma for `frameLevelMap` on classes. -/
theorem frameLevelMap_mk (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) (x : FrameAlgebra N k E) :
    (frameLevelMap N k s h).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (frameMap N k s x) := by rfl

/-- The rings `F_E/G_r`, functorially in the frame and the order. -/
@[expose] def frameLevels : Frame G × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A where
  obj i := FrameLevel N k i.1 (OrderDual.ofDual i.2)
  map s := frameLevelMap N k s.1 (leOfHom s.2)
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (frameMap_id N k i.1 x))
  map_comp s t := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (frameMap_comp N k s.1 t.1 x))

/-! ### Two orders -/

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. For a map `s : E ⟶ F`
the ideal `G_r(F) + G_q(E) F_F`, with independent orders `q` on `E` and `r` on `F`. -/
@[expose] def twoOrderIdeal (s : E ⟶ F) (q r : ℕ+) : Ideal (FrameAlgebra N k F) :=
  frameIdeal N k F r ⊔ (frameIdeal N k E q).map (frameMap N k s)

/-- If the order on the fibre is at most the order on the base, the base ideal is redundant. -/
theorem twoOrderIdeal_of_le (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) :
    twoOrderIdeal N k s q r = frameIdeal N k F r :=
  sup_eq_left.mpr (Ideal.map_le_iff_le_comap.mpr (frameIdeal_le_comap N k s h))

/-- The ideals for two orders decrease in both of them, and squares of substitutions preserve
them. -/
theorem twoOrderIdeal_le_comap {E' F' : Frame G} {s : E ⟶ F} {s' : E' ⟶ F'} {l : E ⟶ E'}
    {m : F ⟶ F'} (w : l ≫ s' = s ≫ m) {q r q' r' : ℕ+} (hq : q' ≤ q) (hr : r' ≤ r) :
    twoOrderIdeal N k s q r ≤ (twoOrderIdeal N k s' q' r').comap (frameMap N k m) := by
  refine sup_le ((frameIdeal_le_comap N k m hr).trans (Ideal.comap_mono le_sup_left)) ?_
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change frameMap N k m (frameMap N k s x) ∈ twoOrderIdeal N k s' q' r'
  rw [← frameMap_comp, ← w, frameMap_comp]
  exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (frameIdeal_le_comap N k l hq hx))

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The ring
`F_F/(G_r(F) + G_q(E) F_F)`. -/
@[expose] def TwoOrder (s : E ⟶ F) (q r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (FrameAlgebra N k F ⧸ twoOrderIdeal N k s q r)

/-- The reduction `F_F/G_r → F_F/(G_r(F) + G_q(E) F_F)`. -/
@[expose] def toTwoOrder (s : E ⟶ F) (q r : ℕ+) : FrameLevel N k F r ⟶ TwoOrder N k s q r :=
  CommAlgCat.ofHom (Ideal.Quotient.factorₐ A le_sup_left)

/-- Characterizing lemma for `toTwoOrder` on classes. -/
theorem toTwoOrder_mk (s : E ⟶ F) (q r : ℕ+) (x : FrameAlgebra N k F) :
    (toTwoOrder N k s q r).hom (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by rfl

/-- If `r ≤ q` the reduction `F_F/G_r → F_F/(G_r(F) + G_q(E) F_F)` is an isomorphism. -/
theorem toTwoOrder_bijective (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) :
    Function.Bijective (toTwoOrder N k s q r).hom := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx : x ∈ twoOrderIdeal N k s q r := Ideal.Quotient.eq_zero_iff_mem.mp hx
    rw [twoOrderIdeal_of_le N k s h] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- The map of the rings for two orders given by a square of substitutions. -/
@[expose] def twoOrderMap {E' F' : Frame G} {s : E ⟶ F} {s' : E' ⟶ F'} {l : E ⟶ E'}
    {m : F ⟶ F'} (w : l ≫ s' = s ≫ m) {q r q' r' : ℕ+} (hq : q' ≤ q) (hr : r' ≤ r) :
    TwoOrder N k s q r ⟶ TwoOrder N k s' q' r' :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (frameMap N k m) (twoOrderIdeal_le_comap N k w hq hr))

/-- Characterizing lemma for `twoOrderMap` on classes. -/
theorem twoOrderMap_mk {E' F' : Frame G} {s : E ⟶ F} {s' : E' ⟶ F'} {l : E ⟶ E'}
    {m : F ⟶ F'} (w : l ≫ s' = s ≫ m) {q r q' r' : ℕ+} (hq : q' ≤ q) (hr : r' ≤ r)
    (x : FrameAlgebra N k F) :
    (twoOrderMap N k w hq hr).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (frameMap N k m x) := by rfl

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The rings for two
orders as a functor of the square of substitutions and of both orders. -/
@[expose] def twoOrders : (Arrow (Frame G) × ℕ+ᵒᵈ) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A where
  obj i := TwoOrder N k i.1.1.hom (OrderDual.ofDual i.1.2) (OrderDual.ofDual i.2)
  map t := twoOrderMap N k t.1.1.w (leOfHom t.1.2) (leOfHom t.2)
  map_id i := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (frameMap_id N k i.1.1.right x))
  map_comp s t := CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (frameMap_comp N k s.1.1.right t.1.1.right x))

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The structure map
`F_E/G_q → F_F/(G_r(F) + G_q(E) F_F)`. There is no condition relating `q` and `r`. -/
@[expose] def twoOrderBase (s : E ⟶ F) (q r : ℕ+) : FrameLevel N k E q ⟶ TwoOrder N k s q r :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (frameMap N k s)
    (Ideal.map_le_iff_le_comap.mp le_sup_right))

/-- The structure map for two orders factors the substitution `F_E/G_q → F_F/G_r` for `r ≤ q`. -/
theorem frameLevelMap_toTwoOrder (s : E ⟶ F) {q r : ℕ+} (h : r ≤ q) :
    frameLevelMap N k s h ≫ toTwoOrder N k s q r = twoOrderBase N k s q r :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)

/-- The structure map for two orders at a common larger order `m`. -/
theorem frameLevelMap_twoOrderBase (s : E ⟶ F) {q r m : ℕ+} (hq : q ≤ m) (hr : r ≤ m) :
    frameLevelMap N k s (le_refl m) ≫ frameLevelMap N k (𝟙 F) hr ≫ toTwoOrder N k s q r =
      frameLevelMap N k (𝟙 E) hq ≫ twoOrderBase N k s q r :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk (twoOrderIdeal N k s q r))
      ((frameMap_id N k F (frameMap N k s x)).trans
        (congrArg (frameMap N k s) (frameMap_id N k E x)).symm))

/-- Characterizing lemma for `twoOrderBase` on classes. -/
theorem twoOrderBase_mk (s : E ⟶ F) (q r : ℕ+) (x : FrameAlgebra N k E) :
    (twoOrderBase N k s q r).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (frameMap N k s x) := by rfl

/-- The structure maps for two orders commute with every square of substitutions. -/
theorem twoOrderBase_naturality {E' F' : Frame G} {s : E ⟶ F} {s' : E' ⟶ F'} {l : E ⟶ E'}
    {m : F ⟶ F'} (w : l ≫ s' = s ≫ m) {q r q' r' : ℕ+} (hq : q' ≤ q) (hr : r' ≤ r) :
    frameLevelMap N k l hq ≫ twoOrderBase N k s' q' r' =
      twoOrderBase N k s q r ≫ twoOrderMap N k w hq hr :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine congrArg (Ideal.Quotient.mk (twoOrderIdeal N k s' q' r')) ?_
    exact (frameMap_comp N k l s' x).symm.trans
      ((congrArg (fun t => frameMap N k t x) w).trans (frameMap_comp N k s m x)))

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. The structure maps
`F_E/G_q → F_F/(G_r(F) + G_q(E) F_F)` form a natural transformation. -/
@[expose] def twoOrderStructure :
    CategoryTheory.Prod.fst (Arrow (Frame G) × ℕ+ᵒᵈ) ℕ+ᵒᵈ ⋙
      Functor.prod Arrow.leftFunc (𝟭 _) ⋙ frameLevels N k ⟶ twoOrders N k where
  app i := twoOrderBase N k i.1.1.hom (OrderDual.ofDual i.1.2) (OrderDual.ofDual i.2)
  naturality _ _ s := twoOrderBase_naturality N k s.1.1.w (leOfHom s.1.2) (leOfHom s.2)

section Jet

open Algebra.TensorProduct in
private theorem twoOrder_le_ker (s : E ⟶ F) (q r : ℕ+) :
    ∃ θ : FrameAlgebra N k F →+* ℚ ⊗[ℤ] (MvPolynomial F.σ A ⧸
        (F.K ^ r.val ⊔ (E.K ^ q.val).map (MvPolynomial.rename (R := A) s.map).toRingHom)),
      twoOrderIdeal N k s q r ≤ RingHom.ker θ ∧
        ∀ x, θ (framePolynomial N k F x) = 1 ⊗ₜ Ideal.Quotient.mk _ x := by
  let J := F.K ^ r.val ⊔ (E.K ^ q.val).map (MvPolynomial.rename (R := A) s.map).toRingHom
  let a : ℚ ⊗[ℤ] (MvPolynomial F.σ A ⧸ F.K ^ r.val) →+* ℚ ⊗[ℤ] (MvPolynomial F.σ A ⧸ J) :=
    (map (AlgHom.id ℤ ℚ) (Ideal.Quotient.factor (le_sup_left : _ ≤ J)).toIntAlgHom).toRingHom
  let b : ℚ ⊗[ℤ] (MvPolynomial E.σ A ⧸ E.K ^ q.val) →+* ℚ ⊗[ℤ] (MvPolynomial F.σ A ⧸ J) :=
    (map (AlgHom.id ℤ ℚ) (Ideal.quotientMap J (MvPolynomial.rename (R := A) s.map).toRingHom
      (Ideal.map_le_iff_le_comap.mp (le_sup_right : _ ≤ J))).toIntAlgHom).toRingHom
  have ha (x) : a (ADIV.AllOrders.rationalJet F.K r x) = 1 ⊗ₜ Ideal.Quotient.mk J x := by
    rw [ADIV.AllOrders.rationalJet_apply]
    exact (map_tmul _ _ _ _).trans (by rw [map_one]; rfl)
  have hb (x) : b (ADIV.AllOrders.rationalJet E.K q x) =
      1 ⊗ₜ Ideal.Quotient.mk J (MvPolynomial.rename s.map x) := by
    rw [ADIV.AllOrders.rationalJet_apply]
    exact (map_tmul _ _ _ _).trans (by rw [map_one]; rfl)
  let L := (a.comp (N.evaluateJet F.le r))
  have hL : L.comp (N.renameLocalization s.map) = b.comp (N.evaluateJet E.le q) := by
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial E.σ A) N.denoms)
    refine RingHom.ext fun x => ?_
    simp only [L, RingHom.comp_apply, N.renameLocalization_algebraMap,
      N.evaluateJet_algebraMap, ha, hb]
  refine ⟨L.comp (ADIV.AllOrders.adams N F.σ k F.K).val.toRingHom, sup_le ?_ ?_, fun x => ?_⟩
  · refine Ideal.mul_le_right.trans fun z hz => ?_
    exact (congrArg a ((N.mem_orderIdeal_iff k F.le r z).mp hz)).trans (map_zero a)
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.mul_le_right.trans fun z hz => ?_)
    exact (RingHom.congr_fun hL z.val).trans
      ((congrArg b ((N.mem_orderIdeal_iff k E.le q z).mp hz)).trans (map_zero b))
  · exact (congrArg a (N.evaluateJet_algebraMap F.le r x)).trans (ha x)

/-- Paper: Complete Definition II.3.5.2.1, p. 187, and the preceding example. A criterion for a
polynomial to be nonzero in the ring for the orders `q` on the base and `r` on the fibre: it suffices
that some additive map to a rational vector space vanishes on `K_F^r` and on the ideal generated by
`K_E^q`, but not on the polynomial. -/
theorem twoOrder_ne_zero (s : E ⟶ F) (q r : ℕ+) {M : Type*} [AddCommGroup M] [Module ℚ M]
    (l : MvPolynomial F.σ A →+ M) (hF : ∀ x ∈ F.K ^ r.val, l x = 0)
    (hE : ∀ x ∈ (E.K ^ q.val).map (MvPolynomial.rename (R := A) s.map).toRingHom, l x = 0)
    (x : MvPolynomial F.σ A) (hx : l x ≠ 0) :
    (Ideal.Quotient.mk (twoOrderIdeal N k s q r) (framePolynomial N k F x) :
      FrameAlgebra N k F ⧸ twoOrderIdeal N k s q r) ≠ 0 := by
  intro h
  obtain ⟨θ, hθ, hp⟩ := twoOrder_le_ker N k s q r
  have h0 : (1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk (F.K ^ r.val ⊔
      (E.K ^ q.val).map (MvPolynomial.rename (R := A) s.map).toRingHom) x = 0 :=
    (hp x).symm.trans (hθ (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let J := F.K ^ r.val ⊔ (E.K ^ q.val).map (MvPolynomial.rename (R := A) s.map).toRingHom
  have hJ : ∀ y ∈ J.toAddSubgroup, l y = 0 := fun y hy => by
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, hF _ h₁, hE _ h₂, add_zero]
  let l₀ : (MvPolynomial F.σ A ⧸ J) →+ M := QuotientAddGroup.lift J.toAddSubgroup l hJ
  let c : ℚ ⊗[ℤ] (MvPolynomial F.σ A ⧸ J) →ₗ[ℤ] M :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun (a : ℚ) y => a • l₀ y)
      (fun a b y => add_smul a b _) (fun n a y => smul_assoc n a _)
      (fun a y z => by rw [map_add, smul_add])
      (fun n a y => by rw [map_zsmul, smul_comm]))
  have hc : c ((1 : ℚ) ⊗ₜ[ℤ] Ideal.Quotient.mk J x) = l x := one_smul ℚ (l x)
  exact hx (hc.symm.trans ((congrArg c h0).trans (map_zero c)))

end Jet

end Masullo.PartII.Chapter3.EtaleMixed
