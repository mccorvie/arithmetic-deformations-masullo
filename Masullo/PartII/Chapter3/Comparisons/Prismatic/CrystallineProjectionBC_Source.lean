module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TestCategoryBridge
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionBC_Nerve
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Points

/-! Complete Theorem II.3.7.1.2, p. 202, and Theorem II.3.8.2.1, p. 208. The relative
Čech–Alexander diagram of a smooth affine scheme over the completed base B, which is not a
crystalline prism, is the nerve of a weakly initial pointed test of its Adams pullback. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.ProjectionBC

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite ChaoticNerve Prismatic FibreEval
open Masullo.ADIV.CompletedSupplements

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}
  [Fact p.val.Prime] {U : X.AffineEtale} [Algebra (A ⧸ G.I) U.left.unop]

local notation "𝐁" => CompletedBase G p
local notation "ℰ" => Scheme.AffineEtale.Spec X
local notation "r₀" => pullbackCoordinate G U.left.unop p
local notation "𝐖" => Opposite.unop (wholeSpace X)

/-- The test with its point in the whole scheme underlying a marked prism. -/
@[expose] def fixedOf (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) {S : CommAlgCat.{u} 𝐁} (Q : Marking (R := U.left.unop) N p S) :
    FixedSpaceTest f N p :=
  let t := ofMarking hU Q
  { ring := S
    delta := Q.delta
    prism := Q.prism
    bounded := Q.bounded
    ideal_eq := Q.ideal_eq
    base_delta := Q.base_delta
    point n := t.point n ≫ U.hom
    overBase n := (Category.assoc _ _ _).trans (t.over n)
    point_compatible n := (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ U.hom) (t.point_compatible n)) }

section Whole

/-- The label of the whole scheme by its affine coordinate ring. -/
@[expose] def wholeLabel [IsIso U.hom] : 𝐖 ⟶ (ℰ).obj U :=
  MorphismProperty.Over.homMk (inv U.hom :) (IsIso.inv_hom_id U.hom)

theorem wholeLabel_left [IsIso U.hom] : (wholeLabel (U := U)).left = inv U.hom := by rfl

variable {S : CommAlgCat.{u} (CompletedBase G p)}
  {t : FixedSpaceTest f N p}
  {ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring}

/-- A map of marked prisms gives a map of tests. -/
def fixedHom [IsIso U.hom]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (Q : Marking (R := U.left.unop) N p S)
    (hρ : IsMark (f := f) (N := N) (p := p) ((FixedSpaceTest.toPrismTest f N p).obj t)
      (wholeLabel (U := U)) ρ)
    (h : S ⟶ t.ring) (hδ : ∀ s : S, h.hom (Q.delta.delta s) = t.delta.delta (h.hom s))
    (hh : ∀ x : U.left.unop, cartierMap h (Q.mark (r₀ x)) = ρ x) : fixedOf hU Q ⟶ t where
  ring := h
  delta := hδ
  point n := by
    have e := (fromMarking hU Q (t := (FixedSpaceTest.toPrismTest f N p).obj t)
      (wholeLabel (U := U)) ρ hρ h hδ hh).point n
    exact ((IsIso.comp_inv_eq U.hom).mp e).trans (Category.assoc _ _ _)

theorem fixedHom_ring [IsIso U.hom]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (Q : Marking (R := U.left.unop) N p S)
    (hρ : IsMark (f := f) (N := N) (p := p) ((FixedSpaceTest.toPrismTest f N p).obj t)
      (wholeLabel (U := U)) ρ)
    (h : S ⟶ t.ring) (hδ : ∀ s : S, h.hom (Q.delta.delta s) = t.delta.delta (h.hom s))
    (hh : ∀ x : U.left.unop, cartierMap h (Q.mark (r₀ x)) = ρ x) :
    (fixedHom hU Q hρ h hδ hh).ring = h := by rfl

/-- A map of tests is a map of marked prisms. -/
theorem fixed_mark [IsIso U.hom]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (Q : Marking (R := U.left.unop) N p S)
    (hρ : IsMark (f := f) (N := N) (p := p) ((FixedSpaceTest.toPrismTest f N p).obj t)
      (wholeLabel (U := U)) ρ)
    (h : fixedOf hU Q ⟶ t) (x : U.left.unop) :
    cartierMap (show S ⟶ t.ring from h.ring) (Q.mark (r₀ x)) = ρ x := by
  let k : ofMarking hU Q ⟶ (FixedSpaceTest.toPrismTest f N p).obj t :=
    { space := wholeLabel (U := U)
      ring := h.ring
      delta := h.delta
      point := fun n => (IsIso.comp_inv_eq U.hom).mpr
        ((h.point n).trans (Category.assoc _ _ _).symm) }
  exact mark_of_hom hU Q k ρ hρ x

end Whole

section Diagram

variable {c : PrimeComparison.Chart G U.left.unop}

private theorem compatible_mark (F : MarkedDiagram N c p) {a b : SimplexCategory} (θ : a ⟶ b)
    (x : U.left.unop) : cartierMap (F.algebras.map θ) ((F.point a).mark (r₀ x)) = (F.point b).mark (r₀ x) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((F.point a).mark (r₀ x))
  exact (congrArg (cartierMap _) hs.symm).trans ((F.compatible θ).2 _ s hs.symm).symm

private theorem fixed_point
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f)
    {S S' : CommAlgCat.{u} 𝐁} (Q : Marking (R := U.left.unop) N p S)
    (Q' : Marking (R := U.left.unop) N p S') (h : S ⟶ S')
    (hδ : ∀ s : S, h.hom (Q.delta.delta s) = Q'.delta.delta (h.hom s))
    (hh : ∀ x : U.left.unop, cartierMap h (Q.mark (r₀ x)) = Q'.mark (r₀ x)) (n : ℕ) :
    (fixedOf hU Q').point n = Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ h.hom.toRingHom
      (residueIdeal_le_comap p h n))) ≫ (fixedOf hU Q).point n := by
  let k : ofMarking hU Q ⟶ ofMarking hU Q' := fromMarking (t := ofMarking hU Q') hU Q
    (𝟙 ((ℰ).obj U)) (Q'.mark.comp (r₀)) (by exact ofMarking_isMark hU Q') h (by exact hδ)
    (by exact hh)
  have e : (ofMarking hU Q').point n = Spec.map (CommRingCat.ofHom (Ideal.quotientMap _
      h.hom.toRingHom (residueIdeal_le_comap p h n))) ≫ (ofMarking hU Q).point n :=
    (Category.comp_id _).symm.trans (k.point n)
  exact (congrArg (· ≫ U.hom) e).trans (Category.assoc _ _ _)

/-- A marked cosimplicial diagram as a diagram of tests. -/
@[expose] def fixedDiagram
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (F : MarkedDiagram N c p) :
    SimplexCategory ⥤ FixedSpaceTest f N p where
  obj a := fixedOf hU (F.point a)
  map {a b} θ :=
    { ring := F.algebras.map θ
      delta := (F.compatible θ).1
      point := by
        exact fixed_point hU (F.point a) (F.point b) (F.algebras.map θ) (F.compatible θ).1
          (compatible_mark F θ) }
  map_id a := FixedSpaceTest.Hom.ext (F.algebras.map_id a)
  map_comp θ ψ := FixedSpaceTest.Hom.ext (F.algebras.map_comp θ ψ)

private theorem fixed_lifts [IsIso U.hom]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (F : MarkedDiagram N c p)
    (hF : F.IsCechAlexander) (a : SimplexCategory) (t : FixedSpaceTest f N p) :
    ∃ L : Fin (a.len + 1) × c.generators → t.ring → Prop,
      (∀ i, ∃ s, L i s) ∧ (∀ i j, i.2 = j.2 → L i = L j) ∧
      (∀ b (h : (fixedDiagram hU F).obj b ⟶ t) (i : Fin (b.len + 1)) j (v : c.generators),
        L (j, v) ((show F.algebras.obj b ⟶ t.ring from h.ring).hom (F.lift b (i, v)))) ∧
      ∀ s : Fin (a.len + 1) × c.generators → t.ring, (∀ i, L i (s i)) →
        ∃! h : (fixedDiagram hU F).obj a ⟶ t,
          ∀ i, (show F.algebras.obj a ⟶ t.ring from h.ring).hom (F.lift a i) = s i := by
  let t' := (FixedSpaceTest.toPrismTest f N p).obj t
  obtain ⟨ρ, hρ⟩ := exists_isMark t' (wholeLabel (U := U))
  have hl := hρ.scalars hU
  refine ⟨fun i s => Ideal.Quotient.mk (cartierIdeal G p t.ring) s = ρ i.2.val,
    fun i => Ideal.Quotient.mk_surjective _, fun i j h => by simp only [h], ?_, fun s hs => ?_⟩
  · intro b h i j v
    refine Eq.trans ?_ (fixed_mark hU (F.point b) hρ h v.val)
    exact congrArg (cartierMap (show F.algebras.obj b ⟶ t.ring from h.ring)) (F.residue b (i, v))
  · obtain ⟨h, ⟨hh, hs'⟩, hu⟩ := hF a t.ring (toMarking t' ρ hl) s fun i =>
      (hs i).trans (toMarking_coordinate t' ρ hl i.2.val).symm
    obtain ⟨hd, hm⟩ := (toMarking_preserves t' ρ hl (F.point a) h).mp hh
    refine ⟨fixedHom hU (F.point a) hρ h hd hm, hs', fun h' e =>
      FixedSpaceTest.Hom.ext (hu _ ⟨?_, e⟩)⟩
    exact (toMarking_preserves t' ρ hl (F.point a) h'.ring).mpr
      ⟨h'.delta, fixed_mark hU (F.point a) hρ h'⟩

private theorem vertex_lift (F : MarkedDiagram N c p) (n : SimplexCategory) (i : Fin (n.len + 1))
    (v : c.generators) : (F.algebras.map (vertex n i)).hom (F.lift ⦋0⦌ (0, v)) = F.lift n (i, v) :=
  F.substitution (vertex n i) (0, v)

theorem fixedDiagram_weak [IsIso U.hom]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (F : MarkedDiagram N c p)
    (hF : F.IsCechAlexander) (t : FixedSpaceTest f N p) :
    Nonempty ((fixedDiagram hU F).obj ⦋0⦌ ⟶ t) := by
  obtain ⟨L, h₁, _, _, h₂⟩ := fixed_lifts hU F hF ⦋0⦌ t
  choose s hs using h₁
  exact ⟨(h₂ s hs).exists.choose⟩

theorem fixedDiagram_glue [IsIso U.hom]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (F : MarkedDiagram N c p)
    (hF : F.IsCechAlexander) (n : SimplexCategory) (t : FixedSpaceTest f N p)
    (v : Fin (n.len + 1) → ((fixedDiagram hU F).obj ⦋0⦌ ⟶ t)) :
    ∃! g : (fixedDiagram hU F).obj n ⟶ t, ∀ i, (fixedDiagram hU F).map (vertex n i) ≫ g = v i := by
  obtain ⟨L, _, _, h₁, h₂⟩ := fixed_lifts hU F hF n t
  obtain ⟨L₀, _, _, h₃, h₄⟩ := fixed_lifts hU F hF ⦋0⦌ t
  let val (h : (fixedDiagram hU F).obj ⦋0⦌ ⟶ t) (x : c.generators) : t.ring :=
    (show F.algebras.obj ⦋0⦌ ⟶ t.ring from h.ring).hom (F.lift ⦋0⦌ (0, x))
  have ext₀ {h h' : (fixedDiagram hU F).obj ⦋0⦌ ⟶ t} (e : ∀ x, val h x = val h' x) : h = h' := by
    refine (h₄ (fun i => val h' i.2) fun i => h₃ ⦋0⦌ h' 0 i.1 i.2).unique
      (fun i => ?_) (fun i => ?_)
    · obtain ⟨i, x⟩ := i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact e x
    · obtain ⟨i, x⟩ := i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  have hv (g : (fixedDiagram hU F).obj n ⟶ t) (i) (x) :
      val ((fixedDiagram hU F).map (vertex n i) ≫ g) x =
        (show F.algebras.obj n ⟶ t.ring from g.ring).hom (F.lift n (i, x)) :=
    congrArg (show F.algebras.obj n ⟶ t.ring from g.ring).hom (vertex_lift F n i x)
  obtain ⟨g, hg, hu⟩ := h₂ (fun i => val (v i.1) i.2) fun i => h₁ ⦋0⦌ (v i.1) 0 i.1 i.2
  refine ⟨g, fun i => ext₀ fun x => (hv g i x).trans (hg (i, x)), fun g' e => hu g' fun i => ?_⟩
  exact (hv g' i.1 i.2).symm.trans (congrArg (val · i.2) (e i.1))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202, and BS Construction 4.17, p. 42. Every relative
Čech–Alexander diagram F of the smooth affine scheme X over B gives the nerve of a weakly initial
pointed test of the Adams pullback, with the rings of F as coefficients. The base prism is not
assumed crystalline. -/
theorem exists_sourceNerve [IsIso U.hom]
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) (F : MarkedDiagram N c p)
    (hF : F.IsCechAlexander) :
    ∃ K : SimplexCategory ⥤ (Site (completedBP p N) (adamsOver p N f))ᵒᵖ, IsNerve K ∧
      ∀ a, Nonempty ((underAlgebras (completedBP p N)).obj
        ((toUnder (completedBP p N) (adamsOver p N f)).obj (K.obj a)) ≅ F.algebras.obj a) := by
  obtain ⟨e, ρ, _⟩ := fixedTests_equiv f N p
  let K := fixedDiagram hU F
  refine ⟨K ⋙ e.inverse, isNerve_of_equivalence e K (fixedDiagram_weak hU F hF)
    (fixedDiagram_glue hU F hF), fun a => ⟨?_⟩⟩
  exact ρ.app (e.inverse.obj (K.obj a)) ≪≫
    (FixedSpaceTest.rings f N p).mapIso (e.counitIso.app (K.obj a))

end Diagram

end Masullo.ADIV.PrimeComparison.ProjectionBC
