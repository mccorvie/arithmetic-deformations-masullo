module

public import Masullo.PartII.Chapter2.Globalisation.SixChart
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Survival of the sixth fraction on the affine étale site

Complete, Proposition II.2.3.1.2, pp. 165–166. A putative divisibility relation in
the colimit holds in a common enlargement. Every covering sieve of the point
contains an arrow from a chart admitting a geometric point in characteristic 3.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.Six
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite ADIV.AllOrders Polynomial

section
variable {R : Type} [CommRing R] {J : Type} [SmallCategory J] [IsFiltered J]

private theorem colimit_detect (s : R) (P : J ⥤ ModuleCat.{0} R) (c : Cocone P)
    (hc : IsColimit c) (i : J) (x : P.obj i)
    (h : ∀ (j : J) (g : i ⟶ j) (z : P.obj j), s • z ≠ P.map g x) (w : c.pt) :
    s • w ≠ c.ι.app i x := by
  intro he
  obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep P hc w
  have hw : c.ι.app j (s • y) = c.ι.app i x := ((c.ι.app j).hom.map_smul s y).trans he
  obtain ⟨l, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq P hc _ _ hw
  exact h l g (P.map f y) (((P.map f).hom.map_smul s y).symm.trans hfg)

end

section
variable {R : Type} [CommRing R] {G : Prism R} {Y : Scheme.{0}}
    {f : Y ⟶ Spec (CommRingCat.of (R ⧸ G.I))} [Smooth f]

private theorem enlarge (U : Y.AffineEtale) (S : Finset U.left.unop) :
    ∃ V : GeneratingSet f U, S ⊆ V.val := by
  classical
  let W := (generatingSet_isFiltered (f := f) U).nonempty.some
  refine ⟨⟨W.val ∪ S, ?_⟩, Finset.subset_union_right⟩
  intro y
  obtain ⟨x, rfl⟩ := W.property y
  let g : W.val → ↥(W.val ∪ S) := fun w => ⟨w.val, Finset.mem_union_left _ w.property⟩
  exact ⟨MvPolynomial.rename g x, MvPolynomial.eval₂Hom_rename _ g _ x⟩

variable (P : Chart f ⥤ CosimplicialObject (ModuleCat.{0} R))
local notation "L" => Functor.lan (Chart.toAffineEtale f)
local notation "η" =>
  Adjunction.unit (Functor.lanAdjunction (Chart.toAffineEtale f) (ModuleCat R : Type 1))
local notation "K" => normalizedCochains P

private theorem restrict_detect (s : R) (C : Chart f) (x : ((K).X 0).obj C)
    (U : Y.AffineEtale) (b : U ⟶ C.U)
    (h : ∀ (W : GeneratingSet f U) (g : C ⟶ (GeneratingSet.toChart U).obj W)
      (z : ((K).X 0).obj ((GeneratingSet.toChart U).obj W)), s • z ≠ ((K).X 0).map g x)
    (w : ((L).obj ((K).X 0)).obj (op U)) :
    s • w ≠ ((L).obj ((K).X 0)).map b.op (((η).app ((K).X 0)).app C x) := by
  classical
  obtain ⟨V, hV⟩ := enlarge (f := f) U (C.V.image b.left.unop)
  let D := GeneratingSet.toChart (f := f) U
  let g : C ⟶ D.obj V := ⟨b, fun _ hu => hV (Finset.mem_image_of_mem _ hu)⟩
  obtain ⟨hf, ⟨hc⟩⟩ := generatingSetCocone_filtered P 0 U
  have e : (generatingSetCocone P 0 U).ι.app V (((K).X 0).map g x) =
      ((L).obj ((K).X 0)).map b.op (((η).app ((K).X 0)).app C x) :=
    ConcreteCategory.congr_hom (((η).app ((K).X 0)).naturality g) x
  intro hw
  refine colimit_detect s _ _ hc V (((K).X 0).map g x) ?_ w (hw.trans e.symm)
  intro W u z hz
  apply h W (g ≫ D.map u) z
  rw [Functor.map_comp]
  exact hz

private theorem unit_d (C : Chart f) (x : ((K).X 0).obj C) :
    ((L).map ((K).d 0 1)).app (op C.U) (((η).app ((K).X 0)).app C x) =
    ((η).app ((K).X 1)).app C (((K).d 0 1).app C x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((η).naturality ((K).d 0 1)) C).symm x

end

local notation "A" => ℤ[X]
local notation "t" => (X + 1 : A)
local notation "Y₀" => Spec (CommRingCat.of ℤ)
local notation "W₀" => AffineEtale.whole (CommRingCat.of ℤ)

private theorem geometric (S : Sieve (W₀)) (hS : S ∈ Scheme.AffineEtale.topology (Y₀) (W₀)) :
    ∃ (U : (Y₀).AffineEtale) (b : U ⟶ W₀), S b ∧
      ∃ (k : Type) (_ : Field k), CharP k 3 ∧ IsAlgClosed k ∧ Nonempty (U.left.unop →+* k) := by
  let x : PrimeSpectrum ℤ := ⟨RingHom.ker (Int.castRingHom (ZMod 3)), RingHom.ker_isPrime _⟩
  obtain ⟨U, b, hb, y, hy⟩ := (EtaleChart.mem_affineEtale_topology _ _).mp hS x
  let p := (show PrimeSpectrum U.left.unop from y).asIdeal
  have hp : b.left.unop.hom (3 : ℤ) ∈ p := by
    change (3 : ℤ) ∈ (show PrimeSpectrum ℤ from Spec.map b.left.unop y).asIdeal
    rw [hy]
    change Int.castRingHom (ZMod 3) 3 = 0
    rw [map_ofNat]
    decide
  erw [map_ofNat] at hp
  have : p.IsPrime := (show PrimeSpectrum U.left.unop from y).isPrime
  let L := FractionRing (U.left.unop ⧸ p)
  let k := AlgebraicClosure L
  let r := ((algebraMap L k).comp (algebraMap (U.left.unop ⧸ p) L)).comp (Ideal.Quotient.mk p)
  refine ⟨U, b, hb, k, inferInstance, (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr ?_,
    inferInstance, ⟨r⟩⟩
  have e : r 3 = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  simpa only [map_ofNat, Nat.cast_ofNat] using e

variable {G : Prism A} (N : Normalized G) (f : Y₀ ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
local notation "M" => completedLevels f N Choice.all
local notation "K" => normalizedCochains M
local notation "L" => Functor.lan (Chart.toAffineEtale f)
local notation "η" =>
  Adjunction.unit (Functor.lanAdjunction (Chart.toAffineEtale f) (ModuleCat A : Type 1))

/-- Paper: Complete Proposition II.2.3.1.2, p. 166. A representative on the whole
affine étale object. Every covering sieve has an arrow on which its restriction
is still nonzero after taking the quotient. -/
public theorem section_class (hG : Hyp G) (hI : G.I = Ideal.span {X - 1})
    (hreg : ∀ C : Chart f, IsSMulRegular (((M).obj C).obj (.mk 0)) t) :
    let P := ((L : (Chart f ⥤ ModuleCat.{0} A) ⥤ _).mapHomologicalComplex (.up ℕ)).obj K
    ∃ x : (P.X 0).obj (op (W₀)), (∃ y, t • y = (3 : A) • x) ∧
      (∃ y, t • y = (P.d 0 1).app (op (W₀)) x) ∧
      ∀ S ∈ Scheme.AffineEtale.topology (Y₀) (W₀),
        ∃ (U : (Y₀).AffineEtale) (b : U ⟶ W₀), S b ∧
          ∀ y : (P.X 0).obj (op U), t • y ≠ (P.X 0).map b.op x := by
  intro P
  obtain ⟨V, hV⟩ := enlarge (f := f) (W₀) {3}
  let C := (GeneratingSet.toChart (W₀)).obj V
  obtain ⟨x, ⟨y, hy⟩, ⟨z, hz⟩, hx⟩ :=
    chart_class N hG hI C (hV (Finset.mem_singleton_self _)) (hreg C)
  let m (n : ℕ) := ((η).app ((K).X n)).app C
  refine ⟨m 0 x, ⟨m 0 y, ?_⟩, ⟨m 1 z, ?_⟩, ?_⟩
  · exact ((m 0).hom.map_smul t y).symm.trans
      ((congrArg (m 0) hy).trans ((m 0).hom.map_smul _ _))
  · exact ((m 1).hom.map_smul t z).symm.trans
      ((congrArg (m 1) hz).trans (unit_d M C x).symm)
  · intro S hS
    obtain ⟨U, b, hb, k, _, _, _, ⟨ρ⟩⟩ := geometric S hS
    exact ⟨U, b, hb, restrict_detect M t C x U b (fun W g =>
      hx ((GeneratingSet.toChart U).obj W) g k ρ)⟩

end Masullo.PartII.Chapter2.Six
