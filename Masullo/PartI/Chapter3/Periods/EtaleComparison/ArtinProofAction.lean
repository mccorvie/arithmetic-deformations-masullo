module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDeck
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofDirect
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofConnected

/-!
# Connectedness and translations after base change

A family over a connected chart with local sections and preconnected
fibres has preconnected total space. An action on a covering of the
family pulls back to the same translations over every such chart.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {T S : TopCat.{0}} (U : Loc(T)) (p : U.left ⟶ S)
local notation "K" => localTopology T
local notation "J" => localTopology S
open Topology

section
variable {E B : TopCat.{0}} {g : E ⟶ B}

/-- A family with local sections has the quotient topology. -/
theorem LocalSections.quotient (h : LocalSections g) : IsQuotientMap g := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun Z => ⟨?_, fun ho =>
    ho.preimage g.hom.continuous⟩, h.surjective⟩
  intro ho
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨V, v, f, hv, hf⟩ := h x
  have hV : IsOpen (V.hom ⁻¹' Z) := by
    rw [← hf]
    exact ho.preimage f.hom.continuous
  have hi : IsLocalHomeomorph V.hom := V.prop
  exact ⟨_, Set.image_preimage_subset V.hom Z, hi.isOpenMap _ hV, v,
    Set.mem_preimage.mpr (hv.symm ▸ hx), hv⟩

end

/-- Preconnectedness after base change to a preconnected chart. -/
theorem family_preconnected (h : LocalSections p) (c : ∀ x, IsPreconnected (p ⁻¹' {x}))
    (V : Loc(S)) [PreconnectedSpace V.left] :
    PreconnectedSpace ((family U p).obj V).left :=
  preconnected_of_quotient (B := V.left) (h.pull V.hom).quotient (pullback_preconnected p V.hom c)

section
variable {A B E Z : TopCat.{0}} {a : Z ⟶ A} {b : Z ⟶ B} {r : A ⟶ E} {g : B ⟶ E}
  {D : Type*} [AddCommGroup D]

/-- Simple transitivity is stable under a topological pullback. -/
theorem Translations.pullback (h : Translations g.hom D) (s : IsPullback a b r g) :
    Translations a.hom D := by
  obtain ⟨σ, h₀, hadd, he, hu⟩ := h
  let t (d : D) := s.lift a (b ≫ TopCat.ofHom (σ d))
    (show a ≫ r = (b ≫ TopCat.ofHom (σ d)) ≫ g by
      rw [s.w]
      exact TopCat.ext fun z => (he d (b z)).symm)
  have ht (d : D) (z : Z) : a (t d z) = a z := ConcreteCategory.congr_hom (s.lift_fst _ _ _) z
  have hb (d : D) (z : Z) : b (t d z) = σ d (b z) :=
    ConcreteCategory.congr_hom (s.lift_snd _ _ _) z
  have ext {x y : Z} (hx : a x = a y) (hy : b x = b y) : x = y :=
    Types.ext_of_isPullback (s.map (forget TopCat)) hx hy
  refine ⟨fun d => (t d).hom, fun z => ext (ht 0 z) ((hb 0 z).trans (h₀ _)),
    ?_, ht, ?_⟩
  · intro d e z
    apply ext ((ht _ _).trans ((ht _ _).trans (ht _ _)).symm)
    rw [hb, hadd, hb, hb]
  · intro x y hxy
    have hg : g (b x) = g (b y) :=
      (ConcreteCategory.congr_hom s.w x).symm.trans
        ((congrArg r hxy).trans (ConcreteCategory.congr_hom s.w y))
    obtain ⟨d, hd, hd₁⟩ := hu _ _ hg
    refine ⟨d, ext ((ht d y).trans hxy.symm) ((hb d y).trans hd), fun e he₁ => hd₁ e ?_⟩
    exact (hb e y).symm.trans (congrArg b he₁)

end

variable {U p} {W : Loc(T)} (i : W ⟶ U) {q : W.left ⟶ S}

/-- The square of projections induced by a map of families is cartesian. -/
theorem family_square (e : i.left ≫ p = q) (V : Loc(S)) :
    IsPullback ((familyMap i e).app V).left ((project W q).app V).left
      ((project U p).app V).left i.left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback V.hom p)
  erw [pullback.lift_fst, e]
  exact IsPullback.of_hasPullback V.hom q

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
