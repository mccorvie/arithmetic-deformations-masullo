module

public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraOrdinalOperation_Naturality

/-!
# Specifying transport on a coCartesian family

Paper: Complete I.3.5.5.1, pp. 107–108. Factor a given edge in the total category while retaining its equation in the homotopy category of diagrams.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.Holim.OrdinalResolution

open CategoryTheory Limits SSet SSet.HomotopyCategory Opposite
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial
attribute [local instance] CategoryTheory.uliftCategory
variable {K X Y : SSet.{1}}

local notation "hm" x:max => HomotopyCategory.mk x
local notation "ℒ" U:max => Equiv.symm (ihomObj₀Equiv _ _) U


open TauCeti CAlgEndpoint
local notation "H" w:max => hm (ℒ w)

variable (p : X ⟶ Y) {s t : Y _⦋0⦌} {e : Edge s t}
    {a : K ⟶ (fiber p s : SSet)} {b : K ⟶ (fiber p t : SSet)}

theorem transport_factor [InnerFibration p] (T : CoCartesianTransport p e)
    (f : Edge (ℒ (a ≫ (fiber p s).ι)) (ℒ (b ≫ (fiber p t).ι)))
    (L : K ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ L = a ≫ (fiber p s).ι) (h₁ : ι₁ ≫ L = b ≫ (fiber p t).ι)
    (h : L ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
    (hc : ∀ x : K _⦋0⦌, (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ L))).IsCoCartesian p)
    (hf : f.edge = SSet.yonedaEquiv (curry L)) :
    ∃ χ : H (a ≫ T.functor) ≅ H b,
      homMk (liftedEdge p T a) ≫ postArrow (fiber p t).ι χ.hom = homMk f := by
  obtain ⟨α,hα,l,h₂,h₁',h₀'⟩ := transport_triangle T b L h₀ h₁ h hc
  have := hα.isIso_homotopyCategoryHomMk
  refine ⟨asIso (homMk α), ?_⟩
  let i := (fiber p t).ι
  let c := (α.map ((ihom K).map i)).ofEq (post_vertex _ i) (post_vertex _ i)
  rw [asIso_hom, postArrow_edge i α c rfl]
  apply homMk_comp_homMk
  exact Edge.CompStruct.mk (SSet.yonedaEquiv (curry l))
    (by rw [curry_delta, h₂]; exact (liftedEdge_eq p T a).symm)
    (by rw [curry_delta]; exact h₀'.symm)
    (by rw [curry_delta, h₁', hf])


end Masullo.Complete.EInfinity.Holim.OrdinalResolution
