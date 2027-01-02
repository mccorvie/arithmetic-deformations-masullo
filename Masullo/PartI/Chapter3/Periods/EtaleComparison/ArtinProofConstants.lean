module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLocal
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Degree zero of the derived unit for a constant sheaf

Pull the map from constant presheaf to constant sheaf back along the
functor of sites. If this map is locally bijective on the source site,
the transpose of the constant coefficient identification is invertible.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite

local notation "Ab₁" => (AddCommGrpCat : Type 2)
attribute [local instance] HasExt.standard

section
variable {C : Type*} {D : Type 1} [Category.{0} C] [Category.{0} D]
  {J : GrothendieckTopology C} (K : GrothendieckTopology D)
  [HasSheafify K Ab₁] (G : C ⥤ D) (A : Ab₁)

/-- The map sending a coefficient to the corresponding constant section
on each realized chart. -/
@[expose] def constants :
    (Functor.const Cᵒᵖ).obj A ⟶ G.op ⋙ ((constantSheaf K Ab₁).obj A).obj :=
  Functor.whiskerLeft G.op (toSheafify K ((Functor.const Dᵒᵖ).obj A))

variable [HasSheafify J Ab₁]

/-- Sheafification inverts a locally bijective map to a sheaf. -/
theorem sheafification_iso {P : Cᵒᵖ ⥤ Ab₁} {Y : Sheaf J Ab₁}
    (f : P ⟶ Y.obj) (hf : J.W f) :
    IsIso (((sheafificationAdjunction J Ab₁).homEquiv P Y).symm f) := by
  erw [Adjunction.homEquiv_counit]
  have := (J.W_iff _).mp hf
  infer_instance

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  {J : GrothendieckTopology C} (K : GrothendieckTopology D)
  [HasSheafify K Ab₁] (G : C ⥤ D) (A : Ab₁)

section
variable {K G} [G.IsContinuous J K] [HasSheafify J Ab₁]
  {L : Sheaf J Ab₁ ⥤ Sheaf K Ab₁}
  (a : L ⊣ G.sheafPushforwardContinuous Ab₁ J K)
  {T : C} (t : IsTerminal T) (u : IsTerminal (G.obj T))

local notation "E" => Functor.obj (constantSheaf J Ab₁) A
local notation "F" => Functor.obj (constantSheaf K Ab₁) A
local notation "R" => G.sheafPushforwardContinuous Ab₁ J K

private def constIso : L.obj E ≅ F :=
  (Adjunction.leftAdjointUniq ((constantSheafAdj J Ab₁ t).comp a)
    (constantSheafAdj K Ab₁ u)).app A

private theorem transpose :
    a.homEquiv E F (constIso A a t u).hom =
      ((sheafificationAdjunction J Ab₁).homEquiv _ ((R).obj F)).symm (constants K G A) := by
  apply ((constantSheafAdj J Ab₁ t).homEquiv _ _).injective
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((constantSheafAdj J Ab₁ t).comp a) (constantSheafAdj K Ab₁ u) A
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply] at h
  refine h.trans ?_
  erw [constantSheafAdj, Adjunction.comp_homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

include a t u in
/-- The comparison on extensions with constant coefficients uses just
local bijectivity in degree zero and local vanishing in positive degrees. -/
theorem constant_mapExt_bijective [J.HasSheafCompose (forget Ab₁)]
    [EnoughInjectives (Sheaf K Ab₁)] [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] (X : Sheaf J Ab₁) (n : ℕ)
    (z : J.W (constants K G A)) (e : Effaces J G F n) :
    Function.Bijective (L.mapExtAddHom.{2,2} X E n) := by
  have hi : IsIso (a.homEquiv E F (constIso A a t u).hom) := by
    rw [transpose]
    exact sheafification_iso _ z
  exact mapExt_bijective a X E (constIso A a t u) n e

end
end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
