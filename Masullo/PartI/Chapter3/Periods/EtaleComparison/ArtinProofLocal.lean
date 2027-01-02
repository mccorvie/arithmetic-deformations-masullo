module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofExt
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.FreeYonedaSectionsUnivLE
public import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# A criterion for comparison on a fixed coefficient sheaf

The covering sieve is required in the source topology. The groups tested
are ordinary object cohomology on the target site. Degree one gives local
lifts of sections, and each further degree gives the corresponding
condition for the cokernel of an injection into an injective sheaf.
-/

public section
noncomputable section

namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
attribute [local instance] HasExt.standard

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [HasSheafify K Ab₁] (G : C ⥤ D)


/-- Sieve on which the given object cohomology class restricts to zero. -/
@[expose] def killingSieve {B : Sheaf K Ab₁} {U : C} {q : ℕ}
    (x : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) B q) : Sieve U where
  arrows _ f := (Ext.mk₀ ((freeYoneda.{1} K).map (G.map f))).comp x (zero_add q) = 0
  downward_closed := by
    intro V W f hf g
    rw [G.map_comp, Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc, hf, Ext.comp_zero]

/-- Every class in each positive degree up to and including the bound is
locally zero after pulling the cohomology presheaf back along the functor. -/
@[expose] def Effaces (B : Sheaf K Ab₁) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < n → ∀ (U : C) (x : Ext.{2} ((freeYoneda.{1} K).obj (G.obj U)) B (i+1)),
    killingSieve G x ∈ J U

section
variable {J G} {S : ShortComplex (Sheaf K Ab₁)}

private theorem restrict_boundary (h : S.ShortExact) {V U : D} (f : V ⟶ U)
    {q : ℕ} (x : Ext.{2} ((freeYoneda.{1} K).obj U) S.X₃ q) :
    (Ext.mk₀ ((freeYoneda.{1} K).map f)).comp (x.comp h.extClass rfl) (zero_add (q+1)) =
      ((Ext.mk₀ ((freeYoneda.{1} K).map f)).comp x (zero_add q)).comp h.extClass rfl :=
  (Ext.comp_assoc _ _ _ (zero_add q) rfl (by rw [zero_add])).symm

/-- Dimension shifting of the local vanishing condition. -/
theorem Effaces.shift (h : S.ShortExact) [Injective S.X₂]
    {n : ℕ} (e : Effaces J G S.X₁ (n+1)) : Effaces J G S.X₃ n := by
  intro i hi U x
  refine J.superset_covering ?_ (e (i+1) (Nat.succ_lt_succ hi) U (x.comp h.extClass rfl))
  intro V f hf
  change (Ext.mk₀ _).comp (x.comp h.extClass rfl) (zero_add (i+1+1)) = 0 at hf
  rw [restrict_boundary] at hf
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ h _ rfl hf
  rw [Ext.eq_zero_of_injective y, Ext.zero_comp] at hy
  exact hy.symm

variable [G.IsContinuous J K] [J.HasSheafCompose (forget Ab₁)]

local notation "R" => G.sheafPushforwardContinuous Ab₁ J K

/-- Vanishing of the degree-one obstruction on a covering sieve suffices
for surjectivity as sheaves, without surjectivity on any fixed object. -/
theorem Effaces.epi (h : S.ShortExact) {n : ℕ} (e : Effaces J G S.X₁ (n+1)) :
    Epi ((R).map S.g) := by
  suffices Sheaf.IsLocallySurjective ((R).map S.g) by infer_instance
  constructor
  intro U s
  let x := (sectionsEquiv.{1} (G.obj U) S.X₃).symm s
  refine J.superset_covering ?_ (e 0 (Nat.zero_lt_succ n) U
    ((Ext.mk₀ x).comp h.extClass rfl))
  intro V f hf
  change (Ext.mk₀ _).comp ((Ext.mk₀ x).comp h.extClass rfl) (zero_add 1) = 0 at hf
  rw [restrict_boundary, Ext.mk₀_comp_mk₀] at hf
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ h _ rfl hf
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective.{2} _ _).surjective y
  rw [Ext.mk₀_comp_mk₀] at hy
  have hu := (Ext.mk₀_bijective.{2} _ _).injective hy
  refine ⟨sectionsEquiv.{1} (G.obj V) S.X₂ u, ?_⟩
  change S.g.hom.app _ (sectionsEquiv.{1} (G.obj V) S.X₂ u) = S.X₃.obj.map (G.map f).op s
  rw [← sectionsEquiv_naturality, hu, sectionsEquiv_naturality_left]
  exact congrArg (S.X₃.obj.map (G.map f).op) ((sectionsEquiv.{1} (G.obj U) S.X₃).apply_symm_apply s)

end

section
variable {J G} [G.IsContinuous J K] [J.HasSheafCompose (forget Ab₁)]
  [HasSheafify J Ab₁] [EnoughInjectives (Sheaf K Ab₁)]
  {L : Sheaf J Ab₁ ⥤ Sheaf K Ab₁} [L.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local notation "R" => G.sheafPushforwardContinuous Ab₁ J K

/-- The Ext adjunction in degree n on a single coefficient with locally
vanishing positive object cohomology through degree n. -/
theorem transfer_bijective (a : L ⊣ R) (X : Sheaf J Ab₁) (B : Sheaf K Ab₁)
    (n : ℕ) (e : Effaces J G B n) :
    Function.Bijective (transfer.{2} L X (a.counit.app B) n) := by
  induction n generalizing B with
  | zero => exact transfer_zero L X _ (a.homEquiv X B).symm.bijective
  | succ n ih =>
    let I : InjectivePresentation B := Classical.arbitrary _
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have h : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have hI : Injective S.X₂ := I.injective
    have : (R).IsRightAdjoint := a.isRightAdjoint
    have : (R).PreservesZeroMorphisms := by infer_instance
    have : Injective (S.map R).X₂ := a.map_injective _ hI
    have g : (S.map R).ShortExact := {
      exact := h.exact.map_of_mono_of_preservesKernel R h.mono_f inferInstance
      mono_f := (R).map_mono S.f
      epi_g := e.epi h }
    refine transfer_succ L X (S := S.map R) (T := S)
      (S.mapNatTrans a.counit) g h n ?_ (ih S.X₃ (e.shift h))
    exact (ih S.X₂ (by
      intro i _ U x
      rw [Ext.eq_zero_of_injective x]
      apply J.superset_covering _ (J.top_mem U)
      intro V f _
      exact Ext.comp_zero _ _ _ _ _)).surjective

/-- The inverse image itself induces the comparison, provided the coefficient
iso has invertible transpose and positive cohomology vanishes locally. -/
theorem mapExt_bijective (a : L ⊣ R) (X Y : Sheaf J Ab₁) {B : Sheaf K Ab₁}
    (i : L.obj Y ≅ B) [IsIso (a.homEquiv Y B i.hom)] (n : ℕ) (e : Effaces J G B n) :
    Function.Bijective (L.mapExtAddHom.{2,2} X Y n) :=
  mapExt_of_transfer a X Y i n (transfer_bijective a X B n e)

end
end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
