module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofStages
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofHensel

/-!
# From higher base change to scalar lifting
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal


section
variable {V S W : Scheme.{0}} {f : V ⟶ S} {y : pt ⟶ S} {p : W ⟶ pt} {b : W ⟶ V}

private theorem pull_at_iso (hb : IsPullback b p f y) {R : Scheme.{0}} (q : R ⟶ pt) [IsIso q] :
    ∃ i : W ⟶ pullback f (q ≫ y), IsIso i ∧ i ≫ pullback.fst f (q ≫ y) = b ∧
      i ≫ pullback.snd f (q ≫ y) = p ≫ inv q := by
  have e : inv q ≫ q ≫ y = y := by rw [IsIso.inv_hom_id_assoc]
  let i := pullback.lift b (p ≫ inv q) (show b ≫ f = (p ≫ inv q) ≫ q ≫ y by
    rw [Category.assoc, e, hb.w])
  have h₁ : i ≫ pullback.fst f (q ≫ y) = b := pullback.lift_fst _ _ _
  have h₂ : i ≫ pullback.snd f (q ≫ y) = p ≫ inv q := pullback.lift_snd _ _ _
  have sq : IsPullback i p (pullback.snd f (q ≫ y)) (inv q) :=
    IsPullback.of_right (by rw [h₁, e]; exact hb) h₂ (IsPullback.of_hasPullback _ _)
  exact ⟨i, sq.isIso_fst_of_isIso, h₁, h₂⟩

local notation "R(" X "," M ")" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab₁) M
private def BijectiveAt {P Q : Scheme.{0}} (k : P ⟶ Q) (a : Q ⟶ V)
    (c : P ⟶ V) (hc : c = k ≫ a) (A : Ab₁) : Prop :=
  Function.Bijective (etaleCohomologyPullback k
    ((smallEtalePullbackAbComp' k a c hc).hom.app R(V,A)) 1)

private theorem wrap_bijective {P Q : Scheme.{0}} (k : P ⟶ Q) (a : Q ⟶ V)
    (c : P ⟶ V) (hc : c = k ≫ a) (A : Ab₁) (h : Function.Bijective (etaleCohomologyPullback k
      ((smallEtalePullbackAbComp' k a c hc).hom.app R(V,A)) 1)) : BijectiveAt k a c hc A := h

private theorem lift_across_iso {P Q : Scheme.{0}} (b : W ⟶ V) (i : W ⟶ P) [IsIso i]
    (k : P ⟶ Q) (a : Q ⟶ V) (c : P ⟶ V) (l : W ⟶ Q)
    (h₁ : b = i ≫ c) (hc : c = k ≫ a) (he : l = i ≫ k) (A : Ab₁)
    (hk : Function.Bijective (etaleCohomologyPullback k
      ((smallEtalePullbackAbComp' k a c hc).hom.app R(V,A)) 1))
    (x : Sheaf.H.{2} R(W,A) 1) :
    ∃ v : Sheaf.H.{2} R(Q,A) 1, restrict_first l v = x := by
  obtain ⟨x₀, rfl⟩ := read_first_surjective b A x
  have hi₀ := bijective_etaleCohomologyPullback_of_isIso i
    ((smallEtalePullbackAbComp' i c b h₁).hom.app R(V,A)) 1
  obtain ⟨x₁, hx₁⟩ := hi₀.surjective x₀
  obtain ⟨x₂, hx₂⟩ := hk.surjective x₁
  refine ⟨read_first a A x₂, ?_⟩
  rw [← restrict_first_comp k i _ he, read_first_transition a A k c hc,
    hx₂, read_first_transition c A i b h₁, hx₁]

private theorem lift_square (hb : IsPullback b p f y) {R T : Scheme.{0}} (q : R ⟶ pt) [IsIso q]
    (d : T ⟶ S) (m : R ⟶ T) (hm : m ≫ d = q ≫ y)
    (k : pullback f (q ≫ y) ⟶ pullback f d) (a : pullback f d ⟶ V)
    (ha : a = pullback.fst f d) (hc : pullback.fst f (q ≫ y) = k ≫ a)
    (h₃ : k ≫ pullback.snd f d = pullback.snd f (q ≫ y) ≫ m)
    (A : Ab₁) (hk : BijectiveAt k _ _ hc A)
    (x : Sheaf.H.{2} R(W,A) 1) :
    ∃ (u : pt ⟶ T) (hu : u ≫ d = y)
      (v : Sheaf.H.{2} R(pullback f d,A) 1), restrict_first (fibre_inclusion hb hu) v = x := by
  obtain ⟨i, hi, h₁, h₂⟩ := pull_at_iso hb q
  let u := inv q ≫ m
  have hu : u ≫ d = y := by rw [show u = inv q ≫ m from rfl, Category.assoc, hm,
    IsIso.inv_hom_id_assoc]
  have he : fibre_inclusion hb hu = i ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← ha, ← hc, h₁, ha]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, h₃, ← Category.assoc, h₂, Category.assoc]
      exact pullback.lift_snd _ _ _
  exact ⟨u, hu, lift_across_iso b i k _ _ (fibre_inclusion hb hu) h₁.symm hc he A hk x⟩

private theorem stalk_bijective [QuasiCompact f] [QuasiSeparated f] (hb : IsPullback b p f y)
    (D : BigEtaleSite.{0}) (h₀ : D.Contains pt) (hS : D.Contains S) (A : Ab₁)
    (h : FirstChange f y p b A hb) (s : GeometricPoint pt) :
    BijectiveAt _ _ _ (strictHenselizationBaseChangeMap_fst D h₀ hS y f s) A := by
  apply wrap_bijective
  unfold FirstChange at h
  exact (isIso_higherBaseChangeMapAb_app_iff_forall_bijective D h₀ hS hb.flip R(V,A) 1).mpr h s

variable (s : GeometricPoint pt)
local notation "s₀" => GeometricPoint.map s y
local notation "L(" D "," hS ")" => strictHenselizationToBase D S hS s₀
local notation "T(" D "," hS ")" => pullback f (L(D,hS))

/-- Lift a class at the given point to the strict henselization of the base. -/
theorem strict_class [QuasiCompact f] [QuasiSeparated f] (hb : IsPullback b p f y)
    (D : BigEtaleSite.{0}) (h₀ : D.Contains pt) (hS : D.Contains S) (A : Ab₁)
    (h : FirstChange f y p b A hb) (hq : IsIso (strictHenselizationToBase D (pt) h₀ s))
    (x : Sheaf.H.{2} R(W,A) 1) :
    ∃ (u : pt ⟶ strictHenselization D S hS s₀) (hu : u ≫ (L(D,hS)) = y)
      (v : Sheaf.H.{2} R(T(D,hS),A) 1), restrict_first (fibre_inclusion hb hu) v = x := by
  let q := strictHenselizationToBase D (pt) h₀ s
  have hk := stalk_bijective hb D h₀ hS A h s
  exact lift_square hb q (L(D,hS)) _ (strictHenselizationSquareMap_comp D h₀ hS y s)
    _ (strictHenselizationBaseChangeToSource D hS f (s.map y)) rfl (strictHenselizationBaseChangeMap_fst D h₀ hS y f s)
    (strictHenselizationBaseChangeMap_snd D h₀ hS y f s) A hk x

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
