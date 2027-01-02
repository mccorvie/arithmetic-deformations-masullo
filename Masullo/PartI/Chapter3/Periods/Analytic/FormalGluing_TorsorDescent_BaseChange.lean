module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Etale

/-!
# Algebra isomorphisms and base change for the étale torsor of an algebra

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The étale torsor of a finite
étale torsor algebra determines the algebra with its action, and the torsor of `A' ⊗[A] B` is the
pullback of the torsor of `B` along `Spec A' → Spec A`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open scoped TensorProduct
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section Isomorphism
variable {G : Type} [AddCommGroup G] [Finite G] {A B C : Type} [CommRing A] [CommRing B]
  [Algebra A B] [Algebra.Etale A B] [MulSemiringAction (Multiplicative G) B]
  [SMulCommClass (Multiplicative G) A B] [Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B]
  [CommRing C] [Algebra A C] [Algebra.Etale A C] [MulSemiringAction (Multiplicative G) C]
  [SMulCommClass (Multiplicative G) A C] [Algebra.IsFiniteEtaleTorsor (Multiplicative G) A C]

theorem sectionTorsor_act (m : coefficients G) (U : ((Spec (CommRingCat.of A)).Etale)ᵒᵖ)
    (s : (sectionSheaf A B).obj.obj U) :
    constAct (sectionTorsor G A B) U m s = ((sectionAction G A B).act m).app U s :=
  torsor_constAct _ _ _ U m s

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the étale torsors of two finite étale torsor
algebras are isomorphic, the algebras are isomorphic, compatibly with the actions of the group. -/
theorem exists_algEquiv
    (h : AbelianTorsor.IsIsomorphic (sectionTorsor G A B) (sectionTorsor G A C)) :
    ∃ e : C ≃ₐ[A] B, ∀ (g : Multiplicative G) (x : C), e (g • x) = g • e x := by
  obtain ⟨φ, hφ⟩ := h
  have hφ : IsIso φ.hom := hφ
  let Φ : (sectionSheaf A B).obj ⟶ (sectionSheaf A C).obj := φ.hom
  have hΦ (U) : Function.Bijective (Φ.app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mp (inferInstanceAs (IsIso (φ.hom.app U)))
  let i : (sectionSheaf A B).obj.obj (op (specEtale A B)) := ULift.up (𝟙 _)
  let ψ : specEtale A B ⟶ specEtale A C := (Φ.app _ i).down
  have nat {U : (Spec (CommRingCat.of A)).Etale} (s : U ⟶ specEtale A B) :
      Φ.app (op U) (ULift.up s) = ULift.up (s ≫ ψ) := by
    refine Eq.trans (congrArg (Φ.app (op U)) (ULift.ext ?_)) (Φ.naturality_apply s.op i)
    exact (Category.comp_id s).symm
  obtain ⟨⟨t⟩, ht⟩ := (hΦ (op (specEtale A C))).2 (ULift.up (𝟙 _))
  have h₁ : t ≫ ψ = 𝟙 _ := congrArg ULift.down ((nat t).symm.trans ht)
  have h₂ : ψ ≫ t = 𝟙 _ := by
    refine congrArg ULift.down ((hΦ (op (specEtale A B))).1 (a₁ := ULift.up (ψ ≫ t)) (a₂ := i) ?_)
    refine (nat _).trans (ULift.ext ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) h₁).trans (Category.comp_id ψ))
  obtain ⟨e, he⟩ := exists_specMap ψ
  obtain ⟨d, hd⟩ := exists_specMap t
  refine ⟨AlgEquiv.ofAlgHom e d (specMap_injective ?_) (specMap_injective ?_), fun g x ↦ ?_⟩
  · rw [specMap_comp, he, hd, specMap_id, h₂]
  · rw [specMap_comp, he, hd, specMap_id, h₁]
  · have h₃ : specMap (MulSemiringAction.toAlgHom A B g) ≫ ψ =
        ψ ≫ specMap (MulSemiringAction.toAlgHom A C g) := by
      let m : coefficients G := ULift.up g.toAdd
      have h₄ : constAct (sectionTorsor G A B) (op (specEtale A B)) m i =
          ULift.up (specMap (MulSemiringAction.toAlgHom A B g)) :=
        (sectionTorsor_act m _ i).trans (ULift.ext ((sectionAction_down G A B m _ i).trans
          (Category.id_comp (specMap (MulSemiringAction.toAlgHom A B g)))))
      refine congrArg ULift.down ((nat _).symm.trans ((congrArg (Φ.app _) h₄.symm).trans ?_))
      exact (φ.map_act _ _ _).trans (sectionTorsor_act m _ _)
    rw [← he, ← specMap_comp, ← specMap_comp] at h₃
    exact (DFunLike.congr_fun (specMap_injective h₃) x).symm

end Isomorphism

section BaseChange
variable (G : Type) [AddCommGroup G] [Finite G] (A A' B : Type) [CommRing A] [CommRing A']
  [Algebra A A'] [CommRing B] [Algebra A B] [Algebra.Etale A B]
  [MulSemiringAction (Multiplicative G) B] [SMulCommClass (Multiplicative G) A B]
  [Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B]
attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

/-- The morphism of spectra given by the structure map of an algebra. -/
local notation "base" => Spec.map (CommRingCat.ofHom (algebraMap A A'))

variable {A A' B} in
private theorem hom_ext {U : (Spec (CommRingCat.of A')).Etale}
    {s t : U ⟶ specEtale A' (A' ⊗[A] B)}
    (h : s.left ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom) =
      t.left ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom)) : s = t := by
  apply MorphismProperty.Over.Hom.ext
  refine (cancel_mono (pullbackSpecIso A A' B).inv).mp (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [pullbackSpecIso_inv_fst']
    exact (MorphismProperty.Over.w s).trans (MorphismProperty.Over.w t).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    rw [pullbackSpecIso_inv_snd]
    exact h

variable {A A' B} in
/-- The base change of a section of the spectrum of an algebra. -/
@[expose] def sectionBaseChange {U : (Spec (CommRingCat.of A)).Etale} (s : U ⟶ specEtale A B) :
    (smallEtaleBaseChange base).obj U ⟶ specEtale A' (A' ⊗[A] B) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.snd U.hom base) (pullback.fst U.hom base ≫ s.left)
      (pullback.condition.symm.trans ((congrArg (pullback.fst U.hom base ≫ ·)
        (MorphismProperty.Over.w s).symm).trans (Category.assoc _ _ _).symm)) ≫
      (pullbackSpecIso A A' B).hom)
    ((Category.assoc _ _ _).trans ((congrArg _ (pullbackSpecIso_hom_fst' A A' B)).trans
      (pullback.lift_fst _ _ _))) trivial

variable {A A' B} in
theorem sectionBaseChange_left {U : (Spec (CommRingCat.of A)).Etale} (s : U ⟶ specEtale A B) :
    (sectionBaseChange (A' := A') s).left ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom) =
      pullback.fst U.hom base ≫ s.left :=
  (Category.assoc _ _ _).trans ((congrArg _ (pullbackSpecIso_hom_snd A A' B)).trans
    (pullback.lift_snd _ _ _))

variable {G A A' B} in
private theorem sectionBaseChange_action {U : (Spec (CommRingCat.of A)).Etale}
    (g : Multiplicative G) (s : U ⟶ specEtale A B) :
    sectionBaseChange (A' := A') (s ≫ specMap (MulSemiringAction.toAlgHom A B g)) =
      sectionBaseChange (A' := A') s ≫
        specMap (MulSemiringAction.toAlgHom A' (A' ⊗[A] B) g) := by
  let ι : CommRingCat.of B ⟶ CommRingCat.of (A' ⊗[A] B) := CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom
  let γ : CommRingCat.of B ⟶ CommRingCat.of B :=
    CommRingCat.ofHom (MulSemiringAction.toAlgHom A B g).toRingHom
  let γ' : CommRingCat.of (A' ⊗[A] B) ⟶ CommRingCat.of (A' ⊗[A] B) :=
    CommRingCat.ofHom (MulSemiringAction.toAlgHom A' (A' ⊗[A] B) g).toRingHom
  have h : γ ≫ ι = ι ≫ γ' := CommRingCat.hom_ext (RingHom.ext fun x ↦
    (Algebra.TensorProduct.rightMulSemiringAction_smul_tmul g (1 : A') x).symm)
  have h' : Spec.map ι ≫ Spec.map γ = Spec.map γ' ≫ Spec.map ι :=
    (Spec.map_comp γ ι).symm.trans ((congrArg Spec.map h).trans (Spec.map_comp ι γ'))
  have hs : (sectionBaseChange (A' := A') s).left ≫ Spec.map ι =
      pullback.fst U.hom base ≫ s.left := sectionBaseChange_left s
  refine hom_ext ((sectionBaseChange_left _).trans ?_)
  exact (Category.assoc _ s.left (Spec.map γ)).symm.trans ((congrArg (· ≫ Spec.map γ) hs.symm).trans
    ((Category.assoc _ (Spec.map ι) (Spec.map γ)).trans ((congrArg _ h').trans
      (Category.assoc _ (Spec.map γ') (Spec.map ι)).symm)))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The étale torsor of the base
change of an algebra is the pullback of the étale torsor of the algebra. -/
@[expose] def sectionPullback :
    Pullback base (sectionTorsor G A B) (sectionTorsor G A' (A' ⊗[A] B)) where
  map :=
    { app U := ↾fun s : (sectionSheaf A B).obj.obj U ↦
        (ULift.up (sectionBaseChange s.down) : (sectionSheaf A' (A' ⊗[A] B)).obj.obj _)
      naturality U V f := by
        ext s
        refine ULift.ext (hom_ext ?_)
        refine (sectionBaseChange_left _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ (congrArg _ (sectionBaseChange_left _).symm)
        refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
        exact congrArg (· ≫ _) (pullback.lift_fst _ _ _).symm }
  equivariant U m s := by
    refine (congrArg (fun z : (sectionSheaf A B).obj.obj U ↦
      (ULift.up (sectionBaseChange z.down) : (sectionSheaf A' (A' ⊗[A] B)).obj.obj _))
      (sectionTorsor_act m U s)).trans (Eq.trans ?_ (sectionTorsor_act m _ _).symm)
    exact ULift.ext (sectionBaseChange_action (Multiplicative.ofAdd m.down) s.down)

end BaseChange

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
