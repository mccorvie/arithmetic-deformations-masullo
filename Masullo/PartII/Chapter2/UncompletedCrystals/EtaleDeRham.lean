module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Models
import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham_Imports

/-! # The I-crystalline case: the module with connection on `X_ét` and the de Rham comparison

Complete, Part II, Proposition II.2.2.1.1 (second assertion), pp. 160-161, equation
(II.2.2.1.2) `2:eq:fac-crystal-reduction`.

For an `I`-crystalline normalized base (`Prism.IsICrystalline`, i.e. `J_p ⊆ pA + I^s` for almost all
`p`, for each fixed `s`) and `X` smooth over `A₀ = A/I`, a finite locally free crystal `ℱ` on
`𝒫_fac(X/A)` induces a finite locally free module `𝒩` on `X` with an integrable pd
quasi-nilpotent connection `∇` over `A₀` (`EtaleMIC`), and
`RΓ(𝒫_fac(X/A), ℱ) ⊗^L_A A₀ ≃ RΓ(X_ét, (𝒩 ⊗ Ω^•_{X/A₀}, d_∇))`.

The module with connection is presented on the affine étale basis of `X`: a sheaf of modules with
finite cartesian restriction, an `A₀`-connection on each section module compatible with restriction
and, in every étale coordinate frame, commuting operators `θ_i` of which, for each section and `n`,
sufficiently high iterates lie in `n!` times the module (pd quasi-nilpotence). `Induces` ties
`(𝒩, ∇)` to the crystal `ℱ` itself, following p. 161: local lifts of the charts and the
degree-one identifications of the level-one rings with the sections of `X`, descent along the
presentations, evaluation on the trivial thickening (`q`), and the first-order part of the
stratification (`δ`, which takes the difference of the two positions to the ordinary differential
and kills squares of the diagonal ideal). `EtaleDR` is the twisted de Rham complex on the small
étale site, linear over `A₀`, with differential specified on the spanning monomials, and
`etaleDRSections` its hypercohomology.

The derived-category descent argument for the structure complex is in §II.2.3.2; §II.2.3.3 concerns
the change of topology before reduction and is not used here. For `ℱ = O_fac` the left hand side is
`siteCohomology` (`facCohomology_unit`), whose identification with `RΓ(X, Ω^•_{X/A₀})` is the one of
`fac_site_classical_identification`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

open scoped TensorProduct

/-! ### Descent along the finite presentations -/

section
open ADIV.AllOrders
section
private theorem fac_eval_surj (C : Chart f) (a : ℕ) :
    Function.Surjective (C.evaluation a) := by
  intro y
  obtain ⟨z, hz⟩ := C.generates y
  obtain ⟨w, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk G.I)
    Ideal.Quotient.mk_surjective z
  refine ⟨MvPolynomial.rename (fun v : C.V => ((0, v) : C.Variables a)) w, ?_⟩
  exact (MvPolynomial.eval₂Hom_rename ((chartScalars f C.U).comp (Ideal.Quotient.mk G.I))
    (fun v : C.V => ((0, v) : C.Variables a)) (fun i => i.2.val) w).trans
    ((MvPolynomial.eval₂Hom_map_hom _ _ _ _).symm.trans hz)

private theorem fac_map_poly {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D)
    (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) (x : MvPolynomial (C.Variables a.len) A) :
    (Chart.levelMap N k g θ h).hom (Ideal.Quotient.mk _
      (algebraMap _ (adams N (C.Variables a.len) k (C.kernel a.len)) x)) =
    Ideal.Quotient.mk _ (algebraMap _ (adams N (D.Variables b.len) k (D.kernel b.len))
      (MvPolynomial.rename (Chart.substitute g θ) x)) := by
  rw [Chart.levelMap_mk]
  apply congrArg (Ideal.Quotient.mk _)
  apply Subtype.ext
  rw [Normalized.adamsMap_val, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    Normalized.renameLocalization_algebraMap]

private theorem fac_level_one_natural [Smooth f] :
    ∃ e : ∀ (C : Chart f) (a : ℕ), C.Level N k a 1 ≃+* C.U.left.unop,
      (∀ C a x, e C a (Ideal.Quotient.mk _ (algebraMap _
          (adams N (C.Variables a) k (C.kernel a)) x)) = C.evaluation a x) ∧
      ∀ {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D) (θ : a ⟶ b) x,
        e D b.len ((Chart.levelMap N k g θ (le_refl 1)).hom x) = g.base.left.unop (e C a.len x) := by
  choose e he using fun (C : Chart f) (a : ℕ) => level_one N k C a
  refine ⟨e, he, fun {C D a b} g θ x => ?_⟩
  obtain ⟨p, hp⟩ := fac_eval_surj f C a.len (e C a.len x)
  have h : Ideal.Quotient.mk _ (algebraMap _ (adams N (C.Variables a.len) k (C.kernel a.len)) p) = x :=
    (e C a.len).injective ((he C a.len p).trans hp)
  rw [← h, fac_map_poly f N k, he, he, Chart.evaluation_substitute]
end

section
open ADIV.ChartDescent

private theorem fac_gen {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T)
    (L : ModuleCat.{u} S) : Function.Bijective (pullGen e.toRingHom L) := by
  let M := (ModuleCat.restrictScalars e.symm.toRingHom).obj L
  let g : L →ₛₗ[e.toRingHom] M :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => congrArg (fun z : S => z • x) (e.symm_apply_apply a).symm }
  constructor
  · intro x y h
    exact (pullLift_gen _ g x).symm.trans
      ((congrArg (pullLift _ g) h).trans (pullLift_gen _ g y))
  · intro y
    refine pull_induction e.toRingHom L (P := fun z => ∃ x, pullGen e.toRingHom L x = z)
      (fun b v => ?_) (fun a b ha hb => ?_) y
    · obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a • v, map_smulₛₗ (pullGen e.toRingHom L) a v⟩
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨z, rfl⟩ := hb
      exact ⟨x+z, map_add _ _ _⟩

private def fac_q {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T)
    {L : ModuleCat.{u} S} {M : ModuleCat.{u} T} (i : Pull e.toRingHom L ≅ M) :
    L ≃+ M :=
  (AddEquiv.ofBijective (pullGen e.toRingHom L).toAddMonoidHom
    (fac_gen e L)).trans i.toLinearEquiv.toAddEquiv

private theorem fac_q_smul {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T)
    {L : ModuleCat.{u} S} {M : ModuleCat.{u} T} (i : Pull e.toRingHom L ≅ M)
    (a : S) (x : L) : fac_q e i (a • x) = e a • fac_q e i x :=
  (congrArg i.hom (map_smulₛₗ (pullGen e.toRingHom L) a x)).trans (i.hom.hom.map_smul _ _)

private theorem fac_base [Smooth f] (U : X.AffineEtale) :
    ∃ V : Finset U.left.unop, Function.Surjective
      (MvPolynomial.eval₂Hom (chartScalars f U) (Subtype.val : V → U.left.unop)) := by
  obtain ⟨C, rfl⟩ := exists_chart (f := f) U
  exact ⟨C.V, C.generates⟩

private def fac_baseChart [Smooth f] (U : X.AffineEtale) : Chart f :=
  ⟨U, (fac_base f U).choose, (fac_base f U).choose_spec⟩

private def fac_baseIndex [Smooth f] (U : X.AffineEtale) : (Σ V : Chart f, U ⟶ V.U) :=
  ⟨fac_baseChart f U, 𝟙 U⟩

private def fac_enlarge [Smooth f] {U : X.AffineEtale} (i : (Σ V : Chart f, U ⟶ V.U)) : Chart f := by
  classical
  let B := fac_baseChart f U
  let V := B.V ∪ i.1.V.image i.2.left.unop
  have h : B.V ⊆ V := Finset.subset_union_left
  refine ⟨U, V, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := B.generates y
  exact ⟨MvPolynomial.rename (fun j : B.V => (⟨j.val, h j.property⟩ : V)) x,
    MvPolynomial.eval₂Hom_rename _ _ _ _⟩

section
variable (R₀ : ((Chart f × ℕ+ᵒᵈ)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u})
variable (e : (C : Chart f) → R₀.obj (op (op ((C, OrderDual.toDual (1 : ℕ+))))) ≃+* C.U.left.unop)

private def fac_point (U : X.AffineEtale) (i : (Σ V : Chart f, U ⟶ V.U)) : ADIV.ChartDescent.Point R₀ U.left.unop :=
  ⟨op (op ((i.1, OrderDual.toDual (1 : ℕ+)))), i.2.left.unop.hom.comp (e i.1).toRingHom⟩

private def fac_arrow {C D : Chart f} (g : C ⟶ D) :
    ((C, OrderDual.toDual (1 : ℕ+)) : Chart f × ℕ+ᵒᵈ) ⟶ (D, OrderDual.toDual (1 : ℕ+)) := (g, 𝟙 _)

private def fac_step (he : (∀ {C D : Chart f} (g : C ⟶ D) x,
    e D (R₀.map (fac_arrow f g).op.op x) = g.base.left.unop (e C x))) {U : X.AffineEtale} (i j : (Σ V : Chart f, U ⟶ V.U)) (g : i.1 ⟶ j.1)
    (h : ∀ x, j.2.left.unop (g.base.left.unop x) = i.2.left.unop x) :
    Step (fac_point f R₀ e U i) (fac_point f R₀ e U j) where
  p := (fac_arrow f g).op.op
  comm := RingHom.ext fun x => (congrArg j.2.left.unop (he g x)).trans (h (e i.1 x))

private def fac_join [Smooth f] (he : (∀ {C D : Chart f} (g : C ⟶ D) x,
    e D (R₀.map (fac_arrow f g).op.op x) = g.base.left.unop (e C x))) (U : X.AffineEtale) (i : (Σ V : Chart f, U ⟶ V.U)) :
    ADIV.ChartDescent.Join (fac_point f R₀ e U) (fac_baseIndex f U) i := by
  classical
  let b := fac_baseIndex f U
  let j : (Σ V : Chart f, U ⟶ V.U) := ⟨fac_enlarge f i, 𝟙 U⟩
  let g : i.1 ⟶ j.1 := ⟨i.2, fun v hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
  let l : b.1 ⟶ j.1 := ⟨𝟙 U, fun _ hv => Finset.mem_union_left _ hv⟩
  exact ⟨i, b, j, fac_step f R₀ e he i i (𝟙 _) (fun _ => rfl),
    fac_step f R₀ e he b b (𝟙 _) (fun _ => rfl),
    fac_step f R₀ e he i j g (fun _ => rfl), fac_step f R₀ e he b j l (fun _ => rfl)⟩

private theorem fac_rel (he : (∀ {C D : Chart f} (g : C ⟶ D) x,
    e D (R₀.map (fac_arrow f g).op.op x) = g.base.left.unop (e C x))) {U : X.AffineEtale} {i j : (Σ V : Chart f, U ⟶ V.U)}
    (p : Step (fac_point f R₀ e U i) (fac_point f R₀ e U j)) (x : i.1.U.left.unop) :
    j.2.left.unop (p.p.unop.unop.1.base.left.unop x) = i.2.left.unop x := by
  obtain ⟨a, rfl⟩ := (e i.1).surjective x
  have h : (fac_arrow f p.p.unop.unop.1).op.op = p.p := by
    apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext rfl (Subsingleton.elim _ _)
  have hv := RingHom.congr_fun p.comm a
  rw [← h] at hv
  exact (congrArg j.2.left.unop (he p.p.unop.unop.1 a).symm).trans hv

private theorem fac_fibres [Smooth f] (he : (∀ {C D : Chart f} (g : C ⟶ D) x,
    e D (R₀.map (fac_arrow f g).op.op x) = g.base.left.unop (e C x))) (U : X.AffineEtale)
    {M : PresheafOfModulesOfCommRing.{u} R₀} (hM : ADIV.FiniteCartesian R₀ M) :
    Nonempty (Fibre M (fac_point f R₀ e U)) := by
  classical
  apply contracted hM (fac_join f R₀ e he U)
  intro i j p
  let b := fac_baseIndex f U
  let i' : (Σ V : Chart f, U ⟶ V.U) := ⟨fac_enlarge f i, 𝟙 U⟩
  let j' : (Σ V : Chart f, U ⟶ V.U) := ⟨fac_enlarge f j, 𝟙 U⟩
  have hp := fac_rel f R₀ e he p
  let g : i'.1 ⟶ j'.1 := ⟨𝟙 U, by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, p.p.unop.unop.1.labels x hx, hp x⟩)⟩
  let r := fac_step f R₀ e he b b (𝟙 _) (fun _ => rfl)
  let s := fac_step f R₀ e he i' j' g (fun _ => rfl)
  refine ⟨p, r, s, ?_, ?_, ?_, ?_⟩
  · exact (Category.id_comp p.p).trans (Category.comp_id p.p).symm
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    refine Prod.ext (Chart.Hom.ext ?_) (Subsingleton.elim _ _)
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Quiver.Hom.unop_inj
    exact CommRingCat.hom_ext (RingHom.ext fun x => (hp x).symm)
  · apply Quiver.Hom.unop_inj
    apply Quiver.Hom.unop_inj
    exact Prod.ext (Chart.Hom.ext rfl) (Subsingleton.elim _ _)
  · exact (Category.id_comp r.p).symm

private def fac_charts [Smooth f] (he : (∀ {C D : Chart f} (g : C ⟶ D) x,
    e D (R₀.map (fac_arrow f g).op.op x) = g.base.left.unop (e C x))) :
    Charts R₀ (affineEtaleRings X) (fun Y => (Σ V : Chart f, Y.unop ⟶ V.U)) where
  pt Y := fac_point f R₀ e Y.unop
  base Y := fac_baseIndex f Y.unop
  linked Y := joined (fac_join f R₀ e he Y.unop)
  push q i := ⟨⟨i.1, q.unop ≫ i.2⟩, rfl⟩

private theorem fac_descend_module [Smooth f] (he : (∀ {C D : Chart f} (g : C ⟶ D) x,
    e D (R₀.map (fac_arrow f g).op.op x) = g.base.left.unop (e C x)))
    (P : PresheafOfModulesOfCommRing.{u} R₀) (hP : ADIV.FiniteCartesian R₀ P) :
    ∃ M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X),
      Presheaf.IsSheaf (Scheme.AffineEtale.topology X) M.presheaf ∧
      ADIV.FiniteCartesian (affineEtaleRings X) M ∧
      ∃ q : ∀ C : Chart f, P.obj (op (op ((C, OrderDual.toDual (1 : ℕ+))))) ≃+ fiber M C.U,
        (∀ (C : Chart f) (a : R₀.obj (op (op ((C, OrderDual.toDual (1 : ℕ+)))))) x, q C (a • x) = e C a • q C x) ∧
        ∀ {C D : Chart f} (g : C ⟶ D) x,
          q D (P.map (fac_arrow f g).op.op x) = M.map g.base.op (q C x) := by
  let H := fac_charts f R₀ e he
  obtain ⟨M, hc, ⟨t⟩⟩ := descend H hP (fun U => fac_fibres f R₀ e he U.unop hP)
  let i (C : Chart f) : (Σ V : Chart f, C.U ⟶ V.U) := ⟨C, 𝟙 C.U⟩
  let a (C : Chart f) : Pull (e C).toRingHom (P.obj (op (op ((C, OrderDual.toDual (1 : ℕ+)))))) ≅ fiber M C.U :=
    t.e (op C.U) (i C)
  refine ⟨M, ?_, hc, fun C => fac_q (e C) (a C), fun C => fac_q_smul (e C) (a C), ?_⟩
  · apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
    rw [isSheaf_iff_isSheaf_of_type]
    exact fun _ S hS => ADIV.projective_sheafFor M hc S (affineEtaleRings_isSheaf X S hS)
  · intro C D g x
    let p : Step ((H.pt (op C.U) (i C)).post ((affineEtaleRings X).map g.base.op).hom)
        (H.pt (op D.U) (i D)) :=
      ⟨(fac_arrow f g).op.op, RingHom.ext (he g)⟩
    exact (t.compat g.base.op (i C) (i D) p x).symm

end

private theorem fac_system [Smooth f]
    (O : (((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u})
    (e : ∀ C : Chart f, degRing O ((C, OrderDual.toDual (1 : ℕ+))) 0 ≃+* C.U.left.unop) (he : (∀ {C D : Chart f} (g : C ⟶ D) x,
    e D (degMap O (fac_arrow f g) (𝟙 (SimplexCategory.mk 0)) x) = g.base.left.unop (e C x))) (Y : (IsConnectionSystem O).FullSubcategory) :
    ∃ M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X),
      Presheaf.IsSheaf (Scheme.AffineEtale.topology X) M.presheaf ∧
      ADIV.FiniteCartesian (affineEtaleRings X) M ∧
      ∃ q : ∀ C : Chart f, Y.obj.system.value ((C, OrderDual.toDual (1 : ℕ+))) ≃+ fiber M C.U,
        (∀ C a x, q C (a • x) = e C a • q C x) ∧
        ∀ {C D : Chart f} (g : C ⟶ D) x,
          q D (Y.obj.system.trans (fac_arrow f g) x) = M.map g.base.op (q C x) := by
  exact fac_descend_module f ((zeroIndex (Chart f × ℕ+ᵒᵈ)).op ⋙ O) e (fun {_ _} g x => he g x)
    Y.obj.system Y.property

end
/-! ### First-order evaluation on the two positions -/

section
open Crystalline
open scoped Pointwise

private theorem fac_level_to_test [Smooth f] (C : Chart f) (a : ℕ) (r : ℕ+)
    (T : DividedPowerRing.{u})
    (b : MvPolynomial (C.Variables a) (A ⧸ G.I) →+* T)
    (hb : RingHom.ker (MvPolynomial.eval₂Hom (chartScalars f C.U)
        (fun v : C.Variables a => v.2.val)) ≤ T.ideal.comap b)
    (hr : T.dividedPowers.pdFiltration r.val = ⊥) :
    ∃ φ : C.Level N k a r →+* T,
      ∀ x : MvPolynomial (C.Variables a) A,
        φ (Ideal.Quotient.mk _ (algebraMap _
          (adams N (C.Variables a) k (C.kernel a)) x)) =
          b (MvPolynomial.map (Ideal.Quotient.mk G.I) x) := by
  let := (chartScalars f C.U).toAlgebra
  let P := Masullo.ADIV.CompletionBridge.coefficientPresentation f (C, SimplexCategory.mk a)
  obtain ⟨ρ⟩ := Masullo.ADIV.AllOrders.Presentation.exists_reduction P N k
  obtain ⟨e, he, hd⟩ := envelopeHom_exists P.pdEnvelope T b
    (Ideal.map_le_iff_le_comap.mpr hb) (isDPMorphism_botDPRing T _)
  have hzero : (pdSystem T.dividedPowers).level r.val = ⊥ := by
    change (r.val.factorial : T) • T.dividedPowers.pdFiltration r.val = ⊥
    rw [hr, Submodule.smul_bot']
  have hfil : P.pdLevels.level r.val ≤ RingHom.ker e := by
    intro z hz
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp (hzero ▸ pd_le hd r.val hz))
  have hl : N.factorialLevel k (C.ideal_le_kernel a) r ≤ RingHom.ker (e.comp ρ.hom) := by
    have h := Ideal.map_le_iff_le_comap.mp ((ρ.uniform_upper r).trans hfil)
    rw [P.weighted_eq_factorialLevel N k r] at h
    exact h
  refine ⟨Ideal.Quotient.lift _ (e.comp ρ.hom) (fun z hz => hl hz), fun x => ?_⟩
  exact (congrArg e (ρ.base x)).trans (RingHom.congr_fun he _)
section
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
private local instance fac_omegaOp : Module Rᵐᵒᵖ (KaehlerDifferential S R) :=
  Module.oppositeOfCommSemiring R _
private local instance fac_omegaCentral : IsCentralScalar R (KaehlerDifferential S R) :=
  Module.isCentralScalar_oppositeOfCommSemiring R _

private theorem fac_first_order [Smooth f] (C : Chart f) :
    letI := (chartScalars f C.U).toAlgebra
    let R := C.U.left.unop
    let Ω := KaehlerDifferential (A ⧸ G.I) R
    ∃ φ : C.Level N k 1 2 →+* TrivSqZeroExt R Ω,
      ∀ x : MvPolynomial (C.Variables 1) A,
        φ (Ideal.Quotient.mk _ (algebraMap _
          (adams N (C.Variables 1) k (C.kernel 1)) x)) =
        MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom R Ω).comp (chartScalars f C.U))
          (fun i : C.Variables 1 => if i.1 = 0 then TrivSqZeroExt.inl i.2.val else
            TrivSqZeroExt.inl i.2.val + TrivSqZeroExt.inr
              (KaehlerDifferential.D (A ⧸ G.I) R i.2.val)) (MvPolynomial.map (Ideal.Quotient.mk G.I) x) := by
  classical
  let := (chartScalars f C.U).toAlgebra
  intro R Ω
  let J := TrivSqZeroExt.kerIdeal R Ω
  have hJ : J ^ 2 = 0 := (TrivSqZeroExt.kerIdeal_sq R Ω).trans Ideal.zero_eq_bot.symm
  let T := DividedPowerRing.of (TrivSqZeroExt R Ω) J (DividedPowers.OfSquareZero.dividedPowers hJ)
  let b := MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom R Ω).comp (chartScalars f C.U))
    (fun i : C.Variables 1 => if i.1 = 0 then TrivSqZeroExt.inl i.2.val else
      TrivSqZeroExt.inl i.2.val + TrivSqZeroExt.inr (KaehlerDifferential.D (A ⧸ G.I) R i.2.val))
  let e := (TrivSqZeroExt.fstHom R R Ω).toRingHom
  let ev := MvPolynomial.eval₂Hom (chartScalars f C.U) (fun i : C.Variables 1 => i.2.val)
  have he : e.comp b = ev := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [e, b, ev, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl]
    · intro i
      simp only [e, b, ev, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, TrivSqZeroExt.fstHom_apply]
      split <;> simp only [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero]
  exact fac_level_to_test f N k C 1 2 T b (fun x hx =>
    RingHom.mem_ker.mpr ((RingHom.congr_fun he x).trans (RingHom.mem_ker.mp hx)))
    (DividedPowers.OfSquareZero.pdFiltration_eq_bot hJ le_rfl)
end
end

section
attribute [local instance] fac_omegaOp fac_omegaCentral
open TrivSqZeroExt

private def fac_poly (C : Chart f) (a : ℕ) (r : ℕ+) :
    MvPolynomial (C.Variables a) A →+* C.Level N k a r :=
  (Ideal.Quotient.mk (N.factorialLevel k (C.ideal_le_kernel a) r)).comp
    (algebraMap _ (adams N (C.Variables a) k (C.kernel a)))

private theorem fac_subst (C : Chart f) {a b : ℕ} (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    {r s : ℕ+} (h : s ≤ r) (x : MvPolynomial (C.Variables a) A) :
    (Chart.levelMap N k (𝟙 C) θ h).hom (fac_poly f N k C a r x) =
    fac_poly f N k C b s (MvPolynomial.rename (Chart.substitute (𝟙 C) θ) x) :=
  fac_map_poly f N k (𝟙 C) θ h x

private theorem fac_int (a : A) (ha : a ∈ N.denoms) :
    ∃ z : ℤ, z ≠ 0 ∧ Ideal.Quotient.mk G.I a = z := by
  induction ha using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨z, hz, rfl⟩ | ⟨n, hn, rfl⟩
    · exact ⟨z, hz, map_intCast _ _⟩
    · refine ⟨_, ?_, N.residue_cyclotomic n hn⟩
      intro h
      have := (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℤ) (n := n) (by omega) (μ := 1)).mp h
      exact absurd (this.eq_orderOf.trans orderOf_one) (by omega)
  | one => exact ⟨1, one_ne_zero, by rw [map_one, Int.cast_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨z, hz, h⟩ := hx
    obtain ⟨w, hw, h'⟩ := hy
    exact ⟨z*w, mul_ne_zero hz hw, by rw [map_mul, h, h', Int.cast_mul]⟩

private theorem fac_ext (C : Chart f) (a : ℕ) (r : ℕ+) {T : Type u} [CommRing T]
    (φ ψ : C.Level N k a r →+* T) (j : (A ⧸ G.I) →+* T)
    (hr : ∀ z : ℤ, z ≠ 0 → IsLeftRegular (z : T))
    (hc : ∀ x, φ (fac_poly f N k C a r (MvPolynomial.C x)) = j (Ideal.Quotient.mk _ x))
    (hd : ∀ x, ψ (fac_poly f N k C a r (MvPolynomial.C x)) = j (Ideal.Quotient.mk _ x))
    (hx : ∀ i, φ (fac_poly f N k C a r (MvPolynomial.X i)) =
      ψ (fac_poly f N k C a r (MvPolynomial.X i))) : φ = ψ := by
  let p := fac_poly f N k C a r
  have he : φ.comp p = ψ.comp p :=
    MvPolynomial.ringHom_ext (fun x => (hc x).trans (hd x).symm) hx
  let P := MvPolynomial (C.Variables a) A
  let B := adams N (C.Variables a) k (C.kernel a)
  let q : B →+* C.Level N k a r := Ideal.Quotient.mk (N.factorialLevel k (C.ideal_le_kernel a) r)
  apply RingHom.ext
  intro t
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid P N.denoms)
    (x : Localization (Algebra.algebraMapSubmonoid P N.denoms))
  have hs : x * algebraMap P B s.val = algebraMap P B b := Subtype.ext hb
  obtain ⟨c, hc', hcs⟩ := s.property
  obtain ⟨z, hz, hcz⟩ := fac_int N c hc'
  have hq : q x * p (MvPolynomial.C c) = p b := by
    rw [← hcs] at hs
    exact (map_mul q x (algebraMap P B (algebraMap A P c))).symm.trans (congrArg q hs)
  have hφ : φ (p (MvPolynomial.C c)) = z :=
    (hc c).trans ((congrArg j hcz).trans (map_intCast _ _))
  have hψ : ψ (p (MvPolynomial.C c)) = z :=
    (hd c).trans ((congrArg j hcz).trans (map_intCast _ _))
  apply hr z hz
  calc
    (z : T) * φ (q x) = φ (p b) := by rw [← hφ, mul_comm, ← map_mul, hq]
    _ = ψ (p b) := RingHom.congr_fun he b
    _ = (z : T) * ψ (q x) := by rw [← hψ, mul_comm, ← map_mul, hq]

private theorem fac_regular {R : Type u} [CommRing R] [Module.Flat ℤ R] (z : ℤ)
    (hz : z ≠ 0) : IsLeftRegular (z : R) := by
  have h := Module.Flat.isSMulRegular_of_isRegular (M := R) (IsRegular.of_ne_zero hz)
  intro x y hxy
  exact h (by simpa only [zsmul_eq_mul] using hxy)

section
variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
local notation "Ω" => KaehlerDifferential S R
local notation "J" => TrivSqZeroExt R Ω

private theorem fac_jet_regular [Algebra.Smooth S R] [Module.Flat ℤ R]
    (z : ℤ) (hz : z ≠ 0) : IsLeftRegular (z : J) := by
  have : Module.Flat R Ω := Module.Flat.of_projective
  have : Module.Flat ℤ Ω := Module.Flat.trans ℤ R _
  have h := Module.Flat.isSMulRegular_of_isRegular (M := Ω) (IsRegular.of_ne_zero hz)
  intro x y hxy
  have he : z • x = z • y := by simpa only [zsmul_eq_mul] using hxy
  exact TrivSqZeroExt.ext
    (Module.Flat.isSMulRegular_of_isRegular (M := R) (IsRegular.of_ne_zero hz) (congrArg fst he))
    (h (congrArg snd he))

private def fac_graph (d : Derivation S R Ω) : R →+* J where
  toFun x := ⟨x, d x⟩
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_one' := TrivSqZeroExt.ext rfl (Derivation.map_one_eq_zero _)
  map_add' _ _ := TrivSqZeroExt.ext rfl (map_add _ _ _)
  map_mul' _ _ := TrivSqZeroExt.ext rfl (Derivation.leibniz _ _ _)

private theorem fac_graph_scalar (d : Derivation S R Ω) (s : S) :
    fac_graph d (algebraMap S R s) = inl (algebraMap S R s) :=
  TrivSqZeroExt.ext rfl (Derivation.map_algebraMap d s)
end

private theorem fac_eval (C : Chart f) (e : C.Level N k 0 1 ≃+* C.U.left.unop)
    (he : ∀ x, e (fac_poly f N k C 0 1 x) = C.evaluation 0 x)
    (x : MvPolynomial (C.Variables 0) A) :
    e ((Chart.levelMap N k (𝟙 C) (𝟙 (SimplexCategory.mk 0)) (show 1 ≤ (2 : ℕ+) from one_le)).hom
      (fac_poly f N k C 0 2 x)) = C.evaluation 0 x := by
  rw [fac_subst, he, Chart.evaluation_substitute]
  rfl

local notation "S₀" => A ⧸ G.I

private def fac_test (C : Chart f) (s : ℕ+) :
    letI := (chartScalars f C.U).toAlgebra
    (diagIdeal (levelRings f N k) (C, OrderDual.toDual (s : ℕ+)) →+
      KaehlerDifferential S₀ C.U.left.unop) → Prop :=
  letI := (chartScalars f C.U).toAlgebra
  let R := C.U.left.unop
  let Ω := KaehlerDifferential S₀ R
  fun δ => ∃ φ : C.Level N k 1 s →+* TrivSqZeroExt R Ω,
    (∀ x : A, φ (fac_poly f N k C 1 s (MvPolynomial.C x)) =
      inl (chartScalars f C.U (Ideal.Quotient.mk G.I x))) ∧
    (∀ i : C.Variables 1, φ (fac_poly f N k C 1 s (MvPolynomial.X i)) =
      if i.1 = 0 then inl i.2.val else inl i.2.val + inr (KaehlerDifferential.D S₀ R i.2.val)) ∧
    (∀ u : diagIdeal (levelRings f N k) (C, OrderDual.toDual (s : ℕ+)), (φ u.val).fst = 0) ∧
    ∀ u, δ u = (φ u.val).snd

section
variable {S R T : Type u} [CommRing S] [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]

private def fac_jetMap (g : R →+* T)
    (l : KaehlerDifferential S R →ₛₗ[g] KaehlerDifferential S T) :
    TrivSqZeroExt R (KaehlerDifferential S R) →+* TrivSqZeroExt T (KaehlerDifferential S T) where
  toFun z := ⟨g z.fst, l z.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero g) (map_zero l)
  map_one' := TrivSqZeroExt.ext (map_one g) (map_zero l)
  map_add' x y := TrivSqZeroExt.ext (map_add g _ _) (map_add l _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul g _ _) (by
    exact (map_add l (x.fst • y.snd) (y.fst • x.snd)).trans
      (congrArg₂ (· + ·) (map_smulₛₗ l _ _) (map_smulₛₗ l _ _)))

private theorem fac_map_inl (g : R →+* T)
    (l : KaehlerDifferential S R →ₛₗ[g] KaehlerDifferential S T) (x : R) :
    fac_jetMap g l (inl x) = inl (g x) :=
  TrivSqZeroExt.ext rfl (map_zero l)

private theorem fac_map_inr (g : R →+* T)
    (l : KaehlerDifferential S R →ₛₗ[g] KaehlerDifferential S T) (x : KaehlerDifferential S R) :
    fac_jetMap g l (inr x) = inr (l x) :=
  TrivSqZeroExt.ext (map_zero g) rfl
end

private def fac_forms {U V : X.AffineEtale} (g : V ⟶ U) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    KaehlerDifferential S₀ U.left.unop →ₛₗ[g.left.unop.hom] KaehlerDifferential S₀ V.left.unop :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f V).toAlgebra
  letI := g.left.unop.hom.toAlgebra
  letI : IsScalarTower S₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  let l := KaehlerDifferential.map S₀ S₀ U.left.unop V.left.unop
  { toFun := l
    map_add' := l.map_add
    map_smul' := fun a x => (l.map_smul a x).trans (algebraMap_smul V.left.unop a (l x)).symm }

private theorem fac_forms_D {U V : X.AffineEtale} (g : V ⟶ U) (x : U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    fac_forms f g (KaehlerDifferential.D S₀ U.left.unop x) =
      KaehlerDifferential.D S₀ V.left.unop (g.left.unop x) := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  let := g.left.unop.hom.toAlgebra
  have : IsScalarTower S₀ U.left.unop V.left.unop :=
    IsScalarTower.of_algebraMap_eq fun a => (RingHom.congr_fun (chartScalars_comp f g) a).symm
  exact KaehlerDifferential.map_D S₀ S₀ U.left.unop V.left.unop x

private theorem fac_delta_natural [Smooth f] {C D : Chart f} (g : C ⟶ D) :
    letI := (chartScalars f C.U).toAlgebra
    letI := (chartScalars f D.U).toAlgebra
    let O := levelRings f N k
    let a : ((C, OrderDual.toDual (2 : ℕ+)) : Chart f × ℕ+ᵒᵈ) ⟶
      (D, OrderDual.toDual (2 : ℕ+)) := (g, 𝟙 _)
    ∀ {δ δ'}, fac_test f N k C 2 δ → fac_test f N k D 2 δ' →
      ∀ u, fac_forms f g.base (δ u) =
        δ' ⟨degMap O a (𝟙 (SimplexCategory.mk 1)) u, diagIdeal_le O a u.property⟩ := by
  let := (chartScalars f C.U).toAlgebra
  let := (chartScalars f D.U).toAlgebra
  intro O a δ δ' h h' u
  obtain ⟨φ, hc, hx, _, hu⟩ := h
  obtain ⟨ψ, hd, hy, _, hv⟩ := h'
  let R := D.U.left.unop
  have : Algebra.Smooth S₀ R :=
    (Masullo.ADIV.CompletionBridge.coefficientPresentation f (D, SimplexCategory.mk 0)).smooth
  have : Module.Flat ℤ S₀ := N.flat
  have : Module.Flat ℤ R := Module.Flat.trans ℤ S₀ R
  let m := fac_jetMap g.base.left.unop.hom (fac_forms f g.base)
  let θ := 𝟙 (SimplexCategory.mk 1)
  let p := (Chart.levelMap N k g θ (le_refl (2 : ℕ+))).hom.toRingHom
  have hp (x) : p (fac_poly f N k C 1 2 x) =
      fac_poly f N k D 1 2 (MvPolynomial.rename (Chart.substitute g θ) x) :=
    fac_map_poly f N k g θ (le_refl (2 : ℕ+)) x
  have he : m.comp φ = ψ.comp p := by
    refine fac_ext f N k C 1 2 _ _ ((inlHom R (KaehlerDifferential S₀ R)).comp
      (chartScalars f D.U)) (fac_jet_regular (S := S₀) (R := R)) ?_ ?_ ?_
    · intro x
      rw [RingHom.comp_apply, hc]
      exact (fac_map_inl _ (fac_forms f g.base) _).trans
        (congrArg inl (RingHom.congr_fun (chartScalars_comp f g.base) _))
    · intro x
      rw [RingHom.comp_apply, hp, MvPolynomial.rename_C, hd]
      rfl
    · intro i
      rw [RingHom.comp_apply, hx, RingHom.comp_apply, hp, MvPolynomial.rename_X, hy]
      by_cases hi : i.1 = 0
      · rw [ite_eq_left hi, ite_eq_left (show (Chart.substitute g θ i).1 = 0 from hi)]
        exact fac_map_inl g.base.left.unop.hom (fac_forms f g.base) i.2.val
      · rw [ite_eq_right hi, ite_eq_right (show (Chart.substitute g θ i).1 ≠ 0 from hi), map_add]
        exact congrArg₂ (· + ·) (fac_map_inl g.base.left.unop.hom (fac_forms f g.base) i.2.val)
          ((fac_map_inr g.base.left.unop.hom (fac_forms f g.base) (KaehlerDifferential.D S₀ C.U.left.unop i.2.val)).trans (congrArg inr (fac_forms_D f g.base _)))
  rw [hu, hv]
  exact congrArg snd (RingHom.congr_fun he u.val)

private theorem fac_all [Smooth f] (C : Chart f)
    (b : C.Level N k 0 2 →+* C.U.left.unop)
    (hb : ∀ x, b (fac_poly f N k C 0 2 x) = C.evaluation 0 x) :
    letI := (chartScalars f C.U).toAlgebra
    let R := C.U.left.unop
    let Ω := KaehlerDifferential S₀ R
    let c := (C, OrderDual.toDual (2 : ℕ+))
    let O := levelRings f N k
    ∃ φ : C.Level N k 1 2 →+* TrivSqZeroExt R Ω,
      (∀ x : A, φ (fac_poly f N k C 1 2 (MvPolynomial.C x)) =
        inl (chartScalars f C.U (Ideal.Quotient.mk G.I x))) ∧
      (∀ i : C.Variables 1, φ (fac_poly f N k C 1 2 (MvPolynomial.X i)) =
        if i.1 = 0 then inl i.2.val else inl i.2.val + inr (KaehlerDifferential.D S₀ R i.2.val)) ∧
      (∀ y, (φ y).fst = b (degenMap O c y)) ∧
      (∀ x, (φ (posMap O c 1 0 x)).snd = 0) ∧
      ∀ x, (φ (posMap O c 1 1 x)).snd = KaehlerDifferential.D S₀ R (b x) := by
  let := (chartScalars f C.U).toAlgebra
  intro R Ω c O
  have hs : Algebra.Smooth S₀ R :=
    (Masullo.ADIV.CompletionBridge.coefficientPresentation f (C, SimplexCategory.mk 0)).smooth
  have : Module.Flat ℤ S₀ := N.flat
  have : Module.Flat ℤ R := Module.Flat.trans ℤ S₀ R
  obtain ⟨φ, hφ⟩ := fac_first_order f N k C
  let j := (inlHom R Ω).comp (chartScalars f C.U)
  have hc (x : A) : φ (fac_poly f N k C 1 2 (MvPolynomial.C x)) =
      j (Ideal.Quotient.mk G.I x) := by
    exact (hφ _).trans (by rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C])
  have hx (i : C.Variables 1) : φ (fac_poly f N k C 1 2 (MvPolynomial.X i)) =
      if i.1 = 0 then inl i.2.val else inl i.2.val + inr (KaehlerDifferential.D S₀ R i.2.val) := by
    exact (hφ _).trans (by rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X'])
  have hf : ((fstHom R R Ω).toRingHom.comp φ) = b.comp (degenMap O c) := by
    let θ := SimplexCategory.σ (n := 0) 0
    let s := (Chart.levelMap N k (𝟙 C) θ (le_refl (2 : ℕ+))).hom.toRingHom
    have hbs (x) : b (s (fac_poly f N k C 1 2 x)) = C.evaluation 1 x :=
      (congrArg b (fac_subst f N k C θ (le_refl (2 : ℕ+)) x)).trans
        ((hb _).trans (Chart.evaluation_substitute (𝟙 C) θ x))
    refine fac_ext f N k C 1 2 _ (b.comp s) (chartScalars f C.U) fac_regular ?_ ?_ ?_
    · intro x
      rw [RingHom.comp_apply, hc]
      rfl
    · intro x
      rw [RingHom.comp_apply, hbs, Chart.evaluation, MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, hbs, hx, Chart.evaluation,
        MvPolynomial.eval₂Hom_X']
      split
      · rfl
      · exact (fst_add _ _).trans (add_zero _)
  have hp (i : Fin 2) (d : Derivation S₀ R Ω)
      (hi : ∀ v : C.V, (if i = 0 then inl v.val else
        inl v.val + inr (KaehlerDifferential.D S₀ R v.val)) = fac_graph d v.val) :
      φ.comp (posMap O c 1 i) = (fac_graph d).comp b := by
    let θ := SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) i
    let p := (Chart.levelMap N k (𝟙 C) θ (le_refl (2 : ℕ+))).hom.toRingHom
    have hp' (x) : p (fac_poly f N k C 0 2 x) =
        fac_poly f N k C 1 2 (MvPolynomial.rename (Chart.substitute (𝟙 C) θ) x) :=
      fac_subst f N k C θ (le_refl (2 : ℕ+)) x
    refine fac_ext f N k C 0 2 (φ.comp p) _ j (fac_jet_regular (S := S₀) (R := R)) ?_ ?_ ?_
    · intro x
      rw [RingHom.comp_apply, hp', MvPolynomial.rename_C, hc]
    · intro x
      rw [RingHom.comp_apply, hb, Chart.evaluation, MvPolynomial.eval₂Hom_C]
      exact fac_graph_scalar d (Ideal.Quotient.mk G.I x)
    · intro v
      rw [RingHom.comp_apply, hp', MvPolynomial.rename_X, hx, RingHom.comp_apply,
        hb, Chart.evaluation, MvPolynomial.eval₂Hom_X']
      exact hi v.2
  refine ⟨φ, hc, hx, fun y => RingHom.congr_fun hf y, fun x => ?_, fun x => ?_⟩
  · have h := hp 0 0 (fun _ => rfl)
    exact congrArg snd (RingHom.congr_fun h x)
  · have h := hp 1 (KaehlerDifferential.D S₀ R) (fun v =>
      inl_fst_add_inr_snd_eq (fac_graph (KaehlerDifferential.D S₀ R) v.val))
    exact congrArg snd (RingHom.congr_fun h x)

private theorem fac_delta [Smooth f] (C : Chart f)
    (e : C.Level N k 0 1 ≃+* C.U.left.unop)
    (he : ∀ x, e (fac_poly f N k C 0 1 x) = C.evaluation 0 x) :
    letI := (chartScalars f C.U).toAlgebra
    let c := fun r : ℕ+ => (C, OrderDual.toDual r)
    let O := levelRings f N k
    let h : c 2 ⟶ c 1 := (𝟙 C, homOfLE (show 1 ≤ (2 : ℕ+) from one_le))
    let b := e.toRingHom.comp (degMap O h (𝟙 (SimplexCategory.mk 0)))
    ∃ δ : diagIdeal O (c 2) →+ KaehlerDifferential S₀ C.U.left.unop,
      fac_test f N k C 2 δ ∧
      (∀ a u, δ (a • u) = b (degenMap O (c 2) a) • δ u) ∧
      ∀ x, δ (diff O (c 2) x) = KaehlerDifferential.D S₀ C.U.left.unop (b x) := by
  let := (chartScalars f C.U).toAlgebra
  intro c O h b
  obtain ⟨φ, hc, hx, hf, h₀, h₁⟩ := fac_all f N k C b (fac_eval f N k C e he)
  let δ : diagIdeal O (c 2) →+ KaehlerDifferential S₀ C.U.left.unop :=
    { toFun u := (φ u.val).snd
      map_zero' := (congrArg snd φ.map_zero).trans snd_zero
      map_add' := fun x y => (congrArg snd (φ.map_add x.val y.val)).trans (snd_add _ _) }
  have hz (u : diagIdeal O (c 2)) : (φ u.val).fst = 0 :=
    (hf _).trans ((congrArg b (RingHom.mem_ker.mp u.property)).trans b.map_zero)
  refine ⟨δ, ⟨φ, hc, hx, hz, fun _ => rfl⟩, fun a u => ?_, fun x => ?_⟩
  · have hz := hz u
    exact (congrArg snd (φ.map_mul a u.val)).trans (by
      rw [snd_mul, hz, MulOpposite.op_zero, zero_smul, add_zero]
      exact congrArg (fun z : C.U.left.unop => z • δ u) (hf a))
  · have hd := congrArg (fun t => (φ t).snd) (diff_coe O (c 2) x)
    refine hd.trans ?_
    exact (congrArg snd (φ.map_sub (posMap O (c 2) 1 1 x) (posMap O (c 2) 1 0 x))).trans
      ((snd_sub _ _).trans ((congrArg₂ (· - ·) (h₁ x) (h₀ x)).trans (sub_zero _)))

end

/-! ### Descent of the Leibniz rule to the closed chart -/

section
open scoped TensorProduct
open TensorProduct

variable {S B T R K : Type u} [CommRing S] [CommRing B] [CommRing T] [CommRing R] [CommRing K]
  [Algebra K R] {Ω : Type u} [AddCommGroup Ω] [Module R Ω] [Module K Ω]
  {L : ModuleCat.{u} S} {M : ModuleCat.{u} R}

private theorem fac_contract (p : S →+* T) (H : Ideal T) (s : T →+* R)
    (δ : H →+ Ω) (hδ : ∀ a u, δ (a • u) = s a • δ u)
    (v : L →+ M) (hv : ∀ a w, v (a • w) = s (p a) • v w) :
    ∃ ℓ : IdealPull p H L →+ M ⊗[R] Ω,
      (∀ u w, ℓ (idealTmul p L u w) = v w ⊗ₜ[R] δ u) ∧
      ∀ a x, ℓ (a • x) = s a • ℓ x := by
  let := p.toAlgebra
  let g : H →+ L →+ M ⊗[R] Ω :=
    { toFun := fun u =>
        { toFun := fun w => v w ⊗ₜ[R] δ u
          map_zero' := by rw [map_zero, zero_tmul]
          map_add' := fun w w' => by rw [map_add, add_tmul] }
      map_zero' := AddMonoidHom.ext fun w => by
        exact (congrArg (fun z => v w ⊗ₜ[R] z) δ.map_zero).trans (tmul_zero _ _)
      map_add' := fun u u' => AddMonoidHom.ext fun w => by
        exact (congrArg (fun z => v w ⊗ₜ[R] z) (δ.map_add u u')).trans (tmul_add _ _ _) }
  have hg (a : S) (u : H) (w : L) : g (a • u) w = g u (a • w) := by
    have ha : δ (a • u) = s (p a) • δ u := hδ (p a) u
    exact (congrArg (fun z => v w ⊗ₜ[R] z) ha).trans ((smul_tmul _ _ _).symm.trans
      (congrArg (fun z => z ⊗ₜ[R] δ u) (hv a w)).symm)
  let ℓ : IdealPull p H L →+ M ⊗[R] Ω := liftAddHom g hg
  have hl (u : H) (w : L) : ℓ (idealTmul p L u w) = v w ⊗ₜ[R] δ u := rfl
  refine ⟨ℓ, hl, fun a x => ?_⟩
  refine idealPull_induction p (P := fun y => ℓ (a • y) = s a • ℓ y) (fun u w => ?_)
    (fun y z hy hz => ?_) x
  · rw [smul_idealTmul, hl, hl, hδ, tmul_smul]
  · rw [smul_add, map_add, hy, hz, map_add, smul_add]

private theorem fac_factor (t : S →+* B) (e : B ≃+* R)
    (d : Derivation K R Ω) (v : L →+ M) (hv : ∀ a w, v (a • w) = e (t a) • v w)
    (D : L →+ M ⊗[R] Ω)
    (hD : ∀ a w, D (a • w) = e (t a) • D w + v w ⊗ₜ[R] d (e (t a))) :
    ∃ l : Pull t L →+ M ⊗[R] Ω, ∀ w, l (pullGen t L w) = D w := by
  let := t.toAlgebra
  let g : B →+ L →+ M ⊗[R] Ω :=
    { toFun := fun b =>
        { toFun := fun w => e b • D w + v w ⊗ₜ[R] d (e b)
          map_zero' := by rw [map_zero, map_zero, smul_zero, zero_tmul, add_zero]
          map_add' := fun x y => by rw [map_add, smul_add, map_add, add_tmul, add_add_add_comm] }
      map_zero' := AddMonoidHom.ext fun w => by
        change e 0 • D w + v w ⊗ₜ[R] d (e 0) = 0
        rw [map_zero, map_zero, zero_smul, tmul_zero, add_zero]
      map_add' := fun a b => AddMonoidHom.ext fun w => by
        change e (a + b) • D w + v w ⊗ₜ[R] d (e (a + b)) =
          e a • D w + v w ⊗ₜ[R] d (e a) + (e b • D w + v w ⊗ₜ[R] d (e b))
        rw [map_add, add_smul, map_add, tmul_add, add_add_add_comm] }
  have hg (a : S) (b : B) (w : L) : g (a • b) w = g b (a • w) := by
    change e (a • b) • D w + v w ⊗ₜ[R] d (e (a • b)) =
      e b • D (a • w) + v (a • w) ⊗ₜ[R] d (e b)
    have ha : a • b = t a * b := Algebra.smul_def _ _
    rw [ha, map_mul, d.leibniz, tmul_add, tmul_smul, tmul_smul, hD, hv, smul_add,
      ← mul_smul, mul_comm (e b), ← smul_tmul', add_assoc, add_comm (e (t a) • (v w ⊗ₜ[R] d (e b)))]
  refine ⟨liftAddHom g hg, fun w => ?_⟩
  change e 1 • D w + v w ⊗ₜ[R] d (e 1) = D w
  rw [map_one, one_smul, d.map_one_eq_zero, tmul_zero, add_zero]

private theorem fac_descend (t : S →+* B) (ht : Function.Surjective t)
    (e : B ≃+* R) (d : Derivation K R Ω)
    (q : Pull t L ≃+ M) (hq : ∀ a w, q (a • w) = e a • q w)
    (D : L →+ M ⊗[R] Ω) (hD : ∀ a w,
      D (a • w) = e (t a) • D w + q (pullGen t L w) ⊗ₜ[R] d (e (t a))) :
    ∃ D₀ : TauCeti.ModuleConnection d M, ∀ w, D₀ (q (pullGen t L w)) = D w := by
  let v := q.toAddMonoidHom.comp (pullGen t L).toAddMonoidHom
  have hv (a w) : q (pullGen t L (a • w)) = e (t a) • q (pullGen t L w) := by
    rw [map_smulₛₗ, hq]
  obtain ⟨l, hl⟩ := fac_factor t e d v hv D hD
  let u := l.comp q.symm.toAddMonoidHom
  have hu (w : L) : u (q (pullGen t L w)) = D w := by
    exact (congrArg l (q.symm_apply_apply (pullGen t L w))).trans (hl w)
  refine ⟨⟨u, fun a m => ?_⟩, hu⟩
  obtain ⟨b, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := ht b
  obtain ⟨x, rfl⟩ := q.surjective m
  have hs : ∃ w, pullGen t L w = x := by
    refine pull_induction t L (P := fun z => ∃ w, pullGen t L w = z) (fun c w => ?_)
      (fun a b ha hb => ?_) x
    · obtain ⟨c, rfl⟩ := ht c
      exact ⟨c • w, map_smulₛₗ (pullGen t L) c w⟩
    · obtain ⟨w, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨w + v, map_add (pullGen t L) w v⟩
  obtain ⟨w, rfl⟩ := hs
  rw [← hv, hu, hu, hD]
end

section
open scoped TensorProduct
variable {K : Type*} [Category* K] {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}
    {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]

private theorem fac_local (Y : (IsConnectionSystem O).FullSubcategory) {c c' : K}
    (h : c ⟶ c') (e : degRing O c' 0 ≃+* R)
    (ht : Function.Surjective (degMap O h (𝟙 (SimplexCategory.mk 0))))
    (M : ModuleCat.{u} R) (q : Y.obj.system.value c' ≃+ M)
    (hq : ∀ a m, q (a • m) = e a • q m)
    (δ : diagIdeal O c →+ KaehlerDifferential S R)
    (hs : ∀ a u, δ (a • u) =
      e (degMap O h (𝟙 (SimplexCategory.mk 0)) (degenMap O c a)) • δ u)
    (hd : ∀ x, δ (diff O c x) =
      KaehlerDifferential.D S R (e (degMap O h (𝟙 (SimplexCategory.mk 0)) x))) :
    ∃ D : TauCeti.ModuleConnection (KaehlerDifferential.D S R) M,
      ∀ v (n : ℕ) (u : Fin n → diagIdeal O c) (w : Fin n → Y.obj.system.value c),
        Y.obj.nabla c v = ∑ i, idealTmul (posMap O c 1 0) _ (u i) (w i) →
        D (q (Y.obj.system.trans h v)) = ∑ i, q (Y.obj.system.trans h (w i)) ⊗ₜ[R] δ (u i) := by
  let t := degMap O h (𝟙 (SimplexCategory.mk 0))
  let L := Y.obj.system.value c
  let p : Pull t L ⟶ Y.obj.system.value c' :=
    ADIV.chartPullback ((zeroIndex K).op ⋙ O) Y.obj.system h.op.op
  have : IsIso p := Y.property.2 h.op.op
  let Q := (asIso p).toLinearEquiv.toAddEquiv.trans q
  have hQ (a w) : Q (a • w) = e a • Q w :=
    (congrArg q (map_smul p.hom a w)).trans (hq a _)
  have hp (w : L) : Q (pullGen t L w) = q (Y.obj.system.trans h w) :=
    congrArg q (ADIV.chartPullback_one_tmul ((zeroIndex K).op ⋙ O) Y.obj.system h.op.op w)
  let v := Q.toAddMonoidHom.comp (pullGen t L).toAddMonoidHom
  let s := (e.toRingHom.comp t).comp (degenMap O c)
  have hpos (i : Fin 2) (a) : s (posMap O c 1 i a) = e (t a) :=
    congrArg (fun z => e (t z)) (RingHom.congr_fun (degenMap_posMap O c i) a)
  obtain ⟨l, hl, hsm⟩ := fac_contract (posMap O c 1 0) (diagIdeal O c) s δ hs v (by
    intro a w
    rw [hpos]
    exact (congrArg Q (map_smulₛₗ (pullGen t L) a w)).trans (hQ _ _))
  obtain ⟨D, hD⟩ := fac_descend t ht e (KaehlerDifferential.D S R) Q hQ
    (l.comp (Y.obj.nabla c)) (by
      intro a w
      rw [AddMonoidHom.comp_apply, Y.obj.leibniz, map_add, hl, hd, hsm, hpos]
      exact add_comm _ _)
  refine ⟨D, fun x n u w hx => ?_⟩
  rw [← hp, hD, AddMonoidHom.comp_apply, hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hl _ _).trans (congrArg (fun z => z ⊗ₜ[R] δ (u i)) (hp _))
end
section
open scoped TensorProduct
attribute [local instance] fac_omegaOp fac_omegaCentral
private theorem fac_connection_data [Smooth f] (F : (IsFacCrystal f N k).FullSubcategory) :
    let Y := ((facConnection f N k).obj F).obj
    let c := fun (C : Chart f) (r : ℕ+) => (C, OrderDual.toDual r)
    let O := levelRings f N k
    ∃ e : ∀ C : Chart f, degRing O (c C 1) 0 ≃+* C.U.left.unop,
      (∀ C x, e C (fac_poly f N k C 0 1 x) = C.evaluation 0 x) ∧
      ∃ M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X),
        Presheaf.IsSheaf (Scheme.AffineEtale.topology X) M.presheaf ∧
        ADIV.FiniteCartesian (affineEtaleRings X) M ∧
        ∃ q : ∀ C : Chart f, Y.system.value (c C 1) ≃+ fiber M C.U,
          (∀ C a x, q C (a • x) = e C a • q C x) ∧
          (∀ {C C' : Chart f} (g : C ⟶ C') x,
            q C' (Y.system.trans (c := c C 1) (c' := c C' 1) (g, 𝟙 _) x) =
              M.map g.base.op (q C x)) ∧
          ∀ C : Chart f,
            letI := (chartScalars f C.U).toAlgebra
            let h : c C 2 ⟶ c C 1 := (𝟙 C, homOfLE (show 1 ≤ (2 : ℕ+) from one_le))
            let b := (e C).toRingHom.comp (degMap O h (𝟙 (SimplexCategory.mk 0)))
            let p := fun v => q C (Y.system.trans h v)
            let d := KaehlerDifferential.D (A ⧸ G.I) C.U.left.unop
            ∃ (δ : diagIdeal O (c C 2) →+ KaehlerDifferential (A ⧸ G.I) C.U.left.unop)
              (D : TauCeti.ModuleConnection d (fiber M C.U)),
              fac_test f N k C 2 δ ∧
              (∀ a u, δ (a • u) = b (degenMap O (c C 2) a) • δ u) ∧
              (∀ x, δ (diff O (c C 2) x) = d (b x)) ∧
              ∀ v (n : ℕ) (u : Fin n → diagIdeal O (c C 2)) (w : Fin n → Y.system.value (c C 2)),
                Y.nabla (c C 2) v = ∑ i, idealTmul (posMap O (c C 2) 1 0) _ (u i) (w i) →
                D (p v) = ∑ i, p (w i) ⊗ₜ[C.U.left.unop] δ (u i) := by
  intro Y c O
  obtain ⟨e', he, ht⟩ := fac_level_one_natural f N k
  let e : ∀ C : Chart f, degRing O (c C 1) 0 ≃+* C.U.left.unop := fun C => e' C 0
  obtain ⟨M, hs, hc, q, hq, hn⟩ := fac_system f O e
    (fun {_ _} g x => ht g (𝟙 (SimplexCategory.mk 0)) x) ((facConnection f N k).obj F)
  refine ⟨e, fun C => he C 0, M, hs, hc, q, hq, hn, fun C => ?_⟩
  let := (chartScalars f C.U).toAlgebra
  intro h b p d
  obtain ⟨δ, htest, hδ, hd⟩ := fac_delta f N k C (e' C 0) (he C 0)
  have hv : Function.Surjective (degMap O h (𝟙 (SimplexCategory.mk 0))) :=
    presentationTower_surjective N k C 0 1
  obtain ⟨D, hD⟩ := fac_local (S := A ⧸ G.I) ((facConnection f N k).obj F)
    h (e C) hv (fiber M C.U) (q C) (hq C) δ hδ hd
  exact ⟨δ, D, htest, hδ, hd, hD⟩
end

section
open scoped TensorProduct
open KaehlerDifferential
local notation "S₀" => A ⧸ G.I

variable (M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X))

private def fac_compatible {U V : X.AffineEtale} (g : V ⟶ U) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    TauCeti.ModuleConnection (D S₀ U.left.unop) (fiber M U) →
      TauCeti.ModuleConnection (D S₀ V.left.unop) (fiber M V) → Prop :=
  letI := (chartScalars f U).toAlgebra
  letI := (chartScalars f V).toAlgebra
  let r : fiber M U →ₛₗ[g.left.unop.hom] fiber M V := M.restrictₛₗ g.op
  fun d d' => ∀ x, TensorProduct.map r (fac_forms f g) (d x) = d' (M.map g.op x)

private theorem fac_same (U : X.AffineEtale) :
    letI := (chartScalars f U).toAlgebra
    ∀ d d', fac_compatible f M (𝟙 U) d d' → d = d' := by
  let := (chartScalars f U).toAlgebra
  intro d d' h
  let l : Ω[U.left.unop⁄S₀] →ₗ[U.left.unop] Ω[U.left.unop⁄S₀] := fac_forms f (𝟙 U)
  let r : fiber M U →ₗ[U.left.unop] fiber M U := M.restrictₛₗ (𝟙 U).op
  have hl : l = LinearMap.id :=
    LinearMap.ext_on (span_range_derivation _ _) (by
      rintro _ ⟨t, rfl⟩
      exact fac_forms_D f (𝟙 U) t)
  have hr : r = LinearMap.id := LinearMap.ext fun x => M.map_id_apply _ x
  apply TauCeti.ModuleConnection.ext
  intro x
  have he : TensorProduct.map r l (d x) = d' (M.map (𝟙 U).op x) := h x
  rw [hl, hr, TensorProduct.map_id] at he
  exact he.trans (congrArg d' (M.map_id_apply (op U) x))

private theorem fac_glue [Smooth f]
    (d : ∀ C : Chart f, letI := (chartScalars f C.U).toAlgebra
      TauCeti.ModuleConnection (D S₀ C.U.left.unop) (fiber M C.U))
    (h : ∀ {C C' : Chart f} (g : C ⟶ C'), fac_compatible f M g.base (d C) (d C')) :
    ∃ d' : ∀ U : X.AffineEtale, letI := (chartScalars f U).toAlgebra
        TauCeti.ModuleConnection (D S₀ U.left.unop) (fiber M U),
      (∀ C : Chart f, d' C.U = d C) ∧
      ∀ {U V : X.AffineEtale} (g : V ⟶ U), fac_compatible f M g (d' U) (d' V) := by
  classical
  let B := fac_baseChart f
  have aux (U : X.AffineEtale) (C : Chart f) (g : U ⟶ C.U) :
      fac_compatible f M g (d C) (d (B U)) := by
    let W := fac_enlarge f (U := U) ⟨C,g⟩
    let a : C ⟶ W := ⟨g, fun _ hv => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)⟩
    let b : B U ⟶ W := ⟨𝟙 U, fun _ hv => Finset.mem_union_left _ hv⟩
    have he : d (B U) = d W := fac_same f M U _ _ (h b)
    rw [he]
    exact h a
  exact ⟨fun U => d (B U), fun C => (fac_same f M C.U _ _ (aux C.U C (𝟙 _))).symm,
    fun {U V} g => aux V (B U) g⟩

private theorem fac_square {K : Type*} [Category* K]
    {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}
    (P : DegreeZeroSystem O) {i j l m : K} (a : i ⟶ j) (b : j ⟶ m)
    (c : i ⟶ l) (d : l ⟶ m) (h : a ≫ b = c ≫ d) (v : P.value i) :
    P.trans b (P.trans a v) = P.trans d (P.trans c v) :=
  (P.map_comp_apply a.op.op b.op.op v).symm.trans
    ((P.congr_map_apply (congrArg (fun z : i ⟶ m => z.op.op) h) v).trans
      (P.map_comp_apply c.op.op d.op.op v))

private theorem fac_surj {K : Type*} [Category* K]
    {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}
    (P : (IsConnectionSystem O).FullSubcategory) {i j : K} (g : i ⟶ j)
    (h : Function.Surjective (degMap O g (𝟙 (SimplexCategory.mk 0)))) :
    Function.Surjective (P.obj.system.trans g) :=
  ADIV.CoefficientReduction.restriction_surjective P.property g.op.op h

private theorem fac_transport {K : Type*} [Category* K]
    {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}} (Y : DiagonalConnection O)
    {i j : K} (a : i ⟶ j) {U V : X.AffineEtale} (g : V ⟶ U)
    (p : Y.system.value i → fiber M U) (p' : Y.system.value j → fiber M V)
    (hs : Function.Surjective p)
    (hp : ∀ w, p' (Y.system.trans a w) = M.map g.op (p w)) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    ∀ (δ : diagIdeal O i →+ Ω[U.left.unop⁄S₀]) (δ' : diagIdeal O j →+ Ω[V.left.unop⁄S₀]),
      (∀ u, fac_forms f g (δ u) =
        δ' ⟨degMap O a (𝟙 (SimplexCategory.mk 1)) u, diagIdeal_le O a u.property⟩) →
      ∀ (d : TauCeti.ModuleConnection (D S₀ U.left.unop) (fiber M U))
        (d' : TauCeti.ModuleConnection (D S₀ V.left.unop) (fiber M V)),
        (∀ v (n : ℕ) (u : Fin n → diagIdeal O i) (w : Fin n → Y.system.value i),
          Y.nabla i v = ∑ l, idealTmul (posMap O i 1 0) _ (u l) (w l) →
          d (p v) = ∑ l, p (w l) ⊗ₜ[U.left.unop] δ (u l)) →
        (∀ v (n : ℕ) (u : Fin n → diagIdeal O j) (w : Fin n → Y.system.value j),
          Y.nabla j v = ∑ l, idealTmul (posMap O j 1 0) _ (u l) (w l) →
          d' (p' v) = ∑ l, p' (w l) ⊗ₜ[V.left.unop] δ' (u l)) →
        fac_compatible f M g d d' := by
  let := (chartScalars f U).toAlgebra
  let := (chartScalars f V).toAlgebra
  intro δ δ' hδ d d' hd hd' x
  obtain ⟨v, rfl⟩ := hs x
  obtain ⟨n, u, w, hn⟩ := exists_sum_idealTmul (posMap O i 1 0) _ (Y.nabla i v)
  let u' (l : Fin n) : diagIdeal O j :=
    ⟨degMap O a (𝟙 (SimplexCategory.mk 1)) (u l), diagIdeal_le O a (u l).property⟩
  have hn' : Y.nabla j (Y.system.trans a v) = ∑ l,
      idealTmul (posMap O j 1 0) _ (u' l) (Y.system.trans a (w l)) := by
    rw [← Y.natural, hn, map_sum]
    exact Finset.sum_congr rfl fun l _ => diagTensorMap_tmul O Y.system a (u l) (w l)
  rw [hd v n u w hn, map_sum, ← hp, hd' _ n u' _ hn']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hm : (show fiber M V from M.map g.op (p (w l))) = p' (Y.system.trans a (w l)) :=
    (hp (w l)).symm
  exact congrArg₂ (fun (x : fiber M V) (y : Ω[V.left.unop⁄S₀]) => x ⊗ₜ[V.left.unop] y)
    hm (hδ (u l))

end

section
open scoped TensorProduct
private theorem fac_global [Smooth f] (F : (IsFacCrystal f N k).FullSubcategory) :
    let Y := ((facConnection f N k).obj F).obj
    let c := fun (C : Chart f) (r : ℕ+) => (C, OrderDual.toDual r)
    let O := levelRings f N k
    ∃ e : ∀ C : Chart f, degRing O (c C 1) 0 ≃+* C.U.left.unop,
      (∀ C x, e C (fac_poly f N k C 0 1 x) = C.evaluation 0 x) ∧
      ∃ M : PresheafOfModulesOfCommRing.{u} (affineEtaleRings X),
        Presheaf.IsSheaf (Scheme.AffineEtale.topology X) M.presheaf ∧
        ADIV.FiniteCartesian (affineEtaleRings X) M ∧
        ∃ q : ∀ C : Chart f, Y.system.value (c C 1) ≃+ fiber M C.U,
          (∀ C a x, q C (a • x) = e C a • q C x) ∧
          (∀ {C C' : Chart f} (g : C ⟶ C') x,
            q C' (Y.system.trans (c := c C 1) (c' := c C' 1) (g, 𝟙 _) x) =
              M.map g.base.op (q C x)) ∧
          ∃ D : ∀ U : X.AffineEtale, letI := (chartScalars f U).toAlgebra
              TauCeti.ModuleConnection (KaehlerDifferential.D (A ⧸ G.I) U.left.unop) (fiber M U),
            (∀ {U V : X.AffineEtale} (g : V ⟶ U), fac_compatible f M g (D U) (D V)) ∧
            ∀ C : Chart f,
            letI := (chartScalars f C.U).toAlgebra
            let h : c C 2 ⟶ c C 1 := (𝟙 C, homOfLE (show 1 ≤ (2 : ℕ+) from one_le))
            let b := (e C).toRingHom.comp (degMap O h (𝟙 (SimplexCategory.mk 0)))
            let p := fun v => q C (Y.system.trans h v)
            let d := KaehlerDifferential.D (A ⧸ G.I) C.U.left.unop
            ∃ (δ : diagIdeal O (c C 2) →+ KaehlerDifferential (A ⧸ G.I) C.U.left.unop),
              fac_test f N k C 2 δ ∧
              (∀ a u, δ (a • u) = b (degenMap O (c C 2) a) • δ u) ∧
              (∀ x, δ (diff O (c C 2) x) = d (b x)) ∧
              ∀ v (n : ℕ) (u : Fin n → diagIdeal O (c C 2)) (w : Fin n → Y.system.value (c C 2)),
                Y.nabla (c C 2) v = ∑ i, idealTmul (posMap O (c C 2) 1 0) _ (u i) (w i) →
                D C.U (p v) = ∑ i, p (w i) ⊗ₜ[C.U.left.unop] δ (u i) := by
  intro Y c O
  obtain ⟨e, he, M, hs, hc, q, hq, ht, h⟩ := fac_connection_data f N k F
  choose δ d hd using h
  let t (C : Chart f) : c C 2 ⟶ c C 1 :=
    (𝟙 C, homOfLE (show 1 ≤ (2 : ℕ+) from one_le))
  let p (C : Chart f) (x : Y.system.value (c C 2)) : fiber M C.U :=
    q C (Y.system.trans (t C) x)
  have hnat {C C' : Chart f} (g : C ⟶ C') :
      fac_compatible f M g.base (d C) (d C') := by
    let a : c C 2 ⟶ c C' 2 := (g, 𝟙 _)
    let b : c C 1 ⟶ c C' 1 := (g, 𝟙 _)
    have hh : a ≫ t C' = t C ≫ b :=
      Prod.ext (Chart.Hom.ext ((Category.id_comp g.base).trans
        (Category.comp_id g.base).symm)) (Subsingleton.elim _ _)
    have hp (v) : p C' (Y.system.trans a v) = M.map g.base.op (p C v) :=
      (congrArg (q C') (fac_square Y.system a (t C') (t C) b hh v)).trans (ht g _)
    have hsur : Function.Surjective (p C) :=
      (q C).surjective.comp (fac_surj ((facConnection f N k).obj F) (t C)
        (presentationTower_surjective N k C 0 1))
    exact fac_transport f M Y a g.base (p C) (p C') hsur hp (δ C) (δ C')
      (fac_delta_natural f N k g (hd C).1 (hd C').1)
      (d C) (d C') (hd C).2.2.2 (hd C').2.2.2
  obtain ⟨D, heq, hD⟩ := fac_glue f M d hnat
  refine ⟨e, he, M, hs, hc, q, hq, ht, D, hD, fun C => ?_⟩
  refine ⟨δ C, (hd C).1, (hd C).2.1, (hd C).2.2.1, ?_⟩
  rw [heq]
  exact (hd C).2.2.2
end

section
open TrivSqZeroExt
attribute [local instance] fac_omegaOp fac_omegaCentral
local notation "S₀" => A ⧸ G.I

section

/-- Extend the map on the diagonal ideal to a first-order evaluation using the
splitting at position zero. Semilinearity is exactly the product rule here. -/
private theorem splitJet {K : Type*} [Category* K] (O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u})
    (c : K) {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (b : degRing O c 0 →+* R)
    (δ : diagIdeal O c →+ KaehlerDifferential S R)
    (hs : ∀ a u, δ (a • u) = b (degenMap O c a) • δ u)
    (hd : ∀ x, δ (diff O c x) = KaehlerDifferential.D S R (b x)) :
    ∃ φ : degRing O c 1 →+* TrivSqZeroExt R (KaehlerDifferential S R),
      (∀ x, φ (posMap O c 1 0 x) = inl (b x)) ∧
      (∀ x, φ (posMap O c 1 1 x) =
        inl (b x) + inr (KaehlerDifferential.D S R (b x))) ∧
      (∀ u : diagIdeal O c, (φ u.val).fst = 0) ∧
      ∀ u : diagIdeal O c, δ u = (φ u.val).snd := by
  let d := degenMap O c
  let p := posMap O c 1 0
  have h (x) : d (p x) = x := RingHom.congr_fun (degenMap_posMap O c 0) x
  let u : degRing O c 1 →+ diagIdeal O c :=
    { toFun := fun x => ⟨x - p (d x), RingHom.mem_ker.mpr
        ((map_sub d _ _).trans ((congrArg (d x - ·) (h _)).trans (sub_self _)))⟩
      map_zero' := Subtype.ext (show (0 : degRing O c 1) - p (d 0) = 0 by
        rw [map_zero, map_zero, sub_self])
      map_add' := fun x y => Subtype.ext (show x + y - p (d (x+y)) =
        x - p (d x) + (y - p (d y)) by rw [map_add, map_add, add_sub_add_comm]) }
  have hm (x y) : u (x * y) = x • u y + p (d y) • u x := by
    apply Subtype.ext
    change x * y - p (d (x * y)) = x * (y - p (d y)) + p (d y) * (x - p (d x))
    rw [map_mul, map_mul, mul_sub, mul_sub, mul_comm (p (d y)) x,
      mul_comm (p (d y)) (p (d x))]
    abel
  have h₀ (x) : u (p x) = 0 := Subtype.ext (show p x - p (d (p x)) = 0 by rw [h, sub_self])
  let φ : degRing O c 1 →+* TrivSqZeroExt R (KaehlerDifferential S R) :=
    { toFun := fun x => ⟨b (d x), δ (u x)⟩
      map_zero' := TrivSqZeroExt.ext ((b.comp d).map_zero) ((δ.comp u).map_zero)
      map_one' := TrivSqZeroExt.ext ((b.comp d).map_one)
        ((congrArg δ ((congrArg u p.map_one.symm).trans (h₀ _))).trans δ.map_zero)
      map_add' := fun x y => TrivSqZeroExt.ext ((b.comp d).map_add x y) ((δ.comp u).map_add x y)
      map_mul' := fun x y => TrivSqZeroExt.ext ((b.comp d).map_mul x y) (by
        change δ (u (x*y)) = b (d x) • δ (u y) + MulOpposite.op (b (d y)) • δ (u x)
        rw [hm, map_add, hs, hs, h, op_smul_eq_smul]) }
  refine ⟨φ, fun x => TrivSqZeroExt.ext (congrArg b (h x))
    ((congrArg δ (h₀ x)).trans δ.map_zero), fun x => ?_, fun a =>
      (congrArg b (RingHom.mem_ker.mp a.property)).trans b.map_zero, fun a => ?_⟩
  · have h₁ : d (posMap O c 1 1 x) = x := RingHom.congr_fun (degenMap_posMap O c 1) x
    have hu : u (posMap O c 1 1 x) = diff O c x :=
      Subtype.ext (congrArg (fun z => posMap O c 1 1 x - p z) h₁)
    apply TrivSqZeroExt.ext
    · exact (congrArg b h₁).trans ((fst_add _ _).trans (add_zero _)).symm
    · exact ((congrArg δ hu).trans (hd x)).trans ((snd_add _ _).trans (zero_add _)).symm
  · refine congrArg δ (Subtype.ext ?_)
    change a.val = a.val - p (d a.val)
    rw [show d a.val = 0 from RingHom.mem_ker.mp a.property, map_zero, sub_zero]

end

private theorem test_of_delta (C : Chart f) (s : ℕ+)
    (e : degRing (levelRings f N k) (C, OrderDual.toDual (1 : ℕ+)) 0 ≃+* C.U.left.unop)
    (he : ∀ x, e (fac_poly f N k C 0 1 x) = C.evaluation 0 x) :
    letI := (chartScalars f C.U).toAlgebra
    let O := levelRings f N k
    let c := fun r : ℕ+ => (C, OrderDual.toDual r)
    let h : c s ⟶ c 1 := (𝟙 C, homOfLE (show 1 ≤ s from one_le))
    let b := e.toRingHom.comp (degMap O h (𝟙 (SimplexCategory.mk 0)))
    ∀ δ : diagIdeal O (c s) →+ KaehlerDifferential S₀ C.U.left.unop,
      (∀ a u, δ (a • u) = b (degenMap O (c s) a) • δ u) →
      (∀ x, δ (diff O (c s) x) = KaehlerDifferential.D S₀ C.U.left.unop (b x)) →
      fac_test f N k C s δ := by
  let := (chartScalars f C.U).toAlgebra
  intro O c h b δ hs hd
  obtain ⟨φ, h₀, h₁, hz, hv⟩ := splitJet O (c s) b δ hs hd
  have hb (x) : b (fac_poly f N k C 0 s x) = C.evaluation 0 x := by
    exact (congrArg e (fac_subst f N k C (𝟙 (SimplexCategory.mk 0)) (show 1 ≤ s from one_le) x)).trans
      ((he _).trans (Chart.evaluation_substitute (𝟙 C) _ x))
  let θ (i : Fin 2) := SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 1) i
  have hp (i : Fin 2) (x) : posMap O (c s) 1 i (fac_poly f N k C 0 s x) =
      fac_poly f N k C 1 s (MvPolynomial.rename (Chart.substitute (𝟙 C) (θ i)) x) :=
    fac_subst f N k C (θ i) (le_refl s) x
  refine ⟨φ, fun x => ?_, fun i => ?_, hz, hv⟩
  · have hc := hp 0 (MvPolynomial.C x)
    rw [MvPolynomial.rename_C] at hc
    exact (congrArg φ hc.symm).trans ((h₀ _).trans
      (congrArg inl ((hb _).trans (MvPolynomial.eval₂Hom_C _ _ _))))
  · obtain ⟨j, v⟩ := i
    have hx : posMap O (c s) 1 j (fac_poly f N k C 0 s (MvPolynomial.X (0,v))) =
        fac_poly f N k C 1 s (MvPolynomial.X (j,v)) := by
      have h' := hp j (MvPolynomial.X (0,v))
      erw [MvPolynomial.rename_X] at h'
      exact h'
    have hv' : b (fac_poly f N k C 0 s (MvPolynomial.X (0,v))) = v.val :=
      (hb _).trans (MvPolynomial.eval₂Hom_X' _ _ _)
    refine (congrArg φ hx.symm).trans ?_
    have hj : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hj j with rfl | rfl
    · exact (h₀ _).trans (congrArg inl hv')
    · exact (h₁ _).trans (congrArg (fun x : C.U.left.unop =>
        inl x + inr (KaehlerDifferential.D S₀ C.U.left.unop x)) hv')

-- Clearing denominators in the torsion-free first-order target shows that
-- all higher tests recover the same differential on the diagonal ideal.
private theorem jetAtOrder [Smooth f] (C : Chart f) (s r : ℕ+) (hr : s ≤ r) :
    letI := (chartScalars f C.U).toAlgebra
    let c := fun n : ℕ+ => (C, OrderDual.toDual n)
    let a : c r ⟶ c s := (𝟙 C, homOfLE hr)
    let O := levelRings f N k
    ∀ {δ}, fac_test f N k C s δ →
    ∀ φ : C.Level N k 1 r →+* TrivSqZeroExt C.U.left.unop
        (KaehlerDifferential S₀ C.U.left.unop),
      (∀ z : A, φ (fac_poly f N k C 1 r (MvPolynomial.C z)) =
        inl (chartScalars f C.U (Ideal.Quotient.mk G.I z))) →
      (∀ i : C.Variables 1, φ (fac_poly f N k C 1 r (MvPolynomial.X i)) =
        if i.1 = 0 then inl i.2.val else
          inl i.2.val + inr (KaehlerDifferential.D S₀ C.U.left.unop i.2.val)) →
      ∀ u : diagIdeal O (c r), (φ u.val).fst = 0 ∧
        δ ⟨degMap O a (𝟙 (SimplexCategory.mk 1)) u, diagIdeal_le O a u.property⟩ = (φ u.val).snd := by
  let := (chartScalars f C.U).toAlgebra
  intro c a O δ hδ φ hc hx
  obtain ⟨ψ, hd, hy, hz, hv⟩ := hδ
  let R := C.U.left.unop
  have : Algebra.Smooth S₀ R :=
    (ADIV.CompletionBridge.coefficientPresentation f (C, SimplexCategory.mk 0)).smooth
  have : Module.Flat ℤ S₀ := N.flat
  have : Module.Flat ℤ R := Module.Flat.trans ℤ S₀ R
  let θ := 𝟙 (SimplexCategory.mk 1)
  let p := (Chart.levelMap N k (𝟙 C) θ hr).hom.toRingHom
  have hp (x) : p (fac_poly f N k C 1 r x) =
      fac_poly f N k C 1 s (MvPolynomial.rename (Chart.substitute (𝟙 C) θ) x) :=
    fac_map_poly f N k (𝟙 C) θ hr x
  have he : φ = ψ.comp p := by
    refine fac_ext f N k C 1 r _ _ ((inlHom R (KaehlerDifferential S₀ R)).comp
      (chartScalars f C.U)) (fac_jet_regular (S := S₀) (R := R)) hc ?_ ?_
    · intro x
      rw [RingHom.comp_apply, hp, MvPolynomial.rename_C, hd]
      rfl
    · intro i
      rw [hx, RingHom.comp_apply, hp, MvPolynomial.rename_X, hy]
      rfl
  intro u
  rw [he]
  let v : diagIdeal O (c s) := ⟨degMap O a θ u, diagIdeal_le O a u.property⟩
  exact ⟨hz v, hv v⟩

private theorem readsJets [Smooth f] (F : (IsFacCrystal f N k).FullSubcategory) (C : Chart f) (s : ℕ+) :
    letI := (chartScalars f C.U).toAlgebra
    let Y := ((facConnection f N k).obj F).obj
    let c := fun r : ℕ+ => (C, OrderDual.toDual r)
    let O := levelRings f N k
    let h : c s ⟶ c 1 := (𝟙 C, homOfLE (show 1 ≤ s from one_le))
    ∀ (L : ModuleCat.{u} C.U.left.unop)
      (D : TauCeti.ModuleConnection (KaehlerDifferential.D S₀ C.U.left.unop) L)
      (q : Y.system.value (c 1) ≃+ L),
      ∀ δ : diagIdeal O (c s) →+ KaehlerDifferential S₀ C.U.left.unop,
        fac_test f N k C s δ →
        (∀ v (n : ℕ) (u : Fin n → diagIdeal O (c s)) (w : Fin n → Y.system.value (c s)),
          Y.nabla (c s) v = ∑ i, idealTmul (posMap O (c s) 1 0) _ (u i) (w i) →
          D (q (Y.system.trans h v)) = ∑ i, q (Y.system.trans h (w i)) ⊗ₜ[C.U.left.unop] δ (u i)) →
        AffineEvaluation.ReadsJets (C := C) (F := F) s L D q := by
  let := (chartScalars f C.U).toAlgebra
  intro Y c O h L D q δ hδ hd r hr _ b φ hc hx
  have ht := jetAtOrder f N k C s r hr hδ φ hc hx
  refine ⟨fun u => (ht u).1, fun x n u y hn => ?_⟩
  let a : c r ⟶ c s := (𝟙 C, homOfLE hr)
  have hp (z : Y.system.value (c r)) : Y.system.trans h (Y.system.trans a z) =
      Y.system.trans b z := by
    have eq : a ≫ h = b := Prod.ext (Category.id_comp _) (Subsingleton.elim _ _)
    exact (Y.system.map_comp_apply a.op.op h.op.op z).symm.trans
      (Y.system.congr_map_apply (congrArg (fun t : c r ⟶ c 1 => t.op.op) eq) z)
  let u' (l : Fin n) : diagIdeal O (c s) :=
    ⟨degMap O a (𝟙 (SimplexCategory.mk 1)) (u l), diagIdeal_le O a (u l).property⟩
  have hn' : Y.nabla (c s) (Y.system.trans a x) = ∑ l,
      idealTmul (posMap O (c s) 1 0) _ (u' l) (Y.system.trans a (y l)) := by
    rw [← Y.natural, hn, map_sum]
    exact Finset.sum_congr rfl fun l _ => diagTensorMap_tmul O Y.system a (u l) (y l)
  refine (congrArg (fun v => D (q v)) (hp x).symm).trans ((hd _ n u' _ hn').trans ?_)
  exact Finset.sum_congr rfl fun i _ => congrArg₂
    (fun v ω => q v ⊗ₜ[C.U.left.unop] ω) (hp (y i)) (ht (u i)).2

private theorem localFlat [Smooth f] (F : (IsFacCrystal f N k).FullSubcategory) (C : Chart f) :
    letI := (chartScalars f C.U).toAlgebra
    let Y := ((facConnection f N k).obj F).obj
    let c := fun r : ℕ+ => (C, OrderDual.toDual r)
    let O := levelRings f N k
    let h : c 2 ⟶ c 1 := (𝟙 C, homOfLE (show 1 ≤ (2 : ℕ+) from one_le))
    ∀ (L : ModuleCat.{u} C.U.left.unop)
      (D : TauCeti.ModuleConnection (KaehlerDifferential.D S₀ C.U.left.unop) L)
      (e : degRing O (c 1) 0 ≃+* C.U.left.unop)
      (q : Y.system.value (c 1) ≃+ L),
      (∀ x, e (fac_poly f N k C 0 1 x) = C.evaluation 0 x) →
      (∀ a x, q (a • x) = e a • q x) →
      ∀ δ : diagIdeal O (c 2) →+ KaehlerDifferential S₀ C.U.left.unop,
        fac_test f N k C 2 δ →
        (∀ v (n : ℕ) (u : Fin n → diagIdeal O (c 2)) (w : Fin n → Y.system.value (c 2)),
          Y.nabla (c 2) v = ∑ i, idealTmul (posMap O (c 2) 1 0) _ (u i) (w i) →
          D (q (Y.system.trans h v)) = ∑ i, q (Y.system.trans h (w i)) ⊗ₜ[C.U.left.unop] δ (u i)) →
        ∀ (d : ℕ) (t : Fin d → C.U.left.unop),
          letI := (MvPolynomial.aeval (R := S₀) t).toRingHom.toAlgebra
          Algebra.Etale (MvPolynomial (Fin d) S₀) C.U.left.unop →
          ∃ θ : Fin d → (L →+ L),
            (∀ m, D m = ∑ i, θ i m ⊗ₜ[C.U.left.unop] KaehlerDifferential.D S₀ C.U.left.unop (t i)) ∧
            (∀ i j m, θ i (θ j m) = θ j (θ i m)) ∧
            ∀ (n : ℕ+) i m, ∃ l : ℕ, ∀ j ≥ l, ∃ y : L, ((θ i)^[j]) m = (n : ℕ).factorial • y := by
  let := (chartScalars f C.U).toAlgebra
  intro Y c O h L D e q he hq δ hδ hd
  refine AffineEvaluation.flat_of_tests N k C F L D e q he hq ?_
  exact readsJets f N k F C 2 L D q δ hδ hd
end
end

/-- Paper: Complete Proposition II.2.2.1.1 (c3), pp. 160-161. For an `I`-crystalline normalized base
and `X` smooth over `A₀`, a finite locally free crystal `ℱ` induces a finite locally free module `𝒩`
with an integrable pd quasi-nilpotent connection `∇` over `A₀`, namely one for which `Induces`
holds: `(𝒩, ∇)` is the evaluation of `ℱ` on the trivial thickening with the first-order part of its
stratification. -/
theorem fac_crystal_connection [Smooth f] (_hc : G.IsICrystalline)
    (F : (IsFacCrystal f N k).FullSubcategory) :
    ∃ E : EtaleMIC f, Induces f N k F E := by
  obtain ⟨e, he, M, hs, hc, q, hq, ht, D, hn, hd⟩ := fac_global f N k F
  refine ⟨⟨M, hs, hc, D, ?_, ?_⟩, ?_⟩
  · intro U V g
    let := (chartScalars f U).toAlgebra
    let := (chartScalars f V).toAlgebra
    let r : fiber M U →ₛₗ[g.left.unop.hom] fiber M V := M.restrictₛₗ g.op
    refine ⟨(TensorProduct.map r (fac_forms f g)).toAddMonoidHom, fun m t => ?_, hn g⟩
    exact congrArg (fun y => r m ⊗ₜ[V.left.unop] y) (fac_forms_D f g t)
  · intro U
    obtain ⟨C, rfl⟩ := exists_chart (f := f) U
    obtain ⟨δ, hδ, _, _, hp⟩ := hd C
    exact localFlat f N k F C (fiber M C.U) (D C.U) (e C) (q C) (he C) (hq C) δ hδ hp
  · refine ⟨e, he, q, hq, ht, fun C => ⟨2, by decide, ?_⟩⟩
    obtain ⟨δ, _, h⟩ := hd C
    exact ⟨δ, h⟩

/-- Paper: Complete Proposition II.2.2.1.1 (c4), p. 160, equation (II.2.2.1.2)
(`2:eq:fac-crystal-reduction`). For an `I`-crystalline normalized base and `X` smooth over `A₀`,
the module `𝒩` with connection induced by a finite locally free crystal `ℱ` (`Induces`) satisfies
`RΓ(𝒫_fac(X/A), ℱ) ⊗^L_A A₀ ≃ RΓ(X_ét, (𝒩 ⊗_{O_X} Ω^•_{X/A₀}, d_∇))` in `D(A₀)`, for every model
of the twisted de Rham complex, and such a model exists.

Forward proof: `Masullo.PartII.Chapter2.Globalisation` for the case of the trivial crystal
(`facCohomology_unit`, `fac_site_classical_identification`). -/
theorem fac_crystal_reduction [Smooth f] (_hc : G.IsICrystalline)
    (F : (IsFacCrystal f N k).FullSubcategory) (E : EtaleMIC f)
    (_h : Induces f N k F E) :
    Nonempty (EtaleDR f E) ∧ ∀ T : EtaleDR f E,
      Nonempty ((reduceToBase G.I).obj (facCohomology f N k F) ≅ etaleDRSections f T) := by
  obtain ⟨e, he, q, hq, ht, hd⟩ := _h
  refine PDNerve.compare_all f N k F E _hc e he q hq ht (fun C => ?_)
  let := (chartScalars f C.U).toAlgebra
  obtain ⟨s, _, δ, hs, hδ, hv⟩ := hd C
  exact ⟨s, readsJets f N k F C s (fiber E.M C.U) (E.D C.U) (q C) δ
    (test_of_delta f N k C s (e C) (he C) δ hs hδ) hv⟩

/-- The module with connection `E` is the structure sheaf with the trivial connection: it is
generated by a horizontal, compatible family of free generators `v U`. -/
@[expose] def IsUnitMIC (E : EtaleMIC f) : Prop :=
  ∃ v : ∀ U : X.AffineEtale, fiber E.M U,
    (∀ U, Function.Bijective (fun a : U.left.unop => a • v U)) ∧
    (∀ {U V : X.AffineEtale} (g : V ⟶ U), E.M.map g.op (v U) = v V) ∧
    ∀ U, E.D U (v U) = 0

section

/- The canonical generator is horizontal already before passing to the special fibre. -/
private theorem p28edr_unit_generator {K : Type*} [Category* K]
    (O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}) :
    let Y := ((stratify O).obj (𝟙_ (Cosimplicial.IsCartesian O).FullSubcategory)).toConnection
    ∃ z : ∀ c, Y.system.value c,
      (∀ c, Function.Bijective (fun a : degRing O c 0 => a • z c)) ∧
      (∀ {c c'} (g : c ⟶ c'), Y.system.trans g (z c) = z c') ∧
      ∀ c, Y.nabla c (z c) = 0 := by
  let T := (stratify O).obj (𝟙_ (Cosimplicial.IsCartesian O).FullSubcategory)
  refine ⟨fun c => (1 : degRing O c 0), fun c => ?_, fun {c c'} g => ?_, fun c => ?_⟩
  · have hb : Function.Bijective (fun a : degRing O c 0 => a * 1) := by
      simp only [mul_one]
      exact Function.bijective_id
    exact hb
  · exact map_one (degMap O g (𝟙 (SimplexCategory.mk 0)))
  · refine idealIncl_injective (degenMap O c) (degenMap_posMap O c 0) (T.system.value c) ?_
    refine (T.incl_operator c (1 : degRing O c 0)).trans ?_
    have he := (congrArg (fun t => t.hom (pullOne (posMap O c 1 1)))
      (edge_unitModule (O := O) c)).trans (unitEdge_one _ _)
    exact (sub_eq_zero.mpr he).trans
      (map_zero (idealIncl (posMap O c 1 0) (diagIdeal O c) (T.system.value c))).symm

/- Enlarge the generators of the target so that an arbitrary restriction lifts to a chart map. -/
private theorem p28edr_restrict (E : EtaleMIC f) (v : ∀ C : Chart f, fiber E.M C.U)
    (hv : ∀ {C D : Chart f} (g : C ⟶ D), E.M.map g.base.op (v C) = v D)
    (C D : Chart f) (g : D.U ⟶ C.U) : E.M.map g.op (v C) = v D := by
  classical
  let W := D.V ∪ C.V.image g.left.unop
  have h : D.V ⊆ W := Finset.subset_union_left
  let D' : Chart f := ⟨D.U, W, by
    intro y
    obtain ⟨x, rfl⟩ := D.generates y
    exact ⟨MvPolynomial.rename (fun i : D.V => (⟨i.val, h i.property⟩ : W)) x,
      MvPolynomial.eval₂Hom_rename _ _ _ _⟩⟩
  let i : D ⟶ D' := ⟨𝟙 D.U, fun _ hx => h hx⟩
  let j : C ⟶ D' := ⟨g, fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
  exact (hv j).trans ((hv i).symm.trans (E.M.map_id_apply (op D.U) (v D)))

private theorem p28edr_glue [Smooth f] (E : EtaleMIC f) (v : ∀ C : Chart f, fiber E.M C.U)
    (hb : ∀ C, Function.Bijective (fun a : C.U.left.unop => a • v C))
    (hv : ∀ {C D : Chart f} (g : C ⟶ D), E.M.map g.base.op (v C) = v D)
    (hd : ∀ C, E.D C.U (v C) = 0) : IsUnitMIC f E := by
  have hex (U : X.AffineEtale) : ∃ w : fiber E.M U,
      ∀ (C : Chart f) (g : U ⟶ C.U), E.M.map g.op (v C) = w := by
    obtain ⟨D, rfl⟩ := exists_chart (f := f) U
    exact ⟨v D, fun C g => p28edr_restrict f E v hv C D g⟩
  choose w hw using hex
  have he (C : Chart f) : w C.U = v C :=
    (hw C.U C (𝟙 _)).symm.trans (E.M.map_id_apply (op C.U) (v C))
  refine ⟨w, fun U => ?_, fun {U V} g => ?_, fun U => ?_⟩
  · obtain ⟨C, rfl⟩ := exists_chart (f := f) U
    rw [he]
    exact hb C
  · obtain ⟨C, rfl⟩ := exists_chart (f := f) U
    rw [he]
    exact hw V C g
  · obtain ⟨C, rfl⟩ := exists_chart (f := f) U
    rw [he]
    exact hd C

private theorem p28edr_unit_mic [Smooth f] (E : EtaleMIC f)
    (h : Induces f N k (unitCrystal f N k) E) : IsUnitMIC f E := by
  let O := levelRings f N k
  let Y := ((facConnection f N k).obj (unitCrystal f N k)).obj
  let c := fun (C : Chart f) (r : ℕ+) => (C, OrderDual.toDual r)
  have hgen : ∃ z : ∀ i, Y.system.value i,
      (∀ i, Function.Bijective (fun a : degRing O i 0 => a • z i)) ∧
      (∀ {i j} (g : i ⟶ j), Y.system.trans g (z i) = z j) ∧
      ∀ i, Y.nabla i (z i) = 0 := p28edr_unit_generator O
  obtain ⟨z, hb, hz, hd⟩ := hgen
  obtain ⟨e, _, q, hq, ht, hop⟩ := h
  refine p28edr_glue f E (fun C => q C (z (c C 1))) (fun C => ?_) (fun {C D} g => ?_) (fun C => ?_)
  · have he : (fun a : C.U.left.unop => a • q C (z (c C 1))) =
        q C ∘ (fun a : degRing O (c C 1) 0 => a • z (c C 1)) ∘ (e C).symm := by
      funext a
      rw [Function.comp_apply, Function.comp_apply, hq, RingEquiv.apply_symm_apply]
    rw [he]
    exact (q C).bijective.comp ((hb _).comp (e C).symm.bijective)
  · exact (ht g _).symm.trans (congrArg (q D) (hz (i := c C 1) (j := c D 1) (g, 𝟙 _)))
  · obtain ⟨r, _, δ, _, _, hD⟩ := hop C
    let t : c C r ⟶ c C 1 := (𝟙 C, homOfLE (show 1 ≤ r from one_le))
    have hzero := hD (z (c C r)) 0 Fin.elim0 Fin.elim0 (by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact hd _)
    refine (congrArg (fun x => E.D C.U (q C x)) (hz t).symm).trans ?_
    exact hzero.trans (by rw [Finset.univ_eq_empty, Finset.sum_empty])

end

/-- Paper: Complete Proposition II.2.2.1.1 (c4), p. 160. For the trivial crystal `O_fac` the module
with connection induced is the structure sheaf with trivial connection (`IsUnitMIC`), its étale
de Rham hypercohomology is the Zariski one `zariskiDeRhamCohomology`, i.e. `RΓ(X, Ω^•_{X/A₀})`, and
the left hand side of (II.2.2.1.2) is identified with the crystalline cohomology of `X/A₀`. -/
theorem fac_crystal_reduction_unit [Smooth f] (_hc : G.IsICrystalline) :
    ∃ E : EtaleMIC f, Induces f N k (unitCrystal f N k) E ∧ IsUnitMIC f E ∧
      ∃ T : EtaleDR f E, Nonempty (etaleDRSections f T ≅ zariskiDeRhamCohomology f) ∧
        IdentifiesWithCrystallineDeRham
          ((reduceToBase G.I).obj (facCohomology f N k (unitCrystal f N k))) f := by
  obtain ⟨E, he⟩ := fac_crystal_connection f N k _hc (unitCrystal f N k)
  obtain ⟨⟨T⟩, ht⟩ := fac_crystal_reduction f N k _hc (unitCrystal f N k) E he
  have hc : IdentifiesWithCrystallineDeRham
      ((reduceToBase G.I).obj (facCohomology f N k (unitCrystal f N k))) f := by
    rw [facCohomology_unit]
    exact (fac_site_classical_identification f N k _hc).1
  refine ⟨E, he, p28edr_unit_mic f N k E he, T, ?_, hc⟩
  obtain ⟨e⟩ := ht T
  obtain ⟨L, ⟨i⟩, _, ⟨j⟩⟩ := hc
  exact ⟨e.symm ≪≫ i.symm ≪≫ j⟩

end Masullo.PartII.Chapter2
