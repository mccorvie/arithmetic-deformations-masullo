module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Sites.CoverLifting
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Cartesian
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Image
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Complete III.4.2.3.4, p. 319. Restriction to cartesian étale charts. -/

public section

noncomputable section

namespace Masullo.ADIII

/-! Restriction of injective presheaves to a family of cartesian lifts. -/

open CategoryTheory Limits Opposite

variable {B : Type*} [Category* B] [Abelian B] [HasCoproducts.{0} B]
    {C D : Type 1} [Category.{0} C] [Category.{0} D]

section Copies

private def copies (d : D) (P : Dᵒᵖ ⥤ B) : Dᵒᵖ ⥤ B where
  obj W := ∐ fun _ : W.unop ⟶ d ↦ P.obj W
  map {W V} f := Sigma.desc fun i ↦ P.map f ≫ Sigma.ι (fun _ : V.unop ⟶ d ↦ P.obj V) (f.unop ≫ i)
  map_id W := by
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_comp_desc, P.map_id, unop_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_comp_desc, P.map_comp, unop_comp, Sigma.ι_comp_desc_assoc, Category.assoc]

private def copiesMap (d : D) {P Q : Dᵒᵖ ⥤ B} (f : P ⟶ Q) :
    copies d P ⟶ copies d Q where
  app W := Limits.Sigma.map (fun _ : W.unop ⟶ d ↦ f.app W)
  naturality W V g := by
    apply Sigma.hom_ext
    intro i
    simp only [copies, Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Category.assoc,
      Sigma.ι_comp_desc, Sigma.ι_map, reassoc_of% (f.naturality g)]

private theorem copiesMap_mono [AB4OfSize.{0} B] (d : D) {P Q : Dᵒᵖ ⥤ B} (f : P ⟶ Q) [Mono f] :
    Mono (copiesMap d f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro W
  let g : Discrete.functor (fun _ : W.unop ⟶ d ↦ P.obj W) ⟶
      Discrete.functor (fun _ : W.unop ⟶ d ↦ Q.obj W) := Discrete.natTrans (fun _ ↦ f.app W)
  have hf := (NatTrans.mono_iff_mono_app f).mp inferInstance W
  have : ∀ i, Mono (g.app i) := fun _ ↦ hf
  have : Mono g := NatTrans.mono_of_mono_app g
  exact colim.map_mono g

private def changeIndex {d d' : D} (h : d ⟶ d') (P : Dᵒᵖ ⥤ B) :
    copies d P ⟶ copies d' P where
  app W := Sigma.desc (fun i : W.unop ⟶ d ↦ Sigma.ι (fun _ : W.unop ⟶ d' ↦ P.obj W) (i ≫ h))
  naturality W V g := by
    apply Sigma.hom_ext
    intro i
    simp only [copies, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]

private def evaluationMap (P : Dᵒᵖ ⥤ B) (d : D) :
    copies d ((Functor.const _).obj (P.obj (op d))) ⟶ P where
  app W := Sigma.desc fun i : W.unop ⟶ d ↦ P.map i.op
  naturality W V g := by
    apply Sigma.hom_ext
    intro i
    simp only [copies, Sigma.ι_comp_desc_assoc, Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp,
      Sigma.ι_comp_desc, op_comp, P.map_comp, Quiver.Hom.op_unop]

/-- Injective presheaves have split surjective restriction along monomorphisms. -/
theorem injective_restriction_epi (I : Dᵒᵖ ⥤ B) [Injective I] {V W : D} (h : V ⟶ W) [Mono h] :
    Epi (I.map h.op) := by
  let P := (Functor.const Dᵒᵖ).obj (I.obj (op V))
  have hm : Mono (changeIndex h P) := by
    rw [NatTrans.mono_iff_mono_app]
    intro Z
    exact MonoCoprod.mono_of_injective' (fun _ : Z.unop ⟶ W ↦ P.obj Z)
      (fun i : Z.unop ⟶ V ↦ i ≫ h) (fun _ _ he ↦ (cancel_mono h).mp he)
  obtain ⟨s, hs⟩ := Injective.factors (evaluationMap I V) (changeIndex h P)
  let g := Sigma.ι (fun _ : W ⟶ W ↦ I.obj (op V)) (𝟙 W) ≫ s.app (op W)
  have hg : g ≫ I.map h.op = 𝟙 _ := by
    have e := congrArg (Sigma.ι (fun _ : V ⟶ V ↦ I.obj (op V)) (𝟙 V) ≫ ·)
      (NatTrans.congr_app hs (op V))
    simp only [P, Functor.const_obj_obj, changeIndex, evaluationMap, NatTrans.comp_app,
      Sigma.ι_comp_desc, op_id, I.map_id] at e
    erw [Sigma.ι_comp_desc_assoc, Category.id_comp] at e
    dsimp only [g]
    erw [Category.assoc, ← s.naturality]
    simp only [copies, P, Sigma.ι_comp_desc_assoc, Functor.const_obj_map, Functor.const_obj_obj, Category.id_comp,
      Quiver.Hom.unop_op, Category.comp_id]
    exact e
  exact epi_of_epi_fac hg

end Copies

section Cartesian

variable (G : C ⥤ D) (p : D ⥤ C) (e : G ⋙ p ≅ 𝟭 C)
    (d : D) (ρ : G ⟶ (Functor.const C).obj d)
    (l : ∀ {W : D}, (W ⟶ d) → (W ⟶ G.obj (p.obj W)))
    {P Q : Cᵒᵖ ⥤ B} {I : Dᵒᵖ ⥤ B}

private def toCopies
    (hl : ∀ {W V : D} (f : V ⟶ W) (i : W ⟶ d),
      f ≫ l i = l (f ≫ i) ≫ G.map (p.map f))
    (u : P ⟶ G.op ⋙ I) : copies d (p.op ⋙ P) ⟶ I where
  app W := Sigma.desc fun i : W.unop ⟶ d ↦
    u.app (op (p.obj W.unop)) ≫ I.map (l i).op
  naturality W V f := by
    apply Sigma.hom_ext
    intro i
    simp only [copies, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc]
    erw [← I.map_comp, ← op_comp, hl, op_comp, I.map_comp]
    exact (reassoc_of% (u.naturality (p.map f.unop).op)) _

private def ofCopies (s : copies d (p.op ⋙ Q) ⟶ I) : Q ⟶ G.op ⋙ I where
  app W := Q.map (e.hom.app W.unop).op ≫
    Sigma.ι (fun _ : G.obj W.unop ⟶ d ↦ Q.obj (op (p.obj (G.obj W.unop)))) (ρ.app W.unop) ≫
      s.app (G.op.obj W)
  naturality W V f := by
    have hn : G.map f.unop ≫ ρ.app W.unop = ρ.app V.unop := by
      rw [ρ.naturality]; exact Category.comp_id _
    erw [Category.assoc, Category.assoc, Functor.comp_map, ← s.naturality]
    dsimp only [copies, Functor.comp_map, Functor.op_map]
    erw [Sigma.ι_comp_desc_assoc, Category.assoc, hn, ← Category.assoc, ← Q.map_comp,
      ← Category.assoc (Q.map (e.hom.app W.unop).op), ← Q.map_comp,
      ← Quiver.Hom.op_unop f, ← op_comp, ← op_comp, e.hom.naturality]
    rfl

/-- Restriction to cartesian lifts preserves injective presheaves. The lift of
each arrow into the terminal chart indexes one summand of the left adjoint. -/
theorem injective_cartesian_restriction [AB4OfSize.{0} B]
    (hl : ∀ {W V : D} (f : V ⟶ W) (i : W ⟶ d),
      f ≫ l i = l (f ≫ i) ≫ G.map (p.map f))
    (he : ∀ U, l (ρ.app U) ≫ G.map (e.hom.app U) = 𝟙 (G.obj U))
    (I : Dᵒᵖ ⥤ B) [Injective I] :
    Injective (G.op ⋙ I) := by
  constructor
  intro P Q u a ha
  have hm : Mono (Functor.whiskerLeft p.op a) := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun W ↦ (NatTrans.mono_iff_mono_app a).mp ha (p.op.obj W)
  have := copiesMap_mono d (Functor.whiskerLeft p.op a)
  obtain ⟨s, hs⟩ := Injective.factors (toCopies G p d l hl u)
    (copiesMap d (Functor.whiskerLeft p.op a))
  refine ⟨ofCopies G p e d ρ s, ?_⟩
  apply NatTrans.ext
  funext W
  have h := congrArg (Sigma.ι (fun _ : G.obj W.unop ⟶ d ↦ P.obj (op (p.obj (G.obj W.unop))))
    (ρ.app W.unop) ≫ ·) (NatTrans.congr_app hs (G.op.obj W))
  dsimp only [copiesMap, toCopies, NatTrans.comp_app, Functor.whiskerLeft_app] at h
  erw [Sigma.ι_map_assoc, Sigma.ι_comp_desc] at h
  dsimp only [ofCopies, NatTrans.comp_app]
  rw [← Category.assoc, ← a.naturality, Category.assoc]
  erw [h, ← Category.assoc, u.naturality, Category.assoc, Functor.comp_map, ← I.map_comp,
    Functor.op_map, Quiver.Hom.unop_op, ← op_comp, he, op_id, I.map_id, Category.comp_id]

end Cartesian
end Masullo.ADIII

namespace Masullo.ADIII.RamifiedCrisObj

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {X : Over (specB H)} (G : X.left.Etale ⥤ RamifiedCrisObj M X)
    (e : ∀ U, (G.obj U).U ≅ U)

private def pulledCovers {C D : Type 1} [Category.{0} C] [Category.{0} D]
    (G : C ⥤ D) (J : GrothendieckTopology C) : GrothendieckTopology D where
  sieves W := {S | ∀ V (f : G.obj V ⟶ W), (S.pullback f).functorPullback G ∈ J V}
  top_mem' W V f := by simp
  pullback_stable' _ _ _ g h V f := by rw [← Sieve.pullback_comp]; exact h V (f ≫ g)
  transitive' W S hs R hr V f := by
    refine J.transitive (hs V f) _ fun U k hk ↦ ?_
    have h := hr (show S (G.map k ≫ f) from hk) U (𝟙 _)
    rw [Sieve.pullback_id] at h
    refine J.superset_covering (fun L a ha ↦ ?_) h
    change R (G.map (a ≫ k) ≫ f)
    rw [G.map_comp, Category.assoc]
    exact ha

private theorem cover_base {W : RamifiedCrisObj M X} (R : Sieve W)
    (hR : ContainsRamifiedCrisCover M W R) :
    ∃ S ∈ X.left.smallEtaleTopology W.U, ∀ {U} (u : U ⟶ W.U), S u →
      ∃ (B : RamifiedCrisObj M X) (f : B ⟶ W), R f ∧ IsRamifiedCrisEtaleArrow M f ∧
        ∃ v : U ⟶ B.U, v ≫ f.u = u := by
  let S : Sieve W.U := {
    arrows := fun {U} u ↦ ∃ (B : RamifiedCrisObj M X) (f : B ⟶ W),
      R f ∧ IsRamifiedCrisEtaleArrow M f ∧ ∃ v : U ⟶ B.U, v ≫ f.u = u
    downward_closed := by
      rintro U V u ⟨B,f,h,hf,v,rfl⟩ k
      exact ⟨B,f,h,hf,k ≫ v,Category.assoc _ _ _⟩ }
  refine ⟨S, ?_, fun _ h ↦ h⟩
  have : MorphismProperty.IsStableUnderComposition @AlgebraicGeometry.Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have h : X.left.smallEtaleTopology = X.left.smallEtalePretopology.toGrothendieck :=
    Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X.left le_rfl
  rw [h]
  refine (Scheme.mem_toGrothendieck_smallPretopology W.U S).mpr fun x ↦ ?_
  obtain ⟨B,f,hf,he,y,hy⟩ := hR (W.i x)
  obtain ⟨z,rfl⟩ := chart_thickening_surjective B y
  have := W.isClosed
  refine ⟨B.U, f.u, z, ⟨B,f,hf,he,𝟙 _,Category.id_comp _⟩, inferInstance, W.i.isClosedEmbedding.injective ?_⟩
  exact (congrArg (fun g : B.U.left ⟶ W.T.left ↦ g z) f.comm.symm).trans hy

/-- The cartesian lifts also lift covering sieves. Thus restriction along
the chart functor preserves colimits of sheaves. -/
theorem chart_isCocontinuous
    (he : ∀ {U V} (f : V ⟶ U), (G.map f).u ≫ (e U).hom = (e V).hom ≫ f)
    : G.IsCocontinuous X.left.smallEtaleTopology (ramifiedCrisTopology M X) where
  cover_lift {U} {R} hR := by
    let J := pulledCovers G X.left.smallEtaleTopology
    have hJ : ∀ W S, ContainsRamifiedCrisCover M W S → S ∈ J W := by
      intro W S h V k
      obtain ⟨L,hL,hf⟩ := cover_base M S h
      refine X.left.smallEtaleTopology.superset_covering (fun Z a ha ↦ ?_)
        (X.left.smallEtaleTopology.pullback_stable ((e V).inv ≫ k.u) hL)
      obtain ⟨B,f,hS,het,v,hv⟩ := hf (a ≫ (e V).inv ≫ k.u) ha
      have hu : ((e Z).hom ≫ v) ≫ f.u = (G.map a ≫ k).u := by
        change _ = (G.map a).u ≫ k.u
        rw [Category.assoc, hv, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id_assoc]
      obtain ⟨q, ⟨hq,_⟩, _⟩ := cartesian_lift_unique f het (G.map a ≫ k) _ hu
      change S (G.map a ≫ k)
      rw [← hq]
      exact S.downward_closed hS q
    have h : R ∈ J (G.obj U) := (GrothendieckTopology.mem_sInf _ _).mp hR J hJ
    simpa only [Sieve.pullback_id] using h U (𝟙 (G.obj U))

/-- Restricting an injective to the étale lifts of a single thickening
gives an injective on the small étale site, even before sheafification. -/
theorem chart_injective
    (he : ∀ {U V} (f : V ⟶ U), (G.map f).u ≫ (e U).hom = (e V).hom ≫ f)
    (hc : ∀ {U V} (f : V ⟶ U), IsRamifiedCrisEtaleArrow M (G.map f))
    {R : Type 1} [CommRing R]
    (I : (RamifiedCrisObj M X)ᵒᵖ ⥤ ModuleCat.{1} R) [Injective I] :
    Injective (G.op ⋙ I) := by
  let T : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
  let hT : IsTerminal T :=
    IsTerminal.ofUniqueHom (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _))
      (fun U f ↦ MorphismProperty.Over.Hom.ext (by
        have h := f.w
        change f.left ≫ 𝟙 X.left = U.hom at h
        exact (Category.comp_id _).symm.trans h))
  let p : RamifiedCrisObj M X ⥤ X.left.Etale :=
    { obj := fun W ↦ W.U
      map := fun f ↦ f.u
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let E : G ⋙ p ≅ 𝟭 _ := NatIso.ofComponents e (fun f ↦ he f)
  let ρ : G ⟶ (Functor.const _).obj (G.obj T) := {
    app := fun U ↦ G.map (hT.from U)
    naturality := fun U V f ↦ by
      rw [← G.map_comp, hT.hom_ext (f ≫ _) (hT.from U)]
      exact (Category.comp_id _).symm }
  have hρ (U) : IsRamifiedCrisEtaleArrow M (ρ.app U) := hc _
  have hu {W} (i : W ⟶ G.obj T) :
      (e W.U).inv ≫ (ρ.app W.U).u = i.u := by
    apply (cancel_mono (e T).hom).mp
    exact hT.hom_ext _ _
  let l {W} (i : W ⟶ G.obj T) := (cartesian_lift_unique _ (hρ _) i _ (hu i)).choose
  have hl {W} (i : W ⟶ G.obj T) : l i ≫ ρ.app W.U = i ∧ (l i).u = (e W.U).inv :=
    (cartesian_lift_unique _ (hρ _) i _ (hu i)).choose_spec.1
  have : AB4OfSize.{0} (ModuleCat.{1} R) := AB4OfSize_shrink.{0,1} _
  refine injective_cartesian_restriction G p E _ ρ l ?_ ?_ I
  · intro W V f i
    have hv : (f.u ≫ (e W.U).inv) ≫ (ρ.app W.U).u = (f ≫ i).u := by
      rw [Category.assoc, hu i]; rfl
    refine (cartesian_lift_unique _ (hρ _) (f ≫ i) _ hv).unique ?_ ?_
    · exact ⟨by rw [Category.assoc, (hl i).1],
        show f.u ≫ (l i).u = _ by rw [(hl i).2]⟩
    · constructor
      · erw [Category.assoc, ρ.naturality, Functor.const_obj_map, Category.comp_id, (hl _).1]
      · change (l (f ≫ i)).u ≫ (G.map f.u).u = _
        apply (cancel_mono (e W.U).hom).mp
        rw [Category.assoc, he, (hl _).2, Iso.inv_hom_id_assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
  · intro U
    refine (cartesian_lift_unique _ (hρ U) (ρ.app U) _ (Category.id_comp _)).unique ?_
      ⟨Category.id_comp _, rfl⟩
    constructor
    · erw [Category.assoc, ρ.naturality, Functor.const_obj_map, Category.comp_id, (hl _).1]
    · change (l (ρ.app U)).u ≫ (G.map (e U).hom).u = _
      apply (cancel_mono (e U).hom).mp
      rw [Category.assoc, he, (hl _).2, Iso.inv_hom_id_assoc, Category.id_comp]

end Masullo.ADIII.RamifiedCrisObj
