module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Cech
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.HSitePrecoverage
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. The spectra of the terms of a Čech conerve of
rings form a Čech nerve over the base scheme. -/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Simplicial
universe u v w

section Conerve
variable {W : Type w} [Category.{v} W] [HasColimits W] (a : Arrow W)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The structure map of a term of the Čech
conerve. -/
@[expose] public def augAt (n : SimplexCategory) : a.left ⟶ a.cechConerve.obj n :=
  a.augmentedCechConerve.hom.app n

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Structure maps of the Čech conerve are compatible
with its cosimplicial maps. -/
public theorem augAt_map {n k : SimplexCategory} (f : n ⟶ k) :
    augAt a n ≫ a.cechConerve.map f = augAt a k :=
  (a.augmentedCechConerve.hom.naturality f).symm.trans (Category.id_comp _)

private def leg (n : SimplexCategory) (i : Fin (n.len + 1)) : a.right ⟶ a.cechConerve.obj n :=
  WidePushout.ι (fun _ : Fin (n.len + 1) ↦ a.hom) i

private theorem leg_const (n : SimplexCategory) (i : Fin (n.len + 1)) :
    leg a ⦋0⦌ 0 ≫ a.cechConerve.map (SimplexCategory.const ⦋0⦌ n i) = leg a n i :=
  WidePushout.ι_desc _ _ _ _ _

private theorem hom_leg (n : SimplexCategory) (i : Fin (n.len + 1)) :
    a.hom ≫ leg a n i = augAt a n :=
  WidePushout.arrow_ι (fun _ : Fin (n.len + 1) ↦ a.hom) i

private theorem conerve_ext {n : SimplexCategory} {T : W} {f g : a.cechConerve.obj n ⟶ T}
    (h : ∀ i, leg a n i ≫ f = leg a n i ≫ g) : f = g := by
  refine WidePushout.hom_ext (fun _ : Fin (n.len + 1) ↦ a.hom) _ _ h ?_
  have e := hom_leg a n 0
  change augAt a n ≫ f = augAt a n ≫ g
  rw [← e]
  exact (Category.assoc _ _ _).trans ((congrArg _ (h 0)).trans (Category.assoc _ _ _).symm)

private theorem conerve_lift {n : SimplexCategory} {T : W} (g : a.left ⟶ T)
    (φ : Fin (n.len + 1) → (a.cechConerve.obj ⦋0⦌ ⟶ T))
    (h : ∀ i, augAt a ⦋0⦌ ≫ φ i = g) :
    ∃ f : a.cechConerve.obj n ⟶ T,
      ∀ i, a.cechConerve.map (SimplexCategory.const ⦋0⦌ n i) ≫ f = φ i := by
  refine ⟨WidePushout.desc g (fun i ↦ leg a ⦋0⦌ 0 ≫ φ i) fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← Category.assoc, hom_leg, h]
  · refine conerve_ext a fun j ↦ ?_
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (leg_const a n i)).trans
      (WidePushout.ι_desc _ _ _ _ _))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The first term of the Čech conerve retracts to
the target of the arrow, under the source. -/
public theorem exists_retract : ∃ r : a.cechConerve.obj ⦋0⦌ ⟶ a.right,
    augAt a ⦋0⦌ ≫ r = a.hom :=
  ⟨WidePushout.desc a.hom (fun _ ↦ 𝟙 _) fun _ ↦ Category.comp_id _, WidePushout.head_desc _ _ _ _⟩
end Conerve

variable (B : BigHSite.{u}) (a : Arrow CommRingCat.{u})

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The spectrum of the source ring in the big site. -/
@[expose] public def base (hX : B.Contains (Spec a.left)) : B.Schemes := ⟨Spec a.left, hX⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The spectrum of a term of the Čech conerve over
the base. -/
@[expose] public def nerveObj (hX : B.Contains (Spec a.left))
    (hn : ∀ n, B.Contains (Spec (a.cechConerve.obj n)))
    (n : SimplexCategory) : Over (base B a hX) :=
  Over.mk (Y := (⟨Spec (a.cechConerve.obj n), hn n⟩ : B.Schemes)) ⟨Spec.map (augAt a n)⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The map on spectra given by a cosimplicial map. -/
@[expose] public def nerveMap (hX : B.Contains (Spec a.left))
    (hn : ∀ n, B.Contains (Spec (a.cechConerve.obj n)))
    {n k : SimplexCategory} (f : n ⟶ k) :
    nerveObj B a hX hn k ⟶ nerveObj B a hX hn n :=
  Over.homMk (⟨Spec.map (a.cechConerve.map f)⟩ :
    (⟨Spec (a.cechConerve.obj k), hn k⟩ : B.Schemes) ⟶ ⟨Spec (a.cechConerve.obj n), hn n⟩) (by
      refine ObjectProperty.hom_ext _ ?_
      exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (augAt_map a f)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The spectra of the terms of the Čech conerve as a
diagram over the base. -/
@[expose] public def nerveDiagram (hX : B.Contains (Spec a.left))
    (hn : ∀ n, B.Contains (Spec (a.cechConerve.obj n)))
    : SimplexCategory ⥤ (Over (base B a hX))ᵒᵖ where
  obj n := op (nerveObj B a hX hn n)
  map f := (nerveMap B a hX hn f).op
  map_id n := congrArg Quiver.Hom.op (Over.OverMorphism.ext (ObjectProperty.hom_ext _
    ((congrArg Spec.map (a.cechConerve.map_id n)).trans (Spec.map_id _))))
  map_comp f g := congrArg Quiver.Hom.op (Over.OverMorphism.ext (ObjectProperty.hom_ext _
    ((congrArg Spec.map (a.cechConerve.map_comp f g)).trans (Spec.map_comp _ _))))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The augmentation of the nerve to its base. -/
@[expose] public def nerveAug (hX : B.Contains (Spec a.left))
    (hn : ∀ n, B.Contains (Spec (a.cechConerve.obj n)))
    :
    (Functor.const SimplexCategory).obj (op (Over.mk (𝟙 (base B a hX)))) ⟶
      nerveDiagram B a hX hn where
  app n := (Over.homMk (⟨Spec.map (augAt a n)⟩ :
    (⟨Spec (a.cechConerve.obj n), hn n⟩ : B.Schemes) ⟶ base B a hX) (Category.comp_id _)).op
  naturality n k f := by
    refine Quiver.Hom.unop_inj (Over.OverMorphism.ext (ObjectProperty.hom_ext _ ?_))
    refine (Category.comp_id _).trans ?_
    exact (congrArg Spec.map (augAt_map a f)).symm.trans (Spec.map_comp _ _)

private theorem spec_natural {U : Scheme.{u}} {R S : CommRingCat.{u}} (f : R ⟶ S)
    (φ : S ⟶ Γ(U, ⊤)) : ΓSpec.adjunction.homEquiv U (op S) φ.op ≫ Spec.map f =
      ΓSpec.adjunction.homEquiv U (op R) (f ≫ φ).op :=
  (ΓSpec.adjunction.homEquiv_naturality_right φ.op f.op).symm

private theorem spec_surj {U : Scheme.{u}} {R : CommRingCat.{u}} (f : U ⟶ Spec R) :
    ∃ φ : R ⟶ Γ(U, ⊤), ΓSpec.adjunction.homEquiv U (op R) φ.op = f :=
  ⟨((ΓSpec.adjunction.homEquiv U (op R)).symm f).unop, Equiv.apply_symm_apply _ _⟩

private theorem spec_inj {U : Scheme.{u}} {R : CommRingCat.{u}} {f g : R ⟶ Γ(U, ⊤)}
    (h : ΓSpec.adjunction.homEquiv U (op R) f.op = ΓSpec.adjunction.homEquiv U (op R) g.op) :
    f = g :=
  Quiver.Hom.op_inj ((ΓSpec.adjunction.homEquiv U (op R)).injective h)

private theorem spec_lift {U : Scheme.{u}} {n : SimplexCategory} (g : U ⟶ Spec a.left)
    (φ : Fin (n.len + 1) → (U ⟶ Spec (a.cechConerve.obj ⦋0⦌)))
    (h : ∀ i, φ i ≫ Spec.map (augAt a ⦋0⦌) = g) :
    ∃ f : U ⟶ Spec (a.cechConerve.obj n), f ≫ Spec.map (augAt a n) = g ∧
      ∀ i, f ≫ Spec.map (a.cechConerve.map (SimplexCategory.const ⦋0⦌ n i)) = φ i := by
  obtain ⟨γ, rfl⟩ := spec_surj g
  choose ψ hψ using fun i ↦ spec_surj (φ i)
  obtain ⟨f, hf⟩ := conerve_lift a γ ψ fun i ↦ spec_inj (by
    rw [← h i, ← hψ i]; exact (spec_natural _ _).symm)
  have hq (i) := (spec_natural (a.cechConerve.map (SimplexCategory.const ⦋0⦌ n i)) f).trans
    ((congrArg (fun q ↦ ΓSpec.adjunction.homEquiv U _ (Quiver.Hom.op q)) (hf i)).trans (hψ i))
  refine ⟨_, ?_, hq⟩
  rw [← augAt_map a (SimplexCategory.const ⦋0⦌ n 0), Spec.map_comp, ← Category.assoc, hq, h]

private theorem spec_ext {U : Scheme.{u}} {n : SimplexCategory}
    {f g : U ⟶ Spec (a.cechConerve.obj n)}
    (h : ∀ i, f ≫ Spec.map (a.cechConerve.map (SimplexCategory.const ⦋0⦌ n i)) =
      g ≫ Spec.map (a.cechConerve.map (SimplexCategory.const ⦋0⦌ n i))) : f = g := by
  obtain ⟨f, rfl⟩ := spec_surj f
  obtain ⟨g, rfl⟩ := spec_surj g
  have : f = g := conerve_ext a fun i ↦ by
    have := spec_inj ((spec_natural _ f).symm.trans ((h i).trans (spec_natural _ g)))
    rw [← leg_const, Category.assoc, Category.assoc, this]
  rw [this]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The nerve has the universal property of a
Čech nerve. -/
public theorem nerve_isCech (hX : B.Contains (Spec a.left))
    (hn : ∀ n, B.Contains (Spec (a.cechConerve.obj n)))
    : IsCech (nerveDiagram B a hX hn) (nerveAug B a hX hn) where
  lift n U g φ h := by
    obtain ⟨f, hg, hf⟩ := spec_lift a (n := n) g.left.hom (fun i ↦ (φ i).left.hom) fun i ↦
      congrArg (fun q ↦ q.left.hom) (h i)
    refine ⟨Over.homMk ⟨f⟩ (ObjectProperty.hom_ext _ ?_), fun i ↦
      Over.OverMorphism.ext (ObjectProperty.hom_ext _ (hf i))⟩
    exact hg.trans (congrArg InducedCategory.Hom.hom ((Category.comp_id _).symm.trans (Over.w g)))
  ext n U f g h := Over.OverMorphism.ext (ObjectProperty.hom_ext _ (spec_ext a fun i ↦
    congrArg (fun q ↦ q.left.hom) (h i)))

end Masullo.Complete.BettiLattices.FormalGluing.Support
