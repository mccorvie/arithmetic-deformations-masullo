module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Amitsur_Alternating
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Cartan

/-!
# Filtered colimits of integral functions and their reductions

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS §5.2. Test the universal
property against a ring. A map out of the integral functions is a map of
presheaves out of the ind-object representing the system of stages.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale Stacks.CechSite

variable {C : Type 1} [Category.{0} C] (Γ : Cᵒᵖ ⥤ CommRingCat.{0})

section Representation

local notation "H" => Functor.leftOp (Pro.extend Γ.rightOp)
variable (T : CommRingCat.{0})
local notation "R" => unopUnop C ⋙ Γ.rightOp ⋙ coyoneda.obj (op (op T))
local notation "L" X:max => Pro.stages X
local notation "D₀" X:max => Pro.diagram Γ.rightOp X ⋙ coyoneda.obj (op (op T))
local notation "pts" => Pro.extend Γ.rightOp ⋙ coyoneda.obj (op (op T))

private def toMaps (X : Pro C) (x : (D₀ X).sections) :
    L X ⟶ R where
  app A := ↾fun v => x.val (op (CostructuredArrow.mk (yonedaEquiv.symm v)))
  naturality {A B} f := by
    ext v
    let a := CostructuredArrow.mk (yonedaEquiv.symm v)
    let b := CostructuredArrow.mk (yonedaEquiv.symm ((L X).map f v))
    have he : yoneda.map f.unop ≫ a.hom = b.hom := by
      apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality']
      exact (congrArg ((L X).map f) (yonedaEquiv.apply_symm_apply v)).trans
        (yonedaEquiv.apply_symm_apply _).symm
    let t : b ⟶ a := CostructuredArrow.homMk f.unop he
    exact (x.property t.op).symm

private def ofMaps (X : Pro C) (v : L X ⟶ R) : (D₀ X).sections := by
  refine ⟨fun a => v.app _ (yonedaEquiv a.unop.hom), ?_⟩
  intro a b f
  have h : (L X).map f.unop.left.op (yonedaEquiv a.unop.hom) =
      yonedaEquiv b.unop.hom := by
    rw [yonedaEquiv_naturality, CostructuredArrow.w]
  exact (v.naturality_apply f.unop.left.op (yonedaEquiv a.unop.hom)).symm.trans
    (congrArg (v.app _) h)


private def represent (X : Pro C) : (pts).obj X ≃ (L X ⟶ R) :=
  let t := isLimitOfPreserves (coyoneda.obj (op (op T))) (limit.isLimit (Pro.diagram Γ.rightOp X))
  (Types.isLimitEquivSections t).trans
    { toFun := toMaps Γ T X
      invFun := ofMaps Γ T X
      left_inv := by
        intro x
        apply Subtype.ext
        funext a
        change x.val (op (CostructuredArrow.mk
          (yonedaEquiv.symm (yonedaEquiv a.unop.hom)))) = x.val a
        rw [Equiv.symm_apply_apply]
        rfl
      right_inv := by
        intro v
        ext A x
        change v.app A (yonedaEquiv (yonedaEquiv.symm x)) = v.app A x
        rw [Equiv.apply_symm_apply] }

private theorem represent_eval (X : Pro C) (x : (pts).obj X) {A : Cᵒᵖ}
    (a : yoneda.obj A ⟶ L X) :
    (represent Γ T X x).app (op A) (yonedaEquiv a) =
      x ≫ limit.π (Pro.diagram Γ.rightOp X) (op (CostructuredArrow.mk a)) := by
  change x ≫ limit.π (Pro.diagram Γ.rightOp X)
    (op (CostructuredArrow.mk (yonedaEquiv.symm (yonedaEquiv a)))) = _
  rw [Equiv.symm_apply_apply]

private theorem represent_map {X Y : Pro C} (f : X ⟶ Y) (x : (pts).obj X) :
    represent Γ T Y ((pts).map f x) =
      (Ind.inclusion _).map f.unop ≫ represent Γ T X x := by
  ext A a
  obtain ⟨a, rfl⟩ := (yonedaEquiv (X := A.unop) (F := L Y)).surjective a
  refine (represent_eval Γ T Y ((pts).map f x) a).trans ?_
  refine Eq.trans ?_ (represent_eval Γ T X x
    (a ≫ (Ind.inclusion _).map f.unop)).symm
  exact (Category.assoc x _ _).trans (congrArg (x ≫ ·)
    (Pro.extend_map_π Γ.rightOp f (op (CostructuredArrow.mk a))))

private def representHom (X : (Pro C)ᵒᵖ) :
    ((H).obj X ⟶ T) ≃ (L X.unop ⟶ R) :=
  (opEquiv (op T) ((Pro.extend Γ.rightOp).obj X.unop)).symm.trans (represent Γ T X.unop)

private theorem represent_comp {X Y : (Pro C)ᵒᵖ} (f : X ⟶ Y) (g : (H).obj Y ⟶ T) :
    representHom Γ T X ((H).map f ≫ g) =
      (Ind.inclusion _).map f.unop.unop ≫ representHom Γ T Y g :=
  represent_map Γ T f.unop g.op

end Representation

variable {I : Type} [SmallCategory I]
local notation "H" => Functor.leftOp (Pro.extend Γ.rightOp)

private def integralColimit [IsCofiltered I] {F : I ⥤ Pro C} {c : Cone F}
    (hc : IsLimit c) : IsColimit ((H).mapCocone c.op) := by
  let K := Ind.inclusion Cᵒᵖ
  let h := isColimitOfPreserves K (isColimitCoconeLeftOpOfCone _ hc)
  let lift (s : Cocone (F.op ⋙ H)) : Cocone (F.leftOp ⋙ K) :=
    { pt := unopUnop C ⋙ Γ.rightOp ⋙ coyoneda.obj (op (op s.pt))
      ι := { app i := representHom Γ s.pt _ (s.ι.app i)
             naturality := by
               intro i j f
               erw [Functor.const_obj_map, Category.comp_id, ← represent_comp Γ s.pt (F.op.map f)]
               exact congrArg (representHom Γ s.pt _) (s.w f) } }
  refine ⟨fun s => (representHom Γ s.pt _).symm (h.desc (lift s)), ?_, ?_⟩
  · intro s i
    apply (representHom Γ s.pt _).injective
    erw [represent_comp, Equiv.apply_symm_apply]
    exact h.fac (lift s) i
  · intro s m hm
    apply (representHom Γ s.pt _).injective
    erw [Equiv.apply_symm_apply]
    apply h.uniq (lift s)
    intro i
    exact (represent_comp Γ s.pt (c.op.ι.app i) m).symm.trans
      (congrArg (representHom Γ s.pt _) (hm i))

section Divisibility

/-- A divisibility relation in a filtered colimit holds at some later stage. -/
theorem eventualDvd [IsFiltered I] {F : I ⥤ CommRingCat.{0}} {c : Cocone F}
    (hc : IsColimit c) {i : I} (x y : F.obj i)
    (h : c.ι.app i x ∣ c.ι.app i y) :
    ∃ (j : I) (f : i ⟶ j), F.map f x ∣ F.map f y := by
  have ht := isColimitOfPreserves (forget CommRingCat) hc
  obtain ⟨z, hz⟩ := h
  obtain ⟨j, w, hw⟩ := Types.jointly_surjective_of_isColimit ht z
  obtain ⟨k, a, b, _⟩ := IsFilteredOrEmpty.cocone_objs i j
  have he : c.ι.app k (F.map a y) = c.ι.app k (F.map a x * F.map b w) := by
    rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      c.w, c.w]
    exact hz.trans (congrArg (c.ι.app i x * ·) hw.symm)
  obtain ⟨l, d, hd⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht
    (F.map a y) (F.map a x * F.map b w)).mp he
  refine ⟨l, a ≫ d, F.map d (F.map b w), ?_⟩
  rw [F.map_comp, CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_mul]
  exact hd

end Divisibility

variable [HasFiniteLimits C] (S : Data C) [IsCofiltered I]
variable {F : I ⥤ (objects S).FullSubcategory} {c : Cone F}

/-- Integral functions on the limit, with the given projections. -/
def integralIsColimit (hc : IsLimit (Functor.mapCone (objects S).ι c)) :
    IsColimit ((integralPresheaf S Γ).mapCocone c.op) :=
  integralColimit Γ hc

/-- Reduction modulo p on a small cofiltered limit of site objects.
The limit hypothesis is on the underlying pro-objects. -/
def modIsColimit (p : ℕ) [Fact p.Prime] (hc : IsLimit (Functor.mapCone (objects S).ι c)) :
    IsColimit ((modPresheaf S Γ p).mapCocone c.op) := by
  have ht := integralIsColimit Γ S hc
  have : PreservesFilteredColimitsOfSize.{0,0} (forget CommRingCat.{1}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget CommRingCat.{1})
  have : ReflectsColimit (F.op ⋙ modPresheaf S Γ p) (forget CommRingCat.{1}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (forget CommRingCat.{1})
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨y, rfl⟩ := modClass_surjective S Γ p (op c.pt) x
    obtain ⟨i, z, hz⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget CommRingCat) ht) y
    refine ⟨i, modClass S Γ p _ z, ?_⟩
    exact (congrArg (modClass S Γ p _) hz.symm).trans
      (modClass_map S Γ p (c.op.ι.app i) z).symm
  · intro i x y h
    obtain ⟨a, rfl⟩ := modClass_surjective S Γ p (F.op.obj i) x
    obtain ⟨b, rfl⟩ := modClass_surjective S Γ p (F.op.obj i) y
    let g := (integralPresheaf S Γ).map (c.op.ι.app i)
    have hd : g p ∣ g (a - b) := by
      rw [map_natCast, map_sub, ← modClass_eq S Γ p]
      exact (modClass_map S Γ p (c.op.ι.app i) a).symm.trans
        (h.trans (modClass_map S Γ p (c.op.ι.app i) b))
    obtain ⟨j, f, hf⟩ := eventualDvd ht (i := i) p (a - b) hd
    refine ⟨j, f, ?_⟩
    rw [map_natCast, map_sub] at hf
    exact (modClass_map S Γ p (F.op.map f) a).trans
      (((modClass_eq S Γ p).mpr hf).trans (modClass_map S Γ p (F.op.map f) b).symm)

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.TowerGeometry
