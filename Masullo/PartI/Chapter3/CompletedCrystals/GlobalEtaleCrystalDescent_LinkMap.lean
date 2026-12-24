module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Link
public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Aligned

/-! # Comparison through a labelled refinement of the starting chart -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

local notation "Labels" Y:arg => Label (etaleRings Y)
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y
local notation "objAt" M:arg L:arg => Functor.obj (atRow (labelLevels _) L) M
variable {M : Cart (overLabels Y)} {L N J' : Labels Y}

namespace Link
variable {f : chartTest L ⟶ U} {g : chartTest L ⟶ V} {C : Cart (levelsAt V)}
  (D : Link f N) (o : OpenAt N U) (l : Move (leg f) (objAt M L) A)

theorem compare_left :
    ∃ m : Move (leg D.p) (objAt M D.T) A,
      ∀ i x, m.app i ((step M D.a).app i x) = l.app i x :=
  (step M D.a).factor l ((leg_comp D.a D.p).trans (congrArg leg D.eq))

/-- Move from the labelled open to the given module via this refinement. -/
@[expose] def via : Move (leg o.arrow) (objAt M N) A :=
  (step M D.b).comp (D.compare_left l).choose
    ((leg_comp D.b D.p).trans (congrArg leg (unique_from_open o.open_ _ _)))

private theorem step_square {S T : Labels Y} (e : L ⟶ S) (a : S ⟶ T)
    (u : L ⟶ T) (w : e ≫ a = u) (i x) :
    (step M a).app i ((step M e).app i x) = (step M u).app i x := by
  subst u
  exact (Evaluation.steps e a _ _).symm

theorem transport (E : Link g J') (t : OpenAt J' V) (m : Move (leg g) (objAt M L) C)
    (v : U ⟶ V) (z : Move (applyTest v) A C) (a : D.T ⟶ E.T) (b : N ⟶ J')
    (ha : D.a ≫ a = E.a) (hv : D.p ≫ v = asTest a ≫ E.p)
    (hz : ∀ i x, z.app i (l.app i x) = m.app i x) (i x) :
    z.app i ((D.via o l).app i x) = (E.via t m).app i ((step M b).app i x) := by
  have he : leg D.p ≫ applyTest v = (rows (labelLevels Y)).map a ≫ leg E.p :=
    (leg_post D.p v).trans ((congrArg leg hv).trans (leg_comp a E.p).symm)
  let c := (D.compare_left l).choose.comp z he
  let d := (step M a).comp (E.compare_left m).choose rfl
  have h (y) : c.app i y = d.app i y := by
    refine ((step M D.a).base i).unique (c.base i) (d.base i) (fun w => ?_) y
    exact (congrArg (z.app i) ((D.compare_left l).choose_spec i w)).trans ((hz i w).trans
      (((E.compare_left m).choose_spec i w).symm.trans
        (congrArg ((E.compare_left m).choose.app i) (step_square D.a a E.a ha i w).symm)))
  have hb := step_square (M := M) D.b a (b ≫ E.b) (label_unique o.open_ _ _) i x
  exact (h ((step M D.b).app i x)).trans (congrArg ((E.compare_left m).choose.app i)
    (hb.trans (Evaluation.steps b E.b i x)))

/-- A simultaneous receiving chart after enlarging the test generators.
One refinement is principal over the starting chart. The other may be
any affine étale chart with the specified factorization. -/
theorem common (E : Link f N) (h : D.Principal) :
    ∃ (V : Test Y) (v : U ⟶ V) (_ : IsPrincipal 1 v)
      (F : Link (f ≫ v) N) (a : D.T ⟶ F.T) (b : E.T ⟶ F.T),
      D.a ≫ a = F.a ∧ E.a ≫ b = F.a ∧
      D.p ≫ v = asTest a ≫ F.p ∧ E.p ≫ v = asTest b ≫ F.p := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨S,p,q,w,hq⟩ := inverse_image hr (asTest E.a)
  have hu : IsUnit (E.p.val.base.hom ((asTest E.a).val.base.hom r)) := by
    change IsUnit ((asTest E.a ≫ E.p).val.base.hom r)
    rw [E.eq,← D.eq]
    exact (principal_unit hr (dvd_refl r)).map D.p.val.base.hom.hom
  obtain ⟨V,u,v,e,hv,_⟩ := receive_more hq E.p hu
  obtain ⟨T,⟨k⟩⟩ := etale_test S (etale_on_open hq)
  obtain ⟨a,ha⟩ := asTest_full (p ≫ k.hom)
  obtain ⟨b,hb⟩ := asTest_full (q ≫ k.hom)
  have h₁ : D.a ≫ a = E.a ≫ b := by
    apply asTest_injective
    rw [asTest_comp,asTest_comp,ha,hb,← Category.assoc,w,Category.assoc]
  have h₂ : D.p ≫ v = p ≫ u := by
    apply principal_ext hr
    rw [← Category.assoc,D.eq,← Category.assoc,w,Category.assoc,e,← Category.assoc,E.eq]
  let F : Link (f ≫ v) N := ⟨T,D.a ≫ a,D.b ≫ a,k.inv ≫ u,by
    rw [asTest_comp,ha,Category.assoc,Category.assoc,k.hom_inv_id_assoc,← h₂,
      ← Category.assoc,D.eq]⟩
  refine ⟨V,v,hv,F,a,b,rfl,h₁.symm,?_,?_⟩
  · change _ = _ ≫ k.inv ≫ u
    rw [ha,Category.assoc,k.hom_inv_id_assoc,h₂]
  · change _ = _ ≫ k.inv ≫ u
    rw [hb,Category.assoc,k.hom_inv_id_assoc,e]

theorem independence (E : Link f N) (h : D.Principal) (i x) :
    (D.via o l).app i x = (E.via o l).app i x := by
  obtain ⟨V,v,hv,F,a,b,ha,hb,h₁,h₂⟩ := D.common E h
  let z := Move.unit (exists_extension (applyTest v)).some A
  let m := l.comp z (leg_post f v)
  classical
  refine detect_move (D.via o l) (E.via o l) {1}
    (by rw [Finset.coe_singleton,Ideal.span_singleton_one]) ?_ i x
  intro t ht
  obtain rfl := Finset.mem_singleton.mp ht
  exact ⟨V,v,hv,_,z,fun j y =>
    (D.transport o l F (o.post v) m v z a (𝟙 N) ha h₁ (fun _ _ => rfl) j y).trans
    (E.transport o l F (o.post v) m v z b (𝟙 N) hb h₂ (fun _ _ => rfl) j y).symm⟩

@[expose] def post (u : U ⟶ V) (w : f ≫ u = g) : Link g N :=
  ⟨D.T,D.a,D.b,D.p ≫ u,by rw [← Category.assoc,D.eq,w]⟩

theorem post_apply (v : U ⟶ V) (w : f ≫ v = g) (z : Move (applyTest v) A C)
    (m : Move (leg g) (objAt M L) C) (h : ∀ j y, z.app j (l.app j y) = m.app j y)
    (i x) :
    z.app i ((D.via o l).app i x) = ((D.post v w).via (o.post v) m).app i x := by
  have e : D.p ≫ v = asTest (𝟙 D.T) ≫ (D.post v w).p := by
    rw [asTest_id]
    exact (Category.id_comp (D.p ≫ v)).symm
  exact (D.transport o l (D.post v w) (o.post v) m v z (𝟙 D.T) (𝟙 N)
    (Category.comp_id _) e h i x).trans (congrArg _ (step_id M N i x))

@[expose] def pre {T : Labels Y} (a : T ⟶ L) {h : chartTest T ⟶ U}
    (e : asTest a ≫ f = h) : Link h N :=
  ⟨D.T,a ≫ D.a,D.b,D.p,by rw [asTest_comp,Category.assoc,D.eq,e]⟩

theorem pre_apply {T : Labels Y} (a : T ⟶ L) {h : chartTest T ⟶ U}
    (e : asTest a ≫ f = h) (m : Move (leg h) (objAt M T) A)
    (hm : ∀ j y, l.app j ((step M a).app j y) = m.app j y) (i x) :
    ((D.pre a e).via o m).app i x = (D.via o l).app i x := by
  let u := (D.pre a e).compare_left m
  let v := D.compare_left l
  refine ((step M (a ≫ D.a)).base i).unique (u.choose.base i) (v.choose.base i)
    (fun y => ?_) ((step M D.b).app i x)
  exact (u.choose_spec i y).trans ((hm i y).symm.trans
    ((v.choose_spec i _).symm.trans
      (congrArg (v.choose.app i) (Evaluation.steps a D.a i y).symm)))

@[expose] def smaller {H : Labels Y} (a : H ⟶ N) : Link f H :=
  ⟨D.T,D.a,a ≫ D.b,D.p,D.eq⟩

theorem smaller_apply {H : Labels Y} (a : H ⟶ N) (t : OpenAt H U) (i x) :
    ((D.smaller a).via t l).app i x = (D.via o l).app i ((step M a).app i x) := by
  have he : (D.smaller a).p ≫ 𝟙 _ = asTest (𝟙 D.T) ≫ D.p := by
    rw [asTest_id]
    exact (Category.comp_id D.p).trans (Category.id_comp D.p).symm
  refine (idle_app A i _).symm.trans ?_
  exact (D.smaller a).transport t l D o l _ (idle A) (𝟙 D.T) a (Category.comp_id _)
    he (fun _ _ => idle_app _ _ _) i x

end Link
end Rows
end Masullo.Complete.Crystals.EtaleDescent
