module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Comparison
public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Descent_Imports

/-!
# Descent to étale stages

Paper: Scholze1, Lemma 3.16 and Corollary 3.17(i), p. 27.
We retain the legs of the filtered colimit computing the left Kan extension.
Thus equality of two restrictions can be checked after a change of stage.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow

section

variable {I : Type} [SmallCategory I] [IsCofiltered I]
    {T : I ⥤ Type} {c : Cone T}

private theorem ontoLeg (hc : IsLimit c)
    (h : ∀ {i j} (f : i ⟶ j) (x : T.obj j),
      (T.map f ⁻¹' {x}).Finite ∧ (T.map f ⁻¹' {x}).Nonempty)
    (i : I) : Function.Surjective (c.π.app i) := by
  intro x
  let D : Over i ⥤ Type := {
    obj j := ↥(T.map j.hom ⁻¹' {x})
    map {j k} f := ↾fun y => ⟨T.map f.left y.val, by
      change T.map k.hom (T.map f.left y.val) = x
      rw [← ConcreteCategory.comp_apply, ← T.map_comp, Over.w]
      exact y.property⟩
    map_id j := by
      ext y
      exact ConcreteCategory.congr_hom (T.map_id _) y.val
    map_comp f g := by
      ext y
      exact ConcreteCategory.congr_hom (T.map_comp _ _) y.val }
  have (j : Over i) : Finite (D.obj j) := (h j.hom x).1.to_subtype
  have (j : Over i) : Nonempty (D.obj j) := (h j.hom x).2.to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system D
  have hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  obtain ⟨y, hy, _⟩ := (Types.isLimit_iff _).mp ⟨hc'⟩ (fun j => (s j).val)
    (fun f => congrArg Subtype.val (hs f))
  refine ⟨y, (hy (Over.mk (𝟙 i))).trans ?_⟩
  have he : T.map (𝟙 i) (s (Over.mk (𝟙 i))).val = x := (s (Over.mk (𝟙 i))).property
  rwa [T.map_id, ConcreteCategory.id_apply] at he

end

variable {C : Type 1} [Category.{0} C] (S : Data C)

local notation "D" => ObjectProperty.FullSubcategory (objects S)
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "H" => proPoints S

section

variable {I : Type} [SmallCategory I] {U : (objects S).FullSubcategory} (A : Stages U.obj I)

/-- A projection in the full subcategory. -/
@[expose] def leg (i : I) : U ⟶ (ν S).obj (A.F.obj i) :=
  ObjectProperty.homMk (A.π.app i)

/-- Compatibility of projections with the transitions of the presentation. -/
theorem leg_comp {i j : I} (f : i ⟶ j) :
    leg S A i ≫ (ν S).map (A.F.map f) = leg S A j := by
  apply (objects S).ι.map_injective
  exact (Cone.mk U.obj A.π).w f

private def stageIndex : Iᵒᵖ ⥤ CostructuredArrow (ν S).op (op U) where
  obj i := CostructuredArrow.mk (Y := op (A.F.obj i.unop)) (leg S A i.unop).op
  map f := CostructuredArrow.homMk (A.F.op.map f) (congrArg Quiver.Hom.op (leg_comp S A f.unop))

variable [IsCofiltered I]

/-- Represent any map to a constant object at one stage. -/
theorem factor {B : C} (g : U ⟶ (ν S).obj B) :
    ∃ (i : I) (d : A.F.obj i ⟶ B), leg S A i ≫ (ν S).map d = g := by
  let c : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone (Cone.mk U.obj A.π)
  have hc : IsColimit c := isColimitCoconeLeftOpOfCone _ A.lim
  obtain ⟨i, a, ha⟩ := Tower.factor hc (A := op B) g.hom.unop
  obtain ⟨d, rfl⟩ := Ind.yoneda.map_surjective a
  exact ⟨i.unop, d.unop, (objects S).ι.map_injective (congrArg Quiver.Hom.op ha)⟩

private theorem stageFinal : (stageIndex S A).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro f
    obtain ⟨i, a, ha⟩ := factor S A (B := f.left.unop) f.hom.unop
    exact ⟨op i, ⟨CostructuredArrow.homMk a.op (congrArg Quiver.Hom.op ha)⟩⟩
  · intro f i g k
    let c : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone (Cone.mk U.obj A.π)
    have hc : IsColimit c := isColimitCoconeLeftOpOfCone _ A.lim
    have w := (CostructuredArrow.w g).trans (CostructuredArrow.w k).symm
    obtain ⟨j, r, s, he⟩ := Rooted.eventually hc (i := i) (j := i)
      (Ind.yoneda.map g.left) (Ind.yoneda.map k.left)
      (congrArg (fun l => l.unop.hom.unop) w)
    obtain ⟨l, t, ht⟩ := IsFilteredOrEmpty.cocone_maps r s
    have he' := congrArg (· ≫ (A.F.op ⋙ Ind.yoneda).map t) he
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ht] at he'
    simp only [Functor.comp_map] at he'
    erw [← Ind.yoneda.map_comp, ← Ind.yoneda.map_comp] at he'
    exact ⟨l, s ≫ t, CostructuredArrow.hom_ext _ _ (Ind.yoneda.map_injective he')⟩

variable (F : Sheaf (EtaleSite S) Ab)

/-- The actual leg of the Kan extension at a map to a constant object. -/
@[expose] def fromStage {B : C} (f : U ⟶ (ν S).obj B) :
    F.obj.obj (op B) ⟶ (stagePresheaf S F).obj (op U) :=
  ((ν S).op.lanUnit.app F.obj).app (op B) ≫ (stagePresheaf S F).map f.op

/-- Paper: Scholze1, Lemma 3.16, p. 27. The canonical restrictions form
a colimit cocone for any presentation, including those of fibre products. -/
def stageColimit :
    IsColimit (Cocone.mk ((stagePresheaf S F).obj (op U))
      (F := A.F.op ⋙ F.obj) {
        app := fun i => fromStage S F (leg S A i.unop)
        naturality := by
          intro i j f
          let e := (stageIndex S A).map f
          exact ((Functor.LeftExtension.mk ((ν S).op.leftKanExtension F.obj)
            ((ν S).op.leftKanExtensionUnit F.obj)).coconeAt (op U)).ι.naturality e }) := by
  have := stageFinal S A
  exact (Functor.Final.isColimitWhiskerEquiv (stageIndex S A) _).symm
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (ν S).op F.obj (op U))

end

section

variable {I : Type} [SmallCategory I] [IsCofiltered I]
  {U V : (objects S).FullSubcategory} (F : Sheaf (EtaleSite S) Ab)
  (A : Stages U.obj I) {B T : C}

private instance filteredForget : PreservesFilteredColimitsOfSize.{0, 0} (forget Ab) :=
  preservesFilteredColimitsOfSize_of_univLE.{1, 1, 0, 0} _

/-- Every section is represented at a stage, with its canonical restriction. -/
private theorem represented (x : (stagePresheaf S F).obj (op U)) :
    ∃ (i : I) (y : F.obj.obj (op (A.F.obj i))), fromStage S F (leg S A i) y = x := by
  obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget Ab) (stageColimit S A F)) x
  exact ⟨i.unop, y, hy⟩

private theorem eventual_eq {i : I} (x y : F.obj.obj (op (A.F.obj i)))
    (e : fromStage S F (leg S A i) x = fromStage S F (leg S A i) y) :
    ∃ (j : I) (f : j ⟶ i), F.obj.map (A.F.map f).op x = F.obj.map (A.F.map f).op y := by
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (forget Ab) (stageColimit S A F)) (i := op i) x y).mp e
  exact ⟨j.unop, f.unop, hf⟩

private theorem precomp (g : V ⟶ U) (p : U ⟶ (ν S).obj B) (x : F.obj.obj (op B)) :
    (stagePresheaf S F).map g.op (fromStage S F p x) = fromStage S F (g ≫ p) x := by
  unfold fromStage
  rw [op_comp, Functor.map_comp]
  rfl

private theorem postcomp (p : U ⟶ (ν S).obj B) (d : B ⟶ T) (x : F.obj.obj (op T)) :
    fromStage S F (p ≫ (ν S).map d) x = fromStage S F p (F.obj.map d.op x) := by
  let α := (ν S).op.lanUnit.app F.obj
  have e : F.obj.map d.op ≫ α.app (op B) =
      α.app (op T) ≫ (stagePresheaf S F).map ((ν S).map d).op := α.naturality d.op
  unfold fromStage
  erw [op_comp, Functor.map_comp, ← Category.assoc, ← e]
  rfl

end

variable [HasFiniteLimits C]

/-- The properties used for pointwise descent. The finite fibre condition
is imposed only on transition maps in the presentations. -/
structure Geometry : Prop where
  products : FibreProducts S
  lifts : FiniteLifts S
  etale {A B : C} (d : A ⟶ B) : S.etale d
  finite {A B : C} (d : A ⟶ B) : S.transition d →
    ∀ x, ((ProEtale.points S).map d ⁻¹' {x}).Finite

open TauCeti AnalyticSite

/-- The point-lifting and finiteness properties of the analytic site. -/
theorem analyticGeometry (X : AdicSpace.{0}) (hX : X.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    Geometry (analyticData X hX) := by
  let := AnalyticEtale.finiteLimits hX
  refine ⟨analyticFibreProducts X hX, analyticFiniteLifts X hX,
    fun d => AnalyticEtale.etale_map hX d, ?_⟩
  intro A B d hd x
  exact (analyticFinite_le_adic X hX d hd.1).finite_preimage_singleton x

section

variable {U V : (objects S).FullSubcategory} {B T : C}

@[expose] def constantPoints : ν S ⋙ proPoints S ≅ ProEtale.points S :=
  Functor.isoWhiskerRight (Pro.extendConst S.space) (forget TopCat)

/-- Projection to the ordinary points of a constant. -/
@[expose] def project (p : U ⟶ (ν S).obj B) : (H).obj U → (ProEtale.points S).obj B :=
  fun x => (constantPoints S).hom.app B ((H).map p x)

/-- Postcomposition on a constant target acts by the ordinary point map. -/
theorem project_map (p : U ⟶ (ν S).obj B) (d : B ⟶ T) (x : (H).obj U) :
    project S (p ≫ (ν S).map d) x = (ProEtale.points S).map d (project S p x) := by
  unfold project
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom ((constantPoints S).hom.naturality d) _

/-- Projection commutes with changes of source. -/
theorem project_comp (g : V ⟶ U) (p : U ⟶ (ν S).obj B) (x : (H).obj V) :
    project S (g ≫ p) x = project S p ((H).map g x) := by
  unfold project
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

/-- Surjectivity on points holds for arbitrary cofiltered presentations
with finite surjective transitions. -/
theorem project_onto (G : Geometry S) {I : Type} [SmallCategory I] [IsCofiltered I]
    (A : Stages U.obj I) (h : ∀ {i j} (f : i ⟶ j), S.transition (A.F.map f))
    (i : I) : Function.Surjective (project S (leg S A i)) := by
  apply ontoLeg (A.pointLimit S) _ i
  intro j k f x
  exact ⟨G.finite _ (h f) x, (S.covering_iff _).mp (h f).2 x⟩

end

section

variable {U : (objects S).FullSubcategory} {B : C} (F : Sheaf (EtaleSite S) Ab)

private theorem forget_sheaf {E : Type 1} [Category.{0} E] {J : GrothendieckTopology E}
    (M : Sheaf J Ab) : Presieve.IsSheaf J (M.obj ⋙ forget Ab) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).mp M.property)

private theorem detecting (p : U ⟶ (ν S).obj B)
    (x y : F.obj.obj (op B)) (e : fromStage S F p x = fromStage S F p y)
    (z : (H).obj U) :
    ∃ (T : C) (d : T ⟶ B), F.obj.map d.op x = F.obj.map d.op y ∧
      project S p z ∈ Set.range ((ProEtale.points S).map d) := by
  obtain ⟨I, _, _, A, hA⟩ := Stages.of_mem S U.property
  obtain ⟨i, d, rfl⟩ := factor S A p
  rw [postcomp, postcomp] at e
  obtain ⟨j, f, hf⟩ := eventual_eq S F A _ _ e
  refine ⟨_, A.F.map f ≫ d, ?_, project S (leg S A j) z, ?_⟩
  · rw [op_comp, F.obj.map_comp]
    exact hf
  · rw [← project_map, (ν S).map_comp, ← Category.assoc, leg_comp]

private theorem distinguish (G : Geometry S) (x y : F.obj.obj (op B))
    (h : ∀ b : (ProEtale.points S).obj B, ∃ (U : D) (p : U ⟶ (ν S).obj B),
      fromStage S F p x = fromStage S F p y ∧ b ∈ Set.range (project S p)) : x = y := by
  let R := Presheaf.equalizerSieve (F := F.obj) (X := op B) x y
  have hr : R.arrows ∈ families S.etale (ProEtale.points S) B := by
    refine (mem_families _ _).mpr ⟨fun _ _ _ => G.etale _, fun b => ?_⟩
    obtain ⟨U, p, e, z, rfl⟩ := h b
    exact detecting S F p x y e z
  apply ((forget_sheaf F).isSheafFor R.arrows
    (Precoverage.generate_mem_toGrothendieck hr)).isSeparatedFor.ext
  exact fun _ _ hd => hd

local notation "η" => toSheafify (ProEtaleSite S) (stagePresheaf S F)

private theorem leg_injective (G : Geometry S) (p : U ⟶ (ν S).obj B)
    (hp : Function.Surjective (project S p)) :
    Function.Injective ((η).app (op U) ∘ fromStage S F p) := by
  intro x y e
  have h := Presheaf.equalizerSieve_mem (ProEtaleSite S) η
    (X := op U) (fromStage S F p x) (fromStage S F p y) e
  apply distinguish S F G
  intro b
  obtain ⟨u, rfl⟩ := hp b
  obtain ⟨V, g, hg, _, v, rfl⟩ := (refinement S G.products _).mp h u
  refine ⟨V, g ≫ p, ?_, v, project_comp S g p v⟩
  rw [← precomp, ← precomp]
  exact hg

/-- Separatedness on the whole site, without any quasi-compactness assumption. -/
theorem toSheafify_injective (G : Geometry S) (U : D) :
    Function.Injective ((η).app (op U)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨I, _, _, A, hA⟩ := Stages.of_mem S U.property
  obtain ⟨i, y, rfl⟩ := represented S F A x
  have hy : y = 0 := by
    apply leg_injective S F G _ (project_onto S G A hA i)
    rw [Function.comp_apply, Function.comp_apply, hx, map_zero, map_zero]
  rw [hy, map_zero]

end

section

local notation "P" => Pro.space S.space ⋙ forget TopCat

variable {L M N A B R : Pro C}

private theorem surjective_pullback (G : Geometry S) (hL : objects S L) (hM : objects S M)
    (hN : objects S N) (f : L ⟶ N) (g : M ⟶ N)
    (hf : Function.Surjective ((P).map f)) :
    Function.Surjective ((P).map (pullback.snd f g)) := by
  intro x
  obtain ⟨y, hy⟩ := hf ((P).map g x)
  obtain ⟨z, _, hz⟩ := proLift S G.lifts hL hM hN f g y x hy
  exact ⟨z, hz⟩

private theorem onto_of_factor {T : Pro C} {e : T ⟶ M} {s : L ⟶ M}
    (d : T ⟶ L) (hd : d ≫ s = e) (he : Function.Surjective ((P).map e)) :
    Function.Surjective ((P).map s) := by
  rw [← hd, Functor.map_comp] at he
  intro x
  obtain ⟨z, hz⟩ := he x
  exact ⟨_, hz⟩

/-- Lifts to a fibre product need not be unique on points. Lift twice,
first along one leg of the product of constants, then along the other. -/
private theorem square_onto (G : Geometry S)
    (hL : objects S L) (hM : objects S M) (hA : objects S A) (hB : objects S B)
    (hR : objects S R) {a : R ⟶ A} {b : R ⟶ B} {d : A ⟶ N} {e : B ⟶ N}
    (sq : IsPullback a b d e) (ha : IsProEtale S a)
    (p : L ⟶ A) (q : M ⟶ B) (hp : Function.Surjective ((P).map p))
    (hq : Function.Surjective ((P).map q))
    {f : L ⟶ N} {g : M ⟶ N} (ef : p ≫ d = f) (eg : q ≫ e = g)
    (t : pullback f g ⟶ R)
    (ht : t ≫ a = pullback.fst f g ≫ p) (kt : t ≫ b = pullback.snd f g ≫ q) :
    Function.Surjective ((P).map t) := by
  let u := pullback.fst p a
  let v := pullback.snd p a
  let r := pullback.fst q (v ≫ b)
  let s := pullback.snd q (v ≫ b)
  have hw : u ≫ p = v ≫ a := pullback.condition
  have hz : r ≫ q = s ≫ v ≫ b := pullback.condition
  have w : (s ≫ u) ≫ f = r ≫ g := by
    rw [← ef, ← eg, Category.assoc, ← Category.assoc u, hw, ← Category.assoc r,
      hz, Category.assoc, Category.assoc, Category.assoc, sq.w]
  have hu := G.products.closure.mem S _ ((IsProEtale S).pullback_fst p a ha) hL
  have hv := surjective_pullback S G hL hR hA p a hp
  have hs := surjective_pullback S G hM hu hB q (v ≫ b) hq
  refine onto_of_factor S (e := s ≫ v) (pullback.lift _ _ w) ?_ ?_
  · apply sq.hom_ext
    · rw [Category.assoc, ht, pullback.lift_fst_assoc, Category.assoc, hw, Category.assoc]
    · rw [Category.assoc, kt, pullback.lift_snd_assoc, hz, Category.assoc]
  · rw [Functor.map_comp]
    exact hv.comp hs

end

section

variable {U V : (objects S).FullSubcategory} {A B T : C}

private theorem onto_map (p : U ⟶ (ν S).obj A) (hp : Function.Surjective (project S p)) :
    Function.Surjective ((H).map p) := by
  intro x
  obtain ⟨z, hz⟩ := hp ((constantPoints S).hom.app A x)
  exact ⟨z, (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app A)).1 hz⟩

private theorem onto_project (p : U ⟶ (ν S).obj A) (hp : Function.Surjective ((H).map p)) :
    Function.Surjective (project S p) :=
  (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app A)).2.comp hp

private theorem overlap (G : Geometry S) (f : U ⟶ (ν S).obj T) (g : V ⟶ (ν S).obj T)
    (hf : IsProEtale S f.hom)
    (p : U ⟶ (ν S).obj A) (q : V ⟶ (ν S).obj B) (d : A ⟶ T) (e : B ⟶ T)
    (ef : p ≫ (ν S).map d = f) (eg : q ≫ (ν S).map e = g)
    (hp : Function.Surjective (project S p)) (hq : Function.Surjective (project S q)) :
    ∃ (W : D) (a : W ⟶ U) (b : W ⟶ V) (t : W ⟶ (ν S).obj (pullback d e)),
      a ≫ f = b ≫ g ∧ t ≫ (ν S).map (pullback.fst d e) = a ≫ p ∧
      t ≫ (ν S).map (pullback.snd d e) = b ≫ q ∧ Function.Surjective (project S t) := by
  let W : D := ⟨_, G.products.closure.mem S _
    ((IsProEtale S).pullback_snd f.hom g.hom hf) V.property⟩
  let a : W ⟶ U := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let b : W ⟶ V := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  have h : a ≫ f = b ≫ g := (objects S).hom_ext pullback.condition
  have sq := (IsPullback.of_hasPullback d e).map (ν S)
  have w : (a ≫ p) ≫ (ν S).map d = (b ≫ q) ≫ (ν S).map e := by
    rw [Category.assoc, ef, Category.assoc, eg, h]
  let t := sq.lift _ _ w
  have ht := sq.lift_fst _ _ w
  have kt := sq.lift_snd _ _ w
  refine ⟨W, a, b, t, h, ht, kt, onto_project S t ?_⟩
  exact square_onto S G U.property V.property (constant_mem S A) (constant_mem S B)
    (constant_mem S _) ((IsPullback.of_hasPullback d e).map (constPro C))
    (const_isProEtale S (G.etale _)) p.hom q.hom (onto_map S p hp) (onto_map S q hq)
    (f := f.hom) (g := g.hom) (congrArg (objects S).ι.map ef)
    (congrArg (objects S).ι.map eg) t.hom
    (congrArg (objects S).ι.map ht)
    (congrArg (objects S).ι.map kt)

end

section

variable (F : Sheaf (EtaleSite S) Ab)
  {U V : (objects S).FullSubcategory} {T A B : C}

local notation "P" => stagePresheaf S F

private theorem presentation (G : Geometry S) (f : U ⟶ (ν S).obj T)
    (x : (P).obj (op U)) :
    ∃ (A : C) (p : U ⟶ (ν S).obj A) (d : A ⟶ T) (y : F.obj.obj (op A)),
      p ≫ (ν S).map d = f ∧ Function.Surjective (project S p) ∧ fromStage S F p y = x := by
  obtain ⟨I, _, _, L, hL⟩ := Stages.of_mem S U.property
  obtain ⟨i, d, rfl⟩ := factor S L f
  obtain ⟨j, y, rfl⟩ := represented S F L x
  obtain ⟨k, r, s, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  refine ⟨_, leg S L k, L.F.map r ≫ d, F.obj.map (L.F.map s).op y, ?_,
    project_onto S G L hL k, ?_⟩
  · rw [Functor.map_comp, ← Category.assoc, leg_comp]
  · rw [← postcomp, leg_comp]

private theorem match_at_stage (G : Geometry S) (f : U ⟶ (ν S).obj T)
    (g : V ⟶ (ν S).obj T) (hf : IsProEtale S f.hom)
    (p : U ⟶ (ν S).obj A) (q : V ⟶ (ν S).obj B) (d : A ⟶ T) (e : B ⟶ T)
    (ef : p ≫ (ν S).map d = f) (eg : q ≫ (ν S).map e = g)
    (hp : Function.Surjective (project S p)) (hq : Function.Surjective (project S q))
    (x : F.obj.obj (op A)) (y : F.obj.obj (op B))
    (h : ∀ (W : D) (a : W ⟶ U) (b : W ⟶ V), a ≫ f = b ≫ g →
      (P).map a.op (fromStage S F p x) = (P).map b.op (fromStage S F q y))
    (Z : C) (a : Z ⟶ A) (b : Z ⟶ B) (w : a ≫ d = b ≫ e) :
    F.obj.map a.op x = F.obj.map b.op y := by
  obtain ⟨W, u, v, t, uv, ht, kt, st⟩ := overlap S G f g hf p q d e ef eg hp hq
  have hh : F.obj.map (pullback.fst d e).op x = F.obj.map (pullback.snd d e).op y := by
    apply leg_injective S F G t st
    rw [Function.comp_apply, Function.comp_apply, ← postcomp, ← postcomp, ht, kt,
      ← precomp, ← precomp, h W u v uv]
  have k := congrArg (F.obj.map (pullback.lift _ _ w).op) hh
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, pullback.lift_fst,
    pullback.lift_snd] at k
  exact k

private theorem glue_constants (G : Geometry S) {ι : Type*} {Y : ι → D}
    (f : ∀ i, Y i ⟶ (ν S).obj T)
    (he : ∀ i, IsProEtale S (f i).hom)
    (hc : ∀ t : (H).obj ((ν S).obj T), ∃ i, t ∈ Set.range ((H).map (f i)))
    (x : ∀ i, (P).obj (op (Y i)))
    (hx : Presieve.Arrows.Compatible ((P) ⋙ forget Ab) f x) :
    ∃ z : (P).obj (op ((ν S).obj T)), ∀ i, (P).map (f i).op z = x i := by
  choose B p d y hd hp hy using fun i => presentation S F G (f i) (x i)
  have hr : Presieve.ofArrows B d ∈ families S.etale (ProEtale.points S) T := by
    refine (mem_families _ _).mpr ⟨fun _ _ _ => G.etale _, fun b => ?_⟩
    obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((constantPoints S).hom.app T)).2 b
    obtain ⟨i, z, rfl⟩ := hc t
    refine ⟨_, d i, .mk i, project S (p i) z, ?_⟩
    rw [← project_map, hd]
    rfl
  have hm : Presieve.Arrows.Compatible (F.obj ⋙ forget Ab) d y := by
    intro i j
    apply match_at_stage S F G (f i) (f j) (he i) (p i) (p j) (d i) (d j)
      (hd i) (hd j) (hp i) (hp j)
    intro W u v w
    rw [hy, hy]
    exact hx i j W u v w
  obtain ⟨z, hz, _⟩ := (Presieve.isSheafFor_arrows_iff _ d).mp
    ((forget_sheaf F).isSheafFor _ (Precoverage.generate_mem_toGrothendieck hr)) y hm
  refine ⟨fromStage S F (𝟙 _) z, fun i => ?_⟩
  have hi : F.obj.map (d i).op z = y i := hz i
  rw [precomp, Category.comp_id, ← hd i, postcomp, hi, hy]

end

section

variable (F : Sheaf (EtaleSite S) Ab) {U : (objects S).FullSubcategory}

local notation "P" => stagePresheaf S F
local notation "η" => toSheafify (ProEtaleSite S) (P)
local notation "M" => Functor.obj (presheafToSheaf (ProEtaleSite S) Ab) (P)

private theorem natural {V : D} (f : V ⟶ U) (x : (P).obj (op U)) :
    (η).app (op V) ((P).map f.op x) = (M).obj.map f.op ((η).app (op U) x) :=
  ConcreteCategory.congr_hom ((η).naturality f.op) x

private theorem iso_of_glue (G : Geometry S) (Q : Type 1 → Prop)
    (select : ∀ (R : Sieve U), R ∈ ProEtaleSite S U →
      ∃ (ι : Type 1) (_ : Q ι) (Y : ι → D) (f : ∀ i, Y i ⟶ U), (∀ i, R (f i)) ∧
        (∀ i, IsProEtale S (f i).hom) ∧ (∀ t : (H).obj U, ∃ i, t ∈ Set.range ((H).map (f i))))
    (glue : ∀ {ι : Type 1}, Q ι → ∀ {Y : ι → D} (f : ∀ i, Y i ⟶ U),
      (∀ i, IsProEtale S (f i).hom) →
      (∀ t : (H).obj U, ∃ i, t ∈ Set.range ((H).map (f i))) →
      ∀ x : ∀ i, (P).obj (op (Y i)), Presieve.Arrows.Compatible ((P) ⋙ forget Ab) f x →
      ∃ z : (P).obj (op U), ∀ i, (P).map (f i).op z = x i) :
    IsIso ((η).app (op U)) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨toSheafify_injective S F G U, ?_⟩
  intro s
  have h := Presheaf.imageSieve_mem (ProEtaleSite S) η (U := op U) s
  obtain ⟨ι, hi, Y, f, hf, he, hc⟩ := select _ h
  have hr := (family_iff S Y f).mpr ⟨fun i => (arrows_iff S G.products.closure _).mpr (he i), hc⟩
  have ex (i : ι) :
      ∃ x : (P).obj (op (Y i)), (η).app _ x = (M).obj.map (f i).op s := hf i
  choose x hx using ex
  have hm : Presieve.Arrows.Compatible ((P) ⋙ forget Ab) f x := by
    intro i j W u v w
    apply toSheafify_injective S F G W
    change (η).app _ ((P).map u.op (x i)) = (η).app _ ((P).map v.op (x j))
    rw [natural, natural, hx, hx, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, w]
  obtain ⟨z, hz⟩ := glue hi f he hc x hm
  refine ⟨z, ((forget_sheaf (M)).isSheafFor _
    (covers S hr)).isSeparatedFor.ext ?_⟩
  rintro V g ⟨i⟩
  exact (natural S F (f i) z).symm.trans ((congrArg ((η).app _) (hz i)).trans (hx i))

/-- Paper: Scholze1, Lemma 3.16, p. 27. At constant objects no finiteness
of the covering family is necessary. -/
theorem constant_isIso (G : Geometry S) (T : C) :
    IsIso ((η).app (op ((ν S).obj T))) :=
  by
    apply iso_of_glue S F G (fun _ => True) _ (fun _ => glue_constants S F G)
    intro R h
    choose Y f hf he hs using (refinement S G.products _).mp h
    exact ⟨ULift.{1} ((H).obj ((ν S).obj T)), trivial, fun i => Y i.down, fun i => f i.down,
      fun i => hf i.down, fun i => he i.down, fun t => ⟨⟨t⟩, hs t⟩⟩

end

/-- Paper: Scholze1, Corollary 3.17(i), p. 27, in degree zero.
The unit is invertible for every abelian étale sheaf. -/
theorem analytic_unit (X : AdicSpace.{0}) (hX : X.IsLocallyNoetherianAnalytic)
    (F : Sheaf (EtaleSite (analyticData X hX)) Ab) :
    letI := AnalyticEtale.finiteLimits hX
    IsIso ((stageUnit (analyticData X hX)).app F) := by
  let := AnalyticEtale.finiteLimits hX
  exact stageUnit_isIso _ F fun T => constant_isIso _ F (analyticGeometry X hX) T.unop

section

variable {ι : Type*} {U : (objects S).FullSubcategory}
    {Y : ι → (objects S).FullSubcategory} (f : ∀ i, Y i ⟶ U)

private theorem align_some (s : Finset ι) :
    ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (B : Stages U.obj I),
      (∀ {j k} (r : j ⟶ k), S.transition (B.F.map r)) ∧
      ∀ i ∈ s, ∃ (A : Stages (Y i).obj I) (d : A.F ⟶ B.F), A.Represents B (f i).hom d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨I, _, _, B, hB⟩ := Stages.of_mem S U.property
    exact ⟨I, inferInstance, inferInstance, B, hB, fun i h => (Finset.notMem_empty i h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨I, _, _, B, hB, h⟩ := ih
    obtain ⟨J, _, _, A, _⟩ := Stages.of_mem S (Y i).property
    obtain ⟨K, _, _, L, R, _, _, a, ha⟩ := A.align B (f i).hom
    refine ⟨K, inferInstance, inferInstance, B.reindex R, fun r => hB (R.map r), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨_, a, ha⟩
    · obtain ⟨T, d, hd⟩ := h j hj
      exact ⟨T.reindex R, Functor.whiskerLeft R d, hd.reindex R⟩

/-- A common index for a finite family. The presentation of the base
retains its finite étale surjective transition maps. -/
theorem align_family [Finite ι] :
    ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (B : Stages U.obj I)
      (A : ∀ i, Stages (Y i).obj I) (d : ∀ i, (A i).F ⟶ B.F),
      (∀ {j k} (r : j ⟶ k), S.transition (B.F.map r)) ∧
      ∀ i, (A i).Represents B (f i).hom (d i) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨I, _, _, B, hB, h⟩ := align_some S f Finset.univ
  choose A d hd using fun i => h i (Finset.mem_univ i)
  exact ⟨I, inferInstance, inferInstance, B, A, d, hB, hd⟩

end

section

variable (F : Sheaf (EtaleSite S) Ab) {I : Type} [SmallCategory I] [IsCofiltered I]
  {U V W : (objects S).FullSubcategory}
  {A : Stages V.obj I} {B : Stages U.obj I} {T : Stages W.obj I}
  {f : V ⟶ U} {g : W ⟶ U} {d : A.F ⟶ B.F} {e : T.F ⟶ B.F}

local notation "P" => stagePresheaf S F

/-- A levelwise representative gives commuting squares on the site. -/
theorem map_leg (h : A.Represents B f.hom d) (i : I) :
    f ≫ leg S B i = leg S A i ≫ (ν S).map (d.app i) :=
  (objects S).hom_ext (h i)

private theorem stage_restrict {i j : I} (r : j ⟶ i)
    (x : F.obj.obj (op (A.F.obj i))) :
    fromStage S F (leg S A j) (F.obj.map (A.F.map r).op x) =
      fromStage S F (leg S A i) x := by
  rw [← postcomp, leg_comp]

/-- A matching equation at a stage. -/
private def Matches {L M N : C} (a : L ⟶ N) (b : M ⟶ N)
    (x : F.obj.obj (op L)) (y : F.obj.obj (op M)) : Prop :=
  ∀ (Z : C) (p : Z ⟶ L) (q : Z ⟶ M), p ≫ a = q ≫ b → F.obj.map p.op x = F.obj.map q.op y

private theorem match_later {i j : I} (r : j ⟶ i)
    (x : F.obj.obj (op (A.F.obj i))) (y : F.obj.obj (op (T.F.obj i)))
    (h : Matches S F (d.app i) (e.app i) x y) :
    Matches S F (d.app j) (e.app j) (F.obj.map (A.F.map r).op x)
      (F.obj.map (T.F.map r).op y) := by
  intro Z a b w
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← F.obj.map_comp, ← op_comp, ← op_comp]
  apply h
  rw [Category.assoc, d.naturality, Category.assoc, e.naturality, ← Category.assoc, w,
    Category.assoc]

private theorem match_on_fibre {Z : (objects S).FullSubcategory} (L : Stages Z.obj I)
    {p : L.F ⟶ A.F} {q : L.F ⟶ T.F} (a : Z ⟶ V) (b : Z ⟶ W)
    (hp : L.Represents A a.hom p) (hq : L.Represents T b.hom q)
    (sq : ∀ i, IsPullback (p.app i) (q.app i) (d.app i) (e.app i))
    (i : I) (x : F.obj.obj (op (A.F.obj i))) (y : F.obj.obj (op (T.F.obj i)))
    (w : (P).map a.op (fromStage S F (leg S A i) x) =
        (P).map b.op (fromStage S F (leg S T i) y)) :
    ∃ (j : I) (r : j ⟶ i), Matches S F (d.app j) (e.app j)
      (F.obj.map (A.F.map r).op x) (F.obj.map (T.F.map r).op y) := by
  rw [precomp, precomp, map_leg S (f := a) (A := L) hp, map_leg S (f := b) (A := L) hq,
    postcomp, postcomp] at w
  obtain ⟨j, r, hr⟩ := eventual_eq S F (U := Z) L _ _ w
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← F.obj.map_comp, ← op_comp, ← op_comp, p.naturality, q.naturality] at hr
  refine ⟨j, r, ?_⟩
  intro R u v huv
  have k := congrArg (F.obj.map ((sq j).lift _ _ huv).op) hr
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
    ← F.obj.map_comp, ← op_comp, ← op_comp, (sq j).lift_fst_assoc, (sq j).lift_snd_assoc,
    op_comp, op_comp, F.obj.map_comp, F.obj.map_comp] at k
  exact k

private theorem eventual_match (G : Geometry S) (hf : IsProEtale S f.hom)
    (hd : A.Represents B f.hom d) (he : T.Represents B g.hom e)
    (i : I) (x : F.obj.obj (op (A.F.obj i))) (y : F.obj.obj (op (T.F.obj i)))
    (h : ∀ (Z : D) (a : Z ⟶ V) (b : Z ⟶ W), a ≫ f = b ≫ g →
      (P).map a.op (fromStage S F (leg S A i) x) =
        (P).map b.op (fromStage S F (leg S T i) y)) :
    ∃ (j : I) (r : j ⟶ i), Matches S F (d.app j) (e.app j)
      (F.obj.map (A.F.map r).op x) (F.obj.map (T.F.map r).op y) := by
  let Z : D := ⟨_, G.products.closure.mem S _
    ((IsProEtale S).pullback_snd f.hom g.hom hf) W.property⟩
  let a : Z ⟶ V := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let b : Z ⟶ W := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  obtain ⟨L, p, q, hp, hq, sq⟩ := Stages.fibreStages hd he
  exact match_on_fibre S F (Z := Z) (d := d) (e := e) L a b hp hq sq i x y
    (h Z a b ((objects S).hom_ext pullback.condition))

end

section

variable (F : Sheaf (EtaleSite S) Ab) {I : Type} [SmallCategory I] [IsCofiltered I]
    {ι : Type*} [Finite ι] {U : (objects S).FullSubcategory}
    {Y : ι → (objects S).FullSubcategory} (f : ∀ i, Y i ⟶ U)
    (B : Stages U.obj I) (A : ∀ i, Stages (Y i).obj I)
    (d : ∀ i, (A i).F ⟶ B.F)

local notation "P" => stagePresheaf S F

private theorem common_stage (x : ∀ i, (P).obj (op (Y i))) :
    ∃ (j : I) (y : ∀ i, F.obj.obj (op ((A i).F.obj j))),
      ∀ i, fromStage S F (leg S (A i) j) (y i) = x i := by
  classical
  let := Fintype.ofFinite ι
  choose k z hz using fun i => represented S F (A i) (x i)
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image k)
  let r (i : ι) : j ⟶ k i := (hj (Finset.mem_image_of_mem k (Finset.mem_univ i))).some
  exact ⟨j, fun i => F.obj.map ((A i).F.map (r i)).op (z i),
    fun i => (stage_restrict S F (A := A i) (r i) (z i)).trans (hz i)⟩

private theorem common_match (G : Geometry S) (hf : ∀ i, IsProEtale S (f i).hom)
    (hd : ∀ i, (A i).Represents B (f i).hom (d i))
    (x : ∀ i, (P).obj (op (Y i))) (hx : Presieve.Arrows.Compatible ((P) ⋙ forget Ab) f x) :
    ∃ (j : I) (y : ∀ i, F.obj.obj (op ((A i).F.obj j))),
      (∀ i, fromStage S F (leg S (A i) j) (y i) = x i) ∧
      Presieve.Arrows.Compatible (F.obj ⋙ forget Ab) (fun i => (d i).app j) y := by
  obtain ⟨j, y, hy⟩ := common_stage S F A x
  have h (t : ι × ι) : ∃ (k : I) (r : k ⟶ j),
      Matches S F ((d t.1).app k) ((d t.2).app k)
        (F.obj.map ((A t.1).F.map r).op (y t.1)) (F.obj.map ((A t.2).F.map r).op (y t.2)) := by
    apply eventual_match S F G (hf t.1) (hd t.1) (hd t.2)
    intro W a b w
    rw [hy, hy]
    exact hx t.1 t.2 W a b w
  choose k r hr using h
  obtain ⟨l, a, b, hb⟩ := IsCofiltered.wideCospan r
  refine ⟨l, fun i => F.obj.map ((A i).F.map a).op (y i),
    fun i => (stage_restrict S F (A := A i) a (y i)).trans (hy i), ?_⟩
  intro i m
  have e := match_later S F (A := A i) (T := A m) (B := B) (d := d i) (e := d m)
    (b (i, m)) _ _ (hr (i, m))
  dsimp only
  rw [← hb (i, m), Functor.map_comp, Functor.map_comp, op_comp, op_comp,
    Functor.map_comp, Functor.map_comp]
  exact e

private theorem stage_cover (G : Geometry S) (hB : ∀ {j k} (r : j ⟶ k), S.transition (B.F.map r))
    (hd : ∀ i, (A i).Represents B (f i).hom (d i))
    (hc : ∀ x : (H).obj U, ∃ i, x ∈ Set.range ((H).map (f i))) (j : I) :
    Sieve.ofArrows _ (fun i => (d i).app j) ∈ EtaleSite S (B.F.obj j) := by
  apply Precoverage.generate_mem_toGrothendieck (J := families S.etale (ProEtale.points S))
  refine (mem_families _ _).mpr ⟨fun _ _ _ => G.etale _, fun x => ?_⟩
  obtain ⟨u, rfl⟩ := project_onto S G B hB j x
  obtain ⟨i, z, rfl⟩ := hc u
  refine ⟨_, _, .mk i, project S (leg S (A i) j) z, ?_⟩
  rw [← project_map, ← map_leg S (hd i), project_comp]

/-- Descent for a finite family of eligible arrows. -/
private theorem finite_glue (G : Geometry S) (hf : ∀ i, IsProEtale S (f i).hom)
    (hc : ∀ x : (H).obj U, ∃ i, x ∈ Set.range ((H).map (f i)))
    (x : ∀ i, (P).obj (op (Y i))) (hx : Presieve.Arrows.Compatible ((P) ⋙ forget Ab) f x) :
    ∃ z : (P).obj (op U), ∀ i, (P).map (f i).op z = x i := by
  obtain ⟨I, _, _, B, A, d, hB, hd⟩ := align_family S f
  obtain ⟨j, y, hy, hm⟩ := common_match S F f B A d G hf hd x hx
  have hr := stage_cover S f B A d G hB hd hc j
  obtain ⟨z, hz, _⟩ := (Presieve.isSheafFor_arrows_iff _ (fun i => (d i).app j)).mp
    ((forget_sheaf F).isSheafFor _ hr) y hm
  refine ⟨fromStage S F (leg S B j) z, fun i => ?_⟩
  have hi : F.obj.map ((d i).app j).op z = y i := hz i
  rw [precomp, map_leg S (hd i), postcomp, hi, hy]

end

section

variable {U : (objects S).FullSubcategory}

/-- A finite refinement by eligible arrows, in the site-theoretic
sense of quasi-compactness (SGA 4 VI 1.1). -/
private theorem finite_family (G : Geometry S) (hU : (ProEtaleSite S).IsQuasiCompactObject U)
    (R : Sieve U) (hR : R ∈ ProEtaleSite S U) :
    ∃ (ι : Type 1) (_ : Finite ι) (Y : ι → D) (f : ∀ i, Y i ⟶ U), (∀ i, R (f i)) ∧
      (∀ i, IsProEtale S (f i).hom) ∧ (∀ t : (H).obj U, ∃ i, t ∈ Set.range ((H).map (f i))) := by
  choose Y f hf he hs using (refinement S G.products _).mp hR
  let E : PreZeroHypercover.{1} U :=
    ⟨ULift.{1} ((H).obj U), fun i => Y i.down, fun i => f i.down⟩
  have hc : E.sieve₀ ∈ ProEtaleSite S U := by
    apply covers
    exact (family_iff S E.X E.f).mpr
      ⟨fun i => (arrows_iff S G.products.closure _).mpr (he i.down),
        fun t => ⟨⟨t⟩, hs t⟩⟩
  obtain ⟨B, φ, hb, hφ⟩ := hU E hc
  refine ⟨Set.range φ.s₀, hφ.to_subtype, fun i => E.X i.val, fun i => E.f i.val,
    fun i => hf i.val.down, fun i => he i.val.down, ?_⟩
  intro t
  obtain ⟨V, g, hg, _, z, rfl⟩ := (refinement S G.products _).mp hb t
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  refine ⟨⟨φ.s₀ i, Set.mem_range_self i⟩, (H).map (a ≫ φ.h₀ i) z, ?_⟩
  change (H).map (E.f (φ.s₀ i)) _ = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Category.assoc, φ.w₀]

variable (F : Sheaf (EtaleSite S) Ab)

local notation "P" => stagePresheaf S F
local notation "η" => toSheafify (ProEtaleSite S) (P)

/-- Paper: Scholze1, Lemma 3.16, p. 27. Sheafification does not change
sections on a quasi-compact object, for arbitrary abelian étale coefficients. -/
theorem qc_isIso (G : Geometry S) (hU : (ProEtaleSite S).IsQuasiCompactObject U) :
    IsIso ((η).app (op U)) := by
  refine iso_of_glue S F G Finite (finite_family S G hU) ?_
  intro ι hi Y f
  exact finite_glue S F f G

/-- Paper: Scholze1, Lemma 3.16, p. 27. All covering presieves on a
quasi-compact object satisfy descent, even with non-quasi-compact members. -/
theorem qc_isSheafFor (G : Geometry S) (hU : (ProEtaleSite S).IsQuasiCompactObject U)
    (R : Presieve U) (hR : Sieve.generate R ∈ ProEtaleSite S U) :
    Presieve.IsSheafFor ((P) ⋙ forget Ab) R := by
  let M := (presheafToSheaf (ProEtaleSite S) Ab).obj (P)
  let e : (P) ⋙ forget Ab ⟶ M.obj ⋙ forget Ab := Functor.whiskerRight η (forget Ab)
  have hinj (V : D) : Function.Injective (e.app (op V)) := toSheafify_injective S F G V
  have hi := qc_isIso S F G hU
  have hs : Function.Surjective (e.app (op U)) :=
    (ConcreteCategory.bijective_of_isIso ((η).app (op U))).2
  intro x hx
  obtain ⟨s, h, hu⟩ := (forget_sheaf M).isSheafFor R hR _ (hx.map e)
  obtain ⟨z, rfl⟩ := hs s
  refine ⟨z, ?_, fun y hy => hinj U (hu _ (hy.map e))⟩
  intro V f hf
  apply hinj V
  rw [NatTrans.naturality_apply]
  exact h _ hf

end

/-- Paper: Scholze1, Lemma 3.16, p. 27, for the analytic pro-étale site.
Any covering family of a quasi-compact object is effective for the stage presheaf. -/
theorem analytic_isSheafFor (X : AdicSpace.{0}) (hX : X.IsLocallyNoetherianAnalytic)
    (F : Sheaf (EtaleSite (analyticData X hX)) Ab)
    {U : (objects (analyticData X hX)).FullSubcategory}
    (hU : (ProEtaleSite (analyticData X hX)).IsQuasiCompactObject U)
    (R : Presieve U) (hR : Sieve.generate R ∈ ProEtaleSite (analyticData X hX) U) :
    Presieve.IsSheafFor (stagePresheaf (analyticData X hX) F ⋙ forget Ab) R := by
  let := AnalyticEtale.finiteLimits hX
  exact qc_isSheafFor _ F (analyticGeometry X hX) hU R hR

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
