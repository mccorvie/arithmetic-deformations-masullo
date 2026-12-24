module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalModelMorphisms
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Pruning_Imports

/-!
# Stable images of systems with finite étale transition maps

Paper: Complete, Theorem I.3.5.3.1, p. 102. Scholze1, Proposition 3.13.
Pruning is universal for maps from admissible systems. Surjectivity
on the test system lets us check an entire family of image conditions
on one stage, even when their finite witnesses vary with the chart.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open ProEtale AnalyticSite AnalyticEtale

section

variable {I : Type} [SmallCategory I] [IsCofiltered I] (F : I ⥤ Type)

private def stable (i : I) : Set (F.obj i) :=
  ⋂ k : Over i, Set.range (F.map k.hom)

private theorem stableMap {i j : I} (a : i ⟶ j) {x : F.obj i} (hx : x ∈ stable F i) :
    F.map a x ∈ stable F j := by
  apply Set.mem_iInter.mpr
  intro k
  obtain ⟨l, b, c, _⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk a) k
  obtain ⟨y, hy⟩ := Set.mem_iInter.mp hx (Over.mk b.left)
  change F.map b.left y = x at hy
  refine ⟨F.map c.left y, ?_⟩
  have e : c.left ≫ k.hom = b.left ≫ a := (Over.w c).trans (Over.w b).symm
  rw [← hy]
  exact ConcreteCategory.congr_hom
    ((F.map_comp _ _).symm.trans ((congrArg F.map e).trans (F.map_comp _ _))) y

private theorem stableLift (h : ∀ {i j} (a : i ⟶ j) (y : F.obj j),
    (F.map a ⁻¹' {y}).Finite) {i j : I} (a : i ⟶ j) {y : F.obj j} (hy : y ∈ stable F j) :
    ∃ x ∈ stable F i, F.map a x = y := by
  let V : Over j ⥤ Type := {
    obj k := {z : F.obj k.left // F.map k.hom z = y}
    map {k l} b := ↾fun z => ⟨F.map b.left z.val, by
      exact (ConcreteCategory.congr_hom ((F.map_comp _ _).symm.trans
        (congrArg F.map (Over.w b))) z.val).trans z.property⟩
    map_id k := by
      ext z
      exact ConcreteCategory.congr_hom (F.map_id k.left) z.val
    map_comp b c := by
      ext z
      exact ConcreteCategory.congr_hom (F.map_comp b.left c.left) z.val }
  have (k : Over j) : Finite (V.obj k) := (h k.hom y).to_subtype
  have (k : Over j) : Nonempty (V.obj k) := by
    obtain ⟨z, hz⟩ := Set.mem_iInter.mp hy k
    exact ⟨z, hz⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system V
  refine ⟨(s (Over.mk a)).val, Set.mem_iInter.mpr fun k => ?_, (s (Over.mk a)).property⟩
  let b : Over.mk (k.hom ≫ a) ⟶ Over.mk a := Over.homMk k.hom rfl
  exact ⟨(s (Over.mk (k.hom ≫ a))).val, congrArg Subtype.val (hs b)⟩

end

section

variable {C : Type 1} [Category.{0} C] {I J : Type} [SmallCategory I] [SmallCategory J]
    [IsCofiltered J] {X Y Z : Pro C} (S : Data C)
    (A : Stages X I) (B : Stages Y J)

local notation "P" => ProEtale.points S

private theorem factorsStage (A : Stages X J) {U : C} (a : X ⟶ (constPro C).obj U) :
    ∃ (i : J) (d : A.F.obj i ⟶ U), a = A.π.app i ≫ (constPro C).map d := by
  let c : Cone (A.F ⋙ constPro C) := Cone.mk X A.π
  let t : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone c
  have ht : IsColimit t := isColimitCoconeLeftOpOfCone _ A.lim
  obtain ⟨i, b, hb⟩ := Tower.factor ht (A := op U) a.unop
  obtain ⟨d, rfl⟩ := Ind.yoneda.map_surjective b
  exact ⟨i.unop, d.unop, congrArg Quiver.Hom.op hb.symm⟩

private theorem stageRange (hB : ∀ {i j} (a : i ⟶ j), S.transition (B.F.map a))
    {i j : J} {U V : C} (d : B.F.obj i ⟶ U) (b : B.F.obj j ⟶ V) (f : V ⟶ U)
    (e : B.π.app i ≫ (constPro C).map d = B.π.app j ≫ (constPro C).map (b ≫ f)) :
    Set.range ((P).map d) ⊆ Set.range ((P).map f) := by
  let c : Cone (B.F ⋙ constPro C) := Cone.mk Y B.π
  let t : Cocone (B.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone c
  have ht : IsColimit t := isColimitCoconeLeftOpOfCone _ B.lim
  obtain ⟨k, r, s, hs⟩ := Rooted.eventually ht (i := op i) (j := op j)
    (Ind.yoneda.map d.op) (Ind.yoneda.map (b ≫ f).op) (congrArg Quiver.Hom.unop e)
  have eq : B.F.map r.unop ≫ d = B.F.map s.unop ≫ b ≫ f := by
    apply (constPro C).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact congrArg Quiver.Hom.op hs
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := (S.covering_iff _).mp (hB r.unop).2 x
  refine ⟨(P).map b ((P).map (B.F.map s.unop) y), ?_⟩
  have h := congrArg (ProEtale.points S).map eq.symm
  simp only [Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h y

private theorem factorsIntoStable (hY : objects S Y) (a : Y ⟶ X) (i : I)
    {U : C} (j : U ⟶ A.F.obj i)
    (h : ∀ {V : C} (d : V ⟶ A.F.obj i),
      Set.range ((P).map d) ⊆ stable (A.F ⋙ P) i → ∃ b, b ≫ j = d) :
    ∃ b, b ≫ (constPro C).map j = a ≫ A.π.app i := by
  obtain ⟨J, _, _, D, hD⟩ := Stages.of_mem S hY
  obtain ⟨k, d, hd⟩ := factorsStage D (a ≫ A.π.app i)
  have hs : Set.range ((P).map d) ⊆ stable (A.F ⋙ P) i := by
    apply Set.subset_iInter
    intro l
    obtain ⟨r, b, hb⟩ := factorsStage D (a ≫ A.π.app l.left)
    apply stageRange S D hD d b (A.F.map l.hom)
    have hw : A.π.app l.left ≫ (constPro C).map (A.F.map l.hom) = A.π.app i :=
      (Cone.mk X A.π).w l.hom
    rw [← hd, Functor.map_comp, ← Category.assoc, ← hb, Category.assoc, hw]
  obtain ⟨b, rfl⟩ := h d hs
  exact ⟨D.π.app k ≫ (constPro C).map b, by rw [hd, Functor.map_comp, Category.assoc]⟩

variable [HasFiniteLimits C] {A} {D : Stages Z I} {f : Z ⟶ X} {j : D.F ⟶ A.F}

private theorem monoStages (hj : ∀ i, Mono (j.app i)) (hf : D.Represents A f j) : Mono f := by
  constructor
  intro W a b h
  apply D.lim.hom_ext
  intro i
  apply (cancel_mono ((constPro C).map (j.app i))).mp
  simp only [Category.assoc]
  change a ≫ D.π.app i ≫ _ = b ≫ D.π.app i ≫ _
  rw [← hf i, ← Category.assoc, ← Category.assoc, h]

private theorem factorStages (hj : ∀ i, Mono (j.app i)) (hf : D.Represents A f j)
    (h : ∀ i {V : C} (d : V ⟶ A.F.obj i),
      Set.range ((P).map d) ⊆ stable (A.F ⋙ P) i → ∃ b, b ≫ j.app i = d)
    (hY : objects S Y) (a : Y ⟶ X) : ∃ b, b ≫ f = a := by
  choose l hl using fun i => factorsIntoStable S A hY a i (j.app i) (h i)
  let c : Cone (D.F ⋙ constPro C) := {
    pt := Y
    π := {
      app := l
      naturality := by
        intro i k r
        erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map]
        apply (cancel_mono ((constPro C).map (j.app k))).mp
        have hw : A.π.app i ≫ (constPro C).map (A.F.map r) = A.π.app k :=
          (Cone.mk X A.π).w r
        rw [hl, Category.assoc, ← Functor.map_comp, j.naturality, Functor.map_comp,
          ← Category.assoc, hl, Category.assoc, hw] } }
  refine ⟨D.lim.lift c, A.lim.hom_ext fun i => ?_⟩
  simp only [Category.assoc]
  change D.lim.lift c ≫ f ≫ A.π.app i = _
  rw [hf i, ← Category.assoc]
  exact (congrArg (· ≫ (constPro C).map (j.app i)) (D.lim.fac c i)).trans (hl i)

end

section

variable {I : Type} [SmallCategory I] [IsCofiltered I] {X Y : AdicSpace.{0}} (m : Y ⟶ X)
    (F : I ⥤ AnalyticEtale X)

local notation "P" => AnalyticEtale.points X
local notation "Q" => AnalyticEtale.points Y
local notation "E" h:max => baseChange m h
local notation "S" h:max => ProEtale.analyticData X h
local notation "T" h:max => ProEtale.analyticData Y h

private theorem cutAt (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hF : ∀ {i j} (r : i ⟶ j), analyticFiniteEtale X (F.map r)) (i : I) :
    ∃ (W : AnalyticEtale X) (j : W ⟶ F.obj i), Mono j ∧ analyticFiniteEtale X j ∧
      Function.Injective ((P).map j) ∧ Set.range ((P).map j) = stable (F ⋙ P) i ∧
      (∀ {V} (a : V ⟶ F.obj i), Set.range ((P).map a) ⊆ stable (F ⋙ P) i → ∃ b, b ≫ j = a) ∧
      (∀ {V} (a : V ⟶ (E hY).obj (F.obj i)),
        Set.range ((Q).map a) ⊆ stable ((F ⋙ E hY) ⋙ Q) i → ∃ b, b ≫ (E hY).map j = a) := by
  obtain ⟨W, j, hj, hfin, hm, he, hu, hv⟩ := pruneChart m hX hY
    (fun k : Over i => F.map k.hom) (fun k => hF _)
  refine ⟨W, j, hj, hfin, hm, he, ?_, ?_⟩
  · intro V a ha
    apply hu
    rw [he]
    exact ha
  · intro V a ha
    apply hv
    rw [he]
    rintro _ ⟨x, rfl⟩
    apply Set.mem_iInter.mpr
    intro k
    obtain ⟨y, hy⟩ := Set.mem_iInter.mp (ha ⟨x, rfl⟩) k
    refine ⟨(proj m hY (F.obj k.left)).hom.base y, ?_⟩
    change ((toAdic Y).map ((E hY).map (F.map k.hom))).hom.base y =
      ((toAdic Y).map a).hom.base x at hy
    erw [← AdicSpace.comp_hom_base_apply, ← baseChange_proj,
      AdicSpace.comp_hom_base_apply, hy]
    rfl

private theorem cutDiagram (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic)
    (hF : ∀ {i j} (r : i ⟶ j), analyticFiniteEtale X (F.map r)) :
    ∃ (G : I ⥤ AnalyticEtale X) (u : G ⟶ F), (∀ i, Mono (u.app i)) ∧
      (∀ {i j} (r : i ⟶ j), (S hX).transition (G.map r)) ∧
      (∀ i {V} (a : V ⟶ F.obj i), Set.range ((P).map a) ⊆ stable (F ⋙ P) i →
        ∃ b, b ≫ u.app i = a) ∧
      (∀ i {V} (a : V ⟶ (E hY).obj (F.obj i)),
        Set.range ((Q).map a) ⊆ stable ((F ⋙ E hY) ⋙ Q) i → ∃ b, b ≫ (E hY).map (u.app i) = a) := by
  choose W j hm hf hi he ha hb using cutAt m F hX hY hF
  have maps (i k : I) (r : i ⟶ k) : ∃ b, b ≫ j k = j i ≫ F.map r := by
    apply ha
    rintro _ ⟨x, rfl⟩
    rw [Functor.map_comp]
    exact stableMap (F ⋙ P) r (show (P).map (j i) x ∈ stable (F ⋙ P) i by
      rw [← he]; exact ⟨x, rfl⟩)
  choose d hd using maps
  let G : I ⥤ AnalyticEtale X := {
    obj := W
    map := fun {i k} => d i k
    map_id i := by
      apply (cancel_mono (j i)).mp
      rw [hd, F.map_id, Category.comp_id, Category.id_comp]
    map_comp := by
      intro i k l r s
      apply (cancel_mono (j l)).mp
      rw [hd, F.map_comp, Category.assoc, hd, ← Category.assoc (d i k r), hd, Category.assoc] }
  refine ⟨G, ⟨j, hd⟩, hm, ?_, ha, hb⟩
  intro i k r
  refine ⟨analyticFiniteCancel X (hf k) ?_, ?_⟩
  · change analyticFiniteEtale X (d i k r ≫ j k)
    rw [hd]
    exact (analyticFiniteEtale X).comp_mem _ _ (hf i) (hF r)
  · change Function.Surjective ((P).map (d i k r))
    intro y
    have finite {a b : I} (s : a ⟶ b) (x : (F ⋙ P).obj b) :
        ((F ⋙ P).map s ⁻¹' {x}).Finite :=
      (AffinoidFiniteEtale.geom (hF s)
        ((F.obj b).etale.isLocallyNoetherianAnalytic_source hX)).finite_preimage_singleton x
    obtain ⟨x, hx, eq⟩ := stableLift (F ⋙ P) finite r
      (show (P).map (j k) y ∈ stable (F ⋙ P) k by rw [← he]; exact ⟨y, rfl⟩)
    rw [← he] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨z, hi k ?_⟩
    have e := congrArg (AnalyticEtale.points X).map (hd i k r)
    rw [Functor.map_comp, Functor.map_comp] at e
    exact (ConcreteCategory.congr_hom e z).trans eq

end

section

variable {I : Type} [SmallCategory I] [IsCofiltered I] {X Y : AdicSpace.{0}}
    (m : Y ⟶ X) {Z : Pro (AnalyticEtale X)} (A : Stages Z I)

local notation "E" h:max => baseChange m h
local notation "S" h:max => ProEtale.analyticData X h
local notation "T" h:max => ProEtale.analyticData Y h

/-- The pruned tower is a subobject of the ambient limit. It has the
same maps *from admissible towers*, both before and after base change. -/
theorem prune (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hF : ∀ {i j} (r : i ⟶ j), analyticFiniteEtale X (A.F.map r)) :
    ∃ (U : Pro (AnalyticEtale X)) (f : U ⟶ Z), objects (S hX) U ∧ Mono f ∧
      (∀ {V} (_ : objects (S hX) V) (a : V ⟶ Z), ∃ b, b ≫ f = a) ∧
      (∀ {V} (_ : objects (T hY) V) (a : V ⟶ (Pro.map (E hY)).obj Z),
        ∃ b, b ≫ (Pro.map (E hY)).map f = a) := by
  have := finiteLimits hX
  have := finiteLimits hY
  have := baseChange_preservesFiniteLimits m hX hY
  obtain ⟨G, u, hu, hG, ha, hb⟩ := cutDiagram m A.F hX hY hF
  let D : Stages (limit (G ⋙ constPro _)) I :=
    ⟨G, (limit.cone _).π, limit.isLimit _⟩
  let c := (Cone.postcompose (Functor.whiskerRight u (constPro _))).obj
    (limit.cone (G ⋙ constPro _))
  let f := A.lim.lift c
  have hf : D.Represents A f u := fun i => A.lim.fac c i
  refine ⟨_, f, D.mem _ hG, monoStages hu hf, ?_, ?_⟩
  · intro V hV a
    exact factorStages (S hX) hu hf ha hV a
  · intro V hV a
    exact factorStages (T hY) (A := mappedStages (E hY) A) (D := mappedStages (E hY) D)
      (j := Functor.whiskerRight u (E hY)) (fun i => (E hY).map_mono (u.app i))
      (mappedRepresents (E hY) hf) hb hV a

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
