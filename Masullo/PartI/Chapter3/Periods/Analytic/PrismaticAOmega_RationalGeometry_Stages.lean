module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Stage_Pull
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Evaluation

/-!
# Residues on inverse images of ordinary opens

Paper: Complete I.3.5.3.1, pp. 102–103, via BMS §5 and Scholze §4.
Use the same cofiltered category for both opens and their intersection.
The cocones take values in the actual presheaf before sheafification.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ProEtaleAcyclicity

variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] (S : Data C)
  {U V W Z : (objects S).FullSubcategory} {I : Type} [SmallCategory I] [IsCofiltered I]

section Residues

variable (Γ : Cᵒᵖ ⥤ CommRingCat.{0}) (p : ℕ) [Fact p.Prime] (B : Stages U.obj I)

local notation "Q" => reduction p ⋙ liftRing

/-- Ordinary sections modulo p map to the residue presheaf by the stage projections. -/
@[expose] def residueCocone : Cocone (B.F.op ⋙ Γ ⋙ Q) where
  pt := (modPresheaf S Γ p).obj (op U)
  ι :=
    { app i := (Q).map (stageMap S Γ (leg S B i.unop))
      naturality i j f := by
        erw [Functor.const_obj_map, Category.comp_id]
        change (Q).map (Γ.map (B.F.map f.unop).op) ≫ (Q).map _ = _
        rw [← Functor.map_comp, stageMap_target, leg_comp] }

section

private def cls (A : CommRingCat.{0}) : A →+* (Q).obj A :=
  ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {(p : A)}))

private theorem cls_onto (A : CommRingCat.{0}) : Function.Surjective (cls p A) := by
  rintro ⟨x⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨y, rfl⟩

private theorem cls_map {A T : CommRingCat.{0}} (f : A ⟶ T) (x : A) :
    (Q).map f (cls p A x) = cls p T (f x) :=
  congrArg ULift.up (ModP.map_mk p f.hom x)

private theorem cls_eq {A : CommRingCat.{0}} (x y : A) :
    cls p A x = cls p A y ↔ (p : A) ∣ x - y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  exact ⟨fun h => congrArg ULift.down h, fun h => congrArg ULift.up h⟩

end

/-- The actual residue ring is the filtered colimit of ordinary residue rings.
Neither flat transition maps nor nonempty opens are required. -/
def residueColimit : IsColimit (residueCocone S Γ p B) := by
  have := reflectsFilteredColimitsOfSize_shrink.{0, 1, 0, 1} (forget CommRingCat.{1})
  refine isColimitOfReflects (forget CommRingCat.{1})
    (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · intro x
    obtain ⟨y, rfl⟩ := cls_onto p ((integralPresheaf S Γ).obj (op U)) x
    obtain ⟨i, z, rfl⟩ := stage_exists S Γ B y
    exact ⟨op i, cls p _ z, (cls_map p (stageMap S Γ (leg S B i)) z).symm⟩
  · intro i x y h
    obtain ⟨x, rfl⟩ := cls_onto p (Γ.obj (op (B.F.obj i.unop))) x
    obtain ⟨y, rfl⟩ := cls_onto p (Γ.obj (op (B.F.obj i.unop))) y
    let f := stageMap S Γ (leg S B i.unop)
    change (Q).map f (cls p _ x) = (Q).map f (cls p _ y) at h
    rw [cls_map, cls_map, cls_eq, ← map_sub, ← map_natCast f.hom p] at h
    obtain ⟨j, r, hr⟩ := stage_divides S Γ B _ _ h
    refine ⟨op j, r.op, ?_⟩
    let g := Γ.map (B.F.map r).op
    change (Q).map g (cls p _ x) = (Q).map g (cls p _ y)
    rw [cls_map, cls_map, cls_eq, ← map_sub, ← map_natCast g.hom p]
    exact hr

/-- For each of the four legs, restriction on the colimit is induced by
the corresponding ordinary restriction. -/
theorem residueRestriction (A : Stages V.obj I) (f : V ⟶ U) (d : A.F ⟶ B.F)
    (h : A.Represents B f.hom d) (i : I) :
    (residueCocone S Γ p B).ι.app (op i) ≫ (modPresheaf S Γ p).map f.op =
      (Q).map (Γ.map (d.app i).op) ≫ (residueCocone S Γ p A).ι.app (op i) := by
  change (Q).map (stageMap S Γ (leg S B i)) ≫ (Q).map ((integralPresheaf S Γ).map f.op) =
    _ ≫ (Q).map (stageMap S Γ (leg S A i))
  rw [← Functor.map_comp, ← Functor.map_comp, stageMap_source, stageMap_target,
    map_leg S (f := f) h]

end Residues

section Geometry

private def fixed (Y : C) (J : Type) [SmallCategory J] [IsCofiltered J] :
    Stages ((constPro C).obj Y) J where
  F := (Functor.const J).obj Y
  π := (Functor.constComp J Y (constPro C)).inv
  lim := by
    have : CategoryTheory.IsConnected J := IsCofiltered.isConnected _
    refine IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (Functor.constComp J Y (constPro C)).symm
        (constCone J ((constPro C).obj Y))).symm (isLimitConstCone J _)) ?_
    exact Cone.ext (Iso.refl _) (fun i => rfl)

private theorem levelPullback (G : Geometry S) (f : V ⟶ U) (g : W ⟶ U)
    (hf : IsProEtale S f.hom) (A : Stages V.obj I) (B : Stages W.obj I) (D : Stages U.obj I)
    (a : A.F ⟶ D.F) (b : B.F ⟶ D.F) (ha : A.Represents D f.hom a)
    (hb : B.Represents D g.hom b) :
    ∃ (L : (objects S).FullSubcategory) (p : L ⟶ V) (q : L ⟶ W)
      (T : Stages L.obj I) (l : T.F ⟶ A.F) (r : T.F ⟶ B.F),
      IsPullback p q f g ∧ IsProEtale S q.hom ∧
      T.Represents A p.hom l ∧ T.Represents B q.hom r ∧
      ∀ i, IsPullback (l.app i) (r.app i) (a.app i) (b.app i) := by
  have hq := (IsProEtale S).pullback_snd f.hom g.hom hf
  let L : (objects S).FullSubcategory := ⟨_, G.products.closure.mem S _ hq W.property⟩
  let p : L ⟶ V := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let q : L ⟶ W := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  have sq : IsPullback ((objects S).ι.map p) ((objects S).ι.map q)
      ((objects S).ι.map f) ((objects S).ι.map g) := IsPullback.of_hasPullback f.hom g.hom
  obtain ⟨T, l, r, hl, hr, hs⟩ := Stages.fibreStages ha hb
  exact ⟨L, p, q, T, l, r, IsPullback.of_map (objects S).ι ((objects S).hom_ext sq.w) sq,
    hq, hl, hr, hs⟩

/-- Over the category of stages mapping to i, compute the inverse image
of an ordinary open by ordinary base changes, retaining its projection. -/
theorem openStages (G : Geometry S) (B : Stages U.obj I) (i : I)
    {X : C} (d : X ⟶ B.F.obj i) :
    let D := B.reindex (Over.forget i)
    ∃ (L : (objects S).FullSubcategory) (p : L ⟶ (ν S).obj X) (q : L ⟶ U)
      (T : Stages L.obj (Over i)) (r : T.F ⟶ D.F),
      IsPullback p q ((ν S).map d) (leg S B i) ∧ IsProEtale S q.hom ∧
      T.Represents D q.hom r ∧
      ∀ j : Over i, ∃ l : T.F.obj j ⟶ X, IsPullback l (r.app j) d (B.F.map j.hom) := by
  let D := B.reindex (Over.forget i)
  let b : D.F ⟶ (Functor.const (Over i)).obj (B.F.obj i) := {
    app j := B.F.map j.hom
    naturality j k f := by
      change B.F.map f.left ≫ B.F.map k.hom = B.F.map j.hom ≫ 𝟙 _
      rw [← Functor.map_comp, Over.w, Category.comp_id] }
  have hb : D.Represents (fixed (B.F.obj i) (Over i)) (leg S B i).hom b := by
    intro j
    exact (Category.comp_id _).trans (congrArg (fun k => (objects S).ι.map k)
      (leg_comp S B j.hom).symm)
  have ha : (fixed X (Over i)).Represents (fixed (B.F.obj i) (Over i))
      ((ν S).map d).hom ((Functor.const (Over i)).map d) := by
    intro j
    exact (Category.comp_id ((constPro C).map d)).trans (Category.id_comp _).symm
  obtain ⟨L, p, q, T, l, r, sq, hq, _, hr, hs⟩ := levelPullback S G ((ν S).map d)
    (leg S B i) (const_isProEtale S (G.etale d)) _ _ _ _ _ ha hb
  exact ⟨L, p, q, T, r, sq, hq, hr, fun j => ⟨l.app j, hs j⟩⟩

/-- After applying openStages to the two opens at i, this gives their
actual intersection and the two restriction maps on that same index category. -/
theorem overlapStages (G : Geometry S) (f : V ⟶ U) (g : W ⟶ U)
    (hf : IsProEtale S f.hom) (A : Stages V.obj I) (B : Stages W.obj I) (D : Stages U.obj I)
    (a : A.F ⟶ D.F) (b : B.F ⟶ D.F) (ha : A.Represents D f.hom a)
    (hb : B.Represents D g.hom b) :
    ∃ (L : (objects S).FullSubcategory) (p : L ⟶ V) (q : L ⟶ W)
      (T : Stages L.obj I) (l : T.F ⟶ A.F) (r : T.F ⟶ B.F),
      IsPullback p q f g ∧ T.Represents A p.hom l ∧ T.Represents B q.hom r ∧
      ∀ i, IsPullback (l.app i) (r.app i) (a.app i) (b.app i) := by
  obtain ⟨L, p, q, T, l, r, sq, _, h⟩ := levelPullback S G f g hf A B D a b ha hb
  exact ⟨L, p, q, T, l, r, sq, h⟩

end Geometry

section Descent

variable (Γ : Cᵒᵖ ⥤ CommRingCat.{0})

local notation "F" => integralPresheaf S Γ

section

private theorem pullLeg {A : Stages V.obj I} {B : Stages U.obj I}
    {f : V ⟶ U} {d : A.F ⟶ B.F} (h : A.Represents B f.hom d)
    (i : I) (x : Γ.obj (op (B.F.obj i))) :
    (F).map f.op (stageMap S Γ (leg S B i) x) =
      stageMap S Γ (leg S A i) (Γ.map (d.app i).op x) := by
  rw [stageMap_source_apply, stageMap_target_apply, map_leg S (f := f) h]

private theorem later {A : Stages V.obj I} {i j : I} (r : j ⟶ i)
    (x : Γ.obj (op (A.F.obj i))) :
    stageMap S Γ (leg S A j) (Γ.map (A.F.map r).op x) = stageMap S Γ (leg S A i) x := by
  rw [stageMap_target_apply, leg_comp]

private theorem move {A : Stages V.obj I} {B : Stages U.obj I} (d : A.F ⟶ B.F)
    {i j : I} (r : j ⟶ i) (x : Γ.obj (op (B.F.obj i))) :
    Γ.map (A.F.map r).op (Γ.map (d.app i).op x) =
      Γ.map (d.app j).op (Γ.map (B.F.map r).op x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Γ.map_comp,
    ← Γ.map_comp, ← op_comp, ← op_comp, d.naturality]

end

variable {A : Stages V.obj I} {B : Stages W.obj I} {D : Stages U.obj I}
  {T : Stages Z.obj I} {f : V ⟶ U} {g : W ⟶ U} {l : Z ⟶ V} {r : Z ⟶ W}
  {a : A.F ⟶ D.F} {b : B.F ⟶ D.F} {s : T.F ⟶ A.F} {t : T.F ⟶ B.F}

/-- Ordinary integral gluing at every stage implies integral gluing
on the actual pro-opens. The matching equation need only hold in the colimit. -/
theorem glueStages (ha : A.Represents D f.hom a) (hb : B.Represents D g.hom b)
    (hs : T.Represents A l.hom s) (ht : T.Represents B r.hom t)
    (glue : ∀ i (x : Γ.obj (op (A.F.obj i))) (y : Γ.obj (op (B.F.obj i))),
      Γ.map (s.app i).op x = Γ.map (t.app i).op y →
      ∃ z, Γ.map (a.app i).op z = x ∧ Γ.map (b.app i).op z = y)
    (x : (F).obj (op V)) (y : (F).obj (op W))
    (h : (F).map l.op x = (F).map r.op y) :
    ∃ z, (F).map f.op z = x ∧ (F).map g.op z = y := by
  obtain ⟨i, x, rfl⟩ := stage_exists S Γ A x
  obtain ⟨j, y, rfl⟩ := stage_exists S Γ B y
  let u := IsCofiltered.minToLeft i j
  let v := IsCofiltered.minToRight i j
  rw [← later S Γ (A := A) u x, ← later S Γ (A := B) v y,
    pullLeg S Γ (f := l) hs, pullLeg S Γ (f := r) ht] at h
  obtain ⟨k, q, hq⟩ := stage_eventually S Γ T _ _ h
  rw [move S Γ s, move S Γ t] at hq
  obtain ⟨z, hz, hw⟩ := glue k _ _ hq
  refine ⟨stageMap S Γ (leg S D k) z, ?_, ?_⟩
  · rw [pullLeg S Γ (f := f) ha, hz, later, later]
  · rw [pullLeg S Γ (f := g) hb, hw, later, later]

/-- A single exponent works on the pro-object if every ordinary overlap
section admits this bounded splitting at some later stage. -/
theorem boundStages (hs : T.Represents A l.hom s) (ht : T.Represents B r.hom t)
    (p N : ℕ) (bound : ∀ i (z : Γ.obj (op (T.F.obj i))), ∃ (j : I) (u : j ⟶ i), ∃ x y,
      (p : Γ.obj (op (T.F.obj j))) ^ N * Γ.map (T.F.map u).op z =
        Γ.map (s.app j).op x - Γ.map (t.app j).op y)
    (z : (F).obj (op Z)) :
    ∃ x y, (p : (F).obj (op Z)) ^ N * z = (F).map l.op x - (F).map r.op y := by
  obtain ⟨i, z, rfl⟩ := stage_exists S Γ T z
  obtain ⟨j, u, x, y, e⟩ := bound i z
  refine ⟨stageMap S Γ (leg S A j) x, stageMap S Γ (leg S B j) y, ?_⟩
  rw [pullLeg S Γ (f := l) hs, pullLeg S Γ (f := r) ht, ← map_sub, ← e, map_mul,
    map_pow, map_natCast, later]

end Descent

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.RationalGeometry
