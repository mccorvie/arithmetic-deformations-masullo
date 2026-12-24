module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleSite_Topology
import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Limits_Imports

/-!
# Computing pro-fibre products on a common index category

We first realize both legs of a cospan by natural transformations, using
compactness of the constants in the opposite category. The resulting
presentation computes both the formal pullback and its space of points.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ProEtale

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C] {I J : Type v} [SmallCategory I] [SmallCategory J]
  {X Y Z : Pro C}

/-- A presentation with specified projections from the given pro-object. -/
structure Stages (X : Pro C) (I : Type v) [SmallCategory I] where
  F : I ⥤ C
  π : (Functor.const I).obj X ⟶ F ⋙ constPro C
  lim : IsLimit (Cone.mk X π)

namespace Stages

variable (A : Stages X I) (B : Stages Y I) (D : Stages Z I)

/-- Reindex a presentation by an initial functor. -/
@[expose] def reindex (G : J ⥤ I) [G.Initial] : Stages X J where
  F := G ⋙ A.F
  π := Functor.whiskerLeft G A.π
  lim := (Functor.Initial.isLimitWhiskerEquiv G _).symm A.lim

/-- Extract a presentation from the membership witness. -/
theorem of_mem (S : Data C) (h : objects S X) :
    ∃ (K : Type v) (_ : SmallCategory K) (_ : IsCofiltered K) (T : Stages X K),
      ∀ {i j} (t : i ⟶ j), S.transition (T.F.map t) := by
  obtain ⟨K, _, _, U, hU, ⟨e⟩⟩ := h
  let i := e ≪≫ Pro.ofDiagramIso U
  let c := (limit.cone (U ⋙ constPro C)).extend i.hom
  exact ⟨K, inferInstance, inferInstance, ⟨U, c.π, IsLimit.extendIso i.hom (limit.isLimit _)⟩, hU⟩

/-- The pro-object underlying a presentation belongs to the site if all maps are transitions. -/
theorem mem [IsCofiltered I] (S : Data C)
    (h : ∀ {i j} (t : i ⟶ j), S.transition (A.F.map t)) : objects S X :=
  ⟨I, inferInstance, inferInstance, A.F, h,
    ⟨A.lim.conePointUniqueUpToIso (limit.isLimit _) ≪≫ (Pro.ofDiagramIso A.F).symm⟩⟩

/-- A level representation of a map of pro-objects. -/
@[expose] def Represents (f : X ⟶ Z) (a : A.F ⟶ D.F) : Prop :=
  ∀ i, f ≫ D.π.app i = A.π.app i ≫ (constPro C).map (a.app i)

theorem Represents.reindex {A : Stages X I} {D : Stages Z I}
    {f : X ⟶ Z} {a : A.F ⟶ D.F} (h : A.Represents D f a) (G : J ⥤ I) [G.Initial] :
    (A.reindex G).Represents (D.reindex G) f (Functor.whiskerLeft G a) :=
  fun i => h (G.obj i)

private def compactIso (T : C) :
    yoneda.obj ((constPro C).obj T) ≅ unopUnop (Ind Cᵒᵖ) ⋙ Ind.inclusion Cᵒᵖ ⋙
      (evaluation _ (Type v)).obj (op (op T)) :=
  NatIso.ofComponents (fun W =>
    ((((opEquiv W.unop ((constPro C).obj T)).trans Ind.inclusion.fullyFaithful.homEquiv).trans
      ((Ind.yonedaCompInclusion.app (op T)).homCongr (Iso.refl _))).trans
      yonedaEquiv).toIso) (by
        intro W V g
        ext a
        change yonedaEquiv (Ind.yonedaCompInclusion.inv.app (op T) ≫
            (Ind.inclusion _).map (a.unop ≫ g.unop.unop)) =
          ((Ind.inclusion _).map g.unop.unop).app (op (op T))
            (yonedaEquiv (Ind.yonedaCompInclusion.inv.app (op T) ≫ (Ind.inclusion _).map a.unop))
        erw [Functor.map_comp, ← Category.assoc]
        rfl)

/-- A single map is represented levelwise after initial changes of index on both sides. -/
theorem align [IsCofiltered I] [IsCofiltered J] (E : Stages Z J) (f : X ⟶ Z) :
    ∃ (K : Type v) (_ : SmallCategory K) (_ : IsCofiltered K)
      (G : K ⥤ I) (H : K ⥤ J) (_ : G.Initial) (_ : H.Initial)
      (a : (A.reindex G).F ⟶ (E.reindex H).F), (A.reindex G).Represents (E.reindex H) f a := by
  have compact (T : C) : PreservesColimitsOfShape Iᵒᵖ (yoneda.obj ((constPro C).obj T)) := by
    let G : (Pro C)ᵒᵖ ⥤ Ind Cᵒᵖ := unopUnop (Ind Cᵒᵖ)
    have : PreservesColimitsOfShape Iᵒᵖ G :=
      inferInstanceAs (PreservesColimitsOfShape Iᵒᵖ (unopUnop (Ind Cᵒᵖ)))
    exact preservesColimitsOfShape_of_natIso
      (F := G ⋙ Ind.inclusion Cᵒᵖ ⋙ (evaluation _ (Type v)).obj (op (op T))) (compactIso T).symm
  have (i : J) : PreservesColimit (A.F ⋙ constPro C).op
      (yoneda.obj ((E.F ⋙ constPro C).obj i)) :=
    (compact (E.F.obj i)).preservesColimit
  obtain ⟨K, _, _, G, H, _, _, a, ha⟩ :=
    exists_eq_isLimitMap_of_preservesColimit_yoneda A.lim E.lim f
  refine ⟨K, inferInstance, inferInstance, G, H, inferInstance, inferInstance,
    { app := fun i => (constPro C).preimage (a.app i)
      naturality := ?_ }, ?_⟩
  · intro i j t
    apply (constPro C).map_injective
    erw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
    exact a.naturality t
  · intro i
    dsimp only
    erw [Functor.map_preimage]
    exact (congrArg (· ≫ E.π.app (H.obj i)) ha).trans (IsLimit.map_π _ _ a i)

/-- The projection on points from a pro-object to a stage. -/
@[expose] def pointCone (S : Data C) : Cone (A.F ⋙ points S) :=
  let H := Pro.space S.space ⋙ forget TopCat
  let e : constPro C ⋙ H ≅ points S :=
    Functor.isoWhiskerRight (Pro.extendConst S.space) (forget TopCat)
  (Cone.postcompose (Functor.whiskerLeft A.F e.hom)).obj (H.mapCone (Cone.mk X A.π))

/-- The underlying set of the pro-object is the inverse limit of the stage point sets. -/
def pointLimit [IsCofiltered I] (S : Data C) : IsLimit (A.pointCone S) := by
  let H := Pro.space S.space ⋙ forget TopCat
  let c : Cone (A.F ⋙ constPro C) := Cone.mk X A.π
  let e : constPro C ⋙ H ≅ points S :=
    Functor.isoWhiskerRight (Pro.extendConst S.space) (forget TopCat)
  refine (IsLimit.postcomposeHomEquiv (Functor.isoWhiskerLeft A.F e) (H.mapCone c)).symm ?_
  let t : Cocone (A.F.op ⋙ Ind.yoneda) := coconeLeftOpOfCone c
  have ht : IsColimit t := isColimitCoconeLeftOpOfCone _ A.lim
  refine Functor.Initial.isLimitWhiskerEquiv (unopUnop I) _ ?_
  exact isLimitOfPreserves (forget TopCat) (Pro.isLimitOfPresentation S.space ht)

section Pullbacks

variable [HasFiniteLimits C] {A : Stages X I} {B : Stages Y I} {D : Stages Z I}
    {f : X ⟶ Z} {g : Y ⟶ Z} (a : A.F ⟶ D.F) (b : B.F ⟶ D.F)

/-- Levelwise pullback of two diagrams. -/
@[expose] def fibre {U V W : I ⥤ C} (a : U ⟶ W) (b : V ⟶ W) : I ⥤ C where
  obj i := pullback (a.app i) (b.app i)
  map {i j} t := pullback.lift (pullback.fst _ _ ≫ U.map t) (pullback.snd _ _ ≫ V.map t)
    (by rw [Category.assoc, Category.assoc, a.naturality, b.naturality,
      pullback.condition_assoc])
  map_id i := by ext <;> simp
  map_comp r t := by ext <;> simp

section

variable {U V W : I ⥤ C} (d : U ⟶ W) (e : V ⟶ W)

@[expose] def fst : fibre d e ⟶ U where
  app _ := pullback.fst _ _
  naturality _ _ _ := pullback.lift_fst _ _ _

@[expose] def snd : fibre d e ⟶ V where
  app _ := pullback.snd _ _
  naturality _ _ _ := pullback.lift_snd _ _ _

end

private theorem sq (i : I) : IsPullback ((constPro C).map ((fst a b).app i))
    ((constPro C).map ((snd a b).app i)) ((constPro C).map (a.app i))
      ((constPro C).map (b.app i)) := (IsPullback.of_hasPullback _ _).map _

variable {a b}

private def fibreLeg (ha : A.Represents D f a) (hb : B.Represents D g b) (i : I) :
    pullback f g ⟶ (constPro C).obj ((fibre a b).obj i) :=
  (sq a b i).lift (pullback.fst f g ≫ A.π.app i) (pullback.snd f g ≫ B.π.app i)
    (by rw [Category.assoc, Category.assoc, ← ha i, ← hb i, pullback.condition_assoc])

private theorem fibreFst (ha : A.Represents D f a) (hb : B.Represents D g b) (i : I) :
    fibreLeg ha hb i ≫ (constPro C).map ((fst a b).app i) = pullback.fst f g ≫ A.π.app i :=
  (sq a b i).lift_fst _ _ _

private theorem fibreSnd (ha : A.Represents D f a) (hb : B.Represents D g b) (i : I) :
    fibreLeg ha hb i ≫ (constPro C).map ((snd a b).app i) = pullback.snd f g ≫ B.π.app i :=
  (sq a b i).lift_snd _ _ _

private theorem naturalLeg {T : Pro C} {V : I ⥤ C} (p : V ⟶ A.F)
    (l : ∀ i, T ⟶ (constPro C).obj (V.obj i)) (e : T ⟶ X)
    (h : ∀ i, l i ≫ (constPro C).map (p.app i) = e ≫ A.π.app i)
    {i j : I} (t : i ⟶ j) :
    l j ≫ (constPro C).map (p.app j) =
      (l i ≫ (constPro C).map (V.map t)) ≫ (constPro C).map (p.app j) := by
  have he : A.π.app i ≫ (constPro C).map (A.F.map t) = A.π.app j :=
    (Cone.mk X A.π).w t
  rw [h, Category.assoc, ← Functor.map_comp, p.naturality t,
    Functor.map_comp, ← Category.assoc, h, Category.assoc, he]

private def fibreCone (ha : A.Represents D f a) (hb : B.Represents D g b) :
    Cone (fibre a b ⋙ constPro C) where
  pt := pullback f g
  π :=
    { app := fibreLeg ha hb
      naturality := by
        intro i j t
        erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map]
        apply (sq a b j).hom_ext
        · exact naturalLeg (A := A) (fst a b) (fibreLeg ha hb) (pullback.fst f g) (fibreFst ha hb) t
        · exact naturalLeg (A := B) (snd a b) (fibreLeg ha hb) (pullback.snd f g) (fibreSnd ha hb) t }

private def fromFibre (ha : A.Represents D f a) (hb : B.Represents D g b)
    (s : Cone (fibre a b ⋙ constPro C)) : s.pt ⟶ pullback f g :=
  pullback.lift (A.lim.lift ((Cone.postcompose (Functor.whiskerRight (fst a b) (constPro C))).obj s))
    (B.lim.lift ((Cone.postcompose (Functor.whiskerRight (snd a b) (constPro C))).obj s)) (by
      apply D.lim.hom_ext
      intro i
      simp only [Category.assoc, ha i, hb i]
      erw [IsLimit.fac_assoc, IsLimit.fac_assoc]
      dsimp only [Cone.postcompose_obj_π, NatTrans.comp_app, Functor.whiskerRight_app]
      erw [Category.assoc, Category.assoc, (sq a b i).w])

private theorem pasteLeg {K : Type*} [Category* K] {U V W T R : K}
    {m : U ⟶ V} {l : V ⟶ W} {p : W ⟶ R} {s : U ⟶ W} {e : V ⟶ T} {q : T ⟶ R}
    (h : m ≫ l = s) (k : l ≫ p = e ≫ q) : (m ≫ e) ≫ q = s ≫ p := by
  rw [Category.assoc, ← k, ← Category.assoc, h]

private def fibreLimit (ha : A.Represents D f a) (hb : B.Represents D g b) :
    IsLimit (fibreCone ha hb) where
  lift := fromFibre ha hb
  fac s i := by
    change fromFibre ha hb s ≫ fibreLeg ha hb i = _
    apply (sq a b i).hom_ext
    · erw [Category.assoc, fibreFst, fromFibre, pullback.lift_fst_assoc]
      exact A.lim.fac _ i
    · erw [Category.assoc, fibreSnd, fromFibre, pullback.lift_snd_assoc]
      exact B.lim.fac _ i
  uniq s m h := by
    change ∀ i, m ≫ fibreLeg ha hb i = s.π.app i at h
    apply pullback.hom_ext
    · erw [fromFibre, pullback.lift_fst]
      apply A.lim.hom_ext
      intro i
      erw [IsLimit.fac]
      change (_ ≫ _) ≫ A.π.app i = s.π.app i ≫ (constPro C).map ((fst a b).app i)
      exact pasteLeg (h i) (fibreFst ha hb i)
    · erw [fromFibre, pullback.lift_snd]
      apply B.lim.hom_ext
      intro i
      erw [IsLimit.fac]
      change (_ ≫ _) ≫ B.π.app i = s.π.app i ≫ (constPro C).map ((snd a b).app i)
      exact pasteLeg (h i) (fibreSnd ha hb i)

/-- Simultaneous levelwise computation, including the two projections. -/
theorem fibreStages (ha : A.Represents D f a) (hb : B.Represents D g b) :
    ∃ T : Stages (pullback f g) I, ∃ (p : T.F ⟶ A.F) (q : T.F ⟶ B.F),
      T.Represents A (pullback.fst f g) p ∧ T.Represents B (pullback.snd f g) q ∧
      ∀ i, IsPullback (p.app i) (q.app i) (a.app i) (b.app i) :=
  ⟨⟨fibre a b, (fibreCone ha hb).π, fibreLimit ha hb⟩, fst a b, snd a b,
    fun i => (fibreFst ha hb i).symm, fun i => (fibreSnd ha hb i).symm,
    fun i => IsPullback.of_hasPullback (a.app i) (b.app i)⟩

end Pullbacks

end Stages

end Masullo.Foundations.PrismaticSite.ProEtale
