module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Charts
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Open charts of the completion of a scheme

Complete, Theorem II.3.8.2.1, p. 208; BS §4, p. 36.

Open subsets of a scheme `Z` over the residue base of a prism `P` give charts of the completion of
`Z`. A locally directed family of open subsets gives a local family of charts. This is the case of
the source prism; `TwistedAffineDescent_Charts` treats the base change along a map of prisms.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ProjectionDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.OpenDescent
open PadicFormalTarget

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}

section Functors

variable {A B : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))}

/-- The projection of a completion to the scheme at each precision. -/
@[expose] def completionProj
    (A : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))) (n : ℕ) :
    ((schemeCompletion P).obj A).level n ⟶ A.left :=
  pullback.fst A.hom (baseMap P n)

/-- The projections of completions to schemes are natural. -/
theorem completionProj_natural (f : A ⟶ B) (n : ℕ) :
    ((schemeCompletion P).map f).app n ≫ completionProj B n = completionProj A n ≫ f.left :=
  pullback.lift_fst _ _ _

/-- A map of schemes over the residue base becomes its base change at every precision. -/
theorem completion_cartesian (f : A ⟶ B) (n : ℕ) :
    IsPullback (((schemeCompletion P).map f).app n) (completionProj A n) (completionProj B n)
      f.left := by
  refine IsPullback.of_right ?_ (completionProj_natural f n)
    (IsPullback.of_hasPullback B.hom (baseMap P n)).flip
  have h : ((schemeCompletion P).map f).app n ≫ pullback.snd B.hom (baseMap P n) =
      pullback.snd A.hom (baseMap P n) := ((schemeCompletion P).map f).over n
  rw [h, Over.w f]
  exact (IsPullback.of_hasPullback A.hom (baseMap P n)).flip

/-- Open immersions of schemes induce open immersions at every precision. -/
theorem completion_openImmersion (f : A ⟶ B) [IsOpenImmersion f.left] (n : ℕ) :
    IsOpenImmersion (((schemeCompletion P).map f).app n) :=
  MorphismProperty.of_isPullback (completion_cartesian f n).flip inferInstance

end Functors

section Opens

variable {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))

/-- The charts of the completion pulled back from open subsets of the scheme. -/
@[expose] def completionChart : Z.Opens ⥤ FormalEt ((schemeCompletion P).obj (Over.mk g)) where
  obj U :=
    { obj := (schemeCompletion P).obj ((openOver g).obj U)
      hom := (schemeCompletion P).map (openInclusion g U)
      etale n := by
        have : IsOpenImmersion (openInclusion g U).left := inferInstanceAs (IsOpenImmersion U.ι)
        have := completion_openImmersion (openInclusion g U) n
        infer_instance }
  map i := ⟨(schemeCompletion P).map ((openOver g).map i),
    ((schemeCompletion P).map_comp _ _).symm.trans
      (congrArg (schemeCompletion P).map (openInclusion_natural g i))⟩
  map_id U := FormalEt.Hom.ext
    ((congrArg (schemeCompletion P).map ((openOver g).map_id U)).trans
    ((schemeCompletion P).map_id _))
  map_comp i j := FormalEt.Hom.ext
    ((congrArg (schemeCompletion P).map ((openOver g).map_comp i j)).trans
      ((schemeCompletion P).map_comp _ _))

/-- The points of an open chart are the points lying over the open subset. -/
theorem mem_completionChart {U V : Z.Opens} (i : U ⟶ V) (n : ℕ)
    (x : ((completionChart g).obj V).obj.level n)
    (hx : (completionProj ((openOver g).obj V) n x).val ∈ U) :
    ∃ y, ((completionChart g).map i).left.app n y = x := by
  obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback
    (completion_cartesian ((openOver g).map i) n) x (⟨_, hx⟩ : U)
    (Subtype.ext (congrArg (fun k : (U : Scheme) ⟶ Z => k ⟨_, hx⟩) (Z.homOfLE_ι (leOfHom i))).symm)
  exact ⟨y, hy⟩

variable {g} in
/-- The position in the scheme of a point of a chart. -/
@[expose] def completionPosition (V : FormalEt ((schemeCompletion P).obj (Over.mk g))) (n : ℕ) :
    V.obj.level n ⟶ Z :=
  V.hom.app n ≫ completionProj (Over.mk g) n

/-- Maps of charts preserve positions in the scheme. -/
theorem completionPosition_natural {V W : FormalEt ((schemeCompletion P).obj (Over.mk g))}
    (f : V ⟶ W) (n : ℕ) :
    f.left.app n ≫ completionPosition W n = completionPosition V n :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun h : V.obj ⟶ _ => h.app n ≫ _) f.w)

/-- The position on an open chart is its projection followed by the open inclusion. -/
theorem completionPosition_chart (U : Z.Opens) (n : ℕ) :
    completionPosition ((completionChart g).obj U) n = completionProj ((openOver g).obj U) n
      ≫ U.ι :=
  completionProj_natural (openInclusion g U) n

/-- The points of an open chart lie over the open subset. -/
theorem completionPosition_mem (U : Z.Opens) (n : ℕ) (x : ((completionChart g).obj U).obj.level n) :
    completionPosition ((completionChart g).obj U) n x ∈ U := by
  rw [completionPosition_chart]
  exact (completionProj ((openOver g).obj U) n x).property

/-- The points of a chart mapping to an open chart lie over the open subset. -/
theorem completionPosition_mem_of_hom {V : FormalEt ((schemeCompletion P).obj (Over.mk g))}
    {U : Z.Opens}
    (f : V ⟶ (completionChart g).obj U) (n : ℕ) (x : V.obj.level n) :
      completionPosition V n x ∈ U := by
  have h := completionPosition_mem g U n (f.left.app n x)
  rwa [← Scheme.Hom.comp_apply, completionPosition_natural] at h

/-- A chart has at most one map to an open chart. -/
theorem completionChart_subsingleton (V : FormalEt ((schemeCompletion P).obj (Over.mk g)))
    (U : Z.Opens) :
    Subsingleton (V ⟶ (completionChart g).obj U) := by
  refine ⟨fun f h => FormalEt.Hom.ext (PadicFormalTarget.Hom.ext (funext fun n => ?_))⟩
  have : IsOpenImmersion (openInclusion g U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have := completion_openImmersion (openInclusion g U) n
  exact (cancel_mono (((schemeCompletion P).map (openInclusion g U)).app n)).mp
    (congrArg (fun k : V.obj ⟶ _ => k.app n) (f.w.trans h.w.symm))

/-- A chart maps to an open chart as soon as its points lie over the open subset. -/
theorem completionChart_lift (V : FormalEt ((schemeCompletion P).obj (Over.mk g))) (U : Z.Opens)
    (h : ∀ n x, completionPosition V n x ∈ U) : Nonempty (V ⟶ (completionChart g).obj U) := by
  have hr (n : ℕ) : Set.range (completionPosition V n) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact h n x
  let sq (n : ℕ) := completion_cartesian (openInclusion g U) n
  let r (n : ℕ) : V.obj.level n ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι (completionPosition V n)
    (hr n)
  have hj (n : ℕ) : r n ≫ U.ι = completionPosition V n := IsOpenImmersion.lift_fac _ _ _
  let l (n : ℕ) : V.obj.level n ⟶ ((completionChart g).obj U).obj.level n :=
    (sq n).lift (V.hom.app n) (r n) (hj n).symm
  have hl (n : ℕ) : l n ≫ ((completionChart g).obj U).hom.app n = V.hom.app n :=
    (sq n).lift_fst _ _ _
  have : IsOpenImmersion (openInclusion g U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have hm (n : ℕ) : Mono (((completionChart g).obj U).hom.app n) := by
    have := completion_openImmersion (openInclusion g U) n
    exact inferInstanceAs (Mono (((schemeCompletion P).map (openInclusion g U)).app n))
  exact ⟨⟨
    { app := l
      over := fun n => by
        rw [← ((completionChart g).obj U).hom.over, ← Category.assoc, hl, V.hom.over]
      naturality := fun n => by
        rw [← cancel_mono (((completionChart g).obj U).hom.app (n + 1)), Category.assoc, hl,
          Category.assoc, ((completionChart g).obj U).hom.naturality, ← Category.assoc, hl,
          V.hom.naturality] },
    PadicFormalTarget.Hom.ext (funext hl)⟩⟩

/-- Open charts form a representably flat functor on the open subsets. -/
theorem completionChart_flat : RepresentablyFlat (completionChart g) where
  cofiltered V :=
    { nonempty := by
        obtain ⟨f⟩ := completionChart_lift g V ⊤ fun _ _ => trivial
        exact ⟨StructuredArrow.mk f⟩
      cone_objs := fun x y => by
        obtain ⟨f⟩ := completionChart_lift g V (x.right ⊓ y.right) fun n v =>
          ⟨completionPosition_mem_of_hom g x.hom n v, completionPosition_mem_of_hom g y.hom n v⟩
        exact ⟨StructuredArrow.mk f,
          StructuredArrow.homMk (homOfLE inf_le_left)
            ((completionChart_subsingleton g V _).elim _ _),
          StructuredArrow.homMk (homOfLE inf_le_right)
            ((completionChart_subsingleton g V _).elim _ _), trivial⟩
      cone_maps := fun x y f h => ⟨x, 𝟙 _, congrArg (𝟙 x ≫ ·)
        (StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))⟩ }

/-- Open charts cover as soon as the open subsets do. -/
theorem completionChart_cover (U : Z.Opens) (S : Sieve ((completionChart g).obj U))
    (h : ∀ z ∈ U, ∃ (V : Z.Opens) (i : V ⟶ U), z ∈ V ∧ S ((completionChart g).map i)) :
    S ∈ JEt _ ((completionChart g).obj U) := by
  rw [mem_JEt_iff]
  intro x
  obtain ⟨V, i, hz, hS⟩ := h _ (completionProj ((openOver g).obj U) 0 x).property
  exact ⟨_, _, hS, mem_completionChart g i 0 x hz⟩

variable {D : Type (u + 1)} [SmallCategory D] {O : D ⥤ Z.Opens}

/-- For Complete Theorem II.3.8.2.1, p. 208. The charts pulled back from a locally directed
family of open subsets form a local family. The members need not be a basis of the
topology of the completion. -/
theorem isLocalFamily_completionChart (h : IsLocallyDirected O) :
    IsLocalFamily (JEt ((schemeCompletion P).obj (Over.mk g))) (O ⋙ completionChart g) where
  sub V d := completionChart_subsingleton g V (O.obj d)
  cover V := by
    obtain ⟨f⟩ := completionChart_lift g V ⊤ fun _ _ => trivial
    let S : Sieve ((completionChart g).obj ⊤) :=
      { arrows := fun V' _ => ∃ d, Nonempty (V' ⟶ (completionChart g).obj (O.obj d))
        downward_closed := by
          rintro V₁ V₂ _ ⟨d, ⟨k⟩⟩ j
          exact ⟨d, ⟨j ≫ k⟩⟩ }
    refine ⟨S.pullback f, (JEt _).pullback_stable f (completionChart_cover g ⊤ S ?_),
      fun V' j hj => hj⟩
    intro z _
    obtain ⟨d, hd⟩ := h.cover z
    exact ⟨O.obj d, homOfLE le_top, hd, d, ⟨𝟙 _⟩⟩
  refine V d e k l := by
    obtain ⟨f⟩ := completionChart_lift g V (O.obj d ⊓ O.obj e) fun n v =>
      ⟨completionPosition_mem_of_hom g (U := O.obj d) k n v,
       completionPosition_mem_of_hom g (U := O.obj e) l n v⟩
    let S : Sieve ((completionChart g).obj (O.obj d ⊓ O.obj e)) :=
      { arrows := fun V' _ => ∃ (c : D) (_ : c ⟶ d) (_ : c ⟶ e),
          Nonempty (V' ⟶ (completionChart g).obj (O.obj c))
        downward_closed := by
          rintro V₁ V₂ _ ⟨c, i, i', ⟨k⟩⟩ j
          exact ⟨c, i, i', ⟨j ≫ k⟩⟩ }
    refine ⟨S.pullback f, (JEt _).pullback_stable f (completionChart_cover g _ S ?_),
      fun V' j hj => hj⟩
    rintro z ⟨hd, he⟩
    obtain ⟨c, i, i', hc⟩ := h.refine z d e hd he
    exact ⟨O.obj c, homOfLE (le_inf (leOfHom (O.map i)) (leOfHom (O.map i'))), hc,
      c, i, i', ⟨𝟙 _⟩⟩

/-- Injective étale sheaves restrict to injective diagrams on a locally directed family. -/
theorem injective_completionChart {R : Type (u + 1)} [CommRing R] (h : IsLocallyDirected O)
    (I : (FormalEt ((schemeCompletion P).obj (Over.mk g)))ᵒᵖ ⥤ ModuleCat.{u + 1} R)
    (hi : Injective I) (hs : Presieve.IsSheaf (JEt _) (I ⋙ forget _)) :
    Injective ((O ⋙ completionChart g).op ⋙ I) := by
  have := completionChart_flat g
  refine injective_restrict h ((completionChart g).op ⋙ I) (injective_flat _ I hi) fun U s hz => ?_
  let S : Sieve ((completionChart g).obj U) :=
    { arrows := fun V' j => I.map j.op s = 0
      downward_closed := by
        intro V₁ V₂ j hj k
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hj, map_zero] }
  have hS : S ∈ JEt _ ((completionChart g).obj U) := completionChart_cover g U S fun z hzU => by
    obtain ⟨V, i, hV, e⟩ := hz z hzU
    exact ⟨V, i, hV, e⟩
  refine (hs.isSeparated _ hS).ext fun V j hj => ?_
  exact Eq.trans hj (map_zero (ConcreteCategory.hom (I.map j.op))).symm

end Opens

end Masullo.ADIV.PrimeComparison.ProjectionDescent
