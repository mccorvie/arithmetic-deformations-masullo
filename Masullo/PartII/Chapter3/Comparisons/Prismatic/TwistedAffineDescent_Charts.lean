module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Comparison
import Masullo.Foundations.PrismaticSite.SchemeTargets
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Open charts of the base change of a completed scheme

Complete, Theorem II.3.8.2.1, p. 208 (TeX 17226–17261).

For a map of prisms `a : P ⟶ Q` and a scheme `Z` over the residue base of `P`, open subsets `U` of
`Z` give charts `openChart a g U` of the base change of the completion of `Z`. The squares over `Z`
are Cartesian at each precision, so a chart maps to `openChart a g U` exactly when its points lie
over `U`. A locally directed family of open subsets of `Z` thus gives a local family of charts, with
no statement about a basis of the topology of the base change.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.OpenDescent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open PadicFormalTarget

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p}

section Functors

variable (P) in
/-- Completion of schemes over the residue base, as a functor. -/
@[expose] def schemeCompletion :
    Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) ⥤ PadicFormalTarget P where
  obj X := ofScheme P X.hom
  map f :=
    { app n := ((Over.pullback (baseMap P n)).map f).left
      over n := Over.w ((Over.pullback (baseMap P n)).map f)
      naturality n := by
        apply pullback.hom_ext
        · simp only [ofScheme, Over.pullback_map_left, Category.assoc, pullback.lift_fst,
            pullback.lift_fst_assoc]
        · simp only [ofScheme, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
            pullback.lift_snd_assoc] }
  map_id X := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_id X)
  map_comp f g := PadicFormalTarget.Hom.ext (funext fun n =>
    (Over.pullback (baseMap P n) ⋙ Over.forget _).map_comp f g)

variable (a : P ⟶ Q)

/-- Base change along a map of prisms of the completion of a scheme. For the crystalline
Frobenius this is `twistedOver`. -/
@[expose] def targetFunctor :
    Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) ⥤ PadicFormalTarget Q :=
  schemeCompletion P ⋙ bcFunctor a

variable {A B : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))}

/-- The projection to the original scheme at each precision. -/
@[expose] def toOriginal (A : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))))
    (n : ℕ) : ((targetFunctor a).obj A).level n ⟶ A.left :=
  pullback.fst _ (baseChangeLevel a n) ≫ pullback.fst A.hom (baseMap P n)

/-- Each precision of the base-changed target is the base change of the original scheme. -/
theorem toOriginal_cartesian (A : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))))
    (n : ℕ) : IsPullback (toOriginal a A n) (((targetFunctor a).obj A).proj n) A.hom
      (baseChangeLevel a n ≫ baseMap P n) :=
  (IsPullback.of_hasPullback ((ofScheme P A.hom).proj n) (baseChangeLevel a n)).paste_horiz
    (IsPullback.of_hasPullback A.hom (baseMap P n))

/-- The projection to the original scheme is natural. -/
theorem toOriginal_natural (f : A ⟶ B) (n : ℕ) :
    ((targetFunctor a).map f).app n ≫ toOriginal a B n = toOriginal a A n ≫ f.left := by
  have h1 : ((targetFunctor a).map f).app n ≫ pullback.fst _ (baseChangeLevel a n) =
      pullback.fst _ (baseChangeLevel a n) ≫ ((schemeCompletion P).map f).app n :=
    bcMap_fst a ((schemeCompletion P).map f) n
  have h2 : ((schemeCompletion P).map f).app n ≫ pullback.fst B.hom (baseMap P n) =
      pullback.fst A.hom (baseMap P n) ≫ f.left := pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

/-- The projections to the original scheme are compatible with the change of precision. -/
theorem toOriginal_step (A : Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))))
    (n : ℕ) : ((targetFunctor a).obj A).step n ≫ toOriginal a A (n + 1) = toOriginal a A n := by
  have h1 : ((targetFunctor a).obj A).step n ≫ pullback.fst _ (baseChangeLevel a (n + 1)) =
      pullback.fst _ (baseChangeLevel a n) ≫ (ofScheme P A.hom).step n := pullback.lift_fst _ _ _
  have h2 : (ofScheme P A.hom).step n ≫ pullback.fst A.hom (baseMap P (n + 1)) =
      pullback.fst A.hom (baseMap P n) := pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))

/-- A map of schemes over the residue base becomes its base change at every precision. -/
theorem map_cartesian (f : A ⟶ B) (n : ℕ) :
    IsPullback (((targetFunctor a).map f).app n) (toOriginal a A n) (toOriginal a B n) f.left := by
  refine IsPullback.of_right ?_ (toOriginal_natural a f n) (toOriginal_cartesian a B n).flip
  rw [((targetFunctor a).map f).over, Over.w f]
  exact (toOriginal_cartesian a A n).flip

/-- Open immersions of schemes induce open immersions at every precision. -/
theorem map_openImmersion (f : A ⟶ B) [IsOpenImmersion f.left] (n : ℕ) :
    IsOpenImmersion (((targetFunctor a).map f).app n) :=
  MorphismProperty.of_isPullback (map_cartesian a f n).flip inferInstance

end Functors

section Opens

variable (a : P ⟶ Q) {Z : Scheme.{u}}
  (g : Z ⟶ Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal)))

/-- Open subschemes as schemes over the residue base. -/
@[expose] def openOver : Z.Opens ⥤
    Over (Spec (CommRingCat.of (P.obj.carrier ⧸ P.obj.prism.ideal))) where
  obj U := Over.mk (U.ι ≫ g)
  map i := Over.homMk (Z.homOfLE (leOfHom i))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (Z.homOfLE_ι (leOfHom i))))
  map_id U := Over.OverMorphism.ext (Z.homOfLE_rfl U)
  map_comp i j := Over.OverMorphism.ext (Z.homOfLE_homOfLE (leOfHom i) (leOfHom j)).symm

/-- The inclusion of an open subscheme, over the residue base. -/
@[expose] def openInclusion (U : Z.Opens) : (openOver g).obj U ⟶ Over.mk g :=
  Over.homMk U.ι rfl

/-- The inclusions of open subschemes are compatible with restriction. -/
theorem openInclusion_natural {U V : Z.Opens} (i : U ⟶ V) :
    (openOver g).map i ≫ openInclusion g V = openInclusion g U :=
  Over.OverMorphism.ext (Z.homOfLE_ι (leOfHom i))

/-- The charts of the base-changed target pulled back from open subsets of the original scheme. -/
@[expose] def openChart : Z.Opens ⥤ FormalEt ((targetFunctor a).obj (Over.mk g)) where
  obj U :=
    { obj := (targetFunctor a).obj ((openOver g).obj U)
      hom := (targetFunctor a).map (openInclusion g U)
      etale n := by
        have : IsOpenImmersion (openInclusion g U).left := inferInstanceAs (IsOpenImmersion U.ι)
        have := map_openImmersion a (openInclusion g U) n
        infer_instance }
  map i := ⟨(targetFunctor a).map ((openOver g).map i),
    ((targetFunctor a).map_comp _ _).symm.trans
      (congrArg (targetFunctor a).map (openInclusion_natural g i))⟩
  map_id U := FormalEt.Hom.ext
    ((congrArg (targetFunctor a).map ((openOver g).map_id U)).trans ((targetFunctor a).map_id _))
  map_comp i j := FormalEt.Hom.ext
    ((congrArg (targetFunctor a).map ((openOver g).map_comp i j)).trans
      ((targetFunctor a).map_comp _ _))

/-- The points of an open chart are the points lying over the open subset. -/
theorem mem_openChart {U V : Z.Opens} (i : U ⟶ V) (n : ℕ)
    (x : ((openChart a g).obj V).obj.level n)
    (hx : (toOriginal a ((openOver g).obj V) n x).val ∈ U) :
    ∃ y, ((openChart a g).map i).left.app n y = x := by
  obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback
    (map_cartesian a ((openOver g).map i) n) x (⟨_, hx⟩ : U)
    (Subtype.ext (congrArg (fun k : (U : Scheme) ⟶ Z => k ⟨_, hx⟩) (Z.homOfLE_ι (leOfHom i))).symm)
  exact ⟨y, hy⟩

variable {a g} in
/-- The position in the original scheme of a point of a chart. -/
@[expose] def position (V : FormalEt ((targetFunctor a).obj (Over.mk g))) (n : ℕ) :
    V.obj.level n ⟶ Z :=
  V.hom.app n ≫ toOriginal a (Over.mk g) n

/-- Maps of charts preserve positions in the original scheme. -/
theorem position_natural {V W : FormalEt ((targetFunctor a).obj (Over.mk g))} (f : V ⟶ W) (n : ℕ) :
    f.left.app n ≫ position W n = position V n :=
  (Category.assoc _ _ _).symm.trans (congrArg (fun h : V.obj ⟶ _ => h.app n ≫ _) f.w)

/-- The position on an open chart is its projection followed by the open inclusion. -/
theorem position_openChart (U : Z.Opens) (n : ℕ) :
    position ((openChart a g).obj U) n = toOriginal a ((openOver g).obj U) n ≫ U.ι :=
  toOriginal_natural a (openInclusion g U) n

/-- The points of an open chart lie over the open subset. -/
theorem position_mem (U : Z.Opens) (n : ℕ) (x : ((openChart a g).obj U).obj.level n) :
    position ((openChart a g).obj U) n x ∈ U := by
  rw [position_openChart]
  exact (toOriginal a ((openOver g).obj U) n x).property

/-- The points of a chart mapping to an open chart lie over the open subset. -/
theorem position_mem_of_hom {V : FormalEt ((targetFunctor a).obj (Over.mk g))} {U : Z.Opens}
    (f : V ⟶ (openChart a g).obj U) (n : ℕ) (x : V.obj.level n) : position V n x ∈ U := by
  have h := position_mem a g U n (f.left.app n x)
  rwa [← Scheme.Hom.comp_apply, position_natural] at h

/-- A chart has at most one map to an open chart. -/
theorem openChart_subsingleton (V : FormalEt ((targetFunctor a).obj (Over.mk g))) (U : Z.Opens) :
    Subsingleton (V ⟶ (openChart a g).obj U) := by
  refine ⟨fun f h => FormalEt.Hom.ext (PadicFormalTarget.Hom.ext (funext fun n => ?_))⟩
  have : IsOpenImmersion (openInclusion g U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have := map_openImmersion a (openInclusion g U) n
  exact (cancel_mono (((targetFunctor a).map (openInclusion g U)).app n)).mp
    (congrArg (fun k : V.obj ⟶ _ => k.app n) (f.w.trans h.w.symm))

/-- A chart maps to an open chart as soon as its points lie over the open subset. -/
theorem openChart_lift (V : FormalEt ((targetFunctor a).obj (Over.mk g))) (U : Z.Opens)
    (h : ∀ n x, position V n x ∈ U) : Nonempty (V ⟶ (openChart a g).obj U) := by
  have hr (n : ℕ) : Set.range (position V n) ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact h n x
  let sq (n : ℕ) := map_cartesian a (openInclusion g U) n
  let r (n : ℕ) : V.obj.level n ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι (position V n) (hr n)
  have hj (n : ℕ) : r n ≫ U.ι = position V n := IsOpenImmersion.lift_fac _ _ _
  let l (n : ℕ) : V.obj.level n ⟶ ((openChart a g).obj U).obj.level n :=
    (sq n).lift (V.hom.app n) (r n) (hj n).symm
  have hl (n : ℕ) : l n ≫ ((openChart a g).obj U).hom.app n = V.hom.app n := (sq n).lift_fst _ _ _
  have : IsOpenImmersion (openInclusion g U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have hm (n : ℕ) : Mono (((openChart a g).obj U).hom.app n) := by
    have := map_openImmersion a (openInclusion g U) n
    exact inferInstanceAs (Mono (((targetFunctor a).map (openInclusion g U)).app n))
  exact ⟨⟨
    { app := l
      over := fun n => by
        rw [← ((openChart a g).obj U).hom.over, ← Category.assoc, hl, V.hom.over]
      naturality := fun n => by
        rw [← cancel_mono (((openChart a g).obj U).hom.app (n + 1)), Category.assoc, hl,
          Category.assoc, ((openChart a g).obj U).hom.naturality, ← Category.assoc, hl,
          V.hom.naturality] },
    PadicFormalTarget.Hom.ext (funext hl)⟩⟩

/-- Open charts form a representably flat functor on the open subsets. -/
theorem openChart_flat : RepresentablyFlat (openChart a g) where
  cofiltered V :=
    { nonempty := by
        obtain ⟨f⟩ := openChart_lift a g V ⊤ fun _ _ => trivial
        exact ⟨StructuredArrow.mk f⟩
      cone_objs := fun x y => by
        obtain ⟨f⟩ := openChart_lift a g V (x.right ⊓ y.right) fun n v =>
          ⟨position_mem_of_hom a g x.hom n v, position_mem_of_hom a g y.hom n v⟩
        exact ⟨StructuredArrow.mk f,
          StructuredArrow.homMk (homOfLE inf_le_left)
            ((openChart_subsingleton a g V _).elim _ _),
          StructuredArrow.homMk (homOfLE inf_le_right)
            ((openChart_subsingleton a g V _).elim _ _), trivial⟩
      cone_maps := fun x y f h => ⟨x, 𝟙 _, congrArg (𝟙 x ≫ ·)
        (StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))⟩ }

/-- Open charts cover as soon as the open subsets do. -/
theorem openChart_cover (U : Z.Opens) (S : Sieve ((openChart a g).obj U))
    (h : ∀ z ∈ U, ∃ (V : Z.Opens) (i : V ⟶ U), z ∈ V ∧ S ((openChart a g).map i)) :
    S ∈ JEt _ ((openChart a g).obj U) := by
  rw [mem_JEt_iff]
  intro x
  obtain ⟨V, i, hz, hS⟩ := h _ (toOriginal a ((openOver g).obj U) 0 x).property
  exact ⟨_, _, hS, mem_openChart a g i 0 x hz⟩

variable {D : Type (u + 1)} [SmallCategory D] {O : D ⥤ Z.Opens}

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The charts pulled back from a locally directed
family of open subsets form a local family. The members need not be a basis of the
topology of the pulled-back target. -/
theorem isLocalFamily_openChart (h : IsLocallyDirected O) :
    IsLocalFamily (JEt ((targetFunctor a).obj (Over.mk g))) (O ⋙ openChart a g) where
  sub V d := openChart_subsingleton a g V (O.obj d)
  cover V := by
    obtain ⟨f⟩ := openChart_lift a g V ⊤ fun _ _ => trivial
    let S : Sieve ((openChart a g).obj ⊤) :=
      { arrows := fun V' _ => ∃ d, Nonempty (V' ⟶ (openChart a g).obj (O.obj d))
        downward_closed := by
          rintro V₁ V₂ _ ⟨d, ⟨k⟩⟩ j
          exact ⟨d, ⟨j ≫ k⟩⟩ }
    refine ⟨S.pullback f, (JEt _).pullback_stable f (openChart_cover a g ⊤ S ?_),
      fun V' j hj => hj⟩
    intro z _
    obtain ⟨d, hd⟩ := h.cover z
    exact ⟨O.obj d, homOfLE le_top, hd, d, ⟨𝟙 _⟩⟩
  refine V d e k l := by
    obtain ⟨f⟩ := openChart_lift a g V (O.obj d ⊓ O.obj e) fun n v =>
      ⟨position_mem_of_hom a g (U := O.obj d) k n v, position_mem_of_hom a g (U := O.obj e) l n v⟩
    let S : Sieve ((openChart a g).obj (O.obj d ⊓ O.obj e)) :=
      { arrows := fun V' _ => ∃ (c : D) (_ : c ⟶ d) (_ : c ⟶ e),
          Nonempty (V' ⟶ (openChart a g).obj (O.obj c))
        downward_closed := by
          rintro V₁ V₂ _ ⟨c, i, i', ⟨k⟩⟩ j
          exact ⟨c, i, i', ⟨j ≫ k⟩⟩ }
    refine ⟨S.pullback f, (JEt _).pullback_stable f (openChart_cover a g _ S ?_),
      fun V' j hj => hj⟩
    rintro z ⟨hd, he⟩
    obtain ⟨c, i, i', hc⟩ := h.refine z d e hd he
    exact ⟨O.obj c, homOfLE (le_inf (leOfHom (O.map i)) (leOfHom (O.map i'))), hc,
      c, i, i', ⟨𝟙 _⟩⟩

/-- Injective étale sheaves restrict to injective diagrams on a locally directed family. -/
theorem injective_openChart {R : Type (u + 1)} [CommRing R] (h : IsLocallyDirected O)
    (I : (FormalEt ((targetFunctor a).obj (Over.mk g)))ᵒᵖ ⥤ ModuleCat.{u + 1} R)
    (hi : Injective I) (hs : Presieve.IsSheaf (JEt _) (I ⋙ forget _)) :
    Injective ((O ⋙ openChart a g).op ⋙ I) := by
  have := openChart_flat a g
  refine injective_restrict h ((openChart a g).op ⋙ I) (injective_flat _ I hi) fun U s hz => ?_
  let S : Sieve ((openChart a g).obj U) :=
    { arrows := fun V' j => I.map j.op s = 0
      downward_closed := by
        intro V₁ V₂ j hj k
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hj, map_zero] }
  have hS : S ∈ JEt _ ((openChart a g).obj U) := openChart_cover a g U S fun z hzU => by
    obtain ⟨V, i, hV, e⟩ := hz z hzU
    exact ⟨V, i, hV, e⟩
  refine (hs.isSeparated _ hS).ext fun V j hj => ?_
  exact Eq.trans hj (map_zero (ConcreteCategory.hom (I.map j.op))).symm

end Opens

end Masullo.Foundations.PrismaticSite.OpenDescent

end
end
