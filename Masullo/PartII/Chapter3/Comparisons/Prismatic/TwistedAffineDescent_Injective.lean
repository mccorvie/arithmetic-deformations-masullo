module

public import Masullo.Foundations.PrismaticSite.EtaleDescent
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Topology.Sheaves.Points
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Functor.Flat
import StacksFrontier.CategoryTheory.Sites.AbelianPullbackExact.LanCriterion

/-!
# Restriction of injective sheaves to a locally directed family of open subsets

Complete, Theorem II.3.8.2.1, p. 208; BS Construction 4.4, p. 37.

Let `O` be a family of open subsets which covers and in which every point of the intersection of two
members lies in a third member contained in both. For each point the members containing it form a
cofiltered category, so stalks along the family are filtered colimits. Injective presheaves with
locally determined sections embed in products of skyscrapers, and a skyscraper restricts to a
skyscraper for the stalk along the family (`injective_restrict`). The family need not be a basis,
and need not be stable under intersections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.OpenDescent

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

section Points

variable {T : Type u} [TopologicalSpace T]

/-- Membership of a point, as a set-valued functor on open subsets. -/
private def memFun (z : T) : Opens T ⥤ Type (u+1) where
  obj U := ULift.{u+1} (PLift (z ∈ U))
  map f := TypeCat.ofHom fun h => ⟨⟨leOfHom f h.down.down⟩⟩

private instance memFun_sub (z : T) (U : Opens T) : Subsingleton ((memFun z).obj U) :=
  inferInstanceAs (Subsingleton (ULift.{u+1} (PLift (z ∈ U))))

variable {D : Type (u+1)} [SmallCategory D]

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The hypothesis on a family of open sets under
which derived sections descend. The family covers, and near each point of a pairwise intersection
there is a member contained in both. It need not be a basis, nor be stable under intersection. -/
structure IsLocallyDirected (O : D ⥤ Opens T) : Prop where
  thin : ∀ {d e : D} (f g : d ⟶ e), f = g
  cover : ∀ z : T, ∃ d, z ∈ O.obj d
  refine : ∀ (z : T) (d e : D), z ∈ O.obj d → z ∈ O.obj e →
    ∃ (c : D) (_ : c ⟶ d) (_ : c ⟶ e), z ∈ O.obj c

private theorem cofiltered {O : D ⥤ Opens T} (h : IsLocallyDirected O) (z : T) :
    IsCofiltered (O ⋙ memFun z).Elements where
  nonempty := by
    obtain ⟨d, hd⟩ := h.cover z
    exact ⟨(O ⋙ memFun z).elementsMk d ⟨⟨hd⟩⟩⟩
  cone_objs x y := by
    obtain ⟨c, a, b, hc⟩ := h.refine z x.obj y.obj x.val.down.down y.val.down.down
    exact ⟨(O ⋙ memFun z).elementsMk c ⟨⟨hc⟩⟩, Functor.Elements.homMk a
      (Subsingleton.elim (α := (memFun z).obj _) _ _),
      Functor.Elements.homMk b (Subsingleton.elim (α := (memFun z).obj _) _ _), trivial⟩
  cone_maps x y f g := ⟨x, 𝟙 _, congrArg (𝟙 x ≫ ·) (Functor.Elements.hom_ext (h.thin _ _))⟩

/-- Stalks along the family, as points for the trivial topology on the index category. -/
private def stalk {O : D ⥤ Opens T} (h : IsLocallyDirected O) (z : T) :
    GrothendieckTopology.Point.{u+1} (⊥ : GrothendieckTopology D) where
  fiber := O ⋙ memFun z
  initiallySmall := initiallySmall_of_essentiallySmall _
  isCofiltered := cofiltered h z
  jointly_surjective {V} S hs x := by
    rw [GrothendieckTopology.bot_covering] at hs
    exact ⟨V, 𝟙 _, hs.symm ▸ trivial, x, Functor.map_id_apply _ _ _⟩

private def wholeStalk (z : T) :
    GrothendieckTopology.Point.{u+1} (⊥ : GrothendieckTopology (Opens T)) where
  fiber := memFun z
  isCofiltered :=
    { nonempty := ⟨(memFun z).elementsMk ⊤ ⟨⟨trivial⟩⟩⟩
      cone_objs x y := ⟨(memFun z).elementsMk (x.obj ⊓ y.obj) ⟨⟨x.val.down.down, y.val.down.down⟩⟩,
        Functor.Elements.homMk (homOfLE inf_le_left) (Subsingleton.elim _ _),
        Functor.Elements.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _), trivial⟩
      cone_maps x y f g := ⟨x, 𝟙 _, congrArg (𝟙 x ≫ ·)
        (Functor.Elements.hom_ext (Subsingleton.elim _ _))⟩ }
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {V} S hs x := by
    rw [GrothendieckTopology.bot_covering] at hs
    exact ⟨V, 𝟙 _, hs.symm ▸ trivial, x, Functor.map_id_apply _ _ _⟩

variable {R : Type (u+1)} [CommRing R]

private theorem sky_injective {C : Type (u+1)} [SmallCategory C]
    (Φ : GrothendieckTopology.Point.{u+1} (⊥ : GrothendieckTopology C))
    (E : ModuleCat.{u+1} R) [Injective E] : Injective (Φ.skyscraperPresheaf E) :=
  Φ.skyscraperPresheafAdjunction.map_injective E inferInstance

private def stalkEmbedding (G : (Opens T)ᵒᵖ ⥤ ModuleCat.{u+1} R) (z : T) :
    G ⟶ (wholeStalk z).skyscraperPresheaf (Injective.under ((wholeStalk z).presheafFiber.obj G)) :=
  (wholeStalk z).skyscraperPresheafHomEquiv (Injective.ι _)

/-- A section is locally zero once all its stalks vanish. -/
private theorem stalkEmbedding_zero (G : (Opens T)ᵒᵖ ⥤ ModuleCat.{u+1} R) (z : T) (U : Opens T)
    (hz : z ∈ U) (s : G.obj (op U)) (hs : (stalkEmbedding G z).app (op U) s = 0) :
    ∃ (V : Opens T) (i : V ⟶ U), z ∈ V ∧ G.map i.op s = 0 := by
  let Φ := wholeStalk z
  let x : Φ.fiber.obj U := ⟨⟨hz⟩⟩
  have e : Φ.toPresheafFiber U x G ≫ Injective.ι (Φ.presheafFiber.obj G) =
      (stalkEmbedding G z).app (op U) ≫ Pi.π _ x :=
    (Φ.skyscraperPresheafHomEquiv_app_π (Injective.ι _) U x).symm
  have e0 : Injective.ι (Φ.presheafFiber.obj G) (Φ.toPresheafFiber U x G s) = 0 := by
    refine (ConcreteCategory.congr_hom e s).trans ?_
    exact (congrArg (ConcreteCategory.hom (Pi.π (fun _ : Φ.fiber.obj U =>
      Injective.under (Φ.presheafFiber.obj G)) x)) hs).trans (map_zero _)
  have e1 : Φ.toPresheafFiber U x G s = Φ.toPresheafFiber U x G 0 := by
    apply (ModuleCat.mono_iff_injective (Injective.ι (Φ.presheafFiber.obj G))).mp inferInstance
    rw [e0, map_zero, map_zero]
  obtain ⟨V, i, y, -, hy⟩ := (Φ.toPresheafFiber_eq_iff' (P := G) U x s 0).mp e1
  exact ⟨V, i, y.down.down, hy.trans (map_zero _)⟩

/-- Restriction to a locally directed family of open subsets preserves injectives, as soon as
sections are determined locally. Embed in a product of skyscrapers: the restriction of each one
is again coinduced from a *filtered* stalk. -/
theorem injective_restrict {O : D ⥤ Opens T} (h : IsLocallyDirected O)
    (G : (Opens T)ᵒᵖ ⥤ ModuleCat.{u+1} R) (hi : Injective G)
    (hsep : ∀ (U : Opens T) (s : G.obj (op U)),
      (∀ z ∈ U, ∃ (V : Opens T) (i : V ⟶ U), z ∈ V ∧ G.map i.op s = 0) → s = 0) :
    Injective (O.op ⋙ G) := by
  let E := fun z : ULift.{u+1} T => Injective.under ((wholeStalk z.down).presheafFiber.obj G)
  let K := fun z : ULift.{u+1} T => (wholeStalk z.down).skyscraperPresheaf (E z)
  let e : G ⟶ ∏ᶜ K := Pi.lift fun z => stalkEmbedding G z.down
  have he : Mono e := by
    rw [NatTrans.mono_iff_mono_app]
    rintro ⟨U⟩
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro s hs
    refine hsep U s fun z hz => stalkEmbedding_zero G z U hz s ?_
    have h1 : (stalkEmbedding G z).app (op U) = e.app (op U) ≫ (Pi.π K ⟨z⟩).app (op U) := by
      have h0 : e ≫ Pi.π K ⟨z⟩ = stalkEmbedding G z := limit.lift_π _ _
      rw [← NatTrans.comp_app, h0]
    rw [h1, ModuleCat.comp_apply, hs, map_zero]
  let r : ∏ᶜ K ⟶ G := Injective.factorThru (𝟙 G) e
  have her : e ≫ r = 𝟙 G := Injective.comp_factorThru _ _
  let F := (Functor.whiskeringLeft Dᵒᵖ (Opens T)ᵒᵖ (ModuleCat.{u+1} R)).obj O.op
  have hK : ∀ z, Injective (F.obj (K z)) := fun z => sky_injective (stalk h z.down) (E z)
  have hP : Injective (F.obj (∏ᶜ K)) :=
    Injective.of_iso (PreservesProduct.iso F K).symm inferInstance
  exact (⟨F.map e, F.map r, by rw [← F.map_comp, her, F.map_id]⟩ :
    Retract (F.obj G) (F.obj (∏ᶜ K))).injective

end Points

section Flat

variable {T : Type u} [TopologicalSpace T] {C : Type (u+1)} [SmallCategory C]
  {R : Type (u+1)} [CommRing R]

/-- Restriction along a representably flat functor from open subsets preserves injective
presheaves: its left adjoint is a filtered left Kan extension. -/
theorem injective_flat (W : Opens T ⥤ C) [RepresentablyFlat W]
    (I : Cᵒᵖ ⥤ ModuleCat.{u+1} R) (hi : Injective I) : Injective (W.op ⋙ I) := by
  let q : AsSmall.{u+1} (Opens T) ⥤ C := AsSmall.down ⋙ W
  have : RepresentablyFlat (AsSmall.down : AsSmall.{u+1} (Opens T) ⥤ Opens T) :=
    inferInstanceAs (RepresentablyFlat (AsSmall.equiv (C := Opens T)).inverse)
  have hq : RepresentablyFlat q := RepresentablyFlat.comp _ _
  have : PreservesFiniteLimits (q.op.lan : (_ ⥤ ModuleCat.{u+1} R) ⥤ _) :=
    lan_preservesFiniteLimits_of_flat _ q
  have h1 : Injective (q.op ⋙ I) :=
    (q.op.lanAdjunction (ModuleCat.{u+1} R)).map_injective I hi
  let e : ((AsSmall.{u+1} (Opens T))ᵒᵖ ⥤ ModuleCat.{u+1} R) ≌ ((Opens T)ᵒᵖ ⥤ ModuleCat.{u+1} R) :=
    (AsSmall.equiv (C := Opens T)).symm.op.congrLeft
  have h2 : Injective (e.functor.obj (q.op ⋙ I)) := e.symm.toAdjunction.map_injective _ h1
  exact h2

end Flat

section Limit

variable {C : Type (u+1)} [SmallCategory C] (J : GrothendieckTopology C)
  {D : Type (u+1)} [SmallCategory D]

/-- The purely site-theoretic conditions satisfied by a locally directed family of
subobjects of the final object. -/
structure IsLocalFamily (W : D ⥤ C) : Prop where
  sub : ∀ (V : C) (d : D), Subsingleton (V ⟶ W.obj d)
  cover : ∀ V : C, ∃ S ∈ J V, ∀ ⦃V' : C⦄ (g : V' ⟶ V), S g → ∃ d, Nonempty (V' ⟶ W.obj d)
  refine : ∀ (V : C) (d e : D), (V ⟶ W.obj d) → (V ⟶ W.obj e) →
    ∃ S ∈ J V, ∀ ⦃V' : C⦄ (g : V' ⟶ V), S g →
      ∃ (c : D) (_ : c ⟶ d) (_ : c ⟶ e), Nonempty (V' ⟶ W.obj c)

variable {R : Type*} [CommRing R] {J}

variable {W : D ⥤ C}

/-- A sheaf has as its value on a final object the limit over a locally directed family. The
compatibility on an intersection is checked on members of the family contained in it. -/
theorem existsUnique_glue (h : IsLocalFamily J W) (F : Cᵒᵖ ⥤ Type*)
    (hF : Presieve.IsSheaf J F) {t : C} (ht : IsTerminal t)
    (s : ∀ d, F.obj (op (W.obj d)))
    (hs : ∀ {d e : D} (a : d ⟶ e), F.map (W.map a).op (s e) = s d) :
    ∃! x : F.obj (op t), ∀ d, F.map (ht.from (W.obj d)).op x = s d := by
  have sep : ∀ {V : C} {S : Sieve V}, S ∈ J V → ∀ x y : F.obj (op V),
      (∀ ⦃V' : C⦄ (g : V' ⟶ V), S g → F.map g.op x = F.map g.op y) → x = y :=
    fun hS x y e => (hF.isSeparated _ hS).ext e
  have agree : ∀ {V : C} {d e : D} (a : V ⟶ W.obj d) (b : V ⟶ W.obj e),
      F.map a.op (s d) = F.map b.op (s e) := by
    intro V d e a b
    obtain ⟨S, hS, hc⟩ := h.refine V d e a b
    refine sep hS _ _ fun V' g hg => ?_
    obtain ⟨c, i, j, ⟨k⟩⟩ := hc g hg
    have hi : g ≫ a = k ≫ W.map i := (h.sub V' d).elim _ _
    have hj : g ≫ b = k ≫ W.map j := (h.sub V' e).elim _ _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hi, hj,
      op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hs, hs]
  obtain ⟨S, hS, hc⟩ := h.cover t
  choose d hd using hc
  let y : Presieve.FamilyOfElements F S.arrows := fun V g hg =>
    F.map (hd g hg).some.op (s (d g hg))
  have hy : y.Compatible := by
    intro V₁ V₂ Z a₁ a₂ g₁ g₂ h₁ h₂ _
    change F.map a₁.op (F.map _ _) = F.map a₂.op (F.map _ _)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact agree _ _
  obtain ⟨x, hx, hu⟩ := hF S hS y hy
  have key : ∀ e, F.map (ht.from (W.obj e)).op x = s e := by
    intro e
    refine sep (J.pullback_stable (ht.from (W.obj e)) hS) _ _ fun V' g hg => ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    exact (hx _ hg).trans (agree _ _)
  refine ⟨x, key, fun x' hx' => hu x' fun V g hg => ?_⟩
  have e : g = (hd g hg).some ≫ ht.from (W.obj (d g hg)) := ht.hom_ext _ _
  change F.map g.op x' = F.map (hd g hg).some.op (s (d g hg))
  rw [← hx' (d g hg), ← Functor.map_comp_apply, ← op_comp, ← e]

end Limit

end Masullo.Foundations.PrismaticSite.OpenDescent

end
end
