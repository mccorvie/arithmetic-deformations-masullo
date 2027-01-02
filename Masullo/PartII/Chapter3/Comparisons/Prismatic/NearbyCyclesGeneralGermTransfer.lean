module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRefinements

/-!
# Transfer of chart conditions to a germ
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite GrothendieckTopology

universe w

variable {B C : Type w} [SmallCategory B] [SmallCategory C]
    (i : C ⥤ B) (K : GrothendieckTopology C)

variable {i K} {W V : B} [i.Faithful]
  {Φ : Point.{w} (⊥ : GrothendieckTopology B)}
  (e : Φ.fiber ⟶ coyoneda.obj (op W))

theorem germ_natural {D E : B} (x : Φ.fiber.obj D) (f : D ⟶ E) :
    e.app E (Φ.fiber.map f x) = e.app D x ≫ f :=
  e.naturality_apply f x

theorem transfer (h : Refines i W) (hl : Lifts i K W) (hf : Factors i W V)
    (he : Equalizes i W V) (hc : ∀ U, Function.Bijective (e.app (i.obj U)))
    (hv : Function.Injective (e.app V)) : Good i K V Φ := by
  have lift (U V : C) (f : U ⟶ V) (x : Φ.fiber.obj (i.obj U))
      (y : Φ.fiber.obj (i.obj V)) (hx : e.app _ x ≫ i.map f = e.app _ y) :
      Φ.fiber.map (i.map f) x = y := (hc V).1 ((germ_natural e x _).trans hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine { nonempty := ?_, cone_objs := ?_, cone_maps := ?_ }
    · intro X Y
      obtain ⟨Z, a, b, z, ha, hb⟩ := h.2.1 X.obj Y.obj (e.app _ X.val) (e.app _ Y.val)
      obtain ⟨u, hu⟩ := (hc Z).2 z
      exact ⟨Functor.elementsMk _ Z u, Functor.Elements.homMk a
        (lift _ _ a u _ (by rw [hu]; exact ha)), Functor.Elements.homMk b
        (lift _ _ b u _ (by rw [hu]; exact hb)), trivial⟩
    · intro X Y f g
      have eq : e.app _ X.val ≫ i.map f.hom = e.app _ X.val ≫ i.map g.hom :=
        (germ_natural e X.val _).symm.trans
          ((congrArg (e.app _) (f.map_val.trans g.map_val.symm)).trans (germ_natural e X.val _))
      obtain ⟨Z, t, z, ht, heq⟩ := h.2.2 Y.obj X.obj _ _ _ eq
      obtain ⟨u, hu⟩ := (hc Z).2 z
      refine ⟨Functor.elementsMk _ Z u, Functor.Elements.homMk t
        (lift _ _ t u _ (by rw [hu]; exact ht)), Functor.Elements.hom_ext ?_⟩
      change t ≫ f.hom = t ≫ g.hom
      exact i.map_injective (by rw [i.map_comp, i.map_comp, heq])
    · obtain ⟨U, ⟨x⟩⟩ := h.1
      exact ⟨Functor.elementsMk _ U ((hc U).2 x).choose⟩
  · intro U S hS x
    obtain ⟨Y, f, hf, y, hy⟩ := hl U S hS (e.app _ x)
    obtain ⟨z, hz⟩ := (hc Y).2 y
    exact ⟨Y, f, hf, z, lift _ _ f z x (by rw [hz]; exact hy)⟩
  · intro v
    obtain ⟨U, f, x, hx⟩ := hf (e.app _ v)
    obtain ⟨z, hz⟩ := (hc U).2 x
    exact ⟨U, f, z, hv (by rw [germ_natural, hz]; exact hx)⟩
  · intro U f g x hx
    obtain ⟨Y, a, y, hy, hfg⟩ := he U (e.app _ x) f g (by
      rw [← germ_natural, ← germ_natural, hx])
    obtain ⟨z, hz⟩ := (hc Y).2 y
    exact ⟨Y, a, z, lift _ _ a z x (by rw [hz]; exact hy), hfg⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
