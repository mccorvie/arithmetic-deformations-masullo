module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Composition
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction

/-!
# The reduction and the change of the base chart

Complete, Part II, Definition II.3.5.2.1, p. 187, and the proof of Theorem II.3.5.2.2, p. 189. The
reduction of the relative complex to the special fibre commutes with the maps for `c → c'`, where a
fibre chart over `U'` is regarded as a fibre chart over `U`.

* `LevelSystem.Hom.derived_baseChange`: a map of systems of levels commutes with the base change maps.
* `complexReduction_baseChange`: the case of the reduction modulo `I`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2 Masullo.Foundations.ChartSite
open scoped CategoryTheory.Prod

universe u v

attribute [local instance] HasDerivedCategory.standard

section Cochains

variable {A : Type u} [CommRing A]
variable {K K' : Type v} [Category.{u} K] [Category.{u} K']
variable {B B' D D' : CommAlgCat.{u} A}
variable {F : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {F' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {H : (K × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {H' : (K' × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{u} A}
variable {c : BaseCone B F} {c' : BaseCone B' F'} {d : BaseCone D H} {d' : BaseCone D' H'}

/-- A commutative square of changes of Čech data gives a commutative square of Čech diagrams. The
index category changes in one direction. -/
theorem cochains_exchange (w : K' ⥤ K) (σ : B ⟶ B') (φ : B ⟶ D) (ψ : B' ⟶ D') (τ : D ⟶ D')
    (e : ψ.hom.toRingHom.comp σ.hom.toRingHom = τ.hom.toRingHom.comp φ.hom.toRingHom)
    (m : Functor.prod (Functor.prod w (𝟭 _)) (𝟭 _) ⋙ F ⟶ F') (n : F' ⟶ H') (n₀ : F ⟶ H)
    (m₀ : Functor.prod (Functor.prod w (𝟭 _)) (𝟭 _) ⋙ H ⟶ H')
    (hm : ∀ i : (K' × SimplexCategory) × ℕ+ᵒᵈ,
      c.app ((w.obj i.1.1, i.1.2), i.2) ≫ m.app i = σ ≫ c'.app i)
    (hn : ∀ i, c'.app i ≫ n.app i = ψ ≫ d'.app i) (hn₀ : ∀ i, c.app i ≫ n₀.app i = φ ≫ d.app i)
    (hm₀ : ∀ i : (K' × SimplexCategory) × ℕ+ᵒᵈ,
      d.app ((w.obj i.1.1, i.1.2), i.2) ≫ m₀.app i = τ ≫ d'.app i)
    (h : ∀ i : (K' × SimplexCategory) × ℕ+ᵒᵈ,
      m.app i ≫ n.app i = n₀.app ((w.obj i.1.1, i.1.2), i.2) ≫ m₀.app i) :
    ((pullDiagram (𝟭 K') B).mapCochainComplexPlus.map
          (CechChange.mk (c := c) (c' := c') σ w m hm).cochains ≫
        (restrictDiagram σ.hom.toRingHom K').mapCochainComplexPlus.map
          (CechChange.mk (c := c') (c' := d') ψ (𝟭 K') n hn).cochains) ≫
        diagramSquare _ _ _ _ e (cechDiagram (algebraOver d')) =
      (pullDiagram w B).mapCochainComplexPlus.map
          (CechChange.mk (c := c) (c' := d) φ (𝟭 K) n₀ hn₀).cochains ≫
        (restrictDiagram φ.hom.toRingHom K').mapCochainComplexPlus.map
          (CechChange.mk (c := d) (c' := d') τ w m₀ hm₀).cochains := by
  let s := CechChange.mk (c := c) (c' := c') σ w m hm
  let p := CechChange.mk (c := c') (c' := d') ψ (𝟭 K') n hn
  let q := CechChange.mk (c := c) (c' := d) φ (𝟭 K) n₀ hn₀
  let s' := CechChange.mk (c := d) (c' := d') τ w m₀ hm₀
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rcases lt_or_ge n 0 with hn' | hn'
  · exact ((pullDiagram w B).map_isZero (CechChange.cechDiagram_isZero c n hn')).eq_of_src _ _
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn'
    refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    refine CechChange.projectDegree_ext d' i b fun r => ?_
    have h₁ := ConcreteCategory.congr_hom (p.cochains_project i b r)
      ((s.cochains.hom.f (b : ℤ)).app i x)
    have h₂ := ConcreteCategory.congr_hom (s.cochains_project i b r) x
    have h₃ := ConcreteCategory.congr_hom (s'.cochains_project i b r)
      ((q.cochains.hom.f (b : ℤ)).app (w.obj i) x)
    have h₄ := ConcreteCategory.congr_hom (q.cochains_project (w.obj i) b r) x
    have h₅ := ConcreteCategory.congr_hom (h ((i, .mk b), r))
      (projectDegree (algebraOver c) (w.obj i) b r x)
    exact (h₁.trans (congrArg (p.map.app ((i, .mk b), r)).hom h₂)).trans
      (h₅.trans (h₃.trans (congrArg (s'.map.app ((i, .mk b), r)).hom h₄)).symm)

end Cochains

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y}

namespace LevelSystem.Hom

variable {S S' : LevelSystem g f} (φ : Hom S S')
variable {C D : Chart g} {a a' : SimplexCategory}

/-- The square of rings of a map of systems and a change of base chart. -/
theorem ring_square (t : C ⟶ D) (θ : a ⟶ a') :
    (φ.ring D a').hom.toRingHom.comp (S.ringMap t θ).hom.toRingHom =
      (S'.ringMap t θ).hom.toRingHom.comp (φ.ring C a).hom.toRingHom :=
  RingHom.ext fun x => ConcreteCategory.congr_hom (φ.ring_naturality t θ) x

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The map of complexes of a map of systems commutes
with the change of the base chart, for all arrows `t : (U, V) → (U', V')` and all maps `θ` of the
simplicial degrees. -/
theorem derived_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    S.baseChange t θ ≫
        (ModuleCat.restrictScalars.{u} (S.ringMap t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (φ.derived D a') ≫
        squarePlus _ _ _ _ (φ.ring_square t θ) (S'.complex D a') =
      φ.derived C a ≫
        (ModuleCat.restrictScalars.{u} (φ.ring C a).hom.toRingHom).mapDerivedCategoryPlus.map
          (S'.baseChange t θ) :=
  derivedChange_exchange _ _ _ _ (φ.ring_square t θ) (transport f t)
    (S.baseChangeData t θ).cochains (φ.change D a').cochains (φ.change C a).cochains
    (S'.baseChangeData t θ).cochains
    (cochains_exchange (transport f t) _ _ _ _ (φ.ring_square t θ) _ _ _ _
      (S.baseChangeData t θ).structure_map (φ.change D a').structure_map
      (φ.change C a).structure_map (S'.baseChangeData t θ).structure_map
      fun i => φ.total.naturality ((((transportLift f t).app i.1.1 ×ₘ θ) ×ₘ 𝟙 i.1.2) ×ₘ 𝟙 i.2))

end LevelSystem.Hom

section Reduction

variable (f) [Smooth g] [Smooth f]
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable {C D : Chart g} {a a' : SimplexCategory}

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map `D̂_c → D̂_{c'}` for `c → c'`. -/
@[expose] def specialBaseMap (t : C ⟶ D) (θ : a ⟶ a') : specialRing f C a ⟶ specialRing f D a' :=
  (specialSystem g f).ringMap t θ

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The map of the complexes of the special fibre for
`c → c'`, over `D̂_c → D̂_{c'}`. -/
@[expose] def specialBaseChange (t : C ⟶ D) (θ : a ⟶ a') : specialComplex f C a ⟶
    (ModuleCat.restrictScalars.{u} (specialBaseMap f t θ).hom.toRingHom).mapDerivedCategoryPlus.obj
      (specialComplex f D a') :=
  (specialSystem g f).baseChange t θ

/-- The square of the rings `D_c → D̂_c` for `c → c'`. -/
theorem specialRing_square (t : C ⟶ D) (θ : a ⟶ a') :
    (specialRingMap f N k D a').hom.toRingHom.comp (baseMap N k t θ).hom.toRingHom =
      (specialBaseMap f t θ).hom.toRingHom.comp (specialRingMap f N k C a).hom.toRingHom :=
  (specialReduction g f N k).ring_square t θ

/-- Paper: Complete Theorem II.3.5.2.2, p. 188, and Definition II.3.5.2.1, p. 187. The reduction of the
relative complex to the special fibre commutes with the maps `C_{H_A,c}(X/Y) → C_{H_A,c'}(X/Y)`. -/
theorem complexReduction_baseChange (t : C ⟶ D) (θ : a ⟶ a') :
    relativeBaseChange f N k t θ ≫
        (ModuleCat.restrictScalars.{u} (baseMap N k t θ).hom.toRingHom).mapDerivedCategoryPlus.map
          (complexReduction f N k D a') ≫
        squarePlus _ _ _ _ (specialRing_square f N k t θ) (specialComplex f D a') =
      complexReduction f N k C a ≫
        (ModuleCat.restrictScalars.{u} (specialRingMap f N k C a).hom.toRingHom
          ).mapDerivedCategoryPlus.map (specialBaseChange f t θ) :=
  (specialReduction g f N k).derived_baseChange t θ

end Reduction

end Masullo.PartII.Chapter3.EtaleMixed
