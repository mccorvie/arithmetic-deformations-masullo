module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedTower_Descent

/-!
# The Kummer tower as a tower of presheaves on the principal opens

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14, pp. 77–80. Fix a chart
`g : ℤ[T₁^±, …, T_d^±] ⟶ R`, for example the torus coordinates of a very small frame. On the poset of
all principal formal opens of `𝒪_C ⊗ R` we put the finite levels and the completed limit of the
Kummer tower of `g` together into presheaves of rings.

* `stagePresheaf`, `limitPresheaf` are the presheaves, with values described by `stagePresheafEquiv`
  and `limitPresheafEquiv`.
* `stageTransition`, `stageInto`, `stagePresheafAction` and `limitPresheafAction` are the
  transition maps and the Kummer actions. They commute with restriction.
* `stage_pairExact`, `limit_pairExact` and `limitModules_descent` are two-open descent, modulo
  every power of `p` and on the completed rings.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.LocalizedTower

open CategoryTheory Opposite Ideal KummerTorus EtaleKummerTower
open Masullo.ADI.Scholze AOmega AOmega.FormalLeg
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R))
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)
local notation "Γ" => gamma q d O

section General

variable {S T T' T'' : Type} [CommRing S] [CommRing T] [CommRing T'] [CommRing T'']
  {φ : 𝒪[c.C] →+* S} {σ : S →+* T} {σ' : S →+* T'} {σ'' : S →+* T''}

/-- Maps between presheaves of completed localizations are determined on global functions. -/
theorem openPresheaf_ext {u v : openPresheaf c (φ := φ) σ ⟶ openPresheaf c σ'}
    (h : ∀ b x, (u.app (op b)).hom (toOpen c σ b x) = (v.app (op b)).hom (toOpen c σ b x)) :
    u = v :=
  NatTrans.ext (funext fun b => CommRingCat.hom_ext
    (open_ext c (C := OpenRing c σ' b.unop) (h b.unop)))

/-- The maps of presheaves induced by maps of algebras compose. -/
theorem openPresheafMap_comp (u : T →+* T') (h : u.comp σ = σ') (v : T' →+* T'')
    (k : v.comp σ' = σ'') (w : T →+* T'') (l : w.comp σ = σ'') (e : v.comp u = w) :
    openPresheafMap c (φ := φ) u h ≫ openPresheafMap c v k = openPresheafMap c w l := by
  subst e
  exact NatTrans.ext (funext fun b => CommRingCat.hom_ext (openMap_comp c u h v k l b.unop))

end General

section Presheaves

/-- The finite level `n` of the Kummer tower on the principal formal opens. -/
@[expose] def stagePresheaf (n : ℕ) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  openPresheaf c (stageMapS c d g n)

/-- The completed limit of the Kummer tower on the principal formal opens. -/
@[expose] def limitPresheaf : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} := openPresheaf c (limitMapS c d g)

/-- The value of level `n` on `D(f)` is the localized level. -/
def stagePresheafEquiv (n : ℕ) (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) :
    LocalStage c d g f n ≃+* (stagePresheaf c d g n).obj (op (principalObj ψ f)) :=
  openEquiv c (stageMapS c d g n) f

/-- The value of the limit on `D(f)` is the localized limit. -/
def limitPresheafEquiv (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) :
    LocalLimit c d g f ≃+* (limitPresheaf c d g).obj (op (principalObj ψ f)) :=
  openEquiv c (limitMapS c d g) f

theorem stagePresheafEquiv_apply (n : ℕ) (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) (x : Stage(q, c, d, g, n)) :
    stagePresheafEquiv c d g n f (toLocalStage c d g f n x) =
      toOpen c (stageMapS c d g n) (principalObj ψ f) x := openEquiv_apply c _ f x

theorem limitPresheafEquiv_apply (f : 𝒪[Cyclo.C c] ⊗[ℤ] R) (x : Limit(q, c, d, g)) :
    limitPresheafEquiv c d g f (toLocalLimit c d g f x) =
      toOpen c (limitMapS c d g) (principalObj ψ f) x := openEquiv_apply c _ f x

/-- The transition maps of the tower of presheaves. -/
@[expose] def stageTransition {m n : ℕ} (h : m ≤ n) :
    stagePresheaf c d g m ⟶ stagePresheaf c d g n :=
  openPresheafMap c (step c d g h) (step_stageMapS c d g h)

/-- The map from a finite level to the completed limit. -/
@[expose] def stageInto (n : ℕ) : stagePresheaf c d g n ⟶ limitPresheaf c d g :=
  openPresheafMap c (intoLimit c d g n) (intoLimit_stageMapS c d g n)

theorem stageTransition_comp {l m n : ℕ} (h : l ≤ m) (i : m ≤ n) :
    stageTransition c d g h ≫ stageTransition c d g i = stageTransition c d g (h.trans i) :=
  openPresheafMap_comp c _ _ _ _ _ _ (step_comp c d g h i)

theorem stageTransition_into {m n : ℕ} (h : m ≤ n) :
    stageTransition c d g h ≫ stageInto c d g n = stageInto c d g m :=
  openPresheafMap_comp c _ _ _ _ _ _ (intoLimit_step c d g h)

/-- The Kummer action on level `n`, as an action on the presheaf. -/
@[expose] def stagePresheafAction (n : ℕ) (t : μ n) : stagePresheaf c d g n ⟶ stagePresheaf c d g n :=
  openPresheafMap c (atStage c d g n t).toAlgHom.toRingHom
    (RingHom.ext (atStage_stageMapS c d g n t))

/-- The Kummer action on the completed limit, as an action on the presheaf. -/
@[expose] def limitPresheafAction (t : Γ) : limitPresheaf c d g ⟶ limitPresheaf c d g :=
  openPresheafMap c (onLimit c d g t).toAlgHom.toRingHom (RingHom.ext (onLimit_limitMapS c d g t))

theorem limitPresheafAction_apply (t : Γ) (b : BasisOpens 𝓑) (x : Limit(q, c, d, g)) :
    ((limitPresheafAction c d g t).app (op b)).hom (toOpen c (limitMapS c d g) b x) =
      toOpen c (limitMapS c d g) b (onLimit c d g t x) :=
  openMap_apply c (onLimit c d g t).toAlgHom.toRingHom
    (RingHom.ext (onLimit_limitMapS c d g t)) b x

theorem stagePresheafAction_apply (n : ℕ) (t : μ n) (b : BasisOpens 𝓑)
    (x : Stage(q, c, d, g, n)) :
    ((stagePresheafAction c d g n t).app (op b)).hom (toOpen c (stageMapS c d g n) b x) =
      toOpen c (stageMapS c d g n) b (atStage c d g n t x) :=
  openMap_apply c (atStage c d g n t).toAlgHom.toRingHom
    (RingHom.ext (atStage_stageMapS c d g n t)) b x

theorem limitPresheafAction_one : limitPresheafAction c d g 1 = 𝟙 _ := by
  refine openPresheaf_ext c fun b x => ?_
  refine (limitPresheafAction_apply c d g 1 b x).trans ?_
  rw [map_one]
  rfl

theorem limitPresheafAction_mul (s t : Γ) :
    limitPresheafAction c d g (s * t) = limitPresheafAction c d g t ≫ limitPresheafAction c d g s := by
  refine openPresheaf_ext c fun b x => ?_
  refine (limitPresheafAction_apply c d g (s * t) b x).trans ?_
  refine Eq.trans ?_ ((congrArg ((limitPresheafAction c d g s).app (op b)).hom
    (limitPresheafAction_apply c d g t b x)).trans
      (limitPresheafAction_apply c d g s b _)).symm
  rw [map_mul]
  rfl

/-- The action on the limit restricts to the actions on the finite levels. -/
theorem stageInto_action (t : Γ) (n : ℕ) :
    stagePresheafAction c d g n (t.val n) ≫ stageInto c d g n =
      stageInto c d g n ≫ limitPresheafAction c d g t :=
  (openPresheafMap_comp c _ _ _ _ ((onLimit c d g t).toAlgHom.toRingHom.comp (intoLimit c d g n))
    (RingHom.ext fun x => (congrArg (onLimit c d g t) (intoLimit_image c d g x n)).trans
      (onLimit_limitMapS c d g t x))
    (RingHom.ext fun x => (onLimit_stage c d g t n x).symm)).trans
    (openPresheafMap_comp c _ _ _ _ _ _ rfl).symm

/-- The tower vanishes on the empty open. -/
theorem presheaf_empty {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    (∀ n, Subsingleton ((stagePresheaf c d g n).obj (op b))) ∧
      Subsingleton ((limitPresheaf c d g).obj (op b)) :=
  ⟨fun _ => openRing_empty c _ h, openRing_empty c _ h⟩

end Presheaves

section Descent

variable {b V W : BasisOpens (principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] R)))}

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for the finite levels, modulo `pᵏ`. -/
theorem stage_pairExact (n k : ℕ) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) :
    PairExact (modMap q k (openRestrict c (stageMapS c d g n) hV))
      (modMap q k (openRestrict c (stageMapS c d g n) hW))
      (modMap q k (openRestrict c (stageMapS c d g n) (interOpen_left c V W)))
      (modMap q k (openRestrict c (stageMapS c d g n) (interOpen_right c V W))) :=
  open_pairExact_mod c _ hV hW hb k

/-- Paper: BMS Proposition 9.14, pp. 77–80. Two-open descent for the limit, modulo `pᵏ`. -/
theorem limit_pairExact (k : ℕ) (hV : V.open ≤ b.open) (hW : W.open ≤ b.open)
    (hb : b.open ≤ V.open ⊔ W.open) :
    PairExact (modMap q k (openRestrict c (limitMapS c d g) hV))
      (modMap q k (openRestrict c (limitMapS c d g) hW))
      (modMap q k (openRestrict c (limitMapS c d g) (interOpen_left c V W)))
      (modMap q k (openRestrict c (limitMapS c d g) (interOpen_right c V W))) :=
  open_pairExact_mod c _ hV hW hb k

/-- Paper: BMS Proposition 9.14, pp. 77–80. The derived form of two-open descent for the limit and
its reductions, over any ring of constants. This is the form in which descent enters a separated
model, for the rings themselves. It says nothing on Witt vectors or on cohomology modulo `μ`. -/
theorem limitModules_descent {A : Type 1} [CommRing A] (a : A →+* Limit(q, c, d, g))
    (hV : V.open ≤ b.open) (hW : W.open ≤ b.open) (hb : b.open ≤ V.open ⊔ W.open) :
    DescentAt (pairSieve b V W)
        ((DerivedCategory.singleFunctor _ 0).obj (openModules c (φ := ψ) (limitMapS c d g) a)) ∧
      ∀ k, DescentAt (pairSieve b V W) ((DerivedCategory.singleFunctor _ 0).obj
        (openReductionModules c (φ := ψ) (limitMapS c d g) a k)) :=
  ⟨openModules_descent c _ a hV hW hb, fun k => openReductionModules_descent c _ a k hV hW hb⟩

end Descent

end Masullo.Foundations.PrismaticSite.LocalizedTower
