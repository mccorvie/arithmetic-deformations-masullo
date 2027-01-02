module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Redundant
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Weights
public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Adic

/-!
# Naturality of the continuous Koszul comparison

Paper: Complete I.3.5.3.1, p. 102, BMS Lemma 7.3 and §9.
A change of labels pulls back continuous cochains along the projection
of root groups and applies the map of Witt rings on values. For the
décalaged Koszul models we use the resulting roof in the derived category.
This does not require the enumerations of the two finite sets to agree.
-/

noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory TopRep Filter Topology Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued

section Inflation

variable {k G H : Type} [CommRing k] [TopologicalSpace k] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  (X : TopRep.{0} k G) (Y : TopRep.{0} k H)

private def inflate (π : H →* G) (f : X.V →ₗ[k] Y.V)
    (hπ : Continuous π) (hf : Continuous f) (n : ℕ) :
    C(Fin n → G, X.V) →ₗ[k] C(Fin n → H, Y.V) where
  toFun x := ⟨fun u => f (x (π ∘ u)), hf.comp (x.continuous.comp
    (continuous_pi fun j => hπ.comp (continuous_apply j)))⟩
  map_add' x y := ContinuousMap.ext fun u => map_add f (x (π ∘ u)) (y (π ∘ u))
  map_smul' a x := ContinuousMap.ext fun u => map_smul f a (x (π ∘ u))

private def inflation (hx : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hy : Continuous fun z : H × Y.V => Y.ρ z.1 z.2)
    (π : H →* G) (f : X.V →ₗ[k] Y.V) (hπ : Continuous π) (hf : Continuous f)
    (e : ∀ t x, f (X.ρ (π t) x) = Y.ρ t (f x)) :
    continuousInhomogeneousCochains X hx ⟶ continuousInhomogeneousCochains Y hy :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (inflate X Y π f hπ hf n)) (by
    intro n
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
    change f (((continuousInhomogeneousCochains X hx).d n (n+1)).hom x (π ∘ u)) =
      ((continuousInhomogeneousCochains Y hy).d n (n+1)).hom (inflate X Y π f hπ hf n x) u
    rw [continuousInhomogeneousCochains_d_apply, continuousInhomogeneousCochains_d_apply,
      map_add, map_sum]
    congr 1
    · exact e _ _
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, ← Fin.comp_contractNth (· * ·) (· * ·) (map_mul π)]
      rfl)

/-- The continuous pullback with coefficients for a group homomorphism
and a continuous equivariant map of representations. -/
public def equivariantPullback (hx : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hy : Continuous fun z : H × Y.V => Y.ρ z.1 z.2)
    (π : H →* G) (f : X.V →ₗ[k] Y.V) (hπ : Continuous π) (hf : Continuous f)
    (e : ∀ t x, f (X.ρ (π t) x) = Y.ρ t (f x)) :
    continuousInhomogeneousCochains X hx ⟶ continuousInhomogeneousCochains Y hy :=
  inflation X Y hx hy π f hπ hf e

public theorem equivariantPullback_apply (hx : Continuous fun z : G × X.V => X.ρ z.1 z.2)
    (hy : Continuous fun z : H × Y.V => Y.ρ z.1 z.2)
    (π : H →* G) (f : X.V →ₗ[k] Y.V) (hπ : Continuous π) (hf : Continuous f)
    (e : ∀ t x, f (X.ρ (π t) x) = Y.ρ t (f x))
    (n : ℕ) (x : C(Fin n → G, X.V)) (u : Fin n → H) :
    (show C(Fin n → H, Y.V) from ((equivariantPullback X Y hx hy π f hπ hf e).f n).hom x) u =
      f (x (π ∘ u)) := by rfl

end Inflation

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard
  scalarTopology scalarDiscrete

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "G" n:max => gamma q n O

section Reindex

variable {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) {d e : ℕ} (U : Fin d → Aˣ) (V : Fin e → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)] [Fact ¬IsUnit (p.val : Completed c b V)]
  (j : Fin d → Fin e) (f : TowerMap c b U V)

local notation "W" x:max => WittVector q (PreTilt (Completed c b x) q)
local notation "Rep" x:max => kummerRepresentation c b x
local notation "w" => periodMap q (TowerMap.completed f)

private theorem projection_cont : Continuous (project c j) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun n => continuous_pi fun i => ?_
  simp only [Function.comp_def, project_apply]
  exact (continuous_apply (j i)).comp ((continuous_apply n).comp continuous_subtypeVal)

/-- Continuity of projection or repetition of any finite list of coordinates. -/
public theorem continuous_project : Continuous (project c j) := projection_cont c j

private theorem reindex_scalars
    (hs : towerScalars c b U = periodMap q (towerBase c b U))
    (ht : towerScalars c b V = periodMap q (towerBase c b V)) (a : W₀) :
    w (towerScalars c b U a) = towerScalars c b V a := by
  have e : f.completed.comp (towerBase c b U) = towerBase c b V := by
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, towerBase_eq c b U 0, towerBase_eq c b V 0,
      TowerMap.completed_stage, TowerMap.over]
  have eq := periodMap_comp (p := q) f.completed (towerBase c b U)
  rw [e] at eq
  rw [hs, ht]
  exact DFunLike.congr_fun eq.symm a

private def wittLinear
    (hs : towerScalars c b U = periodMap q (towerBase c b U))
    (ht : towerScalars c b V = periodMap q (towerBase c b V)) : (Rep U).V →ₗ[W₀] (Rep V).V where
  toFun := w
  map_add' := map_add _
  map_smul' a x := by
    change w (towerScalars c b U a * (show W U from x)) = towerScalars c b V a * w x
    rw [map_mul, reindex_scalars c b U V f hs ht]

private theorem wittLinear_cont
    (hs : towerScalars c b U = periodMap q (towerBase c b U))
    (ht : towerScalars c b V = periodMap q (towerBase c b V)) :
    Continuous (wittLinear c b U V f hs ht) := by
  let : TopologicalSpace (ModP (Completed c b U) q) := ⊥
  let : DiscreteTopology (ModP (Completed c b U) q) := ⟨rfl⟩
  let : TopologicalSpace (ModP (Completed c b V) q) := ⊥
  let : DiscreteTopology (ModP (Completed c b V) q) := ⟨rfl⟩
  let R := fun x : W U => fun i l => PreTilt.coeff l (x.coeff i)
  have hr : Continuous (show (Rep U).V → _ from R) := continuous_induced_dom
  have eq : w = WittVector.map (PreTilt.map q f.completed) := by
    apply WittVector.ringHom_ext_teichmuller
    intro x
    rw [periodMap_teich, WittVector.map_teichmuller]
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_pi fun l => ?_
  change Continuous (fun x : (Rep U).V => PreTilt.coeff l ((w x).coeff i))
  have he (x : W U) : PreTilt.coeff l ((w x).coeff i) =
      ModP.map q f.completed (R x i l) := by
    rw [eq, WittVector.map_coeff, PreTilt.coeff_map]
  refine Continuous.congr (g := fun x : (Rep U).V => PreTilt.coeff l ((w x).coeff i))
    ((show Continuous (ModP.map q f.completed) from
       continuous_of_discreteTopology).comp ((continuous_apply l).comp
         ((continuous_apply i).comp hr))) (fun x => (he x).symm)

/-- Functoriality of the inhomogeneous complex for a tower map over
a projection of the group coordinates. Labels may have repetitions. -/
public def towerMapCochains
    (ha : ∀ u x, w (wittAction c b U (project c j u) x) = wittAction c b V u (w x)) :
    continuousCochains c b U ⟶ continuousCochains c b V :=
  inflation (Rep U) (Rep V) (jointAction c b U) (jointAction c b V) (project c j)
    (wittLinear c b U V f (towerScalars_eq c b U) (towerScalars_eq c b V))
    (projection_cont c j)
    (wittLinear_cont c b U V f (towerScalars_eq c b U) (towerScalars_eq c b V)) ha

public theorem towerMapCochains_apply
    (ha : ∀ u x, w (wittAction c b U (project c j u) x) = wittAction c b V u (w x))
    (n : ℕ) (x : C(Fin n → G d, (Rep U).V)) (u : Fin n → G e) :
    (show C(Fin n → G e, (Rep V).V) from
      ((towerMapCochains c b U V j f ha).f n).hom x) u =
    w (x (project c j ∘ u)) := by rfl

end Reindex

section Enlargement

variable [PeriodPair c] {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "b" => coeff c F
local notation "U" x:max => periodUnits c F x

/-- The two defining equations from the Kummer module needed to identify
the coefficient maps. In module mode those definitions have hidden bodies. -/
public structure WittFormulas : Type where
  scalars : ∀ (s : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c b (U s))],
    towerScalars c b (U s) = periodMap q (towerBase c b (U s))
  enlarge : ∀ (s t : Set.Ici (F.completedUnits (.period c)))
    [Fact ¬IsUnit (p.val : Completed c b (U s))]
    [Fact ¬IsUnit (p.val : Completed c b (U t))] (h : s ≤ t),
    enlargeWitt c F s t h = periodMap q (EnlargedKummer.enlarge c F s t h).completed

variable (S : WittFormulas c F)
  (s t v : Set.Ici (F.completedUnits (.period c)))
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F t))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F v))]

local notation "C₀" x:max => continuousCochains c b (U x)
local notation "Rep" x:max => kummerRepresentation c b (U x)
local notation "Aη" x:max => continuousDecalage c b (U x)
local notation "Kη" x:max => towerDecalage c b (U x)
local notation "eη" x:max => towerDecalageIso c b (U x)

/-- Pullback on inhomogeneous cochains by a genuine enlargement. -/
public def enlargeCochains (h : s ≤ t) : C₀ s ⟶ C₀ t :=
  inflation (Rep s) (Rep t) (jointAction c b (U s)) (jointAction c b (U t))
    (project c (slots (s := s.val) (t := t.val) h))
    (wittLinear c b (U s) (U t) (enlarge c F s t h) (S.scalars s) (S.scalars t))
    (projection_cont c _)
    (wittLinear_cont c b (U s) (U t) (enlarge c F s t h) (S.scalars s) (S.scalars t))
    (fun u x => by
      have eq := enlargeWitt_action c F s t h u
      rw [S.enlarge] at eq
      exact DFunLike.congr_fun eq.symm x)

public theorem enlargeCochains_apply (h : s ≤ t) (n : ℕ)
    (x : C(Fin n → G (s.val.card), (Rep s).V)) (u : Fin n → G (t.val.card)) :
    (show C(Fin n → G (t.val.card), (Rep t).V) from
      ((enlargeCochains c F S s t h).f n).hom x) u =
    enlargeWitt c F s t h (x (project c (slots (s := s.val) (t := t.val) h) ∘ u)) := by
  rw [S.enlarge]
  rfl

public theorem enlargeCochains_id : enlargeCochains c F S s s le_rfl = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
  refine (enlargeCochains_apply c F S s s le_rfl n x u).trans ?_
  rw [enlargeWitt_id, slots_id]
  refine congrArg (fun z => (show C(Fin n → G (s.val.card), (Rep s).V) from x) z) ?_
  funext i
  apply Subtype.ext
  funext m j
  exact project_apply c _ _ (u i) j

public theorem enlargeCochains_comp (h : s ≤ t) (l : t ≤ v) :
    enlargeCochains c F S s t h ≫ enlargeCochains c F S t v l =
      enlargeCochains c F S s v (h.trans l) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
    (LinearMap.ext fun x => ContinuousMap.ext fun u => ?_)
  refine (enlargeCochains_apply c F S t v l n
    (((enlargeCochains c F S s t h).f n).hom x) u).trans ?_
  refine (congrArg (enlargeWitt c F t v l)
    (enlargeCochains_apply c F S s t h n x (project c (slots (s := t.val) (t := v.val) l) ∘ u))).trans ?_
  refine (DFunLike.congr_fun (enlargeWitt_comp c F s t v h l) _).trans ?_
  refine Eq.trans ?_ (enlargeCochains_apply c F S s v (h.trans l) n x u).symm
  apply congrArg (enlargeWitt c F s v (h.trans l))
  apply congrArg (fun z => (show C(Fin n → G (s.val.card), (Rep s).V) from x) z)
  funext i
  apply Subtype.ext
  funext m j
  simp only [Function.comp_apply, project_apply]
  exact congrArg ((u i).val m) (congrFun (slots_comp (s := s.val) (t := t.val) (v := v.val) h l) j)

/-- Derived décalage of inflation with the given map on Witt values. -/
public def enlargeContinuous (h : s ≤ t) :
    DerivedCategory.Q.obj (Aη s) ⟶ DerivedCategory.Q.obj (Aη t) :=
  DerivedCategory.Q.map ((PeriodChart.decalage (.period c)).map (enlargeCochains c F S s t h))

/-- The induced map on Koszul models in the derived category. The left
leg of the roof is the comparison quasi-isomorphism for the smaller list. -/
public def enlargeDecalage (h : s ≤ t) :
    DerivedCategory.Q.obj (Kη s) ⟶ DerivedCategory.Q.obj (Kη t) :=
  (eη s).inv ≫ enlargeContinuous c F S s t h ≫ (eη t).hom

public theorem enlargeDecalage_id : enlargeDecalage c F S s s le_rfl = 𝟙 _ := by
  have e : enlargeContinuous c F S s s le_rfl = 𝟙 _ := by
    rw [enlargeContinuous, enlargeCochains_id]
    exact (PeriodChart.decalage (.period c) ⋙ DerivedCategory.Q).map_id _
  rw [enlargeDecalage, e, Category.id_comp, Iso.inv_hom_id]

public theorem enlargeDecalage_comp (h : s ≤ t) (l : t ≤ v) :
    enlargeDecalage c F S s t h ≫ enlargeDecalage c F S t v l =
      enlargeDecalage c F S s v (h.trans l) := by
  have e : enlargeContinuous c F S s t h ≫ enlargeContinuous c F S t v l =
      enlargeContinuous c F S s v (h.trans l) := by
    rw [enlargeContinuous, enlargeContinuous, enlargeContinuous, ← enlargeCochains_comp c F S s t v h l]
    exact ((PeriodChart.decalage (.period c) ⋙ DerivedCategory.Q).map_comp _ _).symm
  simp only [enlargeDecalage, Category.assoc, Iso.hom_inv_id_assoc, ← e]

/-- Naturality for all inclusions of the generating sets of a frame. -/
public theorem towerDecalageIso_natural (h : s ≤ t) :
    (eη s).hom ≫ enlargeDecalage c F S s t h = enlargeContinuous c F S s t h ≫ (eη t).hom := by
  rw [enlargeDecalage, Iso.hom_inv_id_assoc]

end Enlargement

end Masullo.Foundations.PrismaticSite.AOmega
