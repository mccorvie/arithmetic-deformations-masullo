module

public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Arrows
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Limits
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Family

/-!
# The arrow of limit cones and its two restrictions
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

/-! ## The cylinder on a join that fixes the base -/

section Join

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

variable (K : SSet.{1})
local notation "C" => join Δ[0] K
local notation "p" => fst Δ[1] Δ[0]
local notation "t" => toProd K Δ[1] Δ[0]
local notation "o" => SSet.yonedaEquiv (𝟙 Δ[0])

@[expose] def conePath : Δ[1] ⊗ C ⟶ join Δ[1] K :=
  inv (t) ≫ relJoin.toJoin (p) ≫ join.map (p) (𝟙 K)

theorem conePath_base :
    Δ[1] ◁ join.inr Δ[0] K ≫ conePath K = snd _ _ ≫ join.inr Δ[1] K := by
  rw [conePath, ← side_toProd, Category.assoc, IsIso.hom_inv_id_assoc,
    relJoin.side_toJoin_assoc, join.inr_map]
  simp

theorem conePath_end (i : Fin 2) :
    atEnd i (C) ≫ conePath K =
      join.map (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) := by
  have h := ray_toProd (K := K) (S := Δ[1]) (N := Δ[0]) (stdSimplex.obj₀Equiv.symm i) (o)
  have e : (SSet.const (o) : (Δ[0] : SSet.{1}) ⟶ _) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e, join.map_id] at h
  rw [conePath, atEnd, ← h, Category.assoc, IsIso.hom_inv_id_assoc,
    ray_toJoin_assoc, ← join.map_comp, SSet.const_comp, Category.id_comp]
  rfl

theorem conePath_apex :
    lift (𝟙 Δ[1]) (SSet.const (joinApex K)) ≫ conePath K = join.inl Δ[1] K := by
  let n : (Δ[1] : SSet.{1}) ⟶ Δ[1] ⊗ Δ[0] := lift (𝟙 _) (SSet.const (o))
  let z := SectionLimit.pair _ _ (fits_inl (K := K) (p) n)
  have h : z ≫ (t) = lift (𝟙 Δ[1]) (SSet.const (joinApex K)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [z, n, Category.assoc, toProd_fst, pair_base, lift_fst]
    · rw [Category.assoc, toProd_snd, pair_toJoin_assoc, Category.assoc, join.inl_map,
        ← Category.assoc, lift_snd, lift_snd, SSet.const_comp]
      exact congrArg SSet.const (SSet.yonedaEquiv_comp (𝟙 Δ[0]) (join.inl Δ[0] K) |>.symm.trans
        (congrArg SSet.yonedaEquiv (Category.id_comp _)))
  rw [conePath, ← h, Category.assoc, IsIso.hom_inv_id_assoc, pair_toJoin_assoc,
    Category.assoc, join.inl_map, ← Category.assoc, lift_fst, Category.id_comp]

end Join

/-! ## Reading cylinders as arrows of coherent diagrams -/

section Edges

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)

open CechLimit
variable {K L X : SSet.{1}} {f g : K ⟶ X}

@[expose] def fromCylinder (H : Δ[1] ⊗ K ⟶ X)
    (h₀ : atEnd 0 K ≫ H = f) (h₁ : atEnd 1 K ≫ H = g) : Edge pt(f) pt(g) :=
  (ihomEdgeEquiv _ _).symm (SSet.Homotopy.mk' ((β_ K Δ[1]).hom ≫ H)
    (by rw [← Category.assoc]; exact h₀)
    (by rw [← Category.assoc]; exact h₁))

theorem fromCylinder_eq (H : Δ[1] ⊗ K ⟶ X)
    (h₀ : atEnd 0 K ≫ H = f) (h₁ : atEnd 1 K ≫ H = g) :
    CechLimit.cylinder (fromCylinder H h₀ h₁) = H := by
  rw [CechLimit.cylinder, fromCylinder, Equiv.apply_symm_apply, SSet.Homotopy.mk'_h,
    SymmetricCategory.braiding_swap_eq_inv_braiding, Iso.inv_hom_id_assoc]

theorem pre_cylinder (p : L ⟶ K) (e : Edge pt(f) pt(g))
    {u v : L ⟶ X} (d : Edge pt(u) pt(v))
    (h : Δ[1] ◁ p ≫ CechLimit.cylinder e = CechLimit.cylinder d) :
    ((pre p).app X).app _ e.edge = d.edge := by
  rw [CechLimit.cylinder, CechLimit.cylinder, ihomEdgeEquiv_apply_h, ihomEdgeEquiv_apply_h,
    BraidedCategory.braiding_naturality_right_assoc] at h
  apply (ihomObjEquiv _ _).injective
  rw [ihomObjEquiv_apply, ihomObjEquiv_apply, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
  exact (cancel_epi (β_ Δ[1] L).hom).mp h

theorem id_cylinder (u : K ⟶ X) :
    CechLimit.cylinder (Edge.id pt(u)) = snd Δ[1] K ≫ u := by
  rw [CechLimit.cylinder, ihomEdgeEquiv_apply_h, ← SSet.yonedaEquiv_const_one,
    Equiv.symm_apply_apply, const_ihomObj₀Equiv_symm, uncurry_curry]
  rfl

end Edges

/-! ## An induced comparison retains the entire map of the base diagrams -/

section Induced

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)

open AlgebraScalar CechLimit
variable {K X : SSet.{1}} {c d : join Δ[0] K ⟶ X}
local notation "j" => join.inr Δ[0] K
local notation "z" => joinApex K
local notation "ev" => mapHomotopyCategory (evalAt (z) X)
local notation "res" => mapHomotopyCategory (NatTrans.app (pre (j)) X)

theorem conePath_arrow [X.Quasicategory] (τ : join Δ[1] K ⟶ X)
    (h : join.map (stdSimplex.δ 1) (𝟙 K) ≫ τ = c)
    (k : join.map (stdSimplex.δ 0) (𝟙 K) ≫ τ = d)
    (b : Edge (c.app _ (z)) (d.app _ (z)))
    (hb : b.edge = SSet.yonedaEquiv (join.inl Δ[1] K ≫ τ)) :
    ∃ u : H(c) ⟶ H(d), Arrow.mk ((res).map u) = Arrow.mk (𝟙 H(j ≫ d)) ∧
      Arrow.mk ((ev).map u) = Arrow.mk (homMk b) := by
  let e := fromCylinder (f := c) (g := d) (conePath K ≫ τ)
    (by rw [← Category.assoc, conePath_end, ← stdSimplex.δ_one_eq_const, h])
    (by rw [← Category.assoc, conePath_end, ← stdSimplex.δ_zero_eq_const, k])
  have he : CechLimit.cylinder e = conePath K ≫ τ := fromCylinder_eq _ _ _
  refine ⟨homMk e, ?_, ?_⟩
  · rw [mapHomotopyCategory_map_homMk, ← homMk_id]
    apply arrow_of_edge
    apply pre_cylinder
    rw [he, id_cylinder, ← Category.assoc, conePath_base, ← k, Category.assoc,
      ← Category.assoc (j), join.inr_map, Category.id_comp]
  · rw [mapHomotopyCategory_map_homMk]
    apply arrow_of_edge
    rw [cylinder_track, he, track, ← Category.assoc, conePath_apex, hb]

/-- A map of cones realizing both the given edge on the base and
the prescribed induced arrow on the two limit objects. -/
theorem induced_arrow [X.Quasicategory] (v : Edge pt(j ≫ c) pt(j ≫ d)) (a : Edge (c.app _ (z)) (d.app _ (z)))
    (h : Induced c d v a) :
    ∃ u : H(c) ⟶ H(d), Arrow.mk ((res).map u) = Arrow.mk (homMk v) ∧
      Arrow.mk ((ev).map u) = Arrow.mk (homMk a) := by
  obtain ⟨L, h₀, hL, -, τ, b, h₁, h₂, hb, ha⟩ := h
  obtain ⟨u, hr, hu⟩ := conePath_arrow τ h₁ h₂ b hb
  let e := fromCylinder L h₀ rfl
  have he : CechLimit.cylinder e = L := fromCylinder_eq _ _ _
  refine ⟨homMk e ≫ u, ?_, ?_⟩
  · rw [Functor.map_comp, ← Category.comp_id (homMk v)]
    refine comp_mk ?_ hr
    rw [mapHomotopyCategory_map_homMk]
    exact arrow_of_edge _ _ (pre_cylinder (j) e v (by rw [he, hL]))
  · rw [Functor.map_comp, ha]
    refine comp_mk ?_ hu
    rw [mapHomotopyCategory_map_homMk]
    apply arrow_of_edge
    rw [cylinder_track, he]
    rfl

end Induced

/-! ## Keeping one variable of the curried comparison -/

section Curry

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)

open AlgebraScalar
variable {X Y Z : SSet.{1}}

theorem curry_second (y : Y _⦋0⦌) :
    ihomCurry X Y Z ≫ evalAt y ((ihom X).obj Z) =
      (pre (lift (𝟙 X) (SSet.const y))).app Z := by
  rw [ihomCurry, SSet.curry_evalAt, ← curry_natural_left]
  conv_rhs => rw [← Category.id_comp ((pre _).app Z), ← curry_uncurry (𝟙 _),
    curry_pre_app, uncurry_id_eq_ev]
  rfl

theorem curry_first (x : X _⦋0⦌) :
    ihomCurry X Y Z ≫ (ihom Y).map (evalAt x Z) =
      (pre (lift (SSet.const x) (𝟙 Y))).app Z := by
  rw [ihomCurry, ← curry_natural_right, SSet.curry_evalAt]
  conv_rhs => rw [← Category.id_comp ((pre _).app Z), ← curry_uncurry (𝟙 _),
    curry_pre_app, uncurry_id_eq_ev]
  rfl

variable {T J D D' : Type 1} [Category.{0} T] [Category.{0} J] [Category.{0} D] [Category.{0} D']
  {P : T ⥤ J ⥤ D} {Q : T ⥤ J ⥤ D'} {f : nerve D ⟶ Z} {g : nerve D' ⟶ Z}
  (b : Edge pt(nerveMap (Functor.uncurry.obj P) ≫ f) pt(nerveMap (Functor.uncurry.obj Q) ≫ g))

theorem family_first (t : (nerve T) _⦋0⦌) :
    ((ihom (nerve J)).map (evalAt t Z)).app _ (familyEdge b).edge =
      ((pre (lift (SSet.const t) (𝟙 (nerve J)) ≫ combine T J)).app Z).app _ b.edge := by
  change ((pre (combine T J)).app Z ≫ ihomCurry (nerve T) (nerve J) Z ≫
    (ihom (nerve J)).map (evalAt t Z)).app _ b.edge = _
  rw [curry_first, pre_map, NatTrans.comp_app]
  rfl

theorem family_second (j : (nerve J) _⦋0⦌) :
    (evalAt j ((ihom (nerve T)).obj Z)).app _ (familyEdge b).edge =
      ((pre (lift (𝟙 (nerve T)) (SSet.const j) ≫ combine T J)).app Z).app _ b.edge := by
  change ((pre (combine T J)).app Z ≫ ihomCurry (nerve T) (nerve J) Z ≫
    evalAt j ((ihom (nerve T)).obj Z)).app _ b.edge = _
  rw [curry_second, pre_map, NatTrans.comp_app]
  rfl

end Curry

/-! ## Functoriality and uniqueness of an induced comparison of limit objects -/

section Realizes

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

local notation "pt(" f ")" => Equiv.symm (ihomObj₀Equiv _ _) (f)
local notation "H(" f ")" => HomotopyCategory.mk pt(f)

open AlgebraScalar
variable {K X Y : SSet.{1}} {c d : join Δ[0] K ⟶ X}
local notation "j" => join.inr Δ[0] K
local notation "z" => joinApex K
local notation "ev" => mapHomotopyCategory (evalAt (z) X)
local notation "res" => mapHomotopyCategory (NatTrans.app (pre (j)) X)
local notation "Arr" T:max => Arrow (HomotopyCategory T)
local notation "act" p:max v:max => Functor.obj (Functor.mapArrow (mapHomotopyCategory p)) v

/-- A comparison on the entire cone, specifying the arrows on the base and apex. -/
@[expose] def Realizes (c d : join Δ[0] K ⟶ X)
    (v : Arr ((ihom K).obj X)) (a : Arr X) : Prop :=
  ∃ u : H(c) ⟶ H(d), Arrow.mk ((res).map u) = v ∧ Arrow.mk ((ev).map u) = a

variable {v : Arr ((ihom K).obj X)} {a b : Arr X}

theorem Realizes.unique [X.Quasicategory] (hc : IsLimitCone c) (hd : IsLimitCone d)
    (h : Realizes c d v a) (k : Realizes c d v b) : a = b := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨w, hw, ew⟩ := k
  rw [← eu, ← ew]
  exact congrArg Arrow.mk (detect_limit_morphisms hc hd u w
    (Arrow.mk_injective _ _ (hu.trans hw.symm)))

theorem map_square_mk {A B C D : SSet.{1}} {x y : A _⦋0⦌}
    (e : Edge x y) {l : A ⟶ B} {r : B ⟶ D} {l' : A ⟶ C} {r' : C ⟶ D}
    (h : l ≫ r = l' ≫ r') :
    Arrow.mk ((mapHomotopyCategory r).map ((mapHomotopyCategory l).map (homMk e))) =
      Arrow.mk ((mapHomotopyCategory r').map ((mapHomotopyCategory l').map (homMk e))) :=
  arrow_of_edge ((e.map l).map r) ((e.map l').map r')
    (congrArg (fun p : A ⟶ D => p.app _ e.edge) h)

theorem Realizes.post [X.Quasicategory] (p : X ⟶ Y) (h : Realizes c d v a) :
    Realizes (c ≫ p) (d ≫ p) (act ((ihom K).map p) v) (act p a) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨e,rfl⟩ := homMk_surjective u
  refine ⟨postArrow p (homMk e), ?_, ?_⟩
  · refine (map_mk _ (post_mk p (homMk e))).trans ?_
    change _ = Arrow.mk ((mapHomotopyCategory ((ihom K).map p)).map ((res).map (homMk e)))
    exact map_square_mk e (pre_comm_ihom_map _ _).symm
  · refine (map_mk _ (post_mk p (homMk e))).trans ?_
    change _ = Arrow.mk ((mapHomotopyCategory p).map ((ev).map (homMk e)))
    exact map_square_mk e (CAlgEndpoint.evalAt_natural _ _)

theorem Realizes.of_induced [X.Quasicategory]
    {x y : X _⦋0⦌} {r s : ((ihom K).obj X) _⦋0⦌}
    (l : Edge r s) (t : Edge x y)
    (h : ∃ (w : Edge pt(j ≫ c) pt(j ≫ d)) (e : Edge (c.app _ (z)) (d.app _ (z))),
      w.edge = l.edge ∧ e.edge = t.edge ∧ Induced c d w e) :
    Realizes c d (Arrow.mk (homMk l)) (Arrow.mk (homMk t)) := by
  obtain ⟨w,e,hw,he,h⟩ := h
  rw [← arrow_of_edge _ _ hw, ← arrow_of_edge _ _ he]
  exact induced_arrow _ _ h

end Realizes

end Masullo.Complete.EInfinity.CoherentNormalization
