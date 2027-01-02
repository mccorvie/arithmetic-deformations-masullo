module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Residue
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Finite
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_SpecialEnvelope
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower

/-!
# The affine thickenings of the special fibre on charts and simplices

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `special` be the fibre of a smooth `f : X → Spec (A/I)` over `S/p`. For a precision `n+1`, a
diagonal chart `C` and a simplicial degree `a` the ring `Dᵃ/pⁿ⁺¹` of the ordinary PD envelope has
divided powers on the whole kernel of its map to `R/p`, where `R` is the ring of functions on
`C`. Its spectrum is an affine object of the small crystalline site of `special`. These objects
form one functor in the precision, the chart and the simplex. The structure sheaf on them is the
tower `(pdPrecision p N f).positiveTower`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Crystalline Opposite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open Masullo.ADIV.PrimeComparison.CrystallineTower.Marked (pdPrecision)

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "γ" => crystallineBasePowers p N
local notation "κ" => RingHom.comp (Ideal.Quotient.mk (pI S)) ρ
local notation "special" => pullback.snd f (Spec.map (CommRingCat.ofHom κ))

section Abstract

variable {R T : DividedPowerRing.{u}} (t : R ⟶ T) {U V : Type u} [CommRing U] [CommRing V]
  (e : ((R : Type u) ⧸ R.ideal) ≃+* U) (e' : ((T : Type u) ⧸ T.ideal) ≃+* V) (r : U →+* V)

private theorem closedSpec_square (h : ∀ x : R, e' (Ideal.Quotient.mk T.ideal (t.toRingHom x)) =
    r (e (Ideal.Quotient.mk R.ideal x))) :
    closedSpecMap t ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom e'.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom r) := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ?_))
  obtain ⟨z, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine (congrArg (DividedPowerRing.quotientRingHom t) (e.symm_apply_apply _)).trans ?_
  exact (e'.symm_apply_eq.mpr (h x).symm).symm

end Abstract

section Point

variable (C : DiagonalChart f) (a n : ℕ)

/-- The identification of the closed fibre with the spectrum of `R/p`. -/
@[expose] def residueMap : closedSpec (levelRing p N C a n) ⟶
    Spec (CommRingCat.of (Finite.sections C ⧸ pI (Finite.sections C))) :=
  Spec.map (CommRingCat.ofHom (residueEquiv p N C a n).symm.toRingHom)

theorem residueMap_isIso : IsIso (residueMap p N C a n) := by
  have h : IsIso (CommRingCat.ofHom (residueEquiv p N C a n).symm.toRingHom) :=
    (residueEquiv p N C a n).symm.toCommRingCatIso.isIso_hom
  exact inferInstanceAs (IsIso (Spec.map
    (CommRingCat.ofHom (residueEquiv p N C a n).symm.toRingHom)))

/-- The closed fibre of the thickening, as an open of the special fibre. -/
@[expose] def residuePoint : closedSpec (levelRing p N C a n) ⟶
    pullback f (Spec.map (CommRingCat.ofHom κ)) :=
  residueMap p N C a n ≫ chartPoint p N C

theorem residuePoint_isOpenImmersion : IsOpenImmersion (residuePoint p N C a n) := by
  have := residueMap_isIso p N C a n
  have := chartPoint_isOpenImmersion p N C
  exact inferInstanceAs (IsOpenImmersion (residueMap p N C a n ≫ chartPoint p N C))

/-- The image is the inverse image of the open of the chart. -/
theorem residuePoint_range : Set.range (residuePoint p N C a n) =
    pullback.fst f (Spec.map (CommRingCat.ofHom κ)) ⁻¹' (C.U : Set X) := by
  have := residueMap_isIso p N C a n
  refine Eq.trans ?_ (chartPoint_range p N C)
  rw [residuePoint]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨residueMap p N C a n x, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (residueMap p N C a n).surjective x
    exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩

theorem residuePoint_base : residuePoint p N C a n ≫ special =
    closedSpecMap (baseHom p N C a n) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (chartPoint_snd p N C)).trans ?_
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
  refine RingHom.ext fun z => (residueEquiv p N C a n).symm_apply_eq.mpr ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (RingHom.congr_fun (levelAugmentation_base p N C a n) s).symm

end Point

section PointMap

variable {i j : DiagonalChart f × SimplexCategory} {m n : ℕ}

/-- The map of closed fibres induced by a change of precision, chart and simplex. -/
@[expose] def residueTransition (h : n ≤ m) (t : i ⟶ j) :
    closedSpec (levelRing p N j.1 j.2.len n) ⟶ closedSpec (levelRing p N i.1 i.2.len m) :=
  closedSpecMap (levelHom p N h t)

/-- On closed fibres every transition is restriction of functions between the charts. -/
theorem residueMap_natural (h : n ≤ m) (t : i ⟶ j) :
    residueTransition p N h t ≫ residueMap p N i.1 i.2.len m =
      residueMap p N j.1 j.2.len n ≫ Spec.map (CommRingCat.ofHom (fibreRestriction p t.1)) :=
  closedSpec_square (levelHom p N h t) (residueEquiv p N i.1 i.2.len m)
    (residueEquiv p N j.1 j.2.len n) (fibreRestriction p t.1)
    (levelAugmentation_natural p N h t)

/-- The closed fibres form a diagram of opens of the special fibre. -/
theorem residuePoint_map (h : n ≤ m) (t : i ⟶ j) :
    residueTransition p N h t ≫ residuePoint p N i.1 i.2.len m =
      residuePoint p N j.1 j.2.len n := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ chartPoint p N i.1) (residueMap_natural p N h t)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (residueMap p N j.1 j.2.len n ≫ ·) (chartPoint_natural p N t.1)

end PointMap

section Diagram

variable (f)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The data of the affine thickenings of the special
fibre at all precisions, on all charts and simplices. -/
@[expose] def family : letI := crystallineBaseAlgebra p N
    AffineFamily p γ special (ℕᵒᵖ × (DiagonalChart f × SimplexCategory)) :=
  letI := crystallineBaseAlgebra p N
  { ring := levelRings p N f
    toRing := fun x => baseHom p N x.2.1 x.2.2.len x.1.unop
    toRing_map := fun t => baseHom_levelRings p N f t
    nilpotent := fun x => ⟨x.1.unop+1, level_prime_pow p N x.2.1 x.2.2.len x.1.unop⟩
    point := fun x => residuePoint p N x.2.1 x.2.2.len x.1.unop
    point_open := fun x => residuePoint_isOpenImmersion p N x.2.1 x.2.2.len x.1.unop
    point_base := fun x => residuePoint_base p N x.2.1 x.2.2.len x.1.unop
    point_map := fun t => residuePoint_map p N (leOfHom t.1.unop) t.2 }

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The affine PD thickenings `Spec (Dᵃ/pⁿ⁺¹)` of
the charts of the special fibre, as objects of its small crystalline site. The functor is defined
on all precisions, charts and simplices together. -/
@[expose] def thickenings : letI := crystallineBaseAlgebra p N
    ℕᵒᵖ × (DiagonalChart f × SimplexCategory) ⥤
      (GlobalCrystallineSituation.CrystallineThickening (site p γ special))ᵒᵖ :=
  letI := crystallineBaseAlgebra p N
  (family p N f).functor

/-- The functions on the thickenings, as a tower of diagrams of `S`-modules. -/
@[expose] def functionTower : ℕᵒᵖ ⥤ DiagonalChart f × SimplexCategory ⥤ ModuleCat.{u} S :=
  letI := crystallineBaseAlgebra p N
  Functor.curry.obj (thickenings p N f ⋙ sectionModules p γ special)

private def levelModuleIso (x : ℕᵒᵖ × (DiagonalChart f × SimplexCategory)) :
    letI := crystallineBaseAlgebra p N
    ((pdPrecision p N f).positiveTower.obj x.1).obj x.2 ≅ (family p N f).modules.obj x :=
  letI := crystallineBaseAlgebra p N
  { hom := ModuleCat.ofHom (X := ((pdPrecision p N f).positiveTower.obj x.1).obj x.2)
      (Y := (family p N f).modules.obj x)
      { toFun := fun z => z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    inv := ModuleCat.ofHom (Y := ((pdPrecision p N f).positiveTower.obj x.1).obj x.2)
      (X := (family p N f).modules.obj x)
      { toFun := fun z => z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl }

private theorem levelModule_arrow (n : ℕᵒᵖ) {i j : DiagonalChart f × SimplexCategory} (t : i ⟶ j)
    (z : ((pdPrecision p N f).positiveTower.obj n).obj i) :
    ((pdPrecision p N f).positiveTower.obj n).map t z =
      levelMap p N (le_refl n.unop) t z :=
  (levelMap_diagram p N t z).symm

private theorem levelModule_precision {m n : ℕᵒᵖ} (t : m ⟶ n)
    (i : DiagonalChart f × SimplexCategory)
    (z : ((pdPrecision p N f).positiveTower.obj m).obj i) :
    ((pdPrecision p N f).positiveTower.map t).app i z =
      levelMap p N (leOfHom t.unop) (𝟙 i) z :=
  (pdReduction_apply p f N (Nat.succ_le_succ (leOfHom t.unop)) i z).trans
    (levelMap_precision p N (leOfHom t.unop) z).symm

/-- The tower of ordinary PD quotients is the diagram of divided power rings `levelRings`, as
modules over `S`. -/
def levelTowerIso : letI := crystallineBaseAlgebra p N
    (pdPrecision p N f).positiveTower ≅ Functor.curry.obj (family p N f).modules :=
  letI := crystallineBaseAlgebra p N
  NatIso.ofComponents (fun n => NatIso.ofComponents (fun i => levelModuleIso p N f (n, i))
      (fun t => ModuleCat.hom_ext (LinearMap.ext (levelModule_arrow p N f n t))))
    (fun t => NatTrans.ext (funext fun i =>
      ModuleCat.hom_ext (LinearMap.ext (levelModule_precision p N f t i))))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The structure sheaf on the affine thickenings is
the tower of the ordinary PD quotients, over `S` and naturally in all three variables. -/
@[expose] def functionTowerIso : (pdPrecision p N f).positiveTower ≅ functionTower p N f :=
  letI := crystallineBaseAlgebra p N
  levelTowerIso p N f ≪≫ Functor.curry.mapIso (family p N f).moduleIso

private theorem levelTowerIso_aux (n : ℕᵒᵖ) (i : DiagonalChart f × SimplexCategory)
    (z : finitePDQuotient p N (n.unop+1) (ordinaryPDAlgebra i.1 i.2.len)) :
    ((levelTowerIso p N f).hom.app n).app i z = z := rfl

theorem levelTowerIso_apply (n : ℕᵒᵖ) (i : DiagonalChart f × SimplexCategory)
    (z : finitePDQuotient p N (n.unop+1) (ordinaryPDAlgebra i.1 i.2.len)) :
    ((levelTowerIso p N f).hom.app n).app i z = z := levelTowerIso_aux p N f n i z

/-- On each thickening it is the identification of `Dᵃ/pⁿ⁺¹` with the functions on its
spectrum. -/
theorem functionTowerIso_apply (n : ℕᵒᵖ) (i : DiagonalChart f × SimplexCategory)
    (z : ((pdPrecision p N f).positiveTower.obj n).obj i) :
    letI := crystallineBaseAlgebra p N
    ((functionTowerIso p N f).hom.app n).app i z =
      (family p N f).moduleIso.hom.app (n, i) (((levelTowerIso p N f).hom.app n).app i z) := by
  rfl

/-- The prime satisfies `pⁿ⁺¹ = 0` in the divided power ring of index `n`. -/
theorem levelRings_prime_pow (x : ℕᵒᵖ × (DiagonalChart f × SimplexCategory)) :
    (p.val : (levelRings p N f).obj x) ^ (x.1.unop+1) = 0 :=
  level_prime_pow p N x.2.1 x.2.2.len x.1.unop

/-- The prime satisfies `pⁿ⁺¹ = 0` in the functions on the thickening of index `n`. -/
theorem thickenings_prime_pow (x : ℕᵒᵖ × (DiagonalChart f × SimplexCategory)) :
    letI := crystallineBaseAlgebra p N
    (p.val : (family p N f).functions.obj x) ^ (x.1.unop+1) = 0 :=
  @AffineFamily.section_prime_pow _ _ _ (crystallineBaseAlgebra p N) _ _ _ _ _ (family p N f) x _
    (levelRings_prime_pow p N f x)

/-- The arrows of `levelRings` are the maps of ordinary PD quotients. -/
theorem levelRings_map {x y : ℕᵒᵖ × (DiagonalChart f × SimplexCategory)} (t : x ⟶ y) :
    ((levelRings p N f).map t).toRingHom = levelMap p N (leOfHom t.1.unop) t.2 := rfl

/-- A change of precision, chart and simplex acts on functions by the map of ordinary PD
quotients. -/
theorem thickenings_map {x y : ℕᵒᵖ × (DiagonalChart f × SimplexCategory)} (t : x ⟶ y)
    (z : (levelRings p N f).obj x) :
    letI := crystallineBaseAlgebra p N
    (family p N f).functions.map t ((family p N f).sectionEquiv x z) =
      (family p N f).sectionEquiv y (((levelRings p N f).map t).toRingHom z) :=
  @AffineFamily.sectionEquiv_natural _ _ _ (crystallineBaseAlgebra p N) _ _ _ _ _ (family p N f)
    x y t z

/-- The data of the thickenings at precision `n+1`. -/
@[expose] def levelFamily (n : ℕ) : letI := crystallineBaseAlgebra p N
    AffineFamily p γ special (DiagonalChart f × SimplexCategory) :=
  letI := crystallineBaseAlgebra p N
  (family p N f).precomp (Prod.sectR (op n) _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. The thickenings at precision `n+1`, as objects of
the small crystalline site over the base modulo `pⁿ⁺¹`. -/
@[expose] def finiteThickenings (n : ℕ) : letI := crystallineBaseAlgebra p N
    DiagonalChart f × SimplexCategory ⥤
      (GlobalCrystallineSituation.CrystallineThickening (finiteSite p γ special n))ᵒᵖ :=
  letI := crystallineBaseAlgebra p N
  (levelFamily p N f n).finiteFunctor n fun i => level_prime_pow p N i.1 i.2.len n

/-- The inclusion of the site at precision `n+1` sends them to the level `n` of `thickenings`. -/
@[expose] def finiteThickeningsIso (n : ℕ) : letI := crystallineBaseAlgebra p N
    finiteThickenings p N f n ⋙ (inclusion p γ special n).op ≅
      (Functor.curry.obj (thickenings p N f)).obj (op n) :=
  letI := crystallineBaseAlgebra p N
  (levelFamily p N f n).finiteIso n fun i => level_prime_pow p N i.1 i.2.len n

/-- The image of the closed fibre of a thickening is the part of the special fibre over the
chart. -/
theorem thickenings_range (x : ℕᵒᵖ × (DiagonalChart f × SimplexCategory)) :
    letI := crystallineBaseAlgebra p N
    Set.range ((thickenings p N f).obj x).unop.obj.toX =
      pullback.fst f (Spec.map (CommRingCat.ofHom κ)) ⁻¹' (x.2.1.U : Set X) :=
  residuePoint_range p N x.2.1 x.2.2.len x.1.unop

/-- The chart refinement square. An arrow of indices induces on the closed fibres the restriction
of functions modulo `p` between the charts, for every change of precision and simplex. -/
theorem thickenings_refinement {x y : ℕᵒᵖ × (DiagonalChart f × SimplexCategory)} (t : x ⟶ y) :
    letI := crystallineBaseAlgebra p N
    ((thickenings p N f).map t).unop.hom.sourceHom ≫
        residueMap p N x.2.1 x.2.2.len x.1.unop =
      residueMap p N y.2.1 y.2.2.len y.1.unop ≫
        Spec.map (CommRingCat.ofHom (fibreRestriction p t.2.1)) :=
  residueMap_natural p N (leOfHom t.1.unop) t.2

end Diagram

end Masullo.ADIV.PrimeComparison.CrystallineTower.ChartThickening
