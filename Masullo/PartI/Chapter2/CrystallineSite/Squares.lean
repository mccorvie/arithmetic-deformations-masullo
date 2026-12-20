module

public import Masullo.PartI.Chapter2.CrystallineSite.Site
import Masullo.PartI.Chapter2.CrystallineSite.Site_Imports

/-!
# The closed subscheme `U_W` and the diagrams of Complete Definition I.2.1.1.1 (pp. 54–55)

* `pointOne`, `toScalars`: the point `q = 1` of `Spec(S/(a_r))` and the map `T_i → Spec(S/(a_r))`;
* `CrisQ.residue W`, `CrisQ.marking W`: the closed subscheme `U_W = U ×_{T_i} W` and its map to `X`;
* `CrisQ.residue_square`: the diagram (I.2.1.1.2);
* `CrisQ.residueMap_incl`, `CrisQ.residueMap_marking`, `CrisQ.schemeMap_toScalars`: the diagram
  (I.2.1.1.4) of a morphism of the site.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals

local notation "S" => Polynomial ℤ
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable {X : SmSch}

/-! ### The point `q = 1` of `Spec(S/(a_r))` -/

/-- The value at `q = 1` of `a_r` is zero for `r ≥ 1`. -/
theorem eval_a (r : ℕ+) : Polynomial.eval 1 (Hab.a r.val) = 0 := by
  rw [Hab.a_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    show Polynomial.eval 1 h = 0 from by simp [h], neg_zero, zero_pow r.ne_zero, zero_mul]

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.2). The map `S/(a_r) → ℤ`,
`q ↦ 1`. -/
@[expose] def evalOne (r : ℕ+) : S ⧸ habiroSystem.level r.val →+* ℤ :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 1) (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (eval_a r))))

/-- The map `S/(a_r) → ℤ` is evaluation at `q = 1`. -/
theorem evalOne_mk (r : ℕ+) (s : S) :
    evalOne r (Ideal.Quotient.mk _ s) = Polynomial.eval 1 s := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.2). The closed immersion
`Spec(ℤ) ↪ Spec(S/(a_r))` at `q = 1`. -/
@[expose] def pointOne (r : ℕ+) :
    Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (S ⧸ habiroSystem.level r.val)) :=
  Spec.map (CommRingCat.ofHom (evalOne r))

/-- The point `q = 1` is a closed immersion. -/
instance instIsClosedImmersionPointOne (r : ℕ+) : IsClosedImmersion (pointOne r) :=
  IsClosedImmersion.spec_of_surjective _ fun n =>
    ⟨Ideal.Quotient.mk _ (Polynomial.C n), (evalOne_mk r _).trans Polynomial.eval_C⟩

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.2), for `W = T_i`: the composite
`U ↪ T_i → Spec(S/(a_r))` is `U → X → Spec(ℤ)` followed by the point `q = 1`. -/
theorem immersion_toScalars (i : Index (etaleRings X)) :
    immersion i ≫ toScalars i =
      toX i ≫ specZIsTerminal.from X.obj ≫ pointOne i.chart.r := by
  have h0 : toX i ≫ specZIsTerminal.from X.obj =
      Spec.map (CommRingCat.ofHom (Int.castRingHom (affineChart i).left.unop)) :=
    specZIsTerminal.hom_ext _ _
  rw [← Category.assoc, h0]
  refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
  refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact i.augmentation_scalarS s

/-! ### The closed subscheme `U_W` and its map to `X` -/

/-- The scheme `W` of an object of the site. -/
@[expose] def CrisQ.scheme (W : CrisQ X) : Scheme.{0} := Spec W.W.left.unop

/-- The étale map `W → T_i`. -/
@[expose] def CrisQ.toT (W : CrisQ X) : W.scheme ⟶ T W.idx := W.W.hom

instance instEtaleToT (W : CrisQ X) : Etale W.toT := W.W.prop

/-- The map `W' → W` of a morphism of the site. -/
@[expose] def CrisQ.schemeMap {W' W : CrisQ X} (g : W' ⟶ W) : W'.scheme ⟶ W.scheme :=
  Spec.map g.pullback

/-- Paper: Complete Definition I.2.1.1.1, p. 54. A morphism of the site is "a morphism `W' → W` over the
resulting map `f_{ji} : T_j → T_i`". -/
theorem CrisQ.schemeMap_toT {W' W : CrisQ X} (g : W' ⟶ W) :
    CrisQ.schemeMap g ≫ W.toT = W'.toT ≫ tMap (CrisQ.idxMap g) := g.w

/-- Paper: Complete Definition I.2.1.1.1, p. 54. "We write `U_W = U ×_{T_i} W`." -/
@[expose] def CrisQ.residue (W : CrisQ X) : Scheme.{0} := pullback (immersion W.idx) W.toT

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.2). The inclusion `U_W ↪ W`. -/
@[expose] def CrisQ.residueIncl (W : CrisQ X) : W.residue ⟶ W.scheme :=
  pullback.snd (immersion W.idx) W.toT

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.2). `U_W → W` is a closed
immersion. -/
instance instIsClosedImmersionResidueIncl (W : CrisQ X) : IsClosedImmersion W.residueIncl :=
  inferInstanceAs (IsClosedImmersion (pullback.snd (immersion W.idx) W.toT))

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The projection `U_W → U`. -/
@[expose] def CrisQ.residueToU (W : CrisQ X) : W.residue ⟶ U W.idx :=
  pullback.fst (immersion W.idx) W.toT

/-- `U_W` is the fibre product of `U` and `W` over `T_i`. -/
theorem CrisQ.residue_isPullback (W : CrisQ X) :
    IsPullback W.residueToU W.residueIncl (immersion W.idx) W.toT :=
  IsPullback.of_hasPullback _ _

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.2). The map `U_W → U → X`. "The map
`U_W → X` specifies the point of `X` over which the object lies" (p. 55). -/
@[expose] def CrisQ.marking (W : CrisQ X) : W.residue ⟶ X.obj := W.residueToU ≫ toX W.idx

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The commutative diagram (I.2.1.1.2): the two
composites `U_W → X → Spec(ℤ) → Spec(S/(a_r))` and `U_W → W → Spec(S/(a_r))` agree. -/
theorem CrisQ.residue_square (W : CrisQ X) :
    W.marking ≫ specZIsTerminal.from X.obj ≫ pointOne W.idx.chart.r =
      W.residueIncl ≫ W.toT ≫ toScalars W.idx := by
  rw [CrisQ.marking, Category.assoc, ← immersion_toScalars, ← Category.assoc,
    W.residue_isPullback.w, Category.assoc]

/-- The maps `U'_{W'} → U' → U` and `U'_{W'} → W' → W` agree in `T_i`. -/
theorem CrisQ.residueMap_w {W' W : CrisQ X} (g : W' ⟶ W) :
    (W'.residueToU ≫ uMap (CrisQ.idxMap g)) ≫ immersion W.idx =
      (W'.residueIncl ≫ CrisQ.schemeMap g) ≫ W.toT := by
  rw [Category.assoc, ← immersion_tMap, ← Category.assoc, W'.residue_isPullback.w, Category.assoc,
    Category.assoc, CrisQ.schemeMap_toT]

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.4). The map `U'_{W'} → U_W` induced by
a morphism of the site. -/
@[expose] def CrisQ.residueMap {W' W : CrisQ X} (g : W' ⟶ W) : W'.residue ⟶ W.residue :=
  W.residue_isPullback.lift (W'.residueToU ≫ uMap (CrisQ.idxMap g))
    (W'.residueIncl ≫ CrisQ.schemeMap g) (CrisQ.residueMap_w g)

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.4). The left square:
`U'_{W'} → U_W → W` is `U'_{W'} → W' → W`. -/
theorem CrisQ.residueMap_incl {W' W : CrisQ X} (g : W' ⟶ W) :
    CrisQ.residueMap g ≫ W.residueIncl = W'.residueIncl ≫ CrisQ.schemeMap g :=
  W.residue_isPullback.lift_snd _ _ _

/-- The map `U'_{W'} → U_W` lies over `u : U' → U`. -/
theorem CrisQ.residueMap_toU {W' W : CrisQ X} (g : W' ⟶ W) :
    CrisQ.residueMap g ≫ W.residueToU = W'.residueToU ≫ uMap (CrisQ.idxMap g) :=
  W.residue_isPullback.lift_fst _ _ _

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.4). "a commutative diagram over `X` on
the left": the map `U'_{W'} → U_W` is a map over `X`. -/
theorem CrisQ.residueMap_marking {W' W : CrisQ X} (g : W' ⟶ W) :
    CrisQ.residueMap g ≫ W.marking = W'.marking := by
  rw [CrisQ.marking, ← Category.assoc, CrisQ.residueMap_toU, Category.assoc, uMap_toX,
    CrisQ.marking]

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.4). The closed immersion
`Spec(S/(a_{r'})) ↪ Spec(S/(a_r))` for `r' ≤ r`. -/
@[expose] def scalarsMap {r' r : ℕ+} (hr : r' ≤ r) :
    Spec (CommRingCat.of (S ⧸ habiroSystem.level r'.val)) ⟶
      Spec (CommRingCat.of (S ⧸ habiroSystem.level r.val)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (habiroSystem.anti hr)))

/-- `Spec(S/(a_{r'})) → Spec(S/(a_r))` is a closed immersion. -/
instance instIsClosedImmersionScalarsMap {r' r : ℕ+} (hr : r' ≤ r) :
    IsClosedImmersion (scalarsMap hr) :=
  IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (habiroSystem.anti hr))

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.4). The right square:
`W' → W → Spec(S/(a_r))` is `W' → Spec(S/(a_{r'})) ↪ Spec(S/(a_r))`. -/
theorem CrisQ.schemeMap_toScalars {W' W : CrisQ X} (g : W' ⟶ W) :
    CrisQ.schemeMap g ≫ W.toT ≫ toScalars W.idx =
      (W'.toT ≫ toScalars W'.idx) ≫ scalarsMap (CrisQ.idxMap g).chart.precision := by
  have h1 : tMap (CrisQ.idxMap g) ≫ toScalars W.idx =
      toScalars W'.idx ≫ scalarsMap (CrisQ.idxMap g).chart.precision := by
    refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
    refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Index.ringMap_scalarS (CrisQ.idxMap g) s
  rw [← Category.assoc, CrisQ.schemeMap_toT, Category.assoc, h1, Category.assoc]

end Masullo.Complete.CrystallineSite
