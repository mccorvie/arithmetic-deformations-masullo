module

public import Masullo.PartI.Chapter2.Crystals.Stratifications
public import Masullo.PartI.Chapter2.Crystals.Series
import Masullo.PartI.Chapter2.Crystals.Systems_Imports

/-! # Systems with `q`-connections and stratified modules with connections
(Complete Theorem I.2.2.3.3, pp. 61–62)

The categories `System R` and `ConnPair R`, with their symmetric monoidal structures: the tensor
product has the connection of equation (I.2.2.3.8) (`D_i(v ⊗ w) = D_i v ⊗ w + v ⊗ D_i w +
h X_i D_i v ⊗ D_i w` on pure tensors) and the unit has `D_i(1) = 0`. The structure morphisms are
those of presheaves of modules (the monoidal structures are induced along faithful forgetful
functors). -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory MonoidalCategory Masullo.ADII Masullo.ADII.Site Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels

open scoped Simplicial

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

section Systems

open scoped Classical

variable {M N : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} {ℓ ℓ' : Label R}

/-- The arrow `(U', V', r) → (U, V, r)` of charts (in the direction of schemes) of a map of
labels `ℓ → ℓ'`, at the same precision. -/
@[expose] def labelChartHom (g : ℓ ⟶ ℓ') (r : ℕ+) : (⟨ℓ', r⟩ : Chart R) ⟶ ⟨ℓ, r⟩ :=
  ⟨g, le_rfl⟩

section CrysCHelpers

private theorem crysC_chartComm (g : ℓ ⟶ ℓ') {r s : ℕ+} (h : r ≤ s) :
    (labelChartHom g r ≫ precisionHom ℓ h : Chart.Hom _ _) =
        (precisionHom ℓ' h ≫ labelChartHom g s) :=
  Chart.Hom.ext (Arrow.ext ((Category.id_comp _).trans (Category.comp_id _).symm))

private theorem crysC_comm (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (g : ℓ ⟶ ℓ')
    {r s : ℕ+} (h : r ≤ s) (x : systemModule M ℓ s) :
      (M.map (labelChartHom g r).op).hom ((M.map (precisionHom ℓ h).op).hom x) =
      (M.map (precisionHom ℓ' h).op).hom ((M.map (labelChartHom g s).op).hom x) := by
  have c := crysC_chartComm g h
  have h1 := PresheafOfModules.map_comp_apply M (precisionHom ℓ h).op (labelChartHom g r).op x
  have h2 := PresheafOfModules.map_comp_apply M (labelChartHom g s).op (precisionHom ℓ' h).op x
  have c' : (precisionHom ℓ h).op ≫ (labelChartHom g r).op =
      (labelChartHom g s).op ≫ (precisionHom ℓ' h).op := by
    rw [← op_comp, ← op_comp, c]
  rw [c'] at h1
  exact h1.symm.trans h2

end CrysCHelpers

theorem systemCompat_map (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (g : ℓ ⟶ ℓ')
    {v : SystemProd M ℓ} (hv : systemCompat M ℓ v) :
    systemCompat M ℓ' (fun r : ℕ+ => (M.map (labelChartHom g r).op).hom (v r)) := by
  intro r s h
  have h0 : v r = (M.map (precisionHom ℓ h).op).hom (v s) := hv h
  show (M.map (labelChartHom g r).op).hom (v r) =
    (M.map (precisionHom ℓ' h).op).hom ((M.map (labelChartHom g s).op).hom (v s))
  rw [h0]
  exact crysC_comm M g h (v s)

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The image `v ↦ v'` of a section of `M` over `(U, V)`
in the module over the new chart `(U', V')` along a map of labels, through the base change
isomorphisms `B^0_{c'} ⊗ M_c ≅ M_{c'}` at every precision. -/
@[expose] def Mmap (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (g : ℓ ⟶ ℓ')
    (v : Mlim M ℓ) : Mlim M ℓ' :=
  ⟨fun r : ℕ+ => (M.map (labelChartHom g r).op).hom (v.1 r), systemCompat_map M g v.2⟩

theorem systemCompat_hom (φ : M ⟶ N) {v : SystemProd M ℓ} (hv : systemCompat M ℓ v) :
    systemCompat N ℓ (fun r : ℕ+ => (φ.app (Opposite.op ⟨ℓ, r⟩)).hom (v r)) := by
  intro r s h
  have h0 : v r = (M.map (precisionHom ℓ h).op).hom (v s) := hv h
  show (φ.app (Opposite.op ⟨ℓ, r⟩)).hom (v r) =
    (N.map (precisionHom ℓ h).op).hom ((φ.app (Opposite.op ⟨ℓ, s⟩)).hom (v s))
  rw [h0]
  exact (PresheafOfModules.naturality_apply φ (precisionHom ℓ h).op (v s))

/-- The map `M → N` of limits induced by a morphism of presheaves of modules. -/
@[expose] def MlimMap (φ : M ⟶ N) (ℓ : Label R) (v : Mlim M ℓ) : Mlim N ℓ :=
  ⟨fun r : ℕ+ => (φ.app (Opposite.op ⟨ℓ, r⟩)).hom (v.1 r), systemCompat_hom φ v.2⟩

theorem MlimMap_id (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (ℓ : Label R)
    (v : Mlim M ℓ) : MlimMap (𝟙 M) ℓ v = v := by
  apply Subtype.ext
  funext r
  rfl

theorem MlimMap_comp {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} (φ : M ⟶ N) (ψ : N ⟶ P)
    (ℓ : Label R) (v : Mlim M ℓ) : MlimMap (φ ≫ ψ) ℓ v = MlimMap ψ ℓ (MlimMap φ ℓ v) := by
  apply Subtype.ext
  funext r
  rfl

/-- The images of the generators under a map of labels `α : V → V'`. -/
@[expose] def labelFun (g : ℓ ⟶ ℓ') : Fin ℓ.generators.val.card → Fin ℓ'.generators.val.card :=
  labelMap (R.map g.base) ℓ.generators ℓ'.generators g.labels

/-- Paper: Complete Equation (I.2.2.3.4), p. 61. The right hand side
`∑_{∅ ≠ E ⊆ α^{-1}(u)} (h X'_u)^{|E|−1} ((∏_{i∈E} D_i) v)'`. -/
@[expose] def collisionSum (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (v : Mlim M ℓ) : Mlim M ℓ' :=
  ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
      (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u),
    coeffHX ℓ' u ^ (E.card - 1) • Mmap M g ((E.toList.map nab.op).prod v)

variable (R)

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The category of systems: a finite projective
Cartesian module `(M_r)` on the degree zero charts (compatible systems of finite projective
`B^0_{U,V,r}`-modules with base change isomorphisms), with for each `(U, V)` a flat
`h`-factorially quasi-nilpotent `q`-connection on the limit `M`, such that a map of labels
`α : V → V'` satisfies the collision formula
`D'_u(v') = ∑_{∅ ≠ E ⊆ α^{-1}(u)} (h X'_u)^{|E|−1} ((∏_{i∈E} D_i) v)'`. -/
structure System where
  M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)
  cart : finiteCartesian (chartRings0 R) M
  nab : ∀ ℓ : Label R, QConnection M ℓ
  quasiNilpotent : ∀ ℓ : Label R, (nab ℓ).IsFactorialQN
  collision : ∀ {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card) (v : Mlim M ℓ),
    (nab ℓ').D u (Mmap M g v) = collisionSum (nab ℓ) g u v

variable {R}

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. "Morphisms are compatible families of module
homomorphisms commuting with the connections." -/
@[ext] structure System.Hom (X Y : System R) where
  hom : X.M ⟶ Y.M
  comm : ∀ (ℓ : Label R) i (v : Mlim X.M ℓ),
    MlimMap hom ℓ ((X.nab ℓ).D i v) = (Y.nab ℓ).D i (MlimMap hom ℓ v)

theorem System.comm_id (X : System R) (ℓ : Label R) (i : Fin ℓ.generators.val.card)
    (v : Mlim X.M ℓ) :
    MlimMap (𝟙 X.M) ℓ ((X.nab ℓ).D i v) = (X.nab ℓ).D i (MlimMap (𝟙 X.M) ℓ v) := by
  rw [MlimMap_id, MlimMap_id]

theorem System.comm_comp {X Y Z : System R} (f : System.Hom X Y) (g : System.Hom Y Z)
    (ℓ : Label R) (i : Fin ℓ.generators.val.card) (v : Mlim X.M ℓ) :
    MlimMap (f.hom ≫ g.hom) ℓ ((X.nab ℓ).D i v) = (Z.nab ℓ).D i (MlimMap (f.hom ≫ g.hom) ℓ v) := by
  rw [MlimMap_comp, MlimMap_comp, f.comm, g.comm]

instance instCategorySystem : Category (System R) where
  Hom := System.Hom
  id X := ⟨𝟙 X.M, System.comm_id X⟩
  comp f g := ⟨f.hom ≫ g.hom, System.comm_comp f g⟩
  id_comp f := System.Hom.ext (Category.id_comp f.hom)
  comp_id f := System.Hom.ext (Category.comp_id f.hom)
  assoc f g h := System.Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The underlying degree zero presheaf of a system. -/
@[expose] def System.forgetM : System R ⥤ PresheafOfModulesOfCommRing.{0} (chartRings0 R) where
  obj X := X.M
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Compatibility with the stratification: the Taylor formula -/

variable (M ℓ) in
/-- Paper: Complete Equation (I.2.2.3.5), p. 61. The element `1 ⊗ v` of
`p_1^* M_{(U,V,r)}`. -/
@[expose] def pullUnitOne (r : ℕ+) (v : systemModule M ℓ r) :
    pull (cosimp R (⟨ℓ, r⟩ : Chart R)) (1 : Fin 2) (M.obj (Opposite.op ⟨ℓ, r⟩)) :=
  (((ModuleCat.extendRestrictScalarsAdj
    ((cosimp R (⟨ℓ, r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom).unit.app
      (M.obj (Opposite.op ⟨ℓ, r⟩))).hom v : _)

variable (R) in
/-- Paper: Complete Theorem I.2.2.3.3, p. 61. A stratified module together with a system of
connections on its limits `M = lim_r M_r` which is flat, `h`-factorially quasi-nilpotent, satisfies
the collision formula, and is related to the stratification by the Taylor formula
`ε₀₁(1 ⊗ v) = ∑_ν N_ν(X, Y) D^ν(v)/b_ν` (at every precision `r`; the quotients
`D^ν(v)/b_ν` are the unique `w_ν ∈ M` with `b_ν w_ν = D^ν(v)`). -/
structure ConnPair where
  X : Stratified R
  nab : ∀ ℓ : Label R, QConnection X.M ℓ
  quasiNilpotent : ∀ ℓ : Label R, (nab ℓ).IsFactorialQN
  collision : ∀ {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card) (v : Mlim X.M ℓ),
    (nab ℓ').D u (Mmap X.M g v) = collisionSum (nab ℓ) g u v
  taylor : ∀ (ℓ : Label R) (r : ℕ+) (v : Mlim X.M ℓ),
    ∃ w : Exps ℓ.generators.val.card → Mlim X.M ℓ,
      (∀ ν, coeffScalar ℓ ν.b • w ν = (nab ℓ).pow ν v) ∧
      ((X.strat ⟨ℓ, r⟩).ε.hom).hom (pullUnitOne X.M ℓ r (v.1 r)) = seriesAt ℓ w r

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. A morphism of stratified modules commuting with all
the `D_i`: "a morphism preserves the Taylor isomorphism if and only if it commutes with all the
`D_i`". -/
@[ext] structure ConnPair.Hom (P Q : ConnPair R) where
  hom : P.X ⟶ Q.X
  comm : ∀ (ℓ : Label R) i (v : Mlim P.X.M ℓ),
    MlimMap hom.hom ℓ ((P.nab ℓ).D i v) = (Q.nab ℓ).D i (MlimMap hom.hom ℓ v)

theorem ConnPair.comm_id (P : ConnPair R) (ℓ : Label R) (i : Fin ℓ.generators.val.card)
    (v : Mlim P.X.M ℓ) :
    MlimMap (𝟙 P.X : P.X ⟶ P.X).hom ℓ ((P.nab ℓ).D i v) =
      (P.nab ℓ).D i (MlimMap (𝟙 P.X : P.X ⟶ P.X).hom ℓ v) := by
  have e : (𝟙 P.X : P.X ⟶ P.X).hom = 𝟙 P.X.M := rfl
  rw [e, MlimMap_id, MlimMap_id]

theorem ConnPair.comm_comp {P Q T : ConnPair R} (f : ConnPair.Hom P Q) (g : ConnPair.Hom Q T)
    (ℓ : Label R) (i : Fin ℓ.generators.val.card) (v : Mlim P.X.M ℓ) :
    MlimMap (f.hom ≫ g.hom : P.X ⟶ T.X).hom ℓ ((P.nab ℓ).D i v) =
      (T.nab ℓ).D i (MlimMap (f.hom ≫ g.hom : P.X ⟶ T.X).hom ℓ v) := by
  have e : (f.hom ≫ g.hom : P.X ⟶ T.X).hom = f.hom.hom ≫ g.hom.hom := rfl
  rw [e, MlimMap_comp, MlimMap_comp, f.comm, g.comm]

instance instCategoryConnPair : Category (ConnPair R) where
  Hom := ConnPair.Hom
  id P := ⟨𝟙 P.X, ConnPair.comm_id P⟩
  comp f g := ⟨f.hom ≫ g.hom, ConnPair.comm_comp f g⟩
  id_comp f := ConnPair.Hom.ext (Category.id_comp f.hom)
  comp_id f := ConnPair.Hom.ext (Category.comp_id f.hom)
  assoc f g h := ConnPair.Hom.ext (Category.assoc f.hom g.hom h.hom)

variable (R) in
/-- The stratified module underlying a stratified module with connections. -/
@[expose] def ConnPair.toStratified : ConnPair R ⥤ Stratified R where
  obj P := P.X
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (R) in
/-- The system underlying a stratified module with connections: forget the stratification. -/
@[expose] def ConnPair.toSystem : ConnPair R ⥤ System R where
  obj P := ⟨P.X.M, P.X.cart, P.nab, P.quasiNilpotent, P.collision⟩
  map f := ⟨f.hom.hom, f.comm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### The tensor product and the unit -/

/-- The pure tensor `v ⊗ w ∈ (M ⊗ N)_r = M_r ⊗ N_r` of sections, compatibly in `r`. -/
theorem systemCompat_tmul (v : Mlim M ℓ) (w : Mlim N ℓ) :
    systemCompat (M ⊗ N) ℓ
      (fun r : ℕ+ => (show systemModule (M ⊗ N) ℓ r from
        (v.1 r ⊗ₜ[(chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)] w.1 r))) := by
  intro r s h
  have hv : v.1 r = (M.map (precisionHom ℓ h).op).hom (v.1 s) := v.2 h
  have hw : w.1 r = (N.map (precisionHom ℓ h).op).hom (w.1 s) := w.2 h
  show v.1 r ⊗ₜ[(chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)] w.1 r =
    ((M ⊗ N).map (precisionHom ℓ h).op).hom
      (v.1 s ⊗ₜ[(chartRings0 R).obj (Opposite.op ⟨ℓ, s⟩)] w.1 s)
  rw [hv, hw]
  exact (PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul (M₁ := M) (M₂ := N)
    (precisionHom ℓ h).op (v.1 s) (w.1 s)).symm

/-- Paper: Complete equation (I.2.2.3.8), p. 62. The pure tensor `v ⊗ w` of a section
of `M` and a section of `N`, as a section of `M ⊗ N`. -/
@[expose] def mtmul (v : Mlim M ℓ) (w : Mlim N ℓ) : Mlim (M ⊗ N) ℓ :=
  ⟨fun r : ℕ+ => (show systemModule (M ⊗ N) ℓ r from
        (v.1 r ⊗ₜ[(chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)] w.1 r)), systemCompat_tmul v w⟩

theorem systemCompat_unit :
    systemCompat (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ
      (fun r : ℕ+ => (show systemModule (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ r
        from (1 : (chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩)))) := by
  intro r s h
  exact (PresheafOfModules.unit_map_one (R := (chartRings0 R) ⋙ forget₂ _ _)
    (precisionHom ℓ h).op).symm

/-- The section `1` of the tensor unit (the structure sheaf), whose system of limits is `A`. -/
@[expose] def unitOne (ℓ : Label R) : Mlim (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ :=
  ⟨fun r : ℕ+ => (show systemModule (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ r
        from (1 : (chartRings0 R).obj (Opposite.op ⟨ℓ, r⟩))), systemCompat_unit⟩


/-! ### The tensor connection (equation (I.2.2.3.8)) -/

section TensorConnection

section

open Masullo.ADII.Scholze.RelativeNerve Hab

private theorem limit_ext {v w : Mlim M ℓ} (h : ∀ r, v.val r = w.val r) : v = w :=
  Subtype.ext (funext h)

private theorem partial_one (i : Fin ℓ.generators.val.card) : coeffPartial ℓ i 1 = 0 := by
  let U := (labelPresentation ℓ).blocks 0
  let j := finProdFinEquiv ((0 : Fin 1), i)
  have hd := fractionPartial_coeff U j (MvPolynomial.C 1)
  rw [polynomial_C, map_zero] at hd
  have h0 : fractionPartial U j 1 = 0 := by
    have he : algebraMap (MvPolynomial (Fin ((0 + 1) * ℓ.generators.val.card)) (Polynomial ℤ))
        (U.toAmbient.Bf U.J) (MvPolynomial.C 1) = 1 := by rw [map_one, map_one]
    exact (congrArg (fractionPartial U j) he.symm).trans hd
  have h := envelopePartial_of U j 1
  exact (congrArg (envelopePartial U j) (map_one U.toHabiroEnvelope).symm).trans
    (h.trans ((congrArg U.toHabiroEnvelope h0).trans (map_zero _)))

private theorem partial_mul (i : Fin ℓ.generators.val.card) (a b : coeffA ℓ) :
    coeffPartial ℓ i (a * b) = coeffPartial ℓ i a * b +
      coeffSigma ℓ i a * coeffPartial ℓ i b :=
  envelopePartial_mul ((labelPresentation ℓ).blocks 0)
    (finProdFinEquiv ((0 : Fin 1), i)) a b

private theorem partial_continuous (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ a : coeffA ℓ, coeffProj ℓ s a = 0 → coeffProj ℓ r (coeffPartial ℓ i a) = 0 := by
  let s : ℕ+ := ⟨3 * (3 * r.val + 1), by omega⟩
  refine ⟨s, fun a ha => ?_⟩
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  let j := finProdFinEquiv ((0 : Fin 1), i)
  let x : X.HSystem.limit := a
  let z : X.GSystem.limit := X.GHEquiv.symm a
  have hz : z.val s.val = 0 := ha
  have hh : x.val s.val = 0 := by
    have he : X.GHEquiv z = x := X.GHEquiv.apply_symm_apply a
    have he' := congrArg (fun q : X.HSystem.limit => q.val s.val) he
    change Ideal.quotientMap (X.H s.val) (RingHom.id _) (X.G_le_H s.val) (z.val s.val) = _ at he'
    let f : (U.toAmbient.Bf U.J ⧸ X.GSystem.level s.val) →+*
        (U.toAmbient.Bf U.J ⧸ X.HSystem.level s.val) :=
      Ideal.quotientMap (X.H s.val) (RingHom.id _) (X.G_le_H s.val)
    exact he'.symm.trans ((congrArg f hz).trans f.map_zero)
  have hd : ((envelopePartial U j a : X.HSystem.limit)).val (3 * r.val) =
      Ideal.Quotient.mk (X.H (3 * r.val)) (fractionPartial U j 0) :=
    envelopePartial_residue U j (3 * r.val) a 0 (hh.trans (map_zero (Ideal.Quotient.mk _)).symm)
  change Ideal.Quotient.factor (X.H_three_le_G r.val)
    ((envelopePartial U j a : X.HSystem.limit).val (3 * r.val)) = 0
  rw [hd, map_zero, map_zero, map_zero]

local notation "U₁" => (𝟙_ (PresheafOfModulesOfCommRing (chartRings0 R)))

private theorem unit_proj (a : coeffA ℓ) (r : ℕ+) :
    (a • unitOne ℓ).val r = coeffProj ℓ r a := by
  change coeffProj ℓ r a * 1 = _
  rw [mul_one]

private theorem unit_surjective (ℓ : Label R) :
    Function.Surjective (fun a : coeffA ℓ => a • unitOne ℓ) := by
  intro v
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  let f (n : ℕ) : U.toAmbient.Bf U.J ⧸ X.G n :=
    if h : 0 < n then (v.val (⟨n,h⟩ : ℕ+)) else 0
  have hf : f ∈ X.GSystem.limit := by
    apply TauCeti.mem_ringTowerLimit.mpr
    intro n
    by_cases hn : 0 < n
    · let r : ℕ+ := ⟨n, hn⟩
      let s : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have h : r ≤ s := Nat.le_succ n
      have he : v.val r = ((chartRings0 R).map (precisionHom ℓ h).op).hom (v.val s) := v.property h
      obtain ⟨b, hb⟩ := Index.res_surjective (⟨⟨ℓ, s⟩, ⦋0⦌⟩ : Index R) (v.val s)
      rw [show f n = v.val r from dite_eq_left hn, show f (n + 1) = v.val s from dite_eq_left (Nat.succ_pos n)]
      rw [← hb, he, ← hb]
      exact (Ideal.Quotient.factor_mk _ _).trans (Index.ringMap_precision ℓ ⦋0⦌ h b).symm
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      haveI : Subsingleton (U.toAmbient.Bf U.J ⧸ X.GSystem.level 0) := Ideal.Quotient.subsingleton_iff.mpr (by rfl)
      exact Subsingleton.elim _ _
  let a : coeffA ℓ := X.GHEquiv ⟨f,hf⟩
  refine ⟨a, limit_ext fun r => ?_⟩
  refine (unit_proj a r).trans ?_
  change (X.GHEquiv.symm (X.GHEquiv ⟨f,hf⟩)).val r.val = _
  rw [RingEquiv.symm_apply_apply]
  exact dite_eq_left r.pos

private theorem unit_injective (ℓ : Label R) :
    Function.Injective (fun a : coeffA ℓ => a • unitOne ℓ) := by
  intro a b hab
  let U := (labelPresentation ℓ).blocks 0
  let X := U.fractional
  apply X.GHEquiv.symm.injective
  apply Subtype.ext
  funext n
  by_cases hn : 0 < n
  · have he := congrArg (fun v : Mlim U₁ ℓ => v.val (⟨n,hn⟩ : ℕ+)) hab
    change (a • unitOne ℓ).val (⟨n,hn⟩ : ℕ+) = (b • unitOne ℓ).val (⟨n,hn⟩ : ℕ+) at he
    exact (unit_proj a ⟨n,hn⟩).symm.trans (he.trans (unit_proj b ⟨n,hn⟩))
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    haveI : Subsingleton (U.toAmbient.Bf U.J ⧸ X.GSystem.level 0) := Ideal.Quotient.subsingleton_iff.mpr (by rfl)
    exact Subsingleton.elim _ _

private def unitEquiv (ℓ : Label R) : coeffA ℓ ≃ₗ[coeffA ℓ] Mlim U₁ ℓ :=
  LinearEquiv.ofBijective
    { toFun := fun a => a • unitOne ℓ
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
    ⟨unit_injective ℓ, unit_surjective ℓ⟩

private theorem unitEquiv_apply (a : coeffA ℓ) : unitEquiv ℓ a = a • unitOne ℓ := rfl

private theorem unit_connection (ℓ : Label R) :
    ∃ nab : QConnection U₁ ℓ, ∀ i : Fin ℓ.generators.val.card, nab.D i (unitOne ℓ) = 0 := by
  let e := unitEquiv ℓ
  let D (i : Fin ℓ.generators.val.card) : Mlim U₁ ℓ →+ Mlim U₁ ℓ :=
    e.toLinearMap.toAddMonoidHom.comp ((coeffPartial ℓ i).toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom)
  have hd (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) : D i (e a) = e (coeffPartial ℓ i a) := by
    change e (coeffPartial ℓ i (e.symm (e a))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨{ D := D
            habiro_linear := ?_
            continuous := ?_
            commute := ?_
            leibniz := ?_ }, ?_⟩
  · intro i c v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [← e.map_smul, hd, hd, ← e.map_smul]
    exact congrArg e ((coeffPartial ℓ i).map_smul c a)
  · intro i r
    obtain ⟨s, hs⟩ := partial_continuous (ℓ := ℓ) i r
    refine ⟨s, fun v hv => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [hd]
    exact (unit_proj (coeffPartial ℓ i a) r).trans (hs a ((unit_proj a s).symm.trans hv))
  · intro i j v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [hd, hd, hd, hd]
    exact congrArg e (envelopePartial_commute ((labelPresentation ℓ).blocks 0) _ _ a)
  · intro i f v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [← e.map_smul, hd, hd, ← e.map_smul, ← e.map_smul, ← e.map_add]
    exact congrArg e (partial_mul i f a)
  · intro i
    have he : e 1 = unitOne ℓ := (unitEquiv_apply (1 : coeffA ℓ)).trans (one_smul _ _)
    change D i (unitOne ℓ) = 0
    rw [← he, hd, partial_one, map_zero]

end

section

open Masullo.PartII.Chapter2

private def sectionEval (r : ℕ+) : Mlim M ℓ →+ systemModule M ℓ r where
  toFun v := v.val r
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem sectionEval_apply (r : ℕ+) (v : Mlim M ℓ) :
    sectionEval r v = v.val r := rfl

private def limHom (φ : M ⟶ N) : Mlim M ℓ →ₗ[coeffA ℓ] Mlim N ℓ where
  toFun := MlimMap φ ℓ
  map_add' v w := limit_ext fun r => (φ.app (Opposite.op ⟨ℓ,r⟩)).hom.map_add (v.val r) (w.val r)
  map_smul' a v := limit_ext fun r => (φ.app (Opposite.op ⟨ℓ,r⟩)).hom.map_smul
    (coeffProj ℓ r a) (v.val r)

private theorem limHom_apply (φ : M ⟶ N) (v : Mlim M ℓ) : limHom φ v = MlimMap φ ℓ v := rfl

private def limitContinuous (F : Mlim M ℓ →+ Mlim N ℓ') : Prop :=
  ∀ r : ℕ+, ∃ s : ℕ+, ∀ v : Mlim M ℓ, v.val s = 0 → (F v).val r = 0

private theorem limitContinuous_map (φ : M ⟶ N) : limitContinuous (limHom (ℓ := ℓ) φ).toAddMonoidHom :=
  fun r => ⟨r, fun v hv => by
    let f : systemModule M ℓ r →ₗ[(chartRings0 R).obj (Opposite.op ⟨ℓ,r⟩)] systemModule N ℓ r :=
      (φ.app (Opposite.op ⟨ℓ,r⟩)).hom
    exact (congrArg f hv).trans f.map_zero⟩

private theorem limitContinuous_comp {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    {ℓ'' : Label R} {F : Mlim M ℓ →+ Mlim N ℓ'} {G : Mlim N ℓ' →+ Mlim P ℓ''}
    (hF : limitContinuous F) (hG : limitContinuous G) : limitContinuous (G.comp F) := by
  intro r
  obtain ⟨s, hs⟩ := hG r
  obtain ⟨t, ht⟩ := hF s
  exact ⟨t, fun v hv => hs (F v) (ht v hv)⟩

private theorem limitContinuous_eq {F G : Mlim M ℓ →+ Mlim N ℓ'}
    (hF : limitContinuous F) (hG : limitContinuous G) :
    ∀ r : ℕ+, ∃ s : ℕ+, ∀ v w : Mlim M ℓ, v.val s = w.val s →
      (F v).val r = (F w).val r ∧ (G v).val r = (G w).val r := by
  intro r
  obtain ⟨s, hs⟩ := hF r
  obtain ⟨t, ht⟩ := hG r
  refine ⟨max s t, fun v w hvw => ?_⟩
  have hz : (v - w).val (max s t) = 0 := sub_eq_zero.mpr hvw
  have lower (k : ℕ+) (hk : k ≤ max s t) : (v-w).val k = 0 := by
    rw [(v-w).property hk, hz]
    exact map_zero (M.map (precisionHom ℓ hk).op).hom
  have h1 := hs (v-w) (lower s (le_max_left _ _))
  have h2 := ht (v-w) (lower t (le_max_right _ _))
  rw [map_sub] at h1 h2
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

private theorem mtmul_add_left (v v' : Mlim M ℓ) (w : Mlim N ℓ) :
    mtmul (v + v') w = mtmul v w + mtmul v' w :=
  limit_ext fun _ => TensorProduct.add_tmul _ _ _

private theorem mtmul_add_right (v : Mlim M ℓ) (w w' : Mlim N ℓ) :
    mtmul v (w + w') = mtmul v w + mtmul v w' :=
  limit_ext fun _ => TensorProduct.tmul_add _ _ _

private theorem mtmul_smul_left (a : coeffA ℓ) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    mtmul (a • v) w = a • mtmul v w :=
  limit_ext fun _ => TensorProduct.smul_tmul' _ _ _

private theorem mtmul_smul_right (a : coeffA ℓ) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    mtmul v (a • w) = a • mtmul v w :=
  limit_ext fun _ => TensorProduct.tmul_smul _ _ _

private theorem mtmul_zero_left (w : Mlim N ℓ) :
    mtmul (0 : Mlim M ℓ) w = 0 :=
  limit_ext fun _ => TensorProduct.zero_tmul _ _

private theorem mtmul_zero_right (v : Mlim M ℓ) :
    mtmul v (0 : Mlim N ℓ) = 0 :=
  limit_ext fun _ => TensorProduct.tmul_zero _ _

private theorem tensor_eval_ext {W : Type} [AddCommGroup W] (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (s : ℕ+) (F G : Mlim (M ⊗ N) ℓ →+ W)
    (hF : ∀ v w, v.val s = w.val s → F v = F w)
    (hG : ∀ v w, v.val s = w.val s → G v = G w)
    (h : ∀ v : Mlim M ℓ, ∀ w : Mlim N ℓ, F (mtmul v w) = G (mtmul v w))
    (v : Mlim (M ⊗ N) ℓ) : F v = G v := by
  have hlifts : ∀ x : systemModule (M ⊗ N) ℓ s, ∃ w : Mlim (M ⊗ N) ℓ,
      w.val s = x ∧ F w = G w := by
    intro x
    let A := (chartRings0 R).obj (Opposite.op ⟨ℓ,s⟩)
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      obtain ⟨v,hv⟩ := limit_lift hM s x
      obtain ⟨w,hw⟩ := limit_lift hN s y
      exact ⟨mtmul v w, congrArg₂ (TensorProduct.tmul A) hv hw, h v w⟩
    | add x y hx hy =>
      obtain ⟨vx, hx, hFx⟩ := hx
      obtain ⟨vy, hy, hFy⟩ := hy
      refine ⟨vx+vy, congrArg₂ (· + ·) hx hy, ?_⟩
      rw [map_add, map_add,hFx,hFy]
  obtain ⟨w,hw,hFw⟩ := hlifts (v.val s)
  exact (hF v w hw.symm).trans (hFw.trans (hG v w hw.symm).symm)

private theorem tensor_eval_ext_continuous {W : Type} [AddCommGroup W]
    (hM : TowerAt M ℓ) (hN : TowerAt N ℓ) (F G : Mlim (M ⊗ N) ℓ →+ W)
    (hF : ∃ s : ℕ+, ∀ v w, v.val s = w.val s → F v = F w)
    (hG : ∃ s : ℕ+, ∀ v w, v.val s = w.val s → G v = G w)
    (h : ∀ (v : Mlim M ℓ) (w : Mlim N ℓ), F (mtmul v w) = G (mtmul v w))
    (v : Mlim (M ⊗ N) ℓ) : F v = G v := by
  obtain ⟨s,hs⟩ := hF
  obtain ⟨t,ht⟩ := hG
  have lower (k : ℕ+) (hk : k ≤ max s t) (v w : Mlim (M ⊗ N) ℓ)
      (hv : v.val (max s t) = w.val (max s t)) : v.val k = w.val k :=
    (v.property hk).trans ((congrArg (systemTrans (M ⊗ N) ℓ hk) hv).trans (w.property hk).symm)
  exact tensor_eval_ext hM hN (max s t) F G
    (fun v w hv => hs v w (lower s (le_max_left _ _) v w hv))
    (fun v w hv => ht v w (lower t (le_max_right _ _) v w hv)) h v

private theorem limit_tensor_ext {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (hM : TowerAt M ℓ) (hN : TowerAt N ℓ) {F G : Mlim (M ⊗ N) ℓ →+ Mlim P ℓ'}
    (hF : limitContinuous F) (hG : limitContinuous G)
    (h : ∀ v : Mlim M ℓ, ∀ w : Mlim N ℓ, F (mtmul v w) = G (mtmul v w))
    (v : Mlim (M ⊗ N) ℓ) : F v = G v := by
  apply limit_ext
  intro r
  obtain ⟨s, hs⟩ := limitContinuous_eq hF hG r
  exact tensor_eval_ext hM hN s ((sectionEval r).comp F) ((sectionEval r).comp G)
    (fun v w e => (hs v w e).1) (fun v w e => (hs v w e).2)
    (fun v w => congrArg (sectionEval r) (h v w)) v

private def mtmulRight (w : Mlim N ℓ) : Mlim M ℓ →+ Mlim (M ⊗ N) ℓ where
  toFun v := mtmul v w
  map_add' v v' := mtmul_add_left v v' w
  map_zero' := mtmul_zero_left w

private theorem mtmulRight_continuous (w : Mlim N ℓ) : limitContinuous (mtmulRight (M := M) w) := by
  intro r
  refine ⟨r, fun v hv => ?_⟩
  change v.val r ⊗ₜ[(chartRings0 R).obj (Opposite.op ⟨ℓ,r⟩)] w.val r = _
  exact (congrArg (fun v => v ⊗ₜ[(chartRings0 R).obj (Opposite.op ⟨ℓ,r⟩)] w.val r) hv).trans
    (TensorProduct.zero_tmul _ _)

private theorem lim_whiskerLeft {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (f : N ⟶ P) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    limHom (M ◁ f) (mtmul v w) = mtmul v (limHom f w) :=
  limit_ext fun _ => rfl

private theorem lim_whiskerRight {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (f : M ⟶ P) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    limHom (f ▷ N) (mtmul v w) = mtmul (limHom f v) w :=
  limit_ext fun _ => rfl

private theorem lim_associator {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (v : Mlim M ℓ) (w : Mlim N ℓ) (z : Mlim P ℓ) :
    limHom (α_ M N P).hom (mtmul (mtmul v w) z) = mtmul v (mtmul w z) :=
  limit_ext fun _ => rfl

private theorem lim_braiding (v : Mlim M ℓ) (w : Mlim N ℓ) :
    limHom (β_ M N).hom (mtmul v w) = mtmul w v :=
  limit_ext fun _ => rfl

private theorem lim_leftUnitor (v : Mlim M ℓ) :
    limHom (λ_ M).hom (mtmul (unitOne ℓ) v) = v :=
  limit_ext fun _ => one_smul _ _

private theorem lim_rightUnitor (v : Mlim M ℓ) :
    limHom (ρ_ M).hom (mtmul v (unitOne ℓ)) = v :=
  limit_ext fun _ => one_smul _ _

private theorem lim_leftUnitor_surj (v : Mlim ((𝟙_ _) ⊗ M) ℓ) :
    ∃ w : Mlim M ℓ, mtmul (unitOne ℓ) w = v := by
  refine ⟨limHom (λ_ M).hom v, ?_⟩
  apply limit_ext
  intro r
  let e : (𝟙_ _) ⊗ M ≅ M := λ_ M
  have he := congrArg (fun f => (f.app (Opposite.op ⟨ℓ,r⟩)).hom (v.val r)) e.hom_inv_id
  exact he

private theorem lim_rightUnitor_surj (v : Mlim (M ⊗ (𝟙_ _)) ℓ) :
    ∃ w : Mlim M ℓ, mtmul w (unitOne ℓ) = v := by
  refine ⟨limHom (ρ_ M).hom v, ?_⟩
  apply limit_ext
  intro r
  let e : M ⊗ (𝟙_ _) ≅ M := ρ_ M
  have he := congrArg (fun f => (f.app (Opposite.op ⟨ℓ,r⟩)).hom (v.val r)) e.hom_inv_id
  exact he

end


section

private theorem descend_biadditive {U V U' V' W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W]
    (p : U →+ U') (q : V →+ V') (hp : Function.Surjective p) (hq : Function.Surjective q)
    (B : U →+ V →+ W)
    (h : ∀ u u' v v', p u = p u' → q v = q v' → B u v = B u' v') :
    ∃ B' : U' →+ V' →+ W, ∀ u v, B' (p u) (q v) = B u v := by
  let l (u : U') := (hp u).choose
  let k (v : V') := (hq v).choose
  have hl (u : U') : p (l u) = u := (hp u).choose_spec
  have hk (v : V') : q (k v) = v := (hq v).choose_spec
  let D (u : U') : V' →+ W :=
    { toFun := fun v => B (l u) (k v)
      map_add' := fun v w => by
        rw [← map_add]
        exact h _ _ _ _ rfl ((hk _).trans (by rw [map_add, hk, hk]))
      map_zero' := by
        refine (h _ _ _ 0 rfl ((hk _).trans (map_zero q).symm)).trans (map_zero _) }
  refine ⟨{ toFun := D
            map_add' := fun u v => by
              ext w
              change B (l (u + v)) (k w) = B (l u) (k w) + B (l v) (k w)
              rw [← AddMonoidHom.add_apply, ← map_add]
              exact h _ _ _ _ ((hl _).trans (by rw [map_add, hl, hl])) rfl
            map_zero' := by
              ext v
              change B (l 0) (k v) = 0
              exact (h _ 0 _ _ ((hl _).trans (map_zero p).symm) rfl).trans
                (DFunLike.congr_fun (map_zero B) _) }, fun u v => h _ _ _ _ (hl _) (hk _)⟩

private theorem extends_tensor_biadditive {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)}
    (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (B : Mlim M ℓ →+ Mlim N ℓ →+ Mlim P ℓ)
    (hb : ∀ (a : coeffA ℓ) v w, B (a • v) w = B v (a • w))
    (hc : ∀ r : ℕ+, ∃ s : ℕ+, ∀ v v' w w', v.val s = v'.val s → w.val s = w'.val s →
      (B v w).val r = (B v' w').val r) :
    ∃ F : Mlim (M ⊗ N) ℓ →+ Mlim P ℓ, limitContinuous F ∧
      ∀ v w, F (mtmul v w) = B v w := by
  have hfinite (r : ℕ+) : ∃ s : ℕ+, ∃ F : systemModule (M ⊗ N) ℓ s →+ systemModule P ℓ r,
      ∀ v w, F (mtmul v w |>.val s) = (B v w).val r := by
    obtain ⟨s, hs⟩ := hc r
    let B₀ : Mlim M ℓ →+ Mlim N ℓ →+ systemModule P ℓ r :=
      { toFun v := (sectionEval r).comp (B v)
        map_zero' := by ext w; exact congrArg (sectionEval r) (DFunLike.congr_fun (map_zero B) w)
        map_add' := fun v v' => by
          ext w
          change (sectionEval r) (B (v+v') w) = (sectionEval r) (B v w) + (sectionEval r) (B v' w)
          rw [map_add, AddMonoidHom.add_apply, map_add] }
    obtain ⟨B', hB'⟩ := descend_biadditive (sectionEval s) (sectionEval s)
      (fun x => limit_lift hM s x) (fun x => limit_lift hN s x) B₀ hs
    have hb' : ∀ (a : (chartRings0 R).obj (Opposite.op ⟨ℓ,s⟩)) x y, B' (a • x) y = B' x (a • y) := by
      intro a x y
      obtain ⟨a', ha⟩ := coeffProj_surjective (ℓ := ℓ) s a
      obtain ⟨v, hv⟩ := limit_lift hM s x
      obtain ⟨w, hw⟩ := limit_lift hN s y
      have h₁ : (sectionEval s) (a' • v) = a • x := congrArg₂ (· • ·) ha hv
      have h₂ : (sectionEval s) (a' • w) = a • y := congrArg₂ (· • ·) ha hw
      have he := congrArg (fun z : Mlim P ℓ => z.val r) (hb a' v w)
      exact (congrArg₂ (fun x y => B' x y) h₁.symm hw.symm).trans
        ((hB' (a' • v) w).trans (he.trans ((hB' v (a' • w)).symm.trans
          (congrArg₂ (fun x y => B' x y) hv h₂))))
    refine ⟨s, TensorProduct.liftAddHom B' hb', fun v w => ?_⟩
    exact (TensorProduct.liftAddHom_tmul B' hb' (v.val s) (w.val s)).trans (hB' v w)
  let s (r : ℕ+) := (hfinite r).choose
  let f (r : ℕ+) := (hfinite r).choose_spec.choose
  have hf (r : ℕ+) (v : Mlim M ℓ) (w : Mlim N ℓ) :
      f r (mtmul v w |>.val (s r)) = (B v w).val r := (hfinite r).choose_spec.choose_spec v w
  let F (r : ℕ+) : Mlim (M ⊗ N) ℓ →+ systemModule P ℓ r := (f r).comp (sectionEval (s r))
  have hcompat (v : Mlim (M ⊗ N) ℓ) : systemCompat P ℓ (fun r => F r v) := by
    intro r t h
    let G := (P.map (precisionHom ℓ h).op).hom.toAddMonoidHom.comp (F t)
    have lower (k : ℕ+) (hk : k ≤ max (s r) (s t)) {v w : Mlim (M ⊗ N) ℓ}
        (hv : v.val (max (s r) (s t)) = w.val (max (s r) (s t))) : v.val k = w.val k :=
      (v.property hk).trans ((congrArg (systemTrans (M ⊗ N) ℓ hk) hv).trans (w.property hk).symm)
    exact tensor_eval_ext hM hN (max (s r) (s t)) (F r) G
      (fun v w hv => congrArg (f r) (lower (s r) (le_max_left _ _) hv))
      (fun v w hv => congrArg (fun x => (P.map (precisionHom ℓ h).op).hom (f t x))
        (lower (s t) (le_max_right _ _) hv))
      (fun v w => (hf r v w).trans ((B v w).property h |>.trans
        (congrArg (systemTrans P ℓ h) (hf t v w).symm))) v
  refine ⟨{ toFun := fun v => ⟨fun r => F r v, hcompat v⟩
            map_zero' := limit_ext fun r => map_zero (F r)
            map_add' := fun v w => limit_ext fun r => map_add (F r) v w }, ?_, ?_⟩
  · intro r
    exact ⟨s r, fun v hv => (congrArg (f r) hv).trans (map_zero (f r))⟩
  · intro v w
    exact limit_ext fun r => hf r v w

private def tensorDerivative (nM : QConnection M ℓ) (nN : QConnection N ℓ)
    (i : Fin ℓ.generators.val.card) : Mlim M ℓ →+ Mlim N ℓ →+ Mlim (M ⊗ N) ℓ where
  toFun v :=
    { toFun := fun w => mtmul (nM.D i v) w + mtmul v (nN.D i w) +
        coeffHX ℓ i • mtmul (nM.D i v) (nN.D i w)
      map_zero' := by simp only [map_zero, mtmul_zero_right, smul_zero, add_zero]
      map_add' := fun w w' => by
        simp only [map_add, mtmul_add_right, smul_add]
        abel }
  map_zero' := by
    apply AddMonoidHom.ext
    intro w
    change mtmul (nM.D i 0) w + mtmul 0 (nN.D i w) +
      coeffHX ℓ i • mtmul (nM.D i 0) (nN.D i w) = 0
    simp only [map_zero, mtmul_zero_left, smul_zero, add_zero]
  map_add' := fun v v' => by
    apply AddMonoidHom.ext
    intro w
    change mtmul (nM.D i (v+v')) w + mtmul (v+v') (nN.D i w) +
      coeffHX ℓ i • mtmul (nM.D i (v+v')) (nN.D i w) =
      (mtmul (nM.D i v) w + mtmul v (nN.D i w) + coeffHX ℓ i • mtmul (nM.D i v) (nN.D i w)) +
      (mtmul (nM.D i v') w + mtmul v' (nN.D i w) + coeffHX ℓ i • mtmul (nM.D i v') (nN.D i w))
    simp only [map_add, mtmul_add_left, smul_add]
    abel

private theorem tensorDerivative_apply (nM : QConnection M ℓ) (nN : QConnection N ℓ)
    (i : Fin ℓ.generators.val.card) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    tensorDerivative nM nN i v w = mtmul (nM.D i v) w + mtmul v (nN.D i w) +
      coeffHX ℓ i • mtmul (nM.D i v) (nN.D i w) := rfl

private theorem tensorDerivative_leibniz_left (nM : QConnection M ℓ) (nN : QConnection N ℓ)
    (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    tensorDerivative nM nN i (a • v) w =
      coeffPartial ℓ i a • mtmul v w + coeffSigma ℓ i a • tensorDerivative nM nN i v w := by
  simp only [tensorDerivative_apply, nM.leibniz, mtmul_add_left, mtmul_smul_left, smul_add,
    smul_smul]
  simp only [coeffSigma_def, add_smul]
  rw [mul_comm (coeffHX ℓ i) (a + coeffHX ℓ i * coeffPartial ℓ i a)]
  abel

private theorem tensorDerivative_leibniz_right (nM : QConnection M ℓ) (nN : QConnection N ℓ)
    (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    tensorDerivative nM nN i v (a • w) =
      coeffPartial ℓ i a • mtmul v w + coeffSigma ℓ i a • tensorDerivative nM nN i v w := by
  simp only [tensorDerivative_apply, nN.leibniz, mtmul_add_right, mtmul_smul_right, smul_add,
    smul_smul, coeffSigma_def, add_smul]
  rw [mul_comm (a + coeffHX ℓ i * coeffPartial ℓ i a) (coeffHX ℓ i), mul_add, add_smul]
  abel

private theorem tensorDerivative_continuous (nM : QConnection M ℓ) (nN : QConnection N ℓ)
    (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    ∃ s : ℕ+, ∀ (v v' : Mlim M ℓ) (w w' : Mlim N ℓ), v.val s = v'.val s → w.val s = w'.val s →
      (tensorDerivative nM nN i v w).val r = (tensorDerivative nM nN i v' w').val r := by
  have hid {P : PresheafOfModulesOfCommRing.{0} (chartRings0 R)} :
      limitContinuous (AddMonoidHom.id (Mlim P ℓ)) := fun r => ⟨r, fun _ h => h⟩
  obtain ⟨s, hs⟩ := limitContinuous_eq (nM.continuous i) hid r
  obtain ⟨t, ht⟩ := limitContinuous_eq (nN.continuous i) hid r
  refine ⟨max s t, fun v v' w w' hv hw => ?_⟩
  have hv' : v.val s = v'.val s :=
    (v.property (le_max_left s t)).trans ((congrArg (systemTrans M ℓ (le_max_left s t)) hv).trans
      (v'.property (le_max_left s t)).symm)
  have hw' : w.val t = w'.val t :=
    (w.property (le_max_right s t)).trans ((congrArg (systemTrans N ℓ (le_max_right s t)) hw).trans
      (w'.property (le_max_right s t)).symm)
  obtain ⟨hvD,hvR⟩ := hs v v' hv'
  obtain ⟨hwD,hwR⟩ := ht w w' hw'
  let A := (chartRings0 R).obj (Opposite.op ⟨ℓ,r⟩)
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (TensorProduct.tmul A) hvD hwR) (congrArg₂ (TensorProduct.tmul A) hvR hwD))
    (congrArg (coeffProj ℓ r (coeffHX ℓ i) • ·) (congrArg₂ (TensorProduct.tmul A) hvD hwD))

private theorem limitContinuous_smul (a : coeffA ℓ) :
    limitContinuous (smulAddHom (coeffA ℓ) (Mlim M ℓ) a) := by
  intro r
  refine ⟨r, fun v hv => ?_⟩
  change coeffProj ℓ r a • v.val r = 0
  exact (congrArg (coeffProj ℓ r a • ·) hv).trans (smul_zero _)

private theorem limitContinuous_add {F G : Mlim M ℓ →+ Mlim N ℓ'}
    (hF : limitContinuous F) (hG : limitContinuous G) : limitContinuous (F+G) := by
  intro r
  obtain ⟨s, hs⟩ := hF r
  obtain ⟨t, ht⟩ := hG r
  refine ⟨max s t, fun v hv => ?_⟩
  have lower (k : ℕ+) (h : k ≤ max s t) : v.val k = 0 :=
    (v.property h).trans ((congrArg (systemTrans M ℓ h) hv).trans (map_zero (M.map (precisionHom ℓ h).op).hom))
  change (F v).val r + (G v).val r = 0
  rw [hs v (lower s (le_max_left _ _)), ht v (lower t (le_max_right _ _)), add_zero]

open Masullo.ADII.Scholze.RelativeNerve Hab in
private theorem partial_HX_ne (i j : Fin ℓ.generators.val.card) (hij : i ≠ j) :
    coeffPartial ℓ i (coeffHX ℓ j) = 0 := by
  let U := (labelPresentation ℓ).blocks 0
  let k := finProdFinEquiv ((0 : Fin 1), i)
  let l := finProdFinEquiv ((0 : Fin 1), j)
  have hkl : k ≠ l := fun h => hij (congrArg Prod.snd (finProdFinEquiv.injective h))
  have hh : Masullo.ADII.h ≠ 0 := by
    simpa only [Masullo.ADII.h, Polynomial.C_1] using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have hz : jacksonPolynomial k (MvPolynomial.X l) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (MvPolynomial.C_ne_zero.mpr hh) (MvPolynomial.X_ne_zero k))
    rw [mul_zero, jacksonPolynomial_difference, jacksonShift, MvPolynomial.aeval_X,
      ite_eq_right (Ne.symm hkl), sub_self]
  let b := MvPolynomial.C Masullo.ADII.h * MvPolynomial.X l
  have hb : fractionPartial U k (algebraMap _ _ b) = 0 := by
    change fractionPartial U k (algebraMap _ _ (MvPolynomial.C Masullo.ADII.h * MvPolynomial.X l)) = 0
    simp only [fractionPartial_coeff, jacksonPolynomial_mul, polynomial_C, hz, mul_zero, zero_mul, zero_add, map_zero]
  exact (envelopePartial_of U k _).trans ((congrArg U.toHabiroEnvelope hb).trans (map_zero _))

end

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.8), p. 62. The tensor product of
finite projective towers with `q`-connections carries a `q`-connection with
`D_i(v ⊗ w) = D_i v ⊗ w + v ⊗ D_i w + h X_i D_i v ⊗ D_i w` on pure tensors.

This is an auxiliary lemma, not a reconstruction of a printed claim: the printed proof (p. 62)
verifies the tensor formula (I.2.2.3.8) on pure tensors, which have dense span (they topologically
generate, but do not span, the limit `(M ⊗ N)^{lim}`); the existence of the connection on the limit
is the step used to construct the tensor product of systems. Arbitrary flat `q`-connections are
allowed (no quasi-nilpotence is assumed). -/
theorem exists_tensorConnection (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) :
    ∃ nab : QConnection (M ⊗ N) ℓ,
      ∀ (i : Fin ℓ.generators.val.card) (v : Mlim M ℓ) (w : Mlim N ℓ),
        nab.D i (mtmul v w) = mtmul (nM.D i v) w + mtmul v (nN.D i w) +
          coeffHX ℓ i • mtmul (nM.D i v) (nN.D i w) := by
  classical
  have hex (i : Fin ℓ.generators.val.card) := extends_tensor_biadditive hM hN (tensorDerivative nM nN i)
    (fun a v w => (tensorDerivative_leibniz_left nM nN i a v w).trans
      (tensorDerivative_leibniz_right nM nN i a v w).symm)
    (tensorDerivative_continuous nM nN i)
  choose D hcont hD using hex
  have hD' (i : Fin ℓ.generators.val.card) (v : Mlim M ℓ) (w : Mlim N ℓ) :
      D i (mtmul v w) = mtmul (nM.D i v) w + mtmul v (nN.D i w) +
        coeffHX ℓ i • mtmul (nM.D i v) (nN.D i w) := hD i v w
  have hleib (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) (v : Mlim (M ⊗ N) ℓ) :
      D i (a • v) = coeffPartial ℓ i a • v + coeffSigma ℓ i a • D i v := by
    let F := (D i).comp (smulAddHom (coeffA ℓ) (Mlim (M ⊗ N) ℓ) a)
    let G := smulAddHom (coeffA ℓ) (Mlim (M ⊗ N) ℓ) (coeffPartial ℓ i a) +
      (smulAddHom (coeffA ℓ) (Mlim (M ⊗ N) ℓ) (coeffSigma ℓ i a)).comp (D i)
    apply limit_tensor_ext hM hN (F := F) (G := G)
      (limitContinuous_comp (limitContinuous_smul a) (hcont i))
      (limitContinuous_add (limitContinuous_smul _) (limitContinuous_comp (hcont i) (limitContinuous_smul _))) _ v
    intro x y
    change D i (a • mtmul x y) = coeffPartial ℓ i a • mtmul x y + coeffSigma ℓ i a • D i (mtmul x y)
    rw [← mtmul_smul_left, hD, hD]
    exact tensorDerivative_leibniz_left nM nN i a x y
  have hcomm (i j : Fin ℓ.generators.val.card) (v : Mlim (M ⊗ N) ℓ) :
      D i (D j v) = D j (D i v) := by
    by_cases hij : i = j
    · subst j
      rfl
    apply limit_tensor_ext hM hN (F := (D i).comp (D j)) (G := (D j).comp (D i))
      (limitContinuous_comp (hcont j) (hcont i)) (limitContinuous_comp (hcont i) (hcont j)) _ v
    intro x y
    change D i (D j (mtmul x y)) = D j (D i (mtmul x y))
    have h₁ := partial_HX_ne i j hij
    have h₂ := partial_HX_ne j i (Ne.symm hij)
    have h₃ : coeffSigma ℓ i (coeffHX ℓ j) = coeffHX ℓ j := by rw [coeffSigma_def, h₁, mul_zero, add_zero]
    have h₄ : coeffSigma ℓ j (coeffHX ℓ i) = coeffHX ℓ i := by rw [coeffSigma_def, h₂, mul_zero, add_zero]
    simp only [hD', map_add, hleib, h₁, h₂, h₃, h₄, zero_smul, zero_add, smul_add]
    rw [nM.commute i j, nN.commute i j]
    rw [smul_comm (coeffHX ℓ j) (coeffHX ℓ i)]
    abel
  refine ⟨{ D := D, continuous := hcont, commute := hcomm, leibniz := hleib,
            habiro_linear := ?_ }, hD'⟩
  intro i c v
  have h : coeffPartial ℓ i (algebraMap Hab.Habiro (coeffA ℓ) c) = 0 := by
    have h := (coeffPartial ℓ i).map_smul c (1 : coeffA ℓ)
    rw [partial_one, smul_zero, Algebra.smul_def, mul_one] at h
    exact h
  rw [hleib, h, coeffSigma_def, h, mul_zero, add_zero, zero_smul, zero_add]


/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.8), p. 62. The tensor connection. -/
@[expose] def tensorConn (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) : QConnection (M ⊗ N) ℓ :=
  (exists_tensorConnection hM hN nM nN).choose

theorem tensorConn_D (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (i : Fin ℓ.generators.val.card)
    (v : Mlim M ℓ) (w : Mlim N ℓ) :
    (tensorConn hM hN nM nN).D i (mtmul v w) = mtmul (nM.D i v) w + mtmul v (nN.D i w) +
      coeffHX ℓ i • mtmul (nM.D i v) (nN.D i w) :=
  (exists_tensorConnection hM hN nM nN).choose_spec i v w

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The tensor unit has the connection with
`D_i(1) = 0` (so `D_i(a · 1) = ∂_{q,i}(a) · 1`).

This is an auxiliary lemma (the unit calculation of p. 63): existence of this connection on the
limit `A` of the structure rings. -/
theorem exists_unitConnection (ℓ : Label R) :
    ∃ nab : QConnection (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ,
      ∀ i : Fin ℓ.generators.val.card, nab.D i (unitOne ℓ) = 0 := by
  exact unit_connection ℓ

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The connection of the tensor unit. -/
@[expose] def unitConn (ℓ : Label R) :
    QConnection (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ :=
  (exists_unitConnection ℓ).choose

theorem unitConn_D (ℓ : Label R) (i : Fin ℓ.generators.val.card) :
    (unitConn ℓ).D i (unitOne ℓ) = 0 :=
  (exists_unitConnection ℓ).choose_spec i

section

private theorem tensorLocalEdge_diff_pure (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (E : LocalEdge M ℓ) (F : LocalEdge N ℓ)
    (hE : E.Differential hM nM) (hF : F.Differential hN nN)
    (L : LastOps (M ⊗ N) ℓ 0 0) (i : Fin ℓ.generators.val.card) (r : ℕ+)
    (x : Mlim M ℓ) (y : Mlim N ℓ) :
    L.diff i r ((E.tensor F).value (mtmul x y) (r+1)) =
      (E.tensor F).value ((tensorConn hM hN nM nN).D i (mtmul x y)) r := by
  let T := E.tensor F
  let nab := tensorConn hM hN nM nN
  change L.diff i r (T.value (mtmul x y) (r+1)) = T.value (nab.D i (mtmul x y)) r
  obtain ⟨K⟩ := lastOps_exists (M := M) (ℓ := ℓ) 0 0
  obtain ⟨J⟩ := lastOps_exists (M := N) (ℓ := ℓ) 0 0
  have he := hE.compatible x (show r ≤ r+1 from Nat.le_succ r.val)
  have hf := hF.compatible y (show r ≤ r+1 from Nat.le_succ r.val)
  have hd := last_diff_edgeProduct hM hN K J L i r (E.value x (r+1)) (F.value y (r+1))
  have h₁ : L.diff i r (T.value (mtmul x y) (r+1)) =
      edgeProduct 1 r (E.value (nM.D i x) r) (F.value y r) +
      edgeProduct 1 r (E.value x r) (F.value (nN.D i y) r) +
      ((cosimp R (⟨ℓ,r⟩ : Chart R)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom
        (coeffProj ℓ r (coeffHX ℓ i)) • edgeProduct 1 r (E.value (nM.D i x) r) (F.value (nN.D i y) r) := by
    refine (congrArg (L.diff i r) (E.tensor_value F x y (mtmul x y) (r+1) rfl)).trans ?_
    exact hd.trans (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg₂ (edgeProduct 1 r) (hE.derivative K i x r) hf.symm)
        (congrArg₂ (edgeProduct 1 r) he.symm (hF.derivative J i y r)))
      (congrArg (_ • ·) (congrArg₂ (edgeProduct 1 r) (hE.derivative K i x r) (hF.derivative J i y r))))
  refine h₁.trans ?_
  rw [show nab.D i (mtmul x y) = _ from tensorConn_D hM hN nM nN i x y]
  simp only [LocalEdge.value_add, LocalEdge.value_smul]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (E.tensor_value F (nM.D i x) y (mtmul (nM.D i x) y) r rfl).symm
      (E.tensor_value F x (nN.D i y) (mtmul x (nN.D i y)) r rfl).symm)
    (congrArg (_ • ·) (E.tensor_value F (nM.D i x) (nN.D i y) _ r rfl).symm)

private theorem tensorLocalEdge_compatible (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (E : LocalEdge M ℓ) (F : LocalEdge N ℓ)
    (hE : ∀ v, powCompat ℓ hM 1 (E.value v))
    (hF : ∀ v, powCompat ℓ hN 1 (F.value v)) (v : Mlim (M ⊗ N) ℓ) :
    powCompat ℓ (hM.tensor hN) 1 ((E.tensor F).value v) := by
  intro r s h
  let T := E.tensor F
  let p : powModule (M ⊗ N) ℓ 1 s →+ powModule (M ⊗ N) ℓ 1 r :=
    localPowTransAdd ℓ (hM.tensor hN) 1 h
  let f := T.valueAdd r
  let g := p.comp (T.valueAdd s)
  have hf (v w : Mlim (M ⊗ N) ℓ) (hv : v.val s = w.val s) : f v = f w :=
    T.value_eq r v w ((v.property h).trans
      ((congrArg (systemTrans (M ⊗ N) ℓ h) hv).trans (w.property h).symm))
  have hg (v w : Mlim (M ⊗ N) ℓ) (hv : v.val s = w.val s) : g v = g w :=
    congrArg p (T.value_eq s v w hv)
  have hp (x : Mlim M ℓ) (y : Mlim N ℓ) : f (mtmul x y) = g (mtmul x y) := by
    have hr := E.tensor_value F x y (mtmul x y) r rfl
    have hs := E.tensor_value F x y (mtmul x y) s rfl
    exact hr.trans ((congrArg₂ (edgeProduct 1 r) (hE x h) (hF y h)).trans
      ((powTrans_edgeProduct hM hN 1 h (E.value x s) (F.value y s)).symm.trans
        (congrArg p hs.symm)))
  exact tensor_eval_ext hM hN s f g hf hg hp v

private theorem tensorLocalEdge_eval (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (E : LocalEdge M ℓ) (F : LocalEdge N ℓ)
    (hE : E.Differential hM nM) (hF : F.Differential hN nN)
    (L : LastOps (M ⊗ N) ℓ 0 0) (v : Mlim (M ⊗ N) ℓ) (r : ℕ+) :
    L.ev r ((E.tensor F).value v r) = powUnit (M ⊗ N) ℓ 0 r (v.val r) := by
  let T := E.tensor F
  obtain ⟨K⟩ := lastOps_exists (M := M) (ℓ := ℓ) 0 0
  obtain ⟨J⟩ := lastOps_exists (M := N) (ℓ := ℓ) 0 0
  let f := (L.ev r).comp (T.valueAdd r)
  let g : Mlim (M ⊗ N) ℓ →+ powModule (M ⊗ N) ℓ 0 r :=
    (((ModuleCat.extendRestrictScalarsAdj ((cosimp R (⟨ℓ,r⟩ : Chart R)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom).unit.app
      (systemModule (M ⊗ N) ℓ r)).hom.toAddMonoidHom).comp (sectionEval r)
  have hf (v w : Mlim (M ⊗ N) ℓ) (hv : v.val r = w.val r) : f v = f w :=
    congrArg (L.ev r) (T.value_eq r v w hv)
  have hg (v w : Mlim (M ⊗ N) ℓ) (hv : v.val r = w.val r) : g v = g w :=
    congrArg (powUnit (M ⊗ N) ℓ 0 r) hv
  have hp (x : Mlim M ℓ) (y : Mlim N ℓ) : f (mtmul x y) = g (mtmul x y) :=
    (congrArg (L.ev r) (E.tensor_value F x y (mtmul x y) r rfl)).trans
      ((last_eval_edgeProduct K J L r _ _).trans
        ((congrArg₂ (edgeProduct 0 r) (hE.evaluate K x r) (hF.evaluate J y r)).trans
          (edgeProduct_gen 0 r (x.val r) (y.val r))))
  exact tensor_eval_ext hM hN r f g hf hg hp v

private theorem tensorLocalEdge_diff (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (E : LocalEdge M ℓ) (F : LocalEdge N ℓ)
    (hE : E.Differential hM nM) (hF : F.Differential hN nN)
    (L : LastOps (M ⊗ N) ℓ 0 0) (i : Fin ℓ.generators.val.card) (v : Mlim (M ⊗ N) ℓ) (r : ℕ+) :
    L.diff i r ((E.tensor F).value v (r+1)) = (E.tensor F).value ((tensorConn hM hN nM nN).D i v) r := by
  let T := E.tensor F
  let nab := tensorConn hM hN nM nN
  let f : Mlim (M ⊗ N) ℓ →+ powModule (M ⊗ N) ℓ 1 r :=
    (L.diff i r).comp (T.valueAdd (r+1))
  let g : Mlim (M ⊗ N) ℓ →+ powModule (M ⊗ N) ℓ 1 r :=
    (T.valueAdd r).comp (nab.D i)
  have hf : ∃ s : ℕ+, ∀ v w : Mlim (M ⊗ N) ℓ, v.val s = w.val s → f v = f w :=
    ⟨r+1, fun v w hv => by
      change L.diff i r (T.value v (r+1)) = L.diff i r (T.value w (r+1))
      rw [T.value_eq (r+1) v w hv]⟩
  have hg : ∃ s : ℕ+, ∀ v w : Mlim (M ⊗ N) ℓ, v.val s = w.val s → g v = g w := by
    obtain ⟨s,hs⟩ := nab.continuous i r
    refine ⟨s, fun v w hv => ?_⟩
    have he := hs (v-w) (sub_eq_zero.mpr hv)
    rw [map_sub] at he
    exact T.value_eq r (nab.D i v) (nab.D i w) (sub_eq_zero.mp he)
  have hp (x : Mlim M ℓ) (y : Mlim N ℓ) : f (mtmul x y) = g (mtmul x y) :=
    tensorLocalEdge_diff_pure hM hN nM nN E F hE hF L i r x y
  exact tensor_eval_ext_continuous hM hN f g hf hg hp v

private theorem tensorLocalEdge_differential (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (E : LocalEdge M ℓ) (F : LocalEdge N ℓ)
    (hE : E.Differential hM nM) (hF : F.Differential hN nN) :
    (E.tensor F).Differential (hM.tensor hN) (tensorConn hM hN nM nN) :=
  ⟨tensorLocalEdge_compatible hM hN E F hE.compatible hF.compatible,
    tensorLocalEdge_eval hM hN nM nN E F hE hF,
    tensorLocalEdge_diff hM hN nM nN E F hE hF⟩

private theorem unitEdge_one (ℓ : Label R) (r : ℕ+) :
    (LocalEdge.ofStratified (Stratified.unit R) ℓ).value (unitOne ℓ) r =
      powUnit (Stratified.unit R).M ℓ 1 r ((unitOne ℓ).val r) := by
  let B := cosimp R (⟨ℓ,r⟩ : Chart R)
  let u (j : Fin 2) := (pullUnit B j).hom.hom
    (((ModuleCat.extendRestrictScalarsAdj
      (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).hom).unit.app
      (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌)))).hom (1 : B.obj ⦋0⦌))
  have hu (j : Fin 2) : u j = (1 : B.obj ⦋1⦌) := by
    let f := (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).hom
    letI := f.toAlgebra
    change (1 : B.obj ⦋0⦌) • (1 : B.obj ⦋1⦌) = 1
    exact one_smul _ _
  let e := pullUnit B (0 : Fin 2)
  change e.inv.hom (u 1) = powUnit (Stratified.unit R).M ℓ 1 r ((unitOne ℓ).val r)
  exact (congrArg e.inv.hom ((hu 1).trans (hu 0).symm)).trans (e.hom_inv_id_apply _)

/-- Paper: Complete Theorem I.2.2.3.3, pp. 62–63. Diagonal evaluation
of the scalar unit transport recovers the original coefficient. -/
private theorem unitScalar_eval (ℓ : Label R) (a : coeffA ℓ)
    (L : LastOps (Stratified.unit R).M ℓ 0 0) (r : ℕ+) :
    L.ev r ((LocalEdge.ofStratified (Stratified.unit R) ℓ).value (a • unitOne ℓ) r) =
      powUnit (Stratified.unit R).M ℓ 0 r ((a • unitOne ℓ).val r) := by
  let E := LocalEdge.ofStratified (Stratified.unit R) ℓ
  have he := E.value_smul a (unitOne ℓ) r
  refine (congrArg (L.ev r) he).trans ?_
  refine (congrArg (fun z => L.ev r (_ • z)) (unitEdge_one ℓ r)).trans ?_
  exact last_eval_scalar_gen L a r ((unitOne ℓ).val r)

/-- Paper: Complete Theorem I.2.2.3.3, pp. 62–63. Differentiating the
second-position image of a scalar gives the image of its Jackson derivative. -/
private theorem unitScalar_diff (ℓ : Label R) (a : coeffA ℓ)
    (L : LastOps (Stratified.unit R).M ℓ 0 0) (i : Fin ℓ.generators.val.card) (r : ℕ+) :
    L.diff i r ((LocalEdge.ofStratified (Stratified.unit R) ℓ).value (a • unitOne ℓ) (r+1)) =
      (LocalEdge.ofStratified (Stratified.unit R) ℓ).value (coeffPartial ℓ i a • unitOne ℓ) r := by
  let E := LocalEdge.ofStratified (Stratified.unit R) ℓ
  have he := E.value_smul a (unitOne ℓ) (r+1)
  have he' := E.value_smul (coeffPartial ℓ i a) (unitOne ℓ) r
  refine (congrArg (L.diff i r) he).trans ?_
  refine (congrArg (fun z => L.diff i r (_ • z)) (unitEdge_one ℓ (r+1))).trans ?_
  exact (last_diff_scalar_gen L a i r (unitOne ℓ)).trans
    ((congrArg (_ • ·) (unitEdge_one ℓ r).symm).trans he'.symm)

private theorem unitLocalEdge_differential (ℓ : Label R) :
    (LocalEdge.ofStratified (Stratified.unit R) ℓ).Differential
      (TowerAt.unit ℓ) (unitConn ℓ) := by
  refine ⟨LocalEdge.ofStratified_compatible _ _, ?_, ?_⟩
  · intro L v r
    obtain ⟨a, rfl⟩ := unit_surjective ℓ v
    exact unitScalar_eval ℓ a L r
  · intro L i v r
    obtain ⟨a, rfl⟩ := unit_surjective ℓ v
    have hd : (unitConn ℓ).D i (a • unitOne ℓ) = coeffPartial ℓ i a • unitOne ℓ := by
      rw [(unitConn ℓ).leibniz, unitConn_D, smul_zero, add_zero]
    exact (unitScalar_diff ℓ a L i r).trans
      (congrArg (fun v => (LocalEdge.ofStratified (Stratified.unit R) ℓ).value v r) hd.symm)

end

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The tensor product of `h`-factorially
quasi-nilpotent connections is `h`-factorially quasi-nilpotent. -/
theorem tensorConn_quasiNilpotent (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (qM : nM.IsFactorialQN)
    (qN : nN.IsFactorialQN) : (tensorConn hM hN nM nN).IsFactorialQN := by
  obtain ⟨E, hE⟩ := LocalEdge.exists_of_connection hM nM qM
  obtain ⟨F, hF⟩ := LocalEdge.exists_of_connection hN nN qN
  exact (E.tensor F).quasiNilpotent (hM.tensor hN) _ (tensorLocalEdge_differential hM hN nM nN E F hE hF)

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The unit connection is `h`-factorially
quasi-nilpotent. -/
theorem unitConn_quasiNilpotent (ℓ : Label R) : (unitConn ℓ).IsFactorialQN := by
  exact (LocalEdge.ofStratified (Stratified.unit R) ℓ).quasiNilpotent
    (TowerAt.unit ℓ) (unitConn ℓ) (unitLocalEdge_differential ℓ)

section

private def MmapAdd (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)) (g : ℓ ⟶ ℓ') :
    Mlim M ℓ →+ Mlim M ℓ' where
  toFun := Mmap M g
  map_zero' := limit_ext fun r => (M.map (labelChartHom g r).op).hom.map_zero
  map_add' v w := limit_ext fun r => (M.map (labelChartHom g r).op).hom.map_add (v.val r) (w.val r)

private theorem MmapAdd_continuous (g : ℓ ⟶ ℓ') : limitContinuous (MmapAdd M g) := by
  intro r
  refine ⟨r, fun v hv => ?_⟩
  exact (congrArg (M.map (labelChartHom g r).op).hom hv).trans
    (M.map (labelChartHom g r).op).hom.map_zero

private theorem Mmap_tmul (g : ℓ ⟶ ℓ') (v : Mlim M ℓ) (w : Mlim N ℓ) :
    Mmap (M ⊗ N) g (mtmul v w) = mtmul (Mmap M g v) (Mmap N g w) :=
  limit_ext fun r => PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
    (M₁ := M) (M₂ := N) (labelChartHom g r).op (v.val r) (w.val r)

open scoped Classical in
private def collisionHom (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) : Mlim M ℓ →+ Mlim M ℓ' :=
  ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
      (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u),
    (smulAddHom (coeffA ℓ') (Mlim M ℓ') (coeffHX ℓ' u ^ (E.card-1))).comp
      ((MmapAdd M g).comp (E.toList.map nab.op).prod)

private theorem collisionHom_apply (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) (v : Mlim M ℓ) :
    collisionHom nab g u v = collisionSum nab g u v := by
  classical
  rw [collisionHom, collisionSum]
  generalize (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
      (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert E t hEt ih =>
    rw [Finset.sum_insert hEt, Finset.sum_insert hEt, AddMonoidHom.add_apply, ih]
    rfl

private theorem collisionHom_continuous (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) : limitContinuous (collisionHom nab g u) := by
  classical
  have hc (l : List (Fin ℓ.generators.val.card)) :
      limitContinuous (l.map nab.op).prod := by
    induction l with
    | nil => exact fun r => ⟨r, fun _ hv => hv⟩
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      exact limitContinuous_comp ih (nab.continuous i)
  unfold collisionHom
  generalize (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
      (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun r => ⟨r, fun _ _ => rfl⟩
  | @insert E t hEt ih =>
    rw [Finset.sum_insert hEt]
    exact limitContinuous_add
      (limitContinuous_comp (limitContinuous_comp (hc E.toList) (MmapAdd_continuous g))
        (limitContinuous_smul _)) ih

open scoped Classical

private theorem collisionProd_insert (nab : QConnection M ℓ) {i : Fin ℓ.generators.val.card}
    {E : Finset (Fin ℓ.generators.val.card)} (hi : i ∉ E) :
    ((insert i E).toList.map nab.op).prod = (E.toList.map nab.op).prod * nab.op i := by
  have hc (j k : Fin ℓ.generators.val.card) : Commute (nab.op j) (nab.op k) :=
    AddMonoidHom.ext (nab.commute j k)
  have hpair (l : List (Fin ℓ.generators.val.card)) : (l.map nab.op).Pairwise Commute := by
    rw [List.pairwise_map]
    exact List.pairwise_of_forall (fun j k => hc j k)
  have he := ((Finset.toList_insert hi).map nab.op).prod_eq' (hpair (insert i E).toList)
  rw [List.map_cons, List.prod_cons] at he
  refine he.trans ?_
  apply Commute.list_prod_right
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact hc i j

private def collisionAux (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (S : Finset (Fin ℓ.generators.val.card)) (v : Mlim M ℓ) : Mlim M ℓ' :=
  ∑ E ∈ S.powerset, if E = ∅ then 0 else
    coeffHX ℓ' u ^ (E.card-1) • Mmap M g ((E.toList.map nab.op).prod v)

private theorem collisionAux_full (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (v : Mlim M ℓ) :
    collisionAux nab g u (Finset.univ.filter (fun i => labelFun g i = u)) v = collisionSum nab g u v := by
  unfold collisionAux collisionSum
  simp_rw [← ite_not (p := _ = ∅)]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ, true_and,
      Finset.nonempty_iff_ne_empty]
    tauto
  · intro E _
    rfl

private theorem collisionAux_insert (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    {S : Finset (Fin ℓ.generators.val.card)} {i : Fin ℓ.generators.val.card} (hi : i ∉ S)
    (v : Mlim M ℓ) :
    collisionAux nab g u (insert i S) v =
      collisionAux nab g u S v + Mmap M g (nab.D i v) + coeffHX ℓ' u • collisionAux nab g u S (nab.D i v) := by
  let c := coeffHX ℓ' u
  let f (E : Finset (Fin ℓ.generators.val.card)) (v : Mlim M ℓ) : Mlim M ℓ' :=
    if E = ∅ then 0 else c ^ (E.card-1) • Mmap M g ((E.toList.map nab.op).prod v)
  change (∑ E ∈ (insert i S).powerset, f E v) =
    (∑ E ∈ S.powerset, f E v) + Mmap M g (nab.D i v) + c • (∑ E ∈ S.powerset, f E (nab.D i v))
  rw [Finset.sum_powerset_insert hi, add_assoc]
  congr 1
  have hterm (E : Finset (Fin ℓ.generators.val.card)) (hE : E ∈ S.powerset) :
      f (insert i E) v = (if E = ∅ then Mmap M g (nab.D i v) else 0) + c • f E (nab.D i v) := by
    have hiE : i ∉ E := fun he => hi ((Finset.mem_powerset.mp hE) he)
    have hn : insert i E ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.insert_nonempty _ _)
    have hp := collisionProd_insert nab hiE
    by_cases hE0 : E = ∅
    · subst E
      simp only [f, ite_eq_right hn, Finset.card_insert_of_notMem hiE, Finset.card_empty,
        Nat.zero_add, Nat.sub_self, pow_zero, one_smul, ite_true, smul_zero, add_zero,
        hp, Finset.toList_empty, List.map_nil, List.prod_nil, QConnection.op]
      rfl
    · have hcard : 0 < E.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE0)
      simp only [f, if_neg hn, if_neg hE0, zero_add, hp, Finset.card_insert_of_notMem hiE,
        Nat.add_sub_cancel, smul_smul]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hcard)]
      rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_ite_eq',
    ite_eq_left (Finset.empty_mem_powerset _)]

private theorem collisionAux_add (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (S : Finset (Fin ℓ.generators.val.card)) (v w : Mlim M ℓ) :
    collisionAux nab g u S (v+w) = collisionAux nab g u S v + collisionAux nab g u S w := by
  unfold collisionAux
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro E _
  by_cases hE : E = ∅
  · simp only [hE, ite_true, add_zero]
  · simp only [if_neg hE, map_add]
    change coeffHX ℓ' u ^ (E.card-1) • MmapAdd M g (((E.toList.map nab.op).prod v) +
      ((E.toList.map nab.op).prod w)) = _
    rw [map_add, smul_add]
    rfl

private theorem Mmap_add (g : ℓ ⟶ ℓ') (v w : Mlim M ℓ) :
    Mmap M g (v+w) = Mmap M g v + Mmap M g w :=
  (MmapAdd M g).map_add v w

open Masullo.Complete.Globalisation Masullo.ADII.Scholze.RelativeNerve Hab in
private theorem coeffHX_chart (g : ℓ ⟶ ℓ') (i : Fin ℓ.generators.val.card)
    (r : ℕ+) :
    ((chartRings0 R).map (labelChartHom g r).op).hom (coeffProj ℓ r (coeffHX ℓ i)) =
      coeffProj ℓ' r (coeffHX ℓ' (labelFun g i)) := by
  let X : Index R := ⟨⟨ℓ',r⟩,⦋0⦌⟩
  let Y : Index R := ⟨⟨ℓ,r⟩,⦋0⦌⟩
  let f : X ⟶ Y := ⟨labelChartHom g r, 𝟙 ⦋0⦌⟩
  obtain ⟨φ,hφ,hf⟩ := Index.ringMap_spec f
  let p := MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))
  let b : Y.presentation.toAmbient.Bf Y.presentation.J := algebraMap _ _ p
  have hb : coeffProj ℓ r (coeffHX ℓ i) = Y.res b := rfl
  refine (congrArg ((chartRings0 R).map (labelChartHom g r).op).hom hb).trans ?_
  refine (hf b).trans ?_
  have he : ToricPresentation.fractionalMap φ b =
      algebraMap (MvPolynomial (Fin ((0+1)*ℓ'.generators.val.card)) (Polynomial ℤ)) (X.presentation.toAmbient.Bf X.presentation.J)
        (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), labelFun g i))) := by
    change ToricPresentation.fractionalMap φ (algebraMap _ _ p) = _
    rw [fractionalMap_eq_tensorMap, φ.tensorMap_algebraMap]
    apply congrArg (algebraMap _ _)
    change φ.toRingHom (MvPolynomial.C h * MvPolynomial.X (finProdFinEquiv ((0 : Fin 1), i))) = _
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
    simp only [Index.Hom.labels, Equiv.symm_apply_apply]
    rfl
  exact congrArg X.res he

private theorem Mmap_HX (g : ℓ ⟶ ℓ') (i : Fin ℓ.generators.val.card) (v : Mlim M ℓ) :
    Mmap M g (coeffHX ℓ i • v) = coeffHX ℓ' (labelFun g i) • Mmap M g v := by
  apply limit_ext
  intro r
  exact (M.map_smul (labelChartHom g r).op (coeffProj ℓ r (coeffHX ℓ i)) (v.val r)).trans
    (congrArg (· • (M.map (labelChartHom g r).op).hom (v.val r)) (coeffHX_chart g i r))

private theorem collisionProd_HX (nab : QConnection M ℓ) (l : List (Fin ℓ.generators.val.card))
    (i : Fin ℓ.generators.val.card) (hi : i ∉ l) (v : Mlim M ℓ) :
    (l.map nab.op).prod (coeffHX ℓ i • v) = coeffHX ℓ i • (l.map nab.op).prod v := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hij : j ≠ i := fun hj => hi (hj ▸ List.mem_cons_self)
    have hni : i ∉ l := fun hm => hi (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons, List.prod_cons]
    change nab.D j ((l.map nab.op).prod (coeffHX ℓ i • v)) =
      coeffHX ℓ i • nab.D j ((l.map nab.op).prod v)
    rw [ih hni, nab.leibniz, partial_HX_ne j i hij, coeffSigma_def, partial_HX_ne j i hij,
      mul_zero, add_zero, zero_smul, zero_add]

private theorem collisionAux_HX (nab : QConnection M ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (S : Finset (Fin ℓ.generators.val.card)) (i : Fin ℓ.generators.val.card) (hi : i ∉ S)
    (hui : labelFun g i = u) (v : Mlim M ℓ) :
    collisionAux nab g u S (coeffHX ℓ i • v) =
      coeffHX ℓ' u • collisionAux nab g u S v := by
  unfold collisionAux
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  have hiE : i ∉ E.toList := fun he => hi ((Finset.mem_powerset.mp hE) (Finset.mem_toList.mp he))
  by_cases hE0 : E = ∅
  · simp only [hE0, ite_true, smul_zero]
  · rw [if_neg hE0, if_neg hE0, collisionProd_HX nab E.toList i hiE, Mmap_HX, hui, smul_comm]

private theorem collisionAux_tensor (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (S : Finset (Fin ℓ.generators.val.card)) (hS : ∀ i ∈ S, labelFun g i = u)
    (v : Mlim M ℓ) (w : Mlim N ℓ) :
    collisionAux (tensorConn hM hN nM nN) g u S (mtmul v w) =
      mtmul (collisionAux nM g u S v) (Mmap N g w) +
      mtmul (Mmap M g v) (collisionAux nN g u S w) +
      coeffHX ℓ' u • mtmul (collisionAux nM g u S v) (collisionAux nN g u S w) := by
  let nT := tensorConn hM hN nM nN
  induction S using Finset.induction_on generalizing v w with
  | empty =>
    simp only [collisionAux, Finset.powerset_empty, Finset.sum_singleton, ite_true,
      mtmul_zero_left, mtmul_zero_right, smul_zero, add_zero]
  | @insert i S hi ih =>
    have hiu := hS i (Finset.mem_insert_self _ _)
    have hS' (j) (hj : j ∈ S) := hS j (Finset.mem_insert_of_mem hj)
    have IH (v : Mlim M ℓ) (w : Mlim N ℓ) :
        collisionAux nT g u S (mtmul v w) =
          mtmul (collisionAux nM g u S v) (Mmap N g w) +
          mtmul (Mmap M g v) (collisionAux nN g u S w) +
          coeffHX ℓ' u • mtmul (collisionAux nM g u S v) (collisionAux nN g u S w) := ih hS' v w
    rw [collisionAux_insert nT g u hi, collisionAux_insert nM g u hi,
      collisionAux_insert nN g u hi]
    rw [show nT.D i (mtmul v w) = _ from tensorConn_D hM hN nM nN i v w]
    simp only [Mmap_add, Mmap_HX, hiu, collisionAux_add, collisionAux_HX nT g u S i hi hiu,
      Mmap_tmul, IH, mtmul_add_left, mtmul_add_right, mtmul_smul_left, mtmul_smul_right,
      smul_add]
    abel


/-- Paper: Complete equations (I.2.2.3.4) and (I.2.2.3.8), pp. 61–62.
The finite subset expansion of the collision operator on a pure tensor
is the twisted product of the two finite subset expansions. Each coordinate
in the collision fibre can act on the left factor, the right factor, or both. -/
private theorem collisionSum_tmul (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (g : ℓ ⟶ ℓ')
    (u : Fin ℓ'.generators.val.card) (v : Mlim M ℓ) (w : Mlim N ℓ) :
    collisionSum (tensorConn hM hN nM nN) g u (mtmul v w) =
      mtmul (collisionSum nM g u v) (Mmap N g w) +
        mtmul (Mmap M g v) (collisionSum nN g u w) +
        coeffHX ℓ' u • mtmul (collisionSum nM g u v) (collisionSum nN g u w) := by
  classical
  let S := Finset.univ.filter (fun i : Fin ℓ.generators.val.card => labelFun g i = u)
  have hS (i) (hi : i ∈ S) : labelFun g i = u := (Finset.mem_filter.mp hi).2
  have he := collisionAux_tensor hM hN nM nN g u S hS v w
  exact (collisionAux_full _ g u (mtmul v w)).symm.trans
    (he.trans (congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg (mtmul · (Mmap N g w)) (collisionAux_full nM g u v))
        (congrArg (mtmul (Mmap M g v) ·) (collisionAux_full nN g u w)))
      (congrArg (coeffHX ℓ' u • ·)
        (congrArg₂ mtmul (collisionAux_full nM g u v) (collisionAux_full nN g u w)))))

local notation "OneModule" => (𝟙_ (PresheafOfModulesOfCommRing (chartRings0 R)))

private def coeffLabelMap (g : ℓ ⟶ ℓ') (a : coeffA ℓ) : coeffA ℓ' :=
  (unitEquiv ℓ').symm (Mmap OneModule g (a • unitOne ℓ))

private theorem coeffLabelMap_spec (g : ℓ ⟶ ℓ') (a : coeffA ℓ) :
    coeffLabelMap g a • unitOne ℓ' = Mmap OneModule g (a • unitOne ℓ) := by
  exact (unitEquiv ℓ').apply_symm_apply _

private theorem coeffLabelMap_proj (g : ℓ ⟶ ℓ') (a : coeffA ℓ) (r : ℕ+) :
    coeffProj ℓ' r (coeffLabelMap g a) =
      ((chartRings0 R).map (labelChartHom g r).op).hom (coeffProj ℓ r a) := by
  have he := congrArg (fun v : Mlim OneModule ℓ' => v.val r) (coeffLabelMap_spec g a)
  exact (unit_proj _ r).symm.trans (he.trans
    (congrArg ((chartRings0 R).map (labelChartHom g r).op).hom (unit_proj a r)))

private theorem coeffLabelMap_fractional (g : ℓ ⟶ ℓ') :
    ∃ φ : PresentationMap ((labelPresentation ℓ).blocks 0).toAmbient ((labelPresentation ℓ).blocks 0).J
      ((labelPresentation ℓ').blocks 0).toAmbient ((labelPresentation ℓ').blocks 0).J,
      (φ.toRingHom = (MvPolynomial.rename (fun t : Fin ((0+1)*ℓ.generators.val.card) =>
        finProdFinEquiv ((0 : Fin 1), labelFun g (finProdFinEquiv.symm t).2)) (R := Polynomial ℤ)).toRingHom) ∧
      ∀ b, coeffLabelMap g (((labelPresentation ℓ).blocks 0).toHabiroEnvelope b) =
        ((labelPresentation ℓ').blocks 0).toHabiroEnvelope (ToricPresentation.fractionalMap φ b) := by
  let X (r : ℕ+) : Index R := ⟨⟨ℓ',r⟩,⦋0⦌⟩
  let Y (r : ℕ+) : Index R := ⟨⟨ℓ,r⟩,⦋0⦌⟩
  let f (r : ℕ+) : X r ⟶ Y r := ⟨labelChartHom g r, 𝟙 ⦋0⦌⟩
  let α (t : Fin ((0+1)*ℓ.generators.val.card)) :=
    finProdFinEquiv ((0 : Fin 1), labelFun g (finProdFinEquiv.symm t).2)
  have hlabels (r : ℕ+) : Index.Hom.labels (f r) = α := by
    funext t
    simp only [Index.Hom.labels, α]
    apply congrArg finProdFinEquiv
    exact Prod.ext (@Subsingleton.elim (Fin 1) inferInstance _ _) rfl
  obtain ⟨φ,hφ,_⟩ := Index.ringMap_spec (f 1)
  have hφ' : φ.toRingHom = (MvPolynomial.rename α (R := Polynomial ℤ)).toRingHom :=
    hφ.trans (congrArg (fun l => (MvPolynomial.rename l (R := Polynomial ℤ)).toRingHom) (hlabels 1))
  refine ⟨φ, hφ', fun b => coeffA_ext fun r => ?_⟩
  refine (coeffLabelMap_proj g (show coeffA ℓ from ((labelPresentation ℓ).blocks 0).toHabiroEnvelope b) r).trans ?_
  change (Index.ringMap (f r)).hom ((Y r).res b) = (X r).res (ToricPresentation.fractionalMap φ b)
  obtain ⟨ψ,hψ,h⟩ := Index.ringMap_spec (f r)
  have he : ψ = φ := presentationMap_ext_ring _ _ (hψ.trans
    ((congrArg (fun l => (MvPolynomial.rename l (R := Polynomial ℤ)).toRingHom) (hlabels r)).trans hφ'.symm))
  exact (h b).trans (congrArg (fun g => (X r).res (ToricPresentation.fractionalMap g b)) he)

private theorem unitConn_scalar (i : Fin ℓ.generators.val.card) (a : coeffA ℓ) :
    (unitConn ℓ).D i (a • unitOne ℓ) = coeffPartial ℓ i a • unitOne ℓ := by
  rw [(unitConn ℓ).leibniz, unitConn_D, smul_zero, add_zero]

private theorem unitConn_product (l : List (Fin ℓ.generators.val.card)) (a : coeffA ℓ) :
    (l.map (unitConn ℓ).op).prod (a • unitOne ℓ) =
      ((l.map (coeffPartialOp (ℓ := ℓ))).prod a) • unitOne ℓ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    change (unitConn ℓ).D i ((l.map (unitConn ℓ).op).prod (a • unitOne ℓ)) = _
    rw [ih, unitConn_scalar]
    rfl


end

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.4), p. 61. The tensor connections
satisfy the collision formula when the factors do. -/
theorem tensorConn_collision (cM : finiteCartesian (chartRings0 R) M)
    (cN : finiteCartesian (chartRings0 R) N)
    (nM : ∀ ℓ : Label R, QConnection M ℓ) (nN : ∀ ℓ : Label R, QConnection N ℓ)
    (collM : ∀ {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card) (v : Mlim M ℓ),
      (nM ℓ').D u (Mmap M g v) = collisionSum (nM ℓ) g u v)
    (collN : ∀ {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card) (v : Mlim N ℓ),
      (nN ℓ').D u (Mmap N g v) = collisionSum (nN ℓ) g u v)
    {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card) (v : Mlim (M ⊗ N) ℓ) :
    (tensorConn (TowerAt.of_finiteCartesian cM ℓ') (TowerAt.of_finiteCartesian cN ℓ')
        (nM ℓ') (nN ℓ')).D u (Mmap (M ⊗ N) g v) =
      collisionSum (tensorConn (TowerAt.of_finiteCartesian cM ℓ)
        (TowerAt.of_finiteCartesian cN ℓ) (nM ℓ) (nN ℓ)) g u v := by
  let A := tensorConn (TowerAt.of_finiteCartesian cM ℓ) (TowerAt.of_finiteCartesian cN ℓ)
    (nM ℓ) (nN ℓ)
  let B := tensorConn (TowerAt.of_finiteCartesian cM ℓ') (TowerAt.of_finiteCartesian cN ℓ')
    (nM ℓ') (nN ℓ')
  let F := (B.D u).comp (MmapAdd (M ⊗ N) g)
  let G := collisionHom A g u
  refine (limit_tensor_ext (TowerAt.of_finiteCartesian cM ℓ) (TowerAt.of_finiteCartesian cN ℓ)
    (F := F) (G := G) (limitContinuous_comp (MmapAdd_continuous g) (B.continuous u))
    (collisionHom_continuous A g u) ?_ v).trans (collisionHom_apply A g u v)
  intro x y
  change B.D u (Mmap (M ⊗ N) g (mtmul x y)) = collisionHom A g u (mtmul x y)
  rw [collisionHom_apply, Mmap_tmul]
  refine (tensorConn_D (TowerAt.of_finiteCartesian cM ℓ') (TowerAt.of_finiteCartesian cN ℓ')
    (nM ℓ') (nN ℓ') u (Mmap M g x) (Mmap N g y)).trans ?_
  rw [collM, collN]
  exact (collisionSum_tmul (TowerAt.of_finiteCartesian cM ℓ) (TowerAt.of_finiteCartesian cN ℓ)
    (nM ℓ) (nN ℓ) g u x y).symm

private theorem unitConn_collision_fraction (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (b : ((labelPresentation ℓ).blocks 0).toAmbient.Bf ((labelPresentation ℓ).blocks 0).J) :
    let v : Mlim (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ :=
      (show coeffA ℓ from ((labelPresentation ℓ).blocks 0).toHabiroEnvelope b) • unitOne ℓ
    (unitConn ℓ').D u (Mmap (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) g v) =
      collisionSum (unitConn ℓ) g u v := by
  intro v
  classical
  let U := (labelPresentation ℓ).blocks 0
  let a : coeffA ℓ := U.toHabiroEnvelope b
  obtain ⟨φ,hφ,hF⟩ := coeffLabelMap_fractional g
  change (unitConn ℓ').D u (Mmap (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) g (a • unitOne ℓ)) =
    collisionSum (unitConn ℓ) g u (a • unitOne ℓ)
  rw [← coeffLabelMap_spec, unitConn_scalar]
  have hc := coeffPartial_collision_of_fraction φ (labelFun g) hφ (coeffLabelMap g) hF u b
  have hc' : coeffPartial ℓ' u (coeffLabelMap g a) =
      ∑ E ∈ (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
        (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u),
        coeffHX ℓ' u ^ (E.card-1) * coeffLabelMap g ((E.toList.map (coeffPartialOp (ℓ := ℓ))).prod a) := hc
  rw [hc']
  let t := (Finset.univ : Finset (Finset (Fin ℓ.generators.val.card))).filter
    (fun E => E.Nonempty ∧ ∀ i ∈ E, labelFun g i = u)
  let c (E : Finset (Fin ℓ.generators.val.card)) :=
    coeffHX ℓ' u ^ (E.card - 1) *
      coeffLabelMap g ((E.toList.map (coeffPartialOp (ℓ := ℓ))).prod a)
  change (∑ E ∈ t, c E) • unitOne ℓ' =
    ∑ E ∈ t, coeffHX ℓ' u ^ (E.card - 1) • Mmap _ g
      ((E.toList.map (unitConn ℓ).op).prod (a • unitOne ℓ))
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro E _
  rw [unitConn_product, ← coeffLabelMap_spec]
  exact mul_smul _ _ _

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.4), p. 61. The unit connections satisfy
the collision formula. -/
theorem unitConn_collision {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (v : Mlim (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ) :
    (unitConn ℓ').D u (Mmap (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) g v) =
      collisionSum (unitConn ℓ) g u v := by
  let M := (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R)))
  let F := ((unitConn ℓ').D u).comp (MmapAdd M g)
  let G := collisionHom (unitConn ℓ) g u
  refine (show F v = G v from limit_ext fun r => ?_).trans (collisionHom_apply (unitConn ℓ) g u v)
  obtain ⟨s, hs⟩ := limitContinuous_eq
    (limitContinuous_comp (MmapAdd_continuous (M := M) g) ((unitConn ℓ').continuous u))
    (collisionHom_continuous (unitConn ℓ) g u) r
  obtain ⟨b,hb⟩ := Index.res_surjective (⟨⟨ℓ,s⟩,⦋0⦌⟩ : Index R) (v.val s)
  let a : coeffA ℓ := ((labelPresentation ℓ).blocks 0).toHabiroEnvelope b
  let w : Mlim M ℓ := a • unitOne ℓ
  have hw : w.val s = v.val s := (unit_proj a s).trans hb
  obtain ⟨hf,hg⟩ := hs v w hw.symm
  have he : F w = G w := (unitConn_collision_fraction g u b).trans (collisionHom_apply (unitConn ℓ) g u w).symm
  exact hf.trans ((congrArg (fun z : Mlim M ℓ' => z.val r) he).trans hg.symm)

end TensorConnection

/-! ### The monoidal structure on systems -/

section SystemMonoidal

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The tensor product of systems: the tensor product
of the modules with the tensor connection of equation (I.2.2.3.8). -/
@[expose] def System.tensor (X Y : System R) : System R where
  M := X.M ⊗ Y.M
  cart := (tensor_closed (chartRings0 R)).prop_tensor _ _ X.cart Y.cart
  nab ℓ := tensorConn (TowerAt.of_finiteCartesian X.cart ℓ) (TowerAt.of_finiteCartesian Y.cart ℓ)
    (X.nab ℓ) (Y.nab ℓ)
  quasiNilpotent ℓ := tensorConn_quasiNilpotent _ _ _ _ (X.quasiNilpotent ℓ) (Y.quasiNilpotent ℓ)
  collision := tensorConn_collision X.cart Y.cart X.nab Y.nab X.collision Y.collision

variable (R) in
/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The unit system: the structure sheaf with the
Jackson connection. -/
@[expose] def System.unit : System R where
  M := 𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))
  cart := unit_cartesian (chartRings0 R)
  nab := unitConn
  quasiNilpotent := unitConn_quasiNilpotent
  collision := unitConn_collision

instance instFaithfulSystemForgetM : (System.forgetM (R := R)).Faithful where
  map_injective h := System.Hom.ext h

/-- An isomorphism of the underlying presheaves of modules that commutes with the connections is
an isomorphism of systems. -/
@[expose] def System.isoMk (X Y : System R) (e : X.M ≅ Y.M)
    (h : ∀ (ℓ : Label R) (i : Fin ℓ.generators.val.card) (v : Mlim X.M ℓ),
      MlimMap e.hom ℓ ((X.nab ℓ).D i v) = (Y.nab ℓ).D i (MlimMap e.hom ℓ v)) : X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun ℓ i w => by
    have h1 : MlimMap e.hom ℓ ((X.nab ℓ).D i (MlimMap e.inv ℓ w)) = (Y.nab ℓ).D i w := by
      rw [h, ← MlimMap_comp, e.inv_hom_id, MlimMap_id]
    have h2 := congrArg (MlimMap e.inv ℓ) h1
    rw [← MlimMap_comp, e.hom_inv_id, MlimMap_id] at h2
    exact h2.symm⟩
  hom_inv_id := System.Hom.ext e.hom_inv_id
  inv_hom_id := System.Hom.ext e.inv_hom_id

/-! The obligations that the structure morphisms of presheaves of modules commute with the
tensor connections. -/

section

private theorem system_tensor_D (X Y : System R) (i : Fin ℓ.generators.val.card)
    (v : Mlim X.M ℓ) (w : Mlim Y.M ℓ) :
    ((System.tensor X Y).nab ℓ).D i (mtmul v w) = mtmul ((X.nab ℓ).D i v) w +
      mtmul v ((Y.nab ℓ).D i w) + coeffHX ℓ i • mtmul ((X.nab ℓ).D i v) ((Y.nab ℓ).D i w) :=
  tensorConn_D (TowerAt.of_finiteCartesian X.cart ℓ) (TowerAt.of_finiteCartesian Y.cart ℓ)
    (X.nab ℓ) (Y.nab ℓ) i v w

end

theorem System.whiskerLeft_comm (X : System R) {Y Z : System R} (f : Y ⟶ Z) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X Y).M ℓ) :
    MlimMap (X.M ◁ f.hom) ℓ (((System.tensor X Y).nab ℓ).D i v) =
      ((System.tensor X Z).nab ℓ).D i (MlimMap (X.M ◁ f.hom) ℓ v) := by
  let F := (limHom (ℓ := ℓ) (X.M ◁ f.hom)).toAddMonoidHom.comp (((System.tensor X Y).nab ℓ).D i)
  let G := (((System.tensor X Z).nab ℓ).D i).comp (limHom (ℓ := ℓ) (X.M ◁ f.hom)).toAddMonoidHom
  apply limit_tensor_ext (TowerAt.of_finiteCartesian X.cart ℓ) (TowerAt.of_finiteCartesian Y.cart ℓ)
    (F := F) (G := G)
    (limitContinuous_comp ((System.tensor X Y).nab ℓ |>.continuous i) (limitContinuous_map _))
    (limitContinuous_comp (limitContinuous_map _) ((System.tensor X Z).nab ℓ |>.continuous i)) _ v
  intro x y
  change limHom (X.M ◁ f.hom) (((System.tensor X Y).nab ℓ).D i (mtmul x y)) =
    ((System.tensor X Z).nab ℓ).D i (limHom (X.M ◁ f.hom) (mtmul x y))
  have hc : limHom f.hom ((Y.nab ℓ).D i y) = (Z.nab ℓ).D i (limHom f.hom y) := f.comm ℓ i y
  simp only [system_tensor_D, map_add, map_smul, lim_whiskerLeft, hc]

theorem System.whiskerRight_comm {X Y : System R} (f : X ⟶ Y) (Z : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X Z).M ℓ) :
    MlimMap (f.hom ▷ Z.M) ℓ (((System.tensor X Z).nab ℓ).D i v) =
      ((System.tensor Y Z).nab ℓ).D i (MlimMap (f.hom ▷ Z.M) ℓ v) := by
  let F := (limHom (ℓ := ℓ) (f.hom ▷ Z.M)).toAddMonoidHom.comp (((System.tensor X Z).nab ℓ).D i)
  let G := (((System.tensor Y Z).nab ℓ).D i).comp (limHom (ℓ := ℓ) (f.hom ▷ Z.M)).toAddMonoidHom
  apply limit_tensor_ext (TowerAt.of_finiteCartesian X.cart ℓ) (TowerAt.of_finiteCartesian Z.cart ℓ)
    (F := F) (G := G)
    (limitContinuous_comp ((System.tensor X Z).nab ℓ |>.continuous i) (limitContinuous_map _))
    (limitContinuous_comp (limitContinuous_map _) ((System.tensor Y Z).nab ℓ |>.continuous i)) _ v
  intro x z
  change limHom (f.hom ▷ Z.M) (((System.tensor X Z).nab ℓ).D i (mtmul x z)) =
    ((System.tensor Y Z).nab ℓ).D i (limHom (f.hom ▷ Z.M) (mtmul x z))
  have hc : limHom f.hom ((X.nab ℓ).D i x) = (Y.nab ℓ).D i (limHom f.hom x) := f.comm ℓ i x
  simp only [system_tensor_D, map_add, map_smul, lim_whiskerRight, hc]

theorem System.associator_comm (X Y Z : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor (System.tensor X Y) Z).M ℓ) :
    MlimMap (α_ X.M Y.M Z.M).hom ℓ
        (((System.tensor (System.tensor X Y) Z).nab ℓ).D i v) =
      ((System.tensor X (System.tensor Y Z)).nab ℓ).D i (MlimMap (α_ X.M Y.M Z.M).hom ℓ v) := by
  let L := System.tensor (System.tensor X Y) Z
  let K := System.tensor X (System.tensor Y Z)
  let F := (limHom (ℓ := ℓ) (α_ X.M Y.M Z.M).hom).toAddMonoidHom.comp ((L.nab ℓ).D i)
  let G := ((K.nab ℓ).D i).comp (limHom (ℓ := ℓ) (α_ X.M Y.M Z.M).hom).toAddMonoidHom
  have hF : limitContinuous F := limitContinuous_comp (L.nab ℓ |>.continuous i) (limitContinuous_map _)
  have hG : limitContinuous G := limitContinuous_comp (limitContinuous_map _) (K.nab ℓ |>.continuous i)
  apply limit_tensor_ext (TowerAt.of_finiteCartesian (System.tensor X Y).cart ℓ)
    (TowerAt.of_finiteCartesian Z.cart ℓ) hF hG _ v
  intro xy z
  apply limit_tensor_ext (TowerAt.of_finiteCartesian X.cart ℓ) (TowerAt.of_finiteCartesian Y.cart ℓ)
    (F := F.comp (mtmulRight z)) (G := G.comp (mtmulRight z))
    (limitContinuous_comp (mtmulRight_continuous z) hF)
    (limitContinuous_comp (mtmulRight_continuous z) hG) _ xy
  intro x y
  change limHom (α_ X.M Y.M Z.M).hom
      (((System.tensor (System.tensor X Y) Z).nab ℓ).D i (mtmul (mtmul x y) z)) =
    ((System.tensor X (System.tensor Y Z)).nab ℓ).D i
      (limHom (α_ X.M Y.M Z.M).hom (mtmul (mtmul x y) z))
  erw [lim_associator, system_tensor_D (System.tensor X Y) Z i (mtmul x y) z,
    system_tensor_D X (System.tensor Y Z) i x (mtmul y z), system_tensor_D X Y i x y,
    system_tensor_D Y Z i y z]
  let dx := (X.nab ℓ).D i x
  let dy := (Y.nab ℓ).D i y
  let dz := (Z.nab ℓ).D i z
  let c := coeffHX ℓ i
  change limHom (α_ X.M Y.M Z.M).hom
    (mtmul (mtmul dx y + mtmul x dy + c • mtmul dx dy) z + mtmul (mtmul x y) dz +
      c • mtmul (mtmul dx y + mtmul x dy + c • mtmul dx dy) dz) =
    mtmul dx (mtmul y z) + mtmul x (mtmul dy z + mtmul y dz + c • mtmul dy dz) +
      c • mtmul dx (mtmul dy z + mtmul y dz + c • mtmul dy dz)
  simp only [mtmul_add_left, mtmul_add_right, mtmul_smul_left, mtmul_smul_right,
    map_add, map_smul, smul_add, lim_associator]
  abel

theorem System.leftUnitor_comm (X : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor (System.unit R) X).M ℓ) :
    MlimMap (λ_ X.M).hom ℓ (((System.tensor (System.unit R) X).nab ℓ).D i v) =
      (X.nab ℓ).D i (MlimMap (λ_ X.M).hom ℓ v) := by
  obtain ⟨w,rfl⟩ := lim_leftUnitor_surj v
  change limHom (λ_ X.M).hom (((System.tensor (System.unit R) X).nab ℓ).D i (mtmul (unitOne ℓ) w)) =
    (X.nab ℓ).D i (limHom (λ_ X.M).hom (mtmul (unitOne ℓ) w))
  have h : ((System.unit R).nab ℓ).D i (unitOne ℓ) = 0 := unitConn_D ℓ i
  rw [system_tensor_D (System.unit R) X i (unitOne ℓ) w]
  simp only [h, mtmul_zero_left, smul_zero, zero_add, add_zero]
  exact (lim_leftUnitor (M := X.M) ((X.nab ℓ).D i w)).trans
    (congrArg ((X.nab ℓ).D i) (lim_leftUnitor (M := X.M) w).symm)

theorem System.rightUnitor_comm (X : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X (System.unit R)).M ℓ) :
    MlimMap (ρ_ X.M).hom ℓ (((System.tensor X (System.unit R)).nab ℓ).D i v) =
      (X.nab ℓ).D i (MlimMap (ρ_ X.M).hom ℓ v) := by
  obtain ⟨w,rfl⟩ := lim_rightUnitor_surj v
  change limHom (ρ_ X.M).hom (((System.tensor X (System.unit R)).nab ℓ).D i (mtmul w (unitOne ℓ))) =
    (X.nab ℓ).D i (limHom (ρ_ X.M).hom (mtmul w (unitOne ℓ)))
  have h : ((System.unit R).nab ℓ).D i (unitOne ℓ) = 0 := unitConn_D ℓ i
  rw [system_tensor_D X (System.unit R) i w (unitOne ℓ)]
  simp only [h, mtmul_zero_right, smul_zero, add_zero]
  exact (lim_rightUnitor (M := X.M) ((X.nab ℓ).D i w)).trans
    (congrArg ((X.nab ℓ).D i) (lim_rightUnitor (M := X.M) w).symm)

theorem System.braiding_comm (X Y : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X Y).M ℓ) :
    MlimMap (β_ X.M Y.M).hom ℓ (((System.tensor X Y).nab ℓ).D i v) =
      ((System.tensor Y X).nab ℓ).D i (MlimMap (β_ X.M Y.M).hom ℓ v) := by
  let F := (limHom (ℓ := ℓ) (β_ X.M Y.M).hom).toAddMonoidHom.comp (((System.tensor X Y).nab ℓ).D i)
  let G := (((System.tensor Y X).nab ℓ).D i).comp (limHom (ℓ := ℓ) (β_ X.M Y.M).hom).toAddMonoidHom
  apply limit_tensor_ext (TowerAt.of_finiteCartesian X.cart ℓ) (TowerAt.of_finiteCartesian Y.cart ℓ)
    (F := F) (G := G)
    (limitContinuous_comp ((System.tensor X Y).nab ℓ |>.continuous i) (limitContinuous_map _))
    (limitContinuous_comp (limitContinuous_map _) ((System.tensor Y X).nab ℓ |>.continuous i)) _ v
  intro x y
  change limHom (β_ X.M Y.M).hom (((System.tensor X Y).nab ℓ).D i (mtmul x y)) =
    ((System.tensor Y X).nab ℓ).D i (limHom (β_ X.M Y.M).hom (mtmul x y))
  simp only [system_tensor_D, map_add, map_smul, lim_braiding]
  rw [add_comm (mtmul y _) (mtmul _ x)]

instance instMonoidalCategoryStructSystem : MonoidalCategoryStruct (System R) where
  tensorObj := System.tensor
  whiskerLeft X _ _ f := ⟨X.M ◁ f.hom, System.whiskerLeft_comm X f⟩
  whiskerRight f Z := ⟨f.hom ▷ Z.M, System.whiskerRight_comm f Z⟩
  tensorUnit := System.unit R
  associator X Y Z := System.isoMk _ _ (α_ X.M Y.M Z.M) (System.associator_comm X Y Z)
  leftUnitor X := System.isoMk _ _ (λ_ X.M) (System.leftUnitor_comm X)
  rightUnitor X := System.isoMk _ _ (ρ_ X.M) (System.rightUnitor_comm X)

/-- The inducing data of `System.forgetM`: the underlying presheaf of a tensor product of
systems is the tensor product of the underlying presheaves, on the nose. -/
@[expose] def System.forgetMData : Monoidal.InducingFunctorData (System.forgetM (R := R)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  whiskerRight_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  tensorHom_eq := by
    intros
    erw [Category.id_comp, Category.comp_id]
    exact (tensorHom_def (C := PresheafOfModulesOfCommRing.{0} (chartRings0 R)) _ _).symm
  associator_eq := by
    intros; dsimp [System.forgetM, MonoidalCategoryStruct.tensorObj, System.tensor]
    simp
    erw [Category.id_comp, Category.comp_id]; rfl
  leftUnitor_eq := by
    intros
    dsimp [System.forgetM, MonoidalCategoryStruct.tensorObj, System.tensor,
      MonoidalCategoryStruct.tensorUnit, System.unit]
    simp
    erw [Category.id_comp]; rfl
  rightUnitor_eq := by
    intros
    dsimp [System.forgetM, MonoidalCategoryStruct.tensorObj, System.tensor,
      MonoidalCategoryStruct.tensorUnit, System.unit]
    simp
    erw [Category.id_comp]; rfl

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The monoidal structure on systems, induced by the
faithful forgetful functor to presheaves of modules. -/
instance instMonoidalCategorySystem : MonoidalCategory (System R) :=
  Monoidal.induced System.forgetM System.forgetMData

instance instMonoidalSystemForgetM : (System.forgetM (R := R)).Monoidal :=
  Monoidal.fromInducedMonoidal _ System.forgetMData

instance instBraidedCategorySystem : BraidedCategory (System R) :=
  BraidedCategory.ofFaithful System.forgetM
    (fun X Y => System.isoMk _ _ (β_ X.M Y.M) (System.braiding_comm X Y))
    (fun X Y => (Category.id_comp _).trans (Category.comp_id _).symm)

instance instBraidedSystemForgetM : (System.forgetM (R := R)).Braided where
  braided X Y := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. Systems form a symmetric monoidal category. -/
instance instSymmetricCategorySystem : SymmetricCategory (System R) :=
  SymmetricCategory.ofFaithful System.forgetM

end SystemMonoidal

/-! ### The monoidal structure on stratified modules with connections -/

section ConnPairMonoidal

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.5), p. 61. The Taylor formula for the
tensor product of stratified modules with connections: the tensor stratification `ε_M ⊗ ε_N`
satisfies `ε₀₁(1 ⊗ v) = ∑_ν N_ν(X, Y) D^ν(v)/b_ν` for the tensor connection. -/
theorem ConnPair.tensor_taylor (P Q : ConnPair R) (ℓ : Label R) (r : ℕ+)
    (v : Mlim (Stratified.tensor P.X Q.X).M ℓ) :
    ∃ w : Exps ℓ.generators.val.card → Mlim (Stratified.tensor P.X Q.X).M ℓ,
      (∀ ν, coeffScalar ℓ ν.b • w ν = (tensorConn (TowerAt.of_finiteCartesian P.X.cart ℓ)
        (TowerAt.of_finiteCartesian Q.X.cart ℓ) (P.nab ℓ) (Q.nab ℓ)).pow ν v) ∧
      (((Stratified.tensor P.X Q.X).strat ⟨ℓ, r⟩).ε.hom).hom
        (pullUnitOne (Stratified.tensor P.X Q.X).M ℓ r (v.1 r)) = seriesAt ℓ w r := by
  let hM := TowerAt.of_finiteCartesian P.X.cart ℓ
  let hN := TowerAt.of_finiteCartesian Q.X.cart ℓ
  let E := LocalEdge.ofStratified P.X ℓ
  let F := LocalEdge.ofStratified Q.X ℓ
  have hE : E.Differential hM (P.nab ℓ) :=
    E.differential_of_series hM _ (P.quasiNilpotent ℓ) (fun v r => P.taylor ℓ r v)
  have hF : F.Differential hN (Q.nab ℓ) :=
    F.differential_of_series hN _ (Q.quasiNilpotent ℓ) (fun v r => Q.taylor ℓ r v)
  obtain ⟨w, _, hw, he⟩ := (E.tensor F).coefficients (hM.tensor hN) _
    (tensorLocalEdge_differential hM hN _ _ E F hE hF) v
  exact ⟨w, hw, he r⟩

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The tensor product of stratified modules with
connections: `Stratified.tensor` with the tensor connection. -/
@[expose] def ConnPair.tensor (P Q : ConnPair R) : ConnPair R where
  X := Stratified.tensor P.X Q.X
  nab ℓ := tensorConn (TowerAt.of_finiteCartesian P.X.cart ℓ)
    (TowerAt.of_finiteCartesian Q.X.cart ℓ) (P.nab ℓ) (Q.nab ℓ)
  quasiNilpotent ℓ := tensorConn_quasiNilpotent _ _ _ _ (P.quasiNilpotent ℓ) (Q.quasiNilpotent ℓ)
  collision := tensorConn_collision P.X.cart Q.X.cart P.nab Q.nab P.collision Q.collision
  taylor := ConnPair.tensor_taylor P Q

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.5), p. 61. The Taylor formula for the
unit: the stratification is the identity and `D_i(1) = 0`. -/
theorem ConnPair.unit_taylor (ℓ : Label R) (r : ℕ+) (v : Mlim (Stratified.unit R).M ℓ) :
    ∃ w : Exps ℓ.generators.val.card → Mlim (Stratified.unit R).M ℓ,
      (∀ ν, coeffScalar ℓ ν.b • w ν = (unitConn ℓ).pow ν v) ∧
      (((Stratified.unit R).strat ⟨ℓ, r⟩).ε.hom).hom
        (pullUnitOne (Stratified.unit R).M ℓ r (v.1 r)) = seriesAt ℓ w r := by
  obtain ⟨w, _, hw, he⟩ := (LocalEdge.ofStratified (Stratified.unit R) ℓ).coefficients
    (TowerAt.unit ℓ) (unitConn ℓ) (unitLocalEdge_differential ℓ) v
  exact ⟨w, hw, he r⟩

variable (R) in
/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The unit stratified module with connection. -/
@[expose] def ConnPair.unit : ConnPair R where
  X := Stratified.unit R
  nab := unitConn
  quasiNilpotent := unitConn_quasiNilpotent
  collision := unitConn_collision
  taylor := ConnPair.unit_taylor

instance instFaithfulConnPairToStratified : (ConnPair.toStratified R).Faithful where
  map_injective h := ConnPair.Hom.ext h

/-- An isomorphism of the underlying stratified modules that commutes with the connections is an
isomorphism of stratified modules with connections. -/
@[expose] def ConnPair.isoMk (P Q : ConnPair R) (e : P.X ≅ Q.X)
    (h : ∀ (ℓ : Label R) (i : Fin ℓ.generators.val.card) (v : Mlim P.X.M ℓ),
      MlimMap e.hom.hom ℓ ((P.nab ℓ).D i v) = (Q.nab ℓ).D i (MlimMap e.hom.hom ℓ v)) : P ≅ Q where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun ℓ i w => by
    have h1 : MlimMap e.hom.hom ℓ ((P.nab ℓ).D i (MlimMap e.inv.hom ℓ w)) = (Q.nab ℓ).D i w := by
      rw [h, ← MlimMap_comp, ← Stratified.comp_hom, e.inv_hom_id, Stratified.id_hom, MlimMap_id]
    have h2 := congrArg (MlimMap e.inv.hom ℓ) h1
    rw [← MlimMap_comp, ← Stratified.comp_hom, e.hom_inv_id, Stratified.id_hom, MlimMap_id] at h2
    exact h2.symm⟩
  hom_inv_id := ConnPair.Hom.ext e.hom_inv_id
  inv_hom_id := ConnPair.Hom.ext e.inv_hom_id

theorem ConnPair.whiskerLeft_comm (P : ConnPair R) {Q Q' : ConnPair R} (f : Q ⟶ Q') (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor P Q).X.M ℓ) :
    MlimMap (P.X ◁ f.hom).hom ℓ (((ConnPair.tensor P Q).nab ℓ).D i v) =
      ((ConnPair.tensor P Q').nab ℓ).D i (MlimMap (P.X ◁ f.hom).hom ℓ v) := by
  exact System.whiskerLeft_comm ((ConnPair.toSystem R).obj P) ((ConnPair.toSystem R).map f) ℓ i v

theorem ConnPair.whiskerRight_comm {P P' : ConnPair R} (f : P ⟶ P') (Q : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor P Q).X.M ℓ) :
    MlimMap (f.hom ▷ Q.X).hom ℓ (((ConnPair.tensor P Q).nab ℓ).D i v) =
      ((ConnPair.tensor P' Q).nab ℓ).D i (MlimMap (f.hom ▷ Q.X).hom ℓ v) := by
  exact System.whiskerRight_comm ((ConnPair.toSystem R).map f) ((ConnPair.toSystem R).obj Q) ℓ i v

theorem ConnPair.associator_comm (P Q T : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor (ConnPair.tensor P Q) T).X.M ℓ) :
    MlimMap (α_ P.X Q.X T.X).hom.hom ℓ
        (((ConnPair.tensor (ConnPair.tensor P Q) T).nab ℓ).D i v) =
      ((ConnPair.tensor P (ConnPair.tensor Q T)).nab ℓ).D i
        (MlimMap (α_ P.X Q.X T.X).hom.hom ℓ v) := by
  exact System.associator_comm ((ConnPair.toSystem R).obj P) ((ConnPair.toSystem R).obj Q)
    ((ConnPair.toSystem R).obj T) ℓ i v

theorem ConnPair.leftUnitor_comm (P : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor (ConnPair.unit R) P).X.M ℓ) :
    MlimMap (λ_ P.X).hom.hom ℓ (((ConnPair.tensor (ConnPair.unit R) P).nab ℓ).D i v) =
      (P.nab ℓ).D i (MlimMap (λ_ P.X).hom.hom ℓ v) := by
  exact System.leftUnitor_comm ((ConnPair.toSystem R).obj P) ℓ i v

theorem ConnPair.rightUnitor_comm (P : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor P (ConnPair.unit R)).X.M ℓ) :
    MlimMap (ρ_ P.X).hom.hom ℓ (((ConnPair.tensor P (ConnPair.unit R)).nab ℓ).D i v) =
      (P.nab ℓ).D i (MlimMap (ρ_ P.X).hom.hom ℓ v) := by
  exact System.rightUnitor_comm ((ConnPair.toSystem R).obj P) ℓ i v

theorem ConnPair.braiding_comm (P Q : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor P Q).X.M ℓ) :
    MlimMap (β_ P.X Q.X).hom.hom ℓ (((ConnPair.tensor P Q).nab ℓ).D i v) =
      ((ConnPair.tensor Q P).nab ℓ).D i (MlimMap (β_ P.X Q.X).hom.hom ℓ v) := by
  exact System.braiding_comm ((ConnPair.toSystem R).obj P) ((ConnPair.toSystem R).obj Q) ℓ i v

instance instMonoidalCategoryStructConnPair : MonoidalCategoryStruct (ConnPair R) where
  tensorObj := ConnPair.tensor
  whiskerLeft P _ _ f := ⟨P.X ◁ f.hom, ConnPair.whiskerLeft_comm P f⟩
  whiskerRight f Q := ⟨f.hom ▷ Q.X, ConnPair.whiskerRight_comm f Q⟩
  tensorUnit := ConnPair.unit R
  associator P Q T := ConnPair.isoMk _ _ (α_ P.X Q.X T.X) (ConnPair.associator_comm P Q T)
  leftUnitor P := ConnPair.isoMk _ _ (λ_ P.X) (ConnPair.leftUnitor_comm P)
  rightUnitor P := ConnPair.isoMk _ _ (ρ_ P.X) (ConnPair.rightUnitor_comm P)

/-- The inducing data of `ConnPair.toStratified`: the underlying stratified module of a tensor
product is the tensor product of the underlying stratified modules, on the nose. -/
@[expose] def ConnPair.toStratifiedData :
    Monoidal.InducingFunctorData (ConnPair.toStratified R) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  whiskerRight_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  tensorHom_eq := by
    intros
    erw [Category.id_comp, Category.comp_id]
    exact (tensorHom_def (C := Stratified R) _ _).symm
  associator_eq := by
    intros; dsimp [ConnPair.toStratified, MonoidalCategoryStruct.tensorObj, ConnPair.tensor]
    simp
    erw [Category.id_comp, Category.comp_id]; rfl
  leftUnitor_eq := by
    intros
    dsimp [ConnPair.toStratified, MonoidalCategoryStruct.tensorObj, ConnPair.tensor,
      MonoidalCategoryStruct.tensorUnit, ConnPair.unit]
    simp
    erw [Category.id_comp]; rfl
  rightUnitor_eq := by
    intros
    dsimp [ConnPair.toStratified, MonoidalCategoryStruct.tensorObj, ConnPair.tensor,
      MonoidalCategoryStruct.tensorUnit, ConnPair.unit]
    simp
    erw [Category.id_comp]; rfl

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. The monoidal structure on stratified modules with
connections, induced by the faithful forgetful functor to stratified modules. -/
instance instMonoidalCategoryConnPair : MonoidalCategory (ConnPair R) :=
  Monoidal.induced (ConnPair.toStratified R) ConnPair.toStratifiedData

instance instMonoidalConnPairToStratified : (ConnPair.toStratified R).Monoidal :=
  Monoidal.fromInducedMonoidal _ ConnPair.toStratifiedData

instance instBraidedCategoryConnPair : BraidedCategory (ConnPair R) :=
  BraidedCategory.ofFaithful (ConnPair.toStratified R)
    (fun P Q => ConnPair.isoMk _ _ (β_ P.X Q.X) (ConnPair.braiding_comm P Q))
    (fun P Q => (Category.id_comp _).trans (Category.comp_id _).symm)

instance instBraidedConnPairToStratified : (ConnPair.toStratified R).Braided where
  braided P Q := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Paper: Complete Theorem I.2.2.3.3, p. 61. Stratified modules with connections form a
symmetric monoidal category. -/
instance instSymmetricCategoryConnPair : SymmetricCategory (ConnPair R) :=
  SymmetricCategory.ofFaithful (ConnPair.toStratified R)

/-- The comparison data making `ConnPair.toSystem` strong monoidal: the underlying system of a
tensor product is the tensor product of the underlying systems, on the nose. -/
@[expose] def ConnPair.toSystemCore : (ConnPair.toSystem R).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left := by
    intros; apply System.Hom.ext
    erw [Category.id_comp, Category.comp_id]; rfl
  μIso_hom_natural_right := by
    intros; apply System.Hom.ext
    erw [Category.id_comp, Category.comp_id]; rfl
  associativity := by
    intros
    repeat erw [Iso.refl_hom]
    repeat (first | erw [id_whiskerRight] | erw [whiskerLeft_id] | erw [Category.id_comp] |
      erw [Category.comp_id])
    try (apply System.Hom.ext; rfl)
  left_unitality := by
    intros
    repeat erw [Iso.refl_hom]
    repeat (first | erw [id_whiskerRight] | erw [whiskerLeft_id] | erw [Category.id_comp] |
      erw [Category.comp_id])
    try (apply System.Hom.ext; rfl)
  right_unitality := by
    intros
    repeat erw [Iso.refl_hom]
    repeat (first | erw [id_whiskerRight] | erw [whiskerLeft_id] | erw [Category.id_comp] |
      erw [Category.comp_id])
    try (apply System.Hom.ext; rfl)

instance instMonoidalConnPairToSystem : (ConnPair.toSystem R).Monoidal :=
  (ConnPair.toSystemCore).toMonoidal

instance instBraidedConnPairToSystem : (ConnPair.toSystem R).Braided where
  braided P Q := by
    apply System.Hom.ext
    repeat (first | erw [Category.id_comp] | erw [Category.comp_id])
    try rfl

end ConnPairMonoidal

end Systems

end Masullo.Complete.Crystals
