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
  sorry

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
  sorry

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The connection of the tensor unit. -/
@[expose] def unitConn (ℓ : Label R) :
    QConnection (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ :=
  (exists_unitConnection ℓ).choose

theorem unitConn_D (ℓ : Label R) (i : Fin ℓ.generators.val.card) :
    (unitConn ℓ).D i (unitOne ℓ) = 0 :=
  (exists_unitConnection ℓ).choose_spec i

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The tensor product of `h`-factorially
quasi-nilpotent connections is `h`-factorially quasi-nilpotent. -/
theorem tensorConn_quasiNilpotent (hM : TowerAt M ℓ) (hN : TowerAt N ℓ)
    (nM : QConnection M ℓ) (nN : QConnection N ℓ) (qM : nM.IsFactorialQN)
    (qN : nN.IsFactorialQN) : (tensorConn hM hN nM nN).IsFactorialQN := by
  sorry

/-- Paper: Complete Theorem I.2.2.3.3, p. 62. The unit connection is `h`-factorially
quasi-nilpotent. -/
theorem unitConn_quasiNilpotent (ℓ : Label R) : (unitConn ℓ).IsFactorialQN := by
  sorry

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
  sorry

/-- Paper: Complete Theorem I.2.2.3.3, equation (I.2.2.3.4), p. 61. The unit connections satisfy
the collision formula. -/
theorem unitConn_collision {ℓ ℓ' : Label R} (g : ℓ ⟶ ℓ') (u : Fin ℓ'.generators.val.card)
    (v : Mlim (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) ℓ) :
    (unitConn ℓ').D u (Mmap (𝟙_ (PresheafOfModulesOfCommRing.{0} (chartRings0 R))) g v) =
      collisionSum (unitConn ℓ) g u v := by
  sorry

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

theorem System.whiskerLeft_comm (X : System R) {Y Z : System R} (f : Y ⟶ Z) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X Y).M ℓ) :
    MlimMap (X.M ◁ f.hom) ℓ (((System.tensor X Y).nab ℓ).D i v) =
      ((System.tensor X Z).nab ℓ).D i (MlimMap (X.M ◁ f.hom) ℓ v) := by
  sorry

theorem System.whiskerRight_comm {X Y : System R} (f : X ⟶ Y) (Z : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X Z).M ℓ) :
    MlimMap (f.hom ▷ Z.M) ℓ (((System.tensor X Z).nab ℓ).D i v) =
      ((System.tensor Y Z).nab ℓ).D i (MlimMap (f.hom ▷ Z.M) ℓ v) := by
  sorry

theorem System.associator_comm (X Y Z : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor (System.tensor X Y) Z).M ℓ) :
    MlimMap (α_ X.M Y.M Z.M).hom ℓ
        (((System.tensor (System.tensor X Y) Z).nab ℓ).D i v) =
      ((System.tensor X (System.tensor Y Z)).nab ℓ).D i (MlimMap (α_ X.M Y.M Z.M).hom ℓ v) := by
  sorry

theorem System.leftUnitor_comm (X : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor (System.unit R) X).M ℓ) :
    MlimMap (λ_ X.M).hom ℓ (((System.tensor (System.unit R) X).nab ℓ).D i v) =
      (X.nab ℓ).D i (MlimMap (λ_ X.M).hom ℓ v) := by
  sorry

theorem System.rightUnitor_comm (X : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X (System.unit R)).M ℓ) :
    MlimMap (ρ_ X.M).hom ℓ (((System.tensor X (System.unit R)).nab ℓ).D i v) =
      (X.nab ℓ).D i (MlimMap (ρ_ X.M).hom ℓ v) := by
  sorry

theorem System.braiding_comm (X Y : System R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (System.tensor X Y).M ℓ) :
    MlimMap (β_ X.M Y.M).hom ℓ (((System.tensor X Y).nab ℓ).D i v) =
      ((System.tensor Y X).nab ℓ).D i (MlimMap (β_ X.M Y.M).hom ℓ v) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem ConnPair.whiskerRight_comm {P P' : ConnPair R} (f : P ⟶ P') (Q : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor P Q).X.M ℓ) :
    MlimMap (f.hom ▷ Q.X).hom ℓ (((ConnPair.tensor P Q).nab ℓ).D i v) =
      ((ConnPair.tensor P' Q).nab ℓ).D i (MlimMap (f.hom ▷ Q.X).hom ℓ v) := by
  sorry

theorem ConnPair.associator_comm (P Q T : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor (ConnPair.tensor P Q) T).X.M ℓ) :
    MlimMap (α_ P.X Q.X T.X).hom.hom ℓ
        (((ConnPair.tensor (ConnPair.tensor P Q) T).nab ℓ).D i v) =
      ((ConnPair.tensor P (ConnPair.tensor Q T)).nab ℓ).D i
        (MlimMap (α_ P.X Q.X T.X).hom.hom ℓ v) := by
  sorry

theorem ConnPair.leftUnitor_comm (P : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor (ConnPair.unit R) P).X.M ℓ) :
    MlimMap (λ_ P.X).hom.hom ℓ (((ConnPair.tensor (ConnPair.unit R) P).nab ℓ).D i v) =
      (P.nab ℓ).D i (MlimMap (λ_ P.X).hom.hom ℓ v) := by
  sorry

theorem ConnPair.rightUnitor_comm (P : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor P (ConnPair.unit R)).X.M ℓ) :
    MlimMap (ρ_ P.X).hom.hom ℓ (((ConnPair.tensor P (ConnPair.unit R)).nab ℓ).D i v) =
      (P.nab ℓ).D i (MlimMap (ρ_ P.X).hom.hom ℓ v) := by
  sorry

theorem ConnPair.braiding_comm (P Q : ConnPair R) (ℓ : Label R)
    (i : Fin ℓ.generators.val.card) (v : Mlim (ConnPair.tensor P Q).X.M ℓ) :
    MlimMap (β_ P.X Q.X).hom.hom ℓ (((ConnPair.tensor P Q).nab ℓ).D i v) =
      ((ConnPair.tensor Q P).nab ℓ).D i (MlimMap (β_ P.X Q.X).hom.hom ℓ v) := by
  sorry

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
