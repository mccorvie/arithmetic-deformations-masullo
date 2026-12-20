module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.Charts
public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.OriginalChart_Imports

/-!
# The factorial charts over the original base

Paper: Complete Theorem II.3.7.1.4, p. 205 (setup), with Definitions II.1.2.1.1–2, p. 140,
Definition II.1.6.1.1, p. 155, and §II.2.1.1, p. 158. The cosimplicial diagram of h-factorial
completions `D^a_(U,V)` built from the uncompleted all-orders base `AllOrders.Prism`, its
normalization and the choice of fractions `F` or `F⁺`, on a base `A` that need not be complete.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSupplements

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open PrimeComparison TauCeti
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section ChartD

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {R : Type u} [CommRing R]
  [Algebra (A ⧸ G.I) R]

/-- Paper: Complete Equation (II.1.6.1.1), p. 155, with Definition II.1.5.1.1, p. 152. The h-factorial
completion `D^a_(U,V)` of the polynomial algebra on `a + 1` copies of the generators `V` of a smooth
`A₀`-algebra `R`, as a commutative `A`-algebra, for the normalized all-orders prism `N` and the
choice `c` of fractions `F` or `F⁺`. It is the limit of the tower `(Gᵣ)` of the uncompleted Adams
algebra, and `A` need not be complete. -/
@[expose] def chartD (N : AllOrders.Normalized G) (c : AllOrders.Choice)
    (V : AllOrders.Generators G R) (a : ℕ) : CommAlgCat.{u} A :=
  let T := (V.presentation a).system N c
  letI := FactorialLimit.limitAlgebra T A
  CommAlgCat.of A T.limit

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The map `D^a_(U,V) → D^b_(U',V')` induced by a
substitution of presentations, which preserves every ideal `Gᵣ`. -/
@[expose] def chartDMap (N : AllOrders.Normalized G) (c : AllOrders.Choice)
    {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
    {V : AllOrders.Generators G R} {V' : AllOrders.Generators G R'}
    {a b : ℕ} (s : AllOrders.Substitution (V.presentation a) (V'.presentation b)) :
    chartD N c V a →+* chartD N c V' b :=
  ((V.presentation a).system N c).map ((V'.presentation b).system N c)
    (s.map N c).toRingHom id monotone_id (fun n => s.weighted_le_comap N c (n+1))

/-- Paper: Complete Equation (II.1.6.1.1), p. 155 (helper). The definition of `chartD`. -/
theorem chartD_def (N : AllOrders.Normalized G) (c : AllOrders.Choice)
    (V : AllOrders.Generators G R) (a : ℕ) :
    chartD N c V a =
      (letI := FactorialLimit.limitAlgebra ((V.presentation a).system N c) A;
        CommAlgCat.of A ((V.presentation a).system N c).limit) := by
  rfl

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The map of `chartD` induced by a substitution as
a map of commutative `A`-algebras: the level-preserving map of the towers is `A`-linear. -/
@[expose] def chartDAlgMap (N : AllOrders.Normalized G) (c : AllOrders.Choice)
    {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
    {V : AllOrders.Generators G R} {V' : AllOrders.Generators G R'}
    {a b : ℕ} (s : AllOrders.Substitution (V.presentation a) (V'.presentation b)) :
    chartD N c V a →ₐ[A] chartD N c V' b :=
  { chartDMap N c s with
    commutes' := fun x =>
      (((V.presentation a).system N c).map_of ((V'.presentation b).system N c)
        (s.map N c).toRingHom id monotone_id (fun n => s.weighted_le_comap N c (n+1))
        (algebraMap A _ x)).trans
        (congrArg ((V'.presentation b).system N c).of ((s.map N c).commutes x)) }

/-- Paper: Complete Equation (II.1.6.1.1), p. 155 (helper). The ring map `chartDMap` is the
underlying map of `chartDAlgMap`. -/
theorem chartDMap_eq_algMap (N : AllOrders.Normalized G) (c : AllOrders.Choice)
    {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
    {V : AllOrders.Generators G R} {V' : AllOrders.Generators G R'}
    {a b : ℕ} (s : AllOrders.Substitution (V.presentation a) (V'.presentation b)) :
    chartDMap N c s = (chartDAlgMap N c s).toRingHom := by
  rfl

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. A substitution acts on a compatible family of
residues levelwise through the induced map of the quotients by the ideals `Gᵣ`. -/
theorem chartDMap_apply_val (N : AllOrders.Normalized G) (c : AllOrders.Choice)
    {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
    {V : AllOrders.Generators G R} {V' : AllOrders.Generators G R'}
    {a b : ℕ} (s : AllOrders.Substitution (V.presentation a) (V'.presentation b))
    (x : chartD N c V a) (n : ℕ) :
    (chartDMap N c s x).val n =
      Ideal.quotientMap _ (s.map N c).toRingHom
        (fun _ hx => s.weighted_le_comap N c (n + 1) hx) (x.val n) := by
  rfl

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The map of `chartD` induced by a substitution as
an arrow of commutative `A`-algebras. -/
@[expose] def chartDArrow (N : AllOrders.Normalized G) (c : AllOrders.Choice)
    {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R']
    {V : AllOrders.Generators G R} {V' : AllOrders.Generators G R'}
    {a b : ℕ} (s : AllOrders.Substitution (V.presentation a) (V'.presentation b)) :
    chartD N c V a ⟶ chartD N c V' b :=
  ConcreteCategory.ofHom (C := CommAlgCat A) (chartDAlgMap N c s)

end ChartD

section CsBridgeSubstitution
open AllOrders

variable {A : Type*} [CommRing A] {G : AllOrders.Prism A}
  {R R' R'' : Type*} [CommRing R] [CommRing R'] [CommRing R''] [Algebra (A ⧸ G.I) R]
  [Algebra (A ⧸ G.I) R'] [Algebra (A ⧸ G.I) R''] {σ σ' σ'' : Type*}
  {U : Presentation G R σ} {U' : Presentation G R' σ'} {U'' : Presentation G R'' σ''}
  (N : Normalized G) (c : AllOrders.Choice)

private theorem csBridge_map_id (s : Substitution U U) (h : ∀ x, s.hom x = x)
    (x : adams N σ c U.K) : s.map N c x = x := by
  have he : (s.loc N.denoms).toRingHom = RingHom.id _ := by
    refine IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) (RingHom.ext fun x => ?_)
    exact (s.loc_algebraMap N.denoms x).trans (congrArg _ (h x))
  exact Subtype.ext (RingHom.congr_fun he x.val)

private theorem csBridge_map_comp (s : Substitution U U') (t : Substitution U' U'')
    (w : Substitution U U'') (h : ∀ x, w.hom x = t.hom (s.hom x)) (x : adams N σ c U.K) :
    w.map N c x = t.map N c (s.map N c x) := by
  have he : (w.loc N.denoms).toRingHom =
      (t.loc N.denoms).toRingHom.comp (s.loc N.denoms).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) (RingHom.ext fun x => ?_)
    refine (w.loc_algebraMap N.denoms x).trans ?_
    refine (congrArg _ (h x)).trans ?_
    refine (t.loc_algebraMap N.denoms _).symm.trans ?_
    exact congrArg (t.loc N.denoms) (s.loc_algebraMap N.denoms x).symm
  exact Subtype.ext (RingHom.congr_fun he x.val)

end CsBridgeSubstitution

section CsBridgeChart
universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (c : AllOrders.Choice) {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
  [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R'] [Algebra (A ⧸ G.I) R'']
  {V : AllOrders.Generators G R} {V' : AllOrders.Generators G R'}
  {V'' : AllOrders.Generators G R''} {a b e : ℕ}

private theorem csBridge_chartDArrow_id
    (s : AllOrders.Substitution (V.presentation a) (V.presentation a)) (h : ∀ x, s.hom x = x) :
    chartDArrow N c s = 𝟙 _ := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun n => ?_)
  refine (chartDMap_apply_val N c s x n).trans ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  refine (Ideal.quotientMap_mk (H := fun _ hx => s.weighted_le_comap N c (n + 1) hx)).trans ?_
  exact (congrArg _ (csBridge_map_id N c s h y)).trans hy

private theorem csBridge_chartDArrow_comp
    (s : AllOrders.Substitution (V.presentation a) (V'.presentation b))
    (t : AllOrders.Substitution (V'.presentation b) (V''.presentation e))
    (w : AllOrders.Substitution (V.presentation a) (V''.presentation e))
    (h : ∀ x, w.hom x = t.hom (s.hom x)) :
    chartDArrow N c w = chartDArrow N c s ≫ chartDArrow N c t := by
  refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun n => ?_)
  refine (chartDMap_apply_val N c w x n).trans ?_
  refine Eq.trans ?_ (chartDMap_apply_val N c t (chartDMap N c s x) n).symm
  rw [chartDMap_apply_val N c s x n]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hy]
  refine (Ideal.quotientMap_mk (H := fun _ hx => w.weighted_le_comap N c (n + 1) hx)).trans ?_
  refine (congrArg _ (csBridge_map_comp N c s t w h y)).trans ?_
  refine (Ideal.quotientMap_mk (H := fun _ hx => t.weighted_le_comap N c (n + 1) hx)).symm.trans ?_
  exact congrArg _
    (Ideal.quotientMap_mk (H := fun _ hx => s.weighted_le_comap N c (n + 1) hx)).symm

end CsBridgeChart

section Charts

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The structure morphism `U → X → Spec(A₀)` of an
affine étale chart. -/
@[expose] def chartStruct (b : AffineCharts X) :
    ((chartOpen X).obj b).unop.left ⟶ Spec (CommRingCat.of (A ⧸ G.I)) :=
  ((chartOpen X).obj b).unop.hom ≫ f

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The coefficient map `A₀ → Γ(U)` of an affine étale
chart, through the structure morphism `U → X → Spec(A₀)`. -/
@[expose] def chartScalars (b : AffineCharts X) :
    CommRingCat.of (A ⧸ G.I) ⟶ (chartRing X).obj b :=
  (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ (chartStruct f b).appTop

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The `A₀ = A/I`-algebra structure on the ring
Γ(U) of an affine étale chart `U → X`. -/
@[expose, instance_reducible] def chartAlgebra (b : AffineCharts X) :
    Algebra (A ⧸ G.I) ((chartRing X).obj b) :=
  (chartScalars f b).hom.toAlgebra

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The scalars of `chartAlgebra` are `chartScalars`. -/
theorem chartAlgebra_algebraMap (b : AffineCharts X) :
    (letI := chartAlgebra f b; algebraMap (A ⧸ G.I) ((chartRing X).obj b)) =
      (chartScalars f b).hom := by
  rfl

/-- Paper: Complete Definition II.1.6.1.1, p. 155. An arrow of affine étale charts is a map over X,
so it is linear over A₀. -/
theorem chartMap_scalars {b b' : AffineCharts X} (g : b ⟶ b') :
    chartScalars f b ≫ (chartRing X).map g = chartScalars f b' := by
  let k := ((chartOpen X).map g).unop
  have h : k.left ≫ chartStruct f b = chartStruct f b' := by
    rw [chartStruct, chartStruct, ← Category.assoc]
    exact congrArg (· ≫ f) (CategoryTheory.Over.w k.hom)
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg ((Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).inv ≫ ·) ?_
  exact (Scheme.Hom.comp_appTop k.left (chartStruct f b)).symm.trans
    (congrArg Scheme.Hom.appTop h)

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The ring map of an arrow of charts as an
`A₀`-algebra map. -/
@[expose] def chartAlgHom {b b' : AffineCharts X} (g : b ⟶ b') :
    letI := chartAlgebra f b; letI := chartAlgebra f b'
    (chartRing X).obj b →ₐ[A ⧸ G.I] (chartRing X).obj b' :=
  letI := chartAlgebra f b
  letI := chartAlgebra f b'
  { toRingHom := ((chartRing X).map g).hom
    commutes' := fun x => congrArg (fun h => h.hom x) (chartMap_scalars f g) }

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup), with Definition II.1.6.1.1, p. 155. A pair
`(U,V)` of an affine scheme `U` étale over `X` and a finite set `V` of functions generating Γ(U) as
an algebra over A₀ = A/I, with Γ(U) smooth over A₀ as in `AllOrders.Generators`. Here `A` and the
prism `G` are those of the original, uncompleted base. -/
structure OEtaleChart (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) where
  base : AffineCharts X
  V : Finset ((chartRing X).obj base)
  adjoin : letI := chartAlgebra f base;
    Algebra.adjoin (A ⧸ G.I) (↑V : Set ((chartRing X).obj base)) = ⊤
  smooth : letI := chartAlgebra f base; Algebra.Smooth (A ⧸ G.I) ((chartRing X).obj base)

namespace OEtaleChart
variable {f}

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The generating set of a chart as `AllOrders`
generators of the `A₀`-algebra Γ(U). -/
@[expose] def generators (C : OEtaleChart G f) :
    letI := chartAlgebra f C.base; AllOrders.Generators G ((chartRing X).obj C.base) :=
  letI := chartAlgebra f C.base
  { elems := C.V, adjoin := C.adjoin, smooth := C.smooth }

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). An arrow of labelled charts is a map of
rings over X which takes generators into generators. -/
@[ext] structure Hom (C D : OEtaleChart G f) where
  base : C.base ⟶ D.base
  members : ∀ v ∈ C.V, (chartRing X).map base v ∈ D.V

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Labelled étale charts over the original base
form a small category. -/
instance instCategoryOEtaleChart : SmallCategory (OEtaleChart G f) where
  Hom := Hom
  id C := ⟨𝟙 _, fun v hv => by rw [CategoryTheory.Functor.map_id]; exact hv⟩
  comp g h := ⟨g.base ≫ h.base, fun v hv => by
    rw [CategoryTheory.Functor.map_comp]; exact h.members _ (g.members v hv)⟩
  id_comp g := Hom.ext (Category.id_comp _)
  comp_id g := Hom.ext (Category.comp_id _)
  assoc g h k := Hom.ext (Category.assoc _ _ _)

variable (G f) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Forget the finite set of generators of a
chart. -/
@[expose] def forgetGenerators : OEtaleChart G f ⥤ AffineCharts X where
  obj := base
  map := Hom.base

variable (N : AllOrders.Normalized G) (c : AllOrders.Choice)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The completion `D^a_(U,V)` of the chart `(U,V)`
in simplicial degree `a`, over the original base. -/
@[expose] def D (C : OEtaleChart G f) (a : ℕ) : CommAlgCat.{u} A :=
  letI := chartAlgebra f C.base
  chartD N c C.generators a

variable {C D' : OEtaleChart G f} {a b : SimplexCategory}

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The substitution `T_(j,v) ↦ T_(θ(j),g(v))` of
presentations for an arrow `g` of charts and a map `θ` of simplices. -/
@[expose] def substitution (g : C ⟶ D') (θ : a ⟶ b) :
    letI := chartAlgebra f C.base; letI := chartAlgebra f D'.base
    AllOrders.Substitution (C.generators.presentation a.len) (D'.generators.presentation b.len) :=
  letI := chartAlgebra f C.base
  letI := chartAlgebra f D'.base
  AllOrders.Substitution.rename (chartAlgHom f g.base)
    (fun i => (θ.toOrderHom i.1, ⟨(chartRing X).map g.base i.2.val, g.members _ i.2.property⟩))
    (fun _ => rfl)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The induced map `D^a_(U,V) → D^b_(U',V')` of
factorial completions, as a map of commutative `A`-algebras. -/
@[expose] def factorialArrow (g : C ⟶ D') (θ : a ⟶ b) : D N c C a.len ⟶ D N c D' b.len :=
  letI := chartAlgebra f C.base
  letI := chartAlgebra f D'.base
  chartDArrow N c (substitution g θ)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Identity substitutions act as the
identity. -/
theorem factorialArrow_id (C : OEtaleChart G f) (a : SimplexCategory) :
    factorialArrow N c (𝟙 C) (𝟙 a) = 𝟙 _ := by
  let := chartAlgebra f C.base
  refine csBridge_chartDArrow_id N c (V := C.generators) _ fun x => ?_
  refine (congrArg (fun e => MvPolynomial.rename e x) (funext fun i => ?_)).trans
    (MvPolynomial.rename_id_apply x)
  refine Prod.ext rfl (Subtype.ext ?_)
  exact congrArg (fun h => h.hom i.2.val) (CategoryTheory.Functor.map_id (chartRing X) C.base)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Successive substitutions compose. -/
theorem factorialArrow_comp {C' : OEtaleChart G f} {e : SimplexCategory} (g : C ⟶ D')
    (h : D' ⟶ C') (θ : a ⟶ b) (η : b ⟶ e) :
    factorialArrow N c (g ≫ h) (θ ≫ η) = factorialArrow N c g θ ≫ factorialArrow N c h η := by
  let := chartAlgebra f C.base
  let := chartAlgebra f D'.base
  let := chartAlgebra f C'.base
  refine csBridge_chartDArrow_comp N c (V := C.generators) (V' := D'.generators)
    (V'' := C'.generators) _ _ _ fun x => ?_
  refine (congrArg (fun e => MvPolynomial.rename e x) (funext fun i => ?_)).trans
    (MvPolynomial.rename_rename _ _ x).symm
  refine Prod.ext rfl (Subtype.ext ?_)
  exact congrArg (fun k => k.hom i.2.val)
    (CategoryTheory.Functor.map_comp (chartRing X) g.base h.base)

variable (f) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The cosimplicial diagram `a ↦ ((U,V) ↦
D^a_(U,V))` of commutative `A`-algebras on labelled étale charts, built from the original,
uncompleted base `A` with the choice `c` of fractions. -/
@[expose] def factorialDiagram : SimplexCategory ⥤ OEtaleChart G f ⥤ CommAlgCat.{u} A where
  obj a :=
    { obj := fun C => D N c C a.len
      map := fun g => factorialArrow N c g (𝟙 a)
      map_id := fun C => factorialArrow_id N c C a
      map_comp := fun g h => by
        have := factorialArrow_comp N c g h (𝟙 a) (𝟙 a)
        rwa [Category.comp_id] at this }
  map θ :=
    { app := fun C => factorialArrow N c (𝟙 C) θ
      naturality := fun C D g => by
        have h₁ := factorialArrow_comp N c g (𝟙 D) (𝟙 _) θ
        have h₂ := factorialArrow_comp N c (𝟙 C) g θ (𝟙 _)
        rw [Category.comp_id, Category.id_comp] at h₁ h₂
        exact h₁.symm.trans h₂ }
  map_id a := by
    ext C : 2
    exact factorialArrow_id N c C a
  map_comp θ η := by
    ext C : 2
    have := factorialArrow_comp N c (𝟙 C) (𝟙 C) θ η
    rwa [Category.comp_id] at this

end OEtaleChart

end Charts

section Sections

universe u
variable (A : Type u) [CommRing A] {X : Scheme.{u}} {L : Type u} [SmallCategory L]
  (π : L ⥤ AffineCharts X)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restrict a sheaf of A-modules on the small
étale site of X to the labelled affine charts `L`, which map to affine charts by `π`. -/
@[expose] def restrictToChartsOf :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} A) ⥤ (L ⥤ ModuleCat.{u} A) :=
  sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (π ⋙ chartOpen X)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The affine presheaf `U ↦ colim_V K(U,V)`:
the left Kan extension along `π`, rewritten on the affine étale site. -/
@[expose] def labelColimitOf :
    (L ⥤ ModuleCat.{u} A) ⥤ (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A) :=
  π.lan ⋙ (Functor.whiskeringLeft _ _ _).obj (equivSmallModel.{u} (X.AffineEtaleᵒᵖ)).functor

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The étale sheaf on X associated to `U ↦
colim_V K(U,V)`, sheafified on the affine étale site and transported to the small étale site. -/
@[expose] def associatedSheafOf :
    (L ⥤ ModuleCat.{u} A) ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} A) :=
  labelColimitOf A π ⋙ presheafToSheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} A) ⋙
    (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)).functor

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The associated sheaf is left adjoint to
restriction to labelled charts. -/
@[expose] def associatedSheafAdjunctionOf : associatedSheafOf A π ⊣ restrictToChartsOf A π :=
  (((π).lanAdjunction (ModuleCat.{u} A)).comp
    ((equivSmallModel.{u} (X.AffineEtaleᵒᵖ)).symm.congrLeft
      (E := ModuleCat.{u} A)).toAdjunction).comp
    ((sheafificationAdjunction (Scheme.AffineEtale.topology X) (ModuleCat.{u} A)).comp
      (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} A)).toAdjunction)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The associated sheaf functor preserves zero
maps, as a left adjoint. -/
instance instAdditiveAssociatedSheafOf : (associatedSheafOf A π).PreservesZeroMorphisms :=
  haveI := (associatedSheafAdjunctionOf A π).isLeftAdjoint
  inferInstance

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). Restriction to charts preserves zero maps,
as a right adjoint. -/
instance instAdditiveRestrictToChartsOf : (restrictToChartsOf A π).PreservesZeroMorphisms :=
  haveI := (associatedSheafAdjunctionOf A π).isRightAdjoint
  inferInstance

variable {A π}
variable (K : CochainComplex (L ⥤ ModuleCat.{u} A) ℕ)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The bounded below complex of étale sheaves
associated to a complex of diagrams on the labelled charts. -/
@[expose] def etaleComplexOf : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) ℕ :=
  ((associatedSheafOf A π).mapHomologicalComplex _).obj K

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). A chosen injective resolution of the complex
of étale sheaves attached to `K`. -/
@[expose] def etaleResolutionOf :
    CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) ℕ :=
  (sheafResolution_exists (etaleComplexOf (π := π) K)).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The quasi-isomorphism from the étale complex
to its injective resolution. -/
@[expose] def etaleResolutionMapOf : etaleComplexOf (π := π) K ⟶ etaleResolutionOf (π := π) K :=
  (sheafResolution_exists (etaleComplexOf (π := π) K)).choose_spec.choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The cohomology `RΓ(Y_ét, 𝒦)` as a functor
of Y étale over X, computed on the injective resolution. Deviation: the complexes are bounded below,
and the small étale site of X replaces the big site. -/
@[expose] def etaleSectionsOf : X.Etaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  toDerived (((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} A)).mapHomologicalComplex _).obj
    (etaleResolutionOf (π := π) K))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). On each chart the complex `K(U,V)` maps to
the sections over U of the associated complex of sheaves. -/
@[expose] def etaleUnitMapOf : K ⟶
    ((restrictToChartsOf A π).mapHomologicalComplex _).obj (etaleComplexOf (π := π) K) where
  f n := (associatedSheafAdjunctionOf A π).unit.app (K.X n)
  comm' n m _ := ((associatedSheafAdjunctionOf A π).unit.naturality (K.d n m)).symm

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The map `K(U,V) → RΓ(U_ét, 𝒦)`, natural in
the labelled chart. -/
@[expose] def etaleChartMapOf : toDerived K ⟶ (π ⋙ chartOpen X) ⋙ etaleSectionsOf (π := π) K :=
  toDerivedMap (L := ((restrictToChartsOf A π).mapHomologicalComplex _).obj
      (etaleResolutionOf (π := π) K))
    (etaleUnitMapOf (π := π) K ≫
      ((restrictToChartsOf A π).mapHomologicalComplex _).map (etaleResolutionMapOf (π := π) K))

end Sections

section CsBridgeReflection

private theorem csBridge_unique {C D : Type*} [Category* C] [Category* D] {H S T : C ⥤ D}
    (η : H ⟶ S) (θ : H ⟶ T) (P : D → Prop) (hS : ∀ X, P (S.obj X)) (hT : ∀ X, P (T.obj X))
    (hη : ∀ X E, P E → Function.Bijective fun g : S.obj X ⟶ E => η.app X ≫ g)
    (hθ : ∀ X E, P E → Function.Bijective fun g : T.obj X ⟶ E => θ.app X ≫ g) :
    ∃ e : S ≅ T, ∀ X, η.app X ≫ e.hom.app X = θ.app X := by
  choose f h₁ using fun X => (hη X (T.obj X) (hT X)).surjective (θ.app X)
  choose g h₂ using fun X => (hθ X (S.obj X) (hS X)).surjective (η.app X)
  have hηf (X) : η.app X ≫ f X = θ.app X := h₁ X
  have hθg (X) : θ.app X ≫ g X = η.app X := h₂ X
  let e (X) : S.obj X ≅ T.obj X :=
    { hom := f X
      inv := g X
      hom_inv_id := (hη X (S.obj X) (hS X)).injective (by
        exact (Category.assoc (η.app X) (f X) (g X)).symm.trans
          (by rw [hηf, hθg, Category.comp_id]))
      inv_hom_id := (hθ X (T.obj X) (hT X)).injective (by
        exact (Category.assoc (θ.app X) (g X) (f X)).symm.trans
          (by rw [hθg, hηf, Category.comp_id])) }
  have hnat {X Y} (k : X ⟶ Y) : S.map k ≫ (e Y).hom = (e X).hom ≫ T.map k := by
    apply (hη X (T.obj Y) (hT Y)).injective
    show η.app X ≫ (S.map k ≫ f Y) = η.app X ≫ (f X ≫ T.map k)
    rw [← Category.assoc, ← η.naturality k, Category.assoc, hηf,
      ← Category.assoc, hηf, θ.naturality]
  exact ⟨NatIso.ofComponents e hnat, hηf⟩

universe u
variable {A : Type u} [CommRing A]

private theorem csBridge_reflection (K : Ideal A) (hK : K.FG) :
    (∀ X, _root_.IsDerivedComplete K ((completionFunctor K hK).obj X)) ∧
    ∀ X E, _root_.IsDerivedComplete K E → Function.Bijective
      (fun f : (completionFunctor K hK).obj X ⟶ E => (completionUnit K hK).app X ≫ f) := by
  have h := DerivedCompletion.derivedCompletion_isReflection A (completionGenerators K hK).val
  rw [(completionGenerators K hK).property] at h
  exact h

private theorem csBridge_complete_radical {K L : Ideal A} (h : K.radical = L.radical)
    (X : DerivedCategory (ModuleCat.{u} A)) (hX : _root_.IsDerivedComplete K X) :
    _root_.IsDerivedComplete L X := by
  obtain ⟨Q, hQ, hmem⟩ := exists_isRadical_ideal_isDerivedCompleteAt A X
  have hKQ : K ≤ Q := fun x hx => (hmem x).mpr (hX x hx)
  exact fun x hx => (hmem x).mp
    (hQ.radical_le_iff.mpr hKQ (h ▸ Ideal.le_radical hx))

private theorem csBridge_radical_le (G : AllOrders.Prism A)
    (p : Nat.Primes) : (Ideal.span {(p.val : A)} ⊔ G.I).radical =
      (Ideal.span {(p.val : A)} ⊔ G.J p.val).radical := by
  apply le_antisymm <;> rw [Ideal.radical_le_radical_iff] <;> apply sup_le
  · exact le_sup_left.trans Ideal.le_radical
  · intro x hx
    refine Ideal.mem_radical_iff.mpr ⟨p.val, ?_⟩
    have hphi : G.special.adamsRingHom p.property.ne_zero x ∈
        Ideal.span {(p.val : A)} ⊔ G.J p.val :=
      (le_sup_right : G.J p.val ≤ _)
        (G.map_I_le p.val p.property.one_lt (Ideal.mem_map_of_mem _ hx))
    have hdelta : (p.val : A) * canonicalDelta G.lambda p x ∈
        Ideal.span {(p.val : A)} ⊔ G.J p.val :=
      (le_sup_left : Ideal.span {(p.val : A)} ≤ _) (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    rw [G.special.coe_adamsRingHom, adams_eq_pow_add_delta G.lambda G.special] at hphi
    simpa only [add_sub_cancel_right] using sub_mem hphi hdelta
  · exact le_sup_left.trans Ideal.le_radical
  · exact G.le_radical p

end CsBridgeReflection

section OriginalChain

universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (c : AllOrders.Choice)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The diagram `(U,V) ↦ C_(H_A,V)(Γ(U)) = Tot
D_(U,V)^•` of complexes of A-modules over the original base, with the alternating sum of cofaces.
The choice `c` of the fractions `F` or `F⁺` is made once and carried through the whole chain. -/
@[expose] def chartComplexO : CochainComplex (OEtaleChart G f ⥤ ModuleCat.{u} A) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    (OEtaleChart.factorialDiagram f N c ⋙ (Functor.whiskeringRight _ _ _).obj (modules A))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup), with Lemma II.2.1.2.1, p. 159. The cohomology
`C_A^fac(Y)` with prime-power or all-order factorial coefficients over the original base `A`, as a
functor of Y étale over X: the derived limit of `C_(H_A,V)(Γ(U))` over all labelled charts with a map
`U → Y`. Nothing is completed here. -/
@[expose] def factorialSectionsO : X.Etaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  derivedRan (OEtaleChart.forgetGenerators G f ⋙ chartOpen X) (chartComplexO f N c)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The cohomology `C_A^et(Y) = RΓ(Y_ét, 𝒞_(H_A))`
over the original base, from the same diagram of charts as `factorialSectionsO`. -/
@[expose] def etaleSectionsO : X.Etaleᵒᵖ ⥤ DerivedCategory (ModuleCat.{u} A) :=
  etaleSectionsOf (π := OEtaleChart.forgetGenerators G f) (chartComplexO f N c)

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (setup). The condition specifying the map `C_A^fac →
C_A^et` over the original base: on each chart it is the projection of the derived limit followed by
the passage to the colimit over `V` and to the sections of the étale hypersheaf over `U`. -/
@[expose] def IsFactorialToEtaleO (θ : factorialSectionsO f N c ⟶ etaleSectionsO f N c) : Prop :=
  Functor.whiskerLeft (OEtaleChart.forgetGenerators G f ⋙ chartOpen X) θ =
    derivedRanProjection _ (chartComplexO f N c) ≫
      etaleChartMapOf (π := OEtaleChart.forgetGenerators G f) (chartComplexO f N c)

/-- Paper: Complete Definition II.1.6.1.1, p. 155 (non-vacuity). When `X` is smooth over `A₀`, every
affine étale chart has a finite generating set with smooth algebra of sections, so the label sets of
the original-base charts are nonempty. -/
theorem OEtaleChart.labelsExist [Smooth f] (b : AffineCharts X) :
    ∃ C : OEtaleChart G f, C.base = b := by
  have hE : Etale ((chartOpen X).obj b).unop.hom := ((chartOpen X).obj b).unop.prop
  have hs : Smooth (chartStruct f b) := by
    rw [chartStruct]; infer_instance
  have hA : IsAffine ((chartOpen X).obj b).unop.left :=
    inferInstanceAs (IsAffine (Spec ((chartModel X).obj b).unop.left.unop))
  have h1 : (chartStruct f b).appTop.hom.Smooth :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp hs
  have h2 : (chartScalars f b).hom.Smooth := by
    exact RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (Scheme.ΓSpecIso (CommRingCat.of (A ⧸ G.I))).symm.commRingCatIsoToRingEquiv.bijective) h1
  let := chartAlgebra f b
  have h3 : Algebra.Smooth (A ⧸ G.I) ((chartRing X).obj b) := h2
  obtain ⟨V, hV⟩ := (inferInstance : Algebra.FiniteType (A ⧸ G.I) ((chartRing X).obj b)).out
  exact ⟨⟨b, V, hV, h3⟩, rfl⟩

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The ideal I of a prism of all orders is finitely
generated, being locally principal. -/
theorem prismFg_I (G : AllOrders.Prism A) : G.I.FG :=
  G.locallyPrincipal.fg

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The divisor `J_n` for `n > 1` is finitely
generated, being an invertible module. -/
theorem prismFg_J (G : AllOrders.Prism A) (n : ℕ) (hn : 1 < n) : (G.J n).FG := by
  let : Module.Invertible A (G.J n) := G.cartier n hn
  exact Submodule.FG.of_finite

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Derived completion `LΛ_(p,I)` on complexes of
A-modules, for the ideal `(p,I)` of the original base. -/
@[expose] def primeCompletionO (p : Nat.Primes) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  completionFunctor (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup (prismFg_I G))

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The natural map from a complex to its derived
`(p,I)`-completion over the original base. -/
@[expose] def primeCompletionUnitO (p : Nat.Primes) : 𝟭 _ ⟶ primeCompletionO G p :=
  completionUnit (Ideal.span {(p.val : A)} ⊔ G.I) ((Submodule.fg_span_singleton _).sup (prismFg_I G))

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. Derived completion `LΛ_(p,J_p)` over the original
base. -/
@[expose] def cartierCompletionO (p : Nat.Primes) :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  completionFunctor (Ideal.span {(p.val : A)} ⊔ G.J p.val)
    ((Submodule.fg_span_singleton _).sup (prismFg_J G p.val p.property.one_lt))

variable (G) in
/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The natural map from a complex to its derived
`(p,J_p)`-completion over the original base. -/
@[expose] def cartierCompletionUnitO (p : Nat.Primes) : 𝟭 _ ⟶ cartierCompletionO G p :=
  completionUnit (Ideal.span {(p.val : A)} ⊔ G.J p.val)
    ((Submodule.fg_span_singleton _).sup (prismFg_J G p.val p.property.one_lt))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), first equivalence. Over the
original base, which need not be complete, there is a map `C_A^fac → C_A^et` of functors on étale
X-schemes, given on each chart by the passage to the colimit over `V` and to the étale hypersheaf,
which becomes an equivalence after completion at `(p,I)` for every prime `p`. The choice `c` of
fractions is fixed once, outside the chain. -/
theorem factorialToEtaleO_exists [Smooth f] :
    ∃ θ : factorialSectionsO f N c ⟶ etaleSectionsO f N c, IsFactorialToEtaleO f N c θ ∧
      ∀ p : Nat.Primes, IsIso (Functor.whiskerRight θ (primeCompletionO G p)) := by
  sorry

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The comparison map `C_A^fac → C_A^et` over the
original base. -/
@[expose] def factorialToEtaleO [Smooth f] : factorialSectionsO f N c ⟶ etaleSectionsO f N c :=
  (factorialToEtaleO_exists f N c).choose

/-- Paper: Complete Theorem II.3.7.1.4, p. 205 (helper). The definition of `factorialToEtaleO`. -/
theorem factorialToEtaleO_def [Smooth f] :
    factorialToEtaleO f N c = (factorialToEtaleO_exists f N c).choose := by
  rfl

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. On each labelled chart the comparison map is the
prescribed one. -/
theorem factorialToEtaleO_chart [Smooth f] :
    IsFactorialToEtaleO f N c (factorialToEtaleO f N c) :=
  (factorialToEtaleO_exists f N c).choose_spec.1

/-- Paper: Complete Theorem II.3.7.1.4, p. 205, Equation (II.3.7.1.10), first equivalence. The map
`LΛ_(p,I) C_A^fac(Y) → LΛ_(p,I) C_A^et(Y)` is an isomorphism for every Y étale over X, over the
original base. -/
theorem isIso_factorialToEtaleO_prime [Smooth f] (p : Nat.Primes) :
    IsIso (Functor.whiskerRight (factorialToEtaleO f N c) (primeCompletionO G p)) :=
  (factorialToEtaleO_exists f N c).choose_spec.2 p

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The first equivalence with `(p,J_p)` in place of
`(p,I)`, over the original base. -/
theorem isIso_factorialToEtaleO_cartier [Smooth f] (p : Nat.Primes) :
    IsIso (Functor.whiskerRight (factorialToEtaleO f N c) (cartierCompletionO G p)) := by
  have hr := csBridge_radical_le G p
  have hA := csBridge_reflection (Ideal.span {(p.val : A)} ⊔ G.I)
    ((Submodule.fg_span_singleton _).sup (prismFg_I G))
  have hB := csBridge_reflection (Ideal.span {(p.val : A)} ⊔ G.J p.val)
    ((Submodule.fg_span_singleton _).sup (prismFg_J G p.val p.property.one_lt))
  obtain ⟨e, -⟩ := csBridge_unique (primeCompletionUnitO G p) (cartierCompletionUnitO G p)
    (_root_.IsDerivedComplete (Ideal.span {(p.val : A)} ⊔ G.I)) hA.1
    (fun X => csBridge_complete_radical hr.symm _ (hB.1 X)) hA.2
    (fun X E hE => hB.2 X E (csBridge_complete_radical hr _ hE))
  have := isIso_factorialToEtaleO_prime f N c p
  rw [NatTrans.isIso_iff_isIso_app] at this ⊢
  intro Y
  exact (NatIso.isIso_map_iff e ((factorialToEtaleO f N c).app Y)).mp (this Y)

end OriginalChain

end Masullo.ADIV.CompletedSupplements
