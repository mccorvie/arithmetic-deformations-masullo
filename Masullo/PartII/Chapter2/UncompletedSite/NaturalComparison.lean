module

public import Masullo.Foundations.ChartSite.NaturalComparison
public import Masullo.PartII.Chapter2.UncompletedSite.Zariski

/-!
# Naturality of the comparison with the derived limit

Complete, Part II, Lemma II.2.1.2.1, p. 159 (`2:lem:fac-limits`), which promises a *natural*
equivalence `C_A^fac(X) ≃ R lim_{(U,V)} C_{H_A,V}(Γ(U, O_U))`.

The comparison is chosen simultaneously for all `X` over `A₀` and is required to commute with
the pullback along every change of presentation diagrams (`PresentationRestriction`), including
the étale restriction `Y → X` (`etale_restriction_exists`). The objectwise statement
`siteCohomology_iso_derivedLimit` follows (the `ν` of the unit square being supplied by the
natural statement).

The definitions and `comparison_natural` instantiate
`Masullo.Foundations.ChartSite.NaturalComparison` at the diagrams `levelFunctor f N k`; `levelFunctor_surjectivePrecision` supplies its hypothesis.

Reconstruction: the manuscript does not specify the category in which "natural" is meant. The
formulation below is the project's: a morphism of diagrams on resolutions that induces the given
maps at every whole chart and every normalized degree (`RestrictionLift`,
`PresentationRestriction`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open TauCeti AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]
variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

section NaturalComparison

open Limits

attribute [local instance] HasDerivedCategory.standard

/-- Reconstruction: reindexing on injective resolutions along a functor `v : T ⥤ S` of diagrams,
including the map induced on the limits (the naturality datum of Lemma II.2.1.2.1, p. 159). It
consists of a map `base` of the diagrams on the given complexes, resolutions `i : K → I`,
`j : L → J` by injectives, a lift of `base` to the resolutions (`lift`, compatible with the
differentials and with `i`, `j`), the induced map `sections` of the limits, and the induced map
`pull` on the right derived functors, which is compatible with the unit. -/
@[expose] def RestrictionLift
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] [EnoughInjectives D]
    {S T : Type (u+1)} [Category.{u} S] [Category.{u} T]
    [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
    (P : C ⥤ S ⥤ ModuleCat.{u} A) (P' : D ⥤ T ⥤ ModuleCat.{u} A)
    [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] (v : T ⥤ S)
    (K : CochainComplex.Plus C) (L : CochainComplex.Plus D) :=
  Foundations.ChartSite.RestrictionLift P P' v K L

namespace RestrictionLift

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [EnoughInjectives C] [EnoughInjectives D]
  {S T : Type (u+1)} [Category.{u} S] [Category.{u} T]
  [EssentiallySmall.{u} S] [EssentiallySmall.{u} T]
  {P : C ⥤ S ⥤ ModuleCat.{u} A} {P' : D ⥤ T ⥤ ModuleCat.{u} A}
  [(P ⋙ lim).Additive] [(P' ⋙ lim).Additive] {v : T ⥤ S}
  {K : CochainComplex.Plus C} {L : CochainComplex.Plus D}

/-- The map of the diagrams on the given complexes. -/
@[expose, reducible] def base (r : RestrictionLift P P' v K L) (n : ℤ) :
    v ⋙ P.obj (K.obj.X n) ⟶ P'.obj (L.obj.X n) :=
  Foundations.ChartSite.RestrictionLift.base r n

/-- The maps `base` commute with the differentials. -/
theorem base_chain (r : RestrictionLift P P' v K L) (m n : ℤ) :
    Functor.whiskerLeft v (P.map (K.obj.d m n)) ≫ r.base n =
      r.base m ≫ P'.map (L.obj.d m n) :=
  Foundations.ChartSite.RestrictionLift.base_chain r m n

/-- The resolution of `K`. -/
@[expose, reducible] def I (r : RestrictionLift P P' v K L) :
    CochainComplex.Plus C :=
  Foundations.ChartSite.RestrictionLift.I r

/-- The resolution of `L`. -/
@[expose, reducible] def J (r : RestrictionLift P P' v K L) :
    CochainComplex.Plus D :=
  Foundations.ChartSite.RestrictionLift.J r

/-- The augmentation of the resolution of `K`. -/
@[expose, reducible] def i (r : RestrictionLift P P' v K L) :
    K ⟶ r.I :=
  Foundations.ChartSite.RestrictionLift.i r

/-- The augmentation of the resolution of `L`. -/
@[expose, reducible] def j (r : RestrictionLift P P' v K L) :
    L ⟶ r.J :=
  Foundations.ChartSite.RestrictionLift.j r

/-- The map `i` is a quasi-isomorphism. -/
theorem qi (r : RestrictionLift P P' v K L) :
    QuasiIso r.i.hom :=
  Foundations.ChartSite.RestrictionLift.qi r

/-- The map `j` is a quasi-isomorphism. -/
theorem qj (r : RestrictionLift P P' v K L) :
    QuasiIso r.j.hom :=
  Foundations.ChartSite.RestrictionLift.qj r

/-- The terms of `I` are injective. -/
theorem injI (r : RestrictionLift P P' v K L) (n : ℤ) :
    Injective (r.I.obj.X n) :=
  Foundations.ChartSite.RestrictionLift.injI r n

/-- The terms of `J` are injective. -/
theorem injJ (r : RestrictionLift P P' v K L) (n : ℤ) :
    Injective (r.J.obj.X n) :=
  Foundations.ChartSite.RestrictionLift.injJ r n

/-- The lift of `base` to the resolutions. -/
@[expose, reducible] def lift (r : RestrictionLift P P' v K L) (n : ℤ) :
    v ⋙ P.obj (r.I.obj.X n) ⟶ P'.obj (r.J.obj.X n) :=
  Foundations.ChartSite.RestrictionLift.lift r n

/-- The maps `lift` commute with the differentials. -/
theorem chain (r : RestrictionLift P P' v K L) (m n : ℤ) :
    Functor.whiskerLeft v (P.map (r.I.obj.d m n)) ≫ r.lift n =
      r.lift m ≫ P'.map (r.J.obj.d m n) :=
  Foundations.ChartSite.RestrictionLift.chain r m n

/-- The maps `lift` extend the maps `base`. -/
theorem square (r : RestrictionLift P P' v K L) (n : ℤ) :
    Functor.whiskerLeft v (P.map (r.i.hom.f n)) ≫ r.lift n =
      r.base n ≫ P'.map (r.j.hom.f n) :=
  Foundations.ChartSite.RestrictionLift.square r n

/-- The induced map of the limits. -/
@[expose, reducible] def sections (r : RestrictionLift P P' v K L) :
    (P ⋙ lim).mapCochainComplexPlus.obj r.I ⟶ (P' ⋙ lim).mapCochainComplexPlus.obj r.J :=
  Foundations.ChartSite.RestrictionLift.sections r

/-- The map `sections` is induced by `lift`. -/
theorem projections (r : RestrictionLift P P' v K L) (n : ℤ) (t : T) :
    r.sections.hom.f n ≫ limit.π (P'.obj (r.J.obj.X n)) t =
      limit.π (P.obj (r.I.obj.X n)) (v.obj t) ≫ (r.lift n).app t :=
  Foundations.ChartSite.RestrictionLift.projections r n t

/-- The induced map on the right derived functors. -/
@[expose, reducible] def pull (r : RestrictionLift P P' v K L) :
    (P ⋙ lim).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) ⟶
      (P' ⋙ lim).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L) :=
  Foundations.ChartSite.RestrictionLift.pull r

/-- The resolution of `K` induces an isomorphism on the right derived functor. -/
theorem invertible (r : RestrictionLift P P' v K L) :
    IsIso ((P ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r.i)) :=
  Foundations.ChartSite.RestrictionLift.invertible r

/-- The map `pull` is compatible with `sections` through the units. -/
theorem computes (r : RestrictionLift P P' v K L) :
    letI := r.invertible
    (P ⋙ lim).rightDerivedFunctorPlusUnit.app r.I ≫
        inv ((P ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r.i)) ≫ r.pull ≫
        (P' ⋙ lim).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map r.j) =
      DerivedCategory.Plus.Q.map r.sections ≫ (P' ⋙ lim).rightDerivedFunctorPlusUnit.app r.J :=
  Foundations.ChartSite.RestrictionLift.computes r

end RestrictionLift

/-- Reconstruction: the projection of the degree-`a` normalized cochain `C_{H_A,V}` at the chart
`C` to the level `r` of the completed module `D^a_{U,V}` (Definition II.1.6.1.1, p. 155). -/
@[expose] def projectDegree (C : Chart f) (a : ℕ) (r : ℕ+ᵒᵈ) :
    ((cechDiagram f N k).obj.X (a : ℤ)).obj C ⟶ (levelModules f N k).obj ((C,.mk a),r) :=
  Foundations.ChartSite.projectDegree (C := Chart f) (levelFunctor f N k) C a r

/-- Reconstruction: the value in `B^a_{U,V,r}` of a section in degree zero of `O_fac[0]` over the
whole chart `T_i`. -/
@[expose] def zeroAt (i : Index f) :
    ((structureComplex f N k).obj.X 0).obj.obj (op (EtaleChart.whole N k i)) ⟶
      (levelModules f N k).obj i :=
  Foundations.ChartSite.zeroAt (levelFunctor f N k) i

section Restriction

variable {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

/-- Reconstruction: a change of presentation diagrams `(Y, g) → (X, f)` over `A₀`. It acts on the
charts (`U`), on the étale charts (`V`, with `w` identifying the images of whole charts), and on
all normalized degrees at every whole chart (`allDegrees`), with the compatible resolution
lifts `site` and `cech` on the site and on the Čech–Alexander side. -/
@[expose] def PresentationRestriction (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
    (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : ADIV.AllOrders.Normalized G)
    (k : ADIV.AllOrders.Choice) :=
  Foundations.ChartSite.PresentationRestriction (C := Chart f) (C' := Chart g)
    (levelFunctor f N k) (levelFunctor g N k)

namespace PresentationRestriction

variable {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {N : ADIV.AllOrders.Normalized G} {k : ADIV.AllOrders.Choice}

/-- The action on the presentations. -/
@[expose, reducible] def U (t : PresentationRestriction f g N k) :
    Chart g ⥤ Chart f :=
  Foundations.ChartSite.PresentationRestriction.U t

/-- The action on the étale charts. -/
@[expose, reducible] def V (t : PresentationRestriction f g N k) :
    EtaleChart g N k ⥤ EtaleChart f N k :=
  Foundations.ChartSite.PresentationRestriction.V t

/-- The resolution lift on the site. -/
@[expose, reducible] def site (t : PresentationRestriction f g N k) :
    RestrictionLift (sheafToPresheaf (EtaleChart.topology f N k) (ModuleCat.{u} A))
      (sheafToPresheaf (EtaleChart.topology g N k) _) t.V.op
      (structureComplex f N k) (structureComplex g N k) :=
  Foundations.ChartSite.PresentationRestriction.site t

/-- The resolution lift on the Čech–Alexander side. -/
@[expose, reducible] def cech (t : PresentationRestriction f g N k) :
    RestrictionLift (𝟭 (Chart f ⥤ ModuleCat.{u} A)) (𝟭 (Chart g ⥤ ModuleCat.{u} A))
      t.U (cechDiagram f N k) (cechDiagram g N k) :=
  Foundations.ChartSite.PresentationRestriction.cech t

/-- The comparison of the images of whole charts. -/
@[expose, reducible] def w (t : PresentationRestriction f g N k) (i : Index g) :
    t.V.obj (EtaleChart.whole N k i) ⟶
      EtaleChart.whole N k ((t.U.obj i.1.1,i.1.2),i.2) :=
  Foundations.ChartSite.PresentationRestriction.w t i

/-- The maps `w` are natural in the index. -/
theorem coherent (t : PresentationRestriction f g N k) {i j : Index g} (b : i ⟶ j) :
    t.V.map (EtaleChart.wholeMap N k b) ≫ t.w i =
      t.w j ≫ EtaleChart.wholeMap N k
        (show ((t.U.obj i.1.1,i.1.2),i.2) ⟶ ((t.U.obj j.1.1,j.1.2),j.2) from
          ((t.U.map b.1.1,b.1.2),b.2)) :=
  Foundations.ChartSite.PresentationRestriction.coherent t b

/-- The maps of the rings `B^a_{U,V,r}`. -/
@[expose, reducible] def levels (t : PresentationRestriction f g N k) (i : Index g) :
    (levelModules f N k).obj ((t.U.obj i.1.1,i.1.2),i.2) ⟶ (levelModules g N k).obj i :=
  Foundations.ChartSite.PresentationRestriction.levels t i

/-- On whole charts the map of sections in degree zero is `levels`. -/
theorem agrees (t : PresentationRestriction f g N k) (i : Index g) :
    zeroAt N k ((t.U.obj i.1.1,i.1.2),i.2) ≫ t.levels i =
      ((structureComplex f N k).obj.X 0).obj.map (t.w i).op ≫
        (t.site.base 0).app (op (EtaleChart.whole N k i)) ≫ zeroAt N k i :=
  Foundations.ChartSite.PresentationRestriction.agrees t i

/-- On the Čech–Alexander side the map is `levels` in every degree. -/
theorem allDegrees (t : PresentationRestriction f g N k) (C : Chart g) (a : ℕ) (r : ℕ+ᵒᵈ) :
    (t.cech.base a).app C ≫ projectDegree N k C a r =
      projectDegree N k (t.U.obj C) a r ≫ t.levels ((C,.mk a),r) :=
  Foundations.ChartSite.PresentationRestriction.allDegrees t C a r

end PresentationRestriction

section EtaleRestriction

private def sw339_08_post (h : Y ⟶ X) [Etale h] : Y.AffineEtale ⥤ X.AffineEtale where
  obj U :=
    haveI : Etale U.hom := U.prop
    Scheme.AffineEtale.mk (R := U.left.unop) (U.hom ≫ h)
  map {U V} b :=
    haveI : Etale U.hom := U.prop
    haveI : Etale V.hom := V.prop
    MorphismProperty.CostructuredArrow.homMk b.left trivial
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ h) (Foundations.ChartSite.EtaleChart.affineEtale_w b)))
  map_id _ := MorphismProperty.CostructuredArrow.Hom.ext rfl
  map_comp _ _ := MorphismProperty.CostructuredArrow.Hom.ext rfl

private theorem sw339_08_scalars (h : Y ⟶ X) [Etale h] (comm : h ≫ f = g)
    (U : Y.AffineEtale) : chartScalars f ((sw339_08_post h).obj U) = chartScalars g U :=
  congrArg (fun q : Spec U.left.unop ⟶ Spec (CommRingCat.of (A ⧸ G.I)) =>
    (Spec.preimage q).hom) ((Category.assoc U.hom h f).trans (congrArg (U.hom ≫ ·) comm))

private def sw339_08_charts (h : Y ⟶ X) [Etale h] (comm : h ≫ f = g) :
    Chart g ⥤ Chart f where
  obj C := ⟨(sw339_08_post h).obj C.U, C.V, by
    rw [sw339_08_scalars h comm]
    exact C.generates⟩
  map b := ⟨(sw339_08_post h).map b.base, b.labels⟩
  map_id C := Chart.Hom.ext ((sw339_08_post h).map_id C.U)
  map_comp b c := Chart.Hom.ext ((sw339_08_post h).map_comp c.base b.base)

private theorem sw339_08_kernel (h : Y ⟶ X) [Etale h] (comm : h ≫ f = g)
    (C : Chart g) (a : ℕ) :
    ((sw339_08_charts h comm).obj C).kernel a = C.kernel a :=
  congrArg (fun φ : A ⧸ G.I →+* C.U.left.unop =>
    RingHom.ker (MvPolynomial.eval₂Hom (φ.comp (Ideal.Quotient.mk G.I))
      (fun i : C.Variables a => i.2.val))) (sw339_08_scalars h comm C.U)

-- Transport the quotients and their substitution maps along equality of diagonal ideals.
private theorem sw339_08_level {σ : Type u} {K K' : Ideal (MvPolynomial σ A)}
    (e : K = K') (p : G.I.map (algebraMap A _) ≤ K) (p' : G.I.map (algebraMap A _) ≤ K')
    (r : ℕ+) :
    CommAlgCat.of A (ADIV.AllOrders.adams N σ k K ⧸ N.factorialLevel k p r) =
      CommAlgCat.of A (ADIV.AllOrders.adams N σ k K' ⧸ N.factorialLevel k p' r) := by
  subst K'
  rfl

private def sw339_08_quotientMap {σ τ : Type u} {K : Ideal (MvPolynomial σ A)}
    {L : Ideal (MvPolynomial τ A)} (p : G.I.map (algebraMap A _) ≤ K)
    (q : G.I.map (algebraMap A _) ≤ L) (ρ : σ → τ)
    (b : K ≤ L.comap (MvPolynomial.rename (R := A) ρ)) {r s : ℕ+} (hrs : s ≤ r) :
    CommAlgCat.of A (ADIV.AllOrders.adams N σ k K ⧸ N.factorialLevel k p r) ⟶
      CommAlgCat.of A (ADIV.AllOrders.adams N τ k L ⧸ N.factorialLevel k q s) :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ (N.factorialLevel k q s) (N.adamsMap k ρ b)
    (N.adamsMap_level k p q ρ b hrs))

private theorem sw339_08_map {σ σ' τ τ' : Type u} (eσ : σ = σ') (eτ : τ = τ')
    {K : Ideal (MvPolynomial σ A)} {K' : Ideal (MvPolynomial σ' A)}
    {L : Ideal (MvPolynomial τ A)} {L' : Ideal (MvPolynomial τ' A)}
    (e : K ≍ K') (d : L ≍ L')
    (p : G.I.map (algebraMap A _) ≤ K) (p' : G.I.map (algebraMap A _) ≤ K')
    (q : G.I.map (algebraMap A _) ≤ L) (q' : G.I.map (algebraMap A _) ≤ L')
    (ρ : σ → τ) (ρ' : σ' → τ') (w : ρ ≍ ρ')
    (b : K ≤ L.comap (MvPolynomial.rename (R := A) ρ))
    (b' : K' ≤ L'.comap (MvPolynomial.rename (R := A) ρ')) {r s : ℕ+} (hrs : s ≤ r) :
    sw339_08_quotientMap N k p q ρ b hrs ≍ sw339_08_quotientMap N k p' q' ρ' b' hrs := by
  subst σ' τ'
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq d
  obtain rfl := eq_of_heq w
  rfl

private theorem sw339_08_transition (h : Y ⟶ X) [Etale h] (comm : h ≫ f = g)
    {C D : Chart g} (v : C ⟶ D) {a b : SimplexCategory} (θ : a ⟶ b)
    {r s : ℕ+} (hrs : s ≤ r) :
    Chart.levelMap N k ((sw339_08_charts h comm).map v) θ hrs ≍
      Chart.levelMap N k v θ hrs := by
  let U := sw339_08_charts h comm
  have eC := heq_of_eq (sw339_08_kernel h comm C a.len)
  have eD := heq_of_eq (sw339_08_kernel h comm D b.len)
  exact sw339_08_map N k
    (σ := (U.obj C).Variables a.len) (σ' := C.Variables a.len)
    (τ := (U.obj D).Variables b.len) (τ' := D.Variables b.len)
    (K := (U.obj C).kernel a.len) (K' := C.kernel a.len)
    (L := (U.obj D).kernel b.len) (L' := D.kernel b.len)
    rfl rfl eC eD ((U.obj C).ideal_le_kernel a.len) (C.ideal_le_kernel a.len)
    ((U.obj D).ideal_le_kernel b.len) (D.ideal_le_kernel b.len)
    (Chart.substitute (U.map v) θ) (Chart.substitute v θ) (HEq.refl _)
    (Chart.kernel_substitute (U.map v) θ) (Chart.kernel_substitute v θ) hrs

private theorem sw339_08_diagram (h : Y ⟶ X) [Etale h] (comm : h ≫ f = g) :
    ((sw339_08_charts h comm).prod (𝟭 SimplexCategory)).prod (𝟭 ℕ+ᵒᵈ) ⋙ levelFunctor f N k =
      levelFunctor g N k := by
  let U := sw339_08_charts h comm
  refine Functor.hext (fun i => ?_) (fun i j b => ?_)
  · exact sw339_08_level N k (sw339_08_kernel h comm i.1.1 i.1.2.len)
      ((U.obj i.1.1).ideal_le_kernel _) (i.1.1.ideal_le_kernel _) (OrderDual.ofDual i.2)
  · exact sw339_08_transition N k h comm b.1.1 b.1.2
      (r := OrderDual.ofDual i.2) (s := OrderDual.ofDual j.2) (leOfHom b.2)

private theorem sw339_08_chart (h : Y ⟶ X) [Etale h] (comm : h ≫ f = g)
    {U : Chart g ⥤ Chart f} (e : U = sw339_08_charts h comm) (C : Chart g) :
    ∃ b : (U.obj C).U.left.unop ≅ C.U.left.unop,
      Spec.map b.hom ≫ (U.obj C).U.hom = C.U.hom ≫ h ∧
      Set.image b.hom ((U.obj C).V : Set _) = (C.V : Set _) := by
  subst U
  refine ⟨Iso.refl C.U.left.unop, ?_, Set.image_id _⟩
  exact (congrArg (· ≫ (C.U.hom ≫ h)) (Spec.map_id C.U.left.unop)).trans (Category.id_comp _)

end EtaleRestriction

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Reconstruction: étale restriction `Y → X` over `A₀`
gives a change of presentation diagrams. It keeps the rings and their labels, up to the canonical
identifications: the charts are the base changes (same affine étale `U` over `Y`, same open set of
generators), the maps `w` on whole charts are isomorphisms, and on the sections in degree zero the
restriction is the pullback of functions along the identification `b`. -/
theorem etale_restriction_exists [Smooth f] [Smooth g] (h : Y ⟶ X) [Etale h] (comm : h ≫ f = g) :
    ∃ t : PresentationRestriction f g N k,
      (∀ C : Chart g, ∃ b : (t.U.obj C).U.left.unop ≅ C.U.left.unop,
        Spec.map b.hom ≫ (t.U.obj C).U.hom = C.U.hom ≫ h ∧
        Set.image b.hom ((t.U.obj C).V : Set _) = (C.V : Set _)) ∧
      (∀ i, IsIso (t.w i)) ∧
      ∀ W : EtaleChart g N k, ∃ b : (t.V.obj W).W.left.unop ≅ W.W.left.unop,
        ∀ x : ((structureComplex f N k).obj.X 0).obj.obj (op (t.V.obj W)),
          ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (EtaleChart.structureSheaf g N k)).hom.hom.app (op W))
            ((t.site.base 0).app (op W) x) =
          b.hom (((HomologicalComplex.singleObjXSelf (.up ℤ) 0
            (EtaleChart.structureSheaf f N k)).hom.hom.app (op (t.V.obj W))) x) := by
  obtain ⟨t, hU, hw, _, hW⟩ := Foundations.ChartSite.presentationRestriction_of_iso
    (D := levelFunctor f N k) (D' := levelFunctor g N k) (sw339_08_charts h comm)
    (eqToIso (sw339_08_diagram N k h comm))
  exact ⟨t, sw339_08_chart h comm hU, hw, hW⟩

end Restriction

variable (f) in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. "The transition maps are surjective": the map
`B^a_{U,V,r+1} → B^a_{U,V,r}` is surjective. This is the only property of the rings `B^a_{U,V,r}`
used in the comparison of `Masullo.Foundations.ChartSite`. -/
theorem levelFunctor_surjectivePrecision :
    Foundations.ChartSite.SurjectivePrecision (C := Chart f) (levelFunctor f N k) := by
  intro C a r x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  refine (Chart.levelMap_mk N k (𝟙 C) (𝟙 a) (PNat.lt_add_right r 1).le x).trans
    (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a.len)) x.val

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The equivalence `C_A^fac(X) ≃ R lim_{(U,V)}
C_{H_A,V}(Γ(U, O_U))`, chosen simultaneously for all smooth `X` over `A₀` so that it is natural:
each `e f` extends the map `ν` of ordinary global sections to the rings `B^0_{U,V,r}` (the unit
square), and `(e f).hom ≫ t.cech.pull = t.site.pull ≫ (e g).hom` for every change of presentation
diagrams `t`, in particular for étale restriction (`etale_restriction_exists`). -/
theorem comparison_natural :
    ∃ e : ∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        siteCohomology f N k ≅
          (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (cechDiagram f N k)),
      (∀ {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f],
        ∃ ν : (globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
            (structureComplex f N k) ⟶
          (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram f N k),
          (∀ (C : Chart f) (r : ℕ+), ν.hom.f 0 ≫ cochainAt N k C r =
            sectionAt N k ((C, .mk 0), OrderDual.toDual r)) ∧
          (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app _ ≫
            (e f).hom = DerivedCategory.Plus.Q.map ν ≫
            (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _) ∧
      ∀ {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
        (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] [Smooth g]
        (t : PresentationRestriction f g N k),
        (e f).hom ≫ t.cech.pull = t.site.pull ≫ (e g).hom := by
  obtain ⟨e, h₁, h₂⟩ := Foundations.ChartSite.comparison_natural.{u, u + 1} A
  exact ⟨fun f _ => e (levelFunctor f N k) (levelFunctor_surjectivePrecision f N k),
    fun f _ => h₁ (levelFunctor f N k) (levelFunctor_surjectivePrecision f N k),
    fun f g _ _ t => h₂ (levelFunctor f N k) (levelFunctor g N k) _ _ t⟩

variable (f) in
/-- Paper: Complete Lemma II.2.1.2.1, p. 159. Sections over all the presentations: `C_A^fac(X) ≃ R
lim_{(U,V)} C_{H_A,V}(Γ(U, O_U))`, with the arrows in the direction of ring maps. The objectwise
form of `comparison_natural`: `e` extends the map `ν` sending an ordinary global section of
`O_fac` to its values in the rings `B^0_{U,V,r}`, through the canonical maps from sections to
derived sections and from the limit to the derived limit. -/
theorem siteCohomology_iso_derivedLimit [Smooth f] :
    ∃ (ν : (globalSections A (EtaleChart.topology f N k)).mapCochainComplexPlus.obj
          (structureComplex f N k) ⟶
        (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).mapCochainComplexPlus.obj (cechDiagram f N k))
      (e : siteCohomology f N k ≅
        (derivedLimit A (Chart f)).obj (DerivedCategory.Plus.Q.obj (cechDiagram f N k))),
      (∀ (C : Chart f) (r : ℕ+), ν.hom.f 0 ≫ cochainAt N k C r =
          sectionAt N k ((C, .mk 0), OrderDual.toDual r)) ∧
      (globalSections A (EtaleChart.topology f N k)).rightDerivedFunctorPlusUnit.app _ ≫ e.hom =
        DerivedCategory.Plus.Q.map ν ≫
          (lim : (Chart f ⥤ ModuleCat.{u} A) ⥤ _).rightDerivedFunctorPlusUnit.app _ := by
  obtain ⟨e, h, -⟩ := comparison_natural (A := A) (G := G) N k
  obtain ⟨ν, hν₁, hν₂⟩ := h f
  exact ⟨ν, e f, hν₁, hν₂⟩

end NaturalComparison

end Masullo.PartII.Chapter2
