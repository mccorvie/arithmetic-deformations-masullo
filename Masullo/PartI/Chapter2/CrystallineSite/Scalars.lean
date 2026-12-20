module

public import Masullo.Foundations.ChartSite.NaturalComparison
public import Masullo.PartI.Chapter2.Crystals.Sections
import Masullo.PartI.Chapter2.CrystallineSite.Scalars_Imports

/-!
# The chart rings of the `q`-crystalline site as algebras over Habiro's ring

Complete §I.2.1.1, p. 54. "Since `h^r` belongs to `F^r B^a_V`, the scalar action factors through
`S/(a_r)`". The rings `B^a_{U,V,r} = B^a_V / G_r B^a_V` (`Crystals.Index.ring`) are therefore algebras
over `ℋ = lim_r S/(a_r)`, through the projection `ℋ → S/(a_r)`, and the substitutions of Definition
I.2.1.1.1 are `ℋ`-linear. This gives the diagram of `ℋ`-algebras `chartAlgebras R` on the index
category `(Label R × Δ) × ℕ+ᵒᵈ`, with arrows in the direction of the ring maps ("We order the arrows
of the index category in the direction of the ring maps", p. 56).

The rings are those of Part I, built from the primewise fractions and the filtration `G_r`.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab
  Masullo.Foundations

local notation "S" => Polynomial ℤ

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

section Scalars

variable (X : Index R)

/-- Paper: Complete §I.2.1.1, p. 54. The scalar action of `S = ℤ[q]` on `B^a_{U,V,r}`. -/
@[expose] def Index.scalarS : S →+* X.ring :=
  (Ideal.Quotient.mk (X.presentation.fractional.G X.chart.r.val)).comp
    ((algebraMap (MvPolynomial (Fin ((X.a.len + 1) * X.chart.label.generators.val.card)) S)
      (X.presentation.toAmbient.Bf X.presentation.J)).comp (algebraMap S _))

/-- The action of `s ∈ S` is the residue of the constant `s`. -/
theorem Index.scalarS_apply (s : S) :
    X.scalarS s = X.res (algebraMap _ _ (algebraMap S
      (MvPolynomial (Fin ((X.a.len + 1) * X.chart.label.generators.val.card)) S) s)) := by rfl

/-- Paper: Complete §I.2.1.1, p. 54. "Since `h^r` belongs to `F^r B^a_V`, the scalar action factors
through `S/(a_r)`, where `a_r = (−h)^r [r]_q!`": the scalar `a_r` acts as zero on `B^a_{U,V,r}`. -/
theorem Index.scalarS_a : X.scalarS (Hab.a X.chart.r.val) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (a_mem_G X.presentation.fractional X.chart.r.val)

/-- Paper: Complete §I.2.1.1, p. 54. The map `S/(a_r) → B^a_{U,V,r}`. -/
@[expose] def Index.scalarLevel : S ⧸ habiroSystem.level X.chart.r.val →+* X.ring :=
  Ideal.Quotient.lift _ X.scalarS (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr X.scalarS_a)))

/-- The map `S/(a_r) → B^a_{U,V,r}` is induced by the action of `S`. -/
theorem Index.scalarLevel_mk (s : S) : X.scalarLevel (Ideal.Quotient.mk _ s) = X.scalarS s := by rfl

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55 ("a sheaf of `ℋ`-algebras"). The structure map
`ℋ → S/(a_r) → B^a_{U,V,r}`. -/
@[expose] def Index.scalar : Habiro →+* X.ring := X.scalarLevel.comp (proj X.chart.r.val)

/-- The structure map `ℋ → B^a_{U,V,r}` factors through `ℋ → S/(a_r)`. -/
theorem Index.scalar_apply (x : Habiro) : X.scalar x = X.scalarLevel (proj X.chart.r.val x) := by rfl

/-- The scalar `x ∈ ℋ` acts on `B^a_{U,V,r}` as any `s ∈ S` with the same residue modulo `a_r`. -/
theorem Index.scalar_of_proj {x : Habiro} {s : S}
    (h : proj X.chart.r.val x = Ideal.Quotient.mk _ s) : X.scalar x = X.scalarS s := by
  rw [Index.scalar_apply, h, Index.scalarLevel_mk]

/-- On `S ⊂ ℋ` the structure map is the action of `S`. -/
theorem Index.scalar_ofS (s : S) : X.scalar (ofS s) = X.scalarS s :=
  X.scalar_of_proj (proj_ofS _ s)

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The ring `B^a_{U,V,r}` as an `ℋ`-algebra. -/
@[expose] def Index.algebra : CommAlgCat.{0} Habiro :=
  letI := X.scalar.toAlgebra
  CommAlgCat.of Habiro X.ring

/-- The structure map of the `ℋ`-algebra `B^a_{U,V,r}`. -/
theorem Index.algebraMap_algebra : algebraMap Habiro X.algebra = X.scalar := by rfl

end Scalars

section Linear

open ToricPresentation

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The map of the algebras of fractions `B^a_V` induced by
a substitution is the substitution itself on the polynomial algebra. -/
theorem fractionalMap_coeff {e k : ℕ} {A A' : Type} [CommRing A] [Algebra S A]
    [CommRing A'] [Algebra S A'] {U : ToricPresentation e A} {V : ToricPresentation k A'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : MvPolynomial (Fin e) S) :
    fractionalMap g (algebraMap _ (U.toAmbient.Bf U.J) x) =
      algebraMap _ (V.toAmbient.Bf V.J) (g.toRingHom x) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← (U.toAmbient.includeFraction U.J p).commutes x, fractionalMap_includeFraction,
    ← (V.toAmbient.includeFraction V.J p).commutes (g.toRingHom x)]
  exact congrArg (V.toAmbient.includeFraction V.J p) (Subtype.ext
    (IsLocalization.map_eq (M := U.toAmbient.denoms p) (T := V.toAmbient.denoms p)
      (g.maps_denoms p) x))

variable {X Y : Index R}

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The substitutions `X_{b,v} ↦ X_{θ(b), u^*v}` fix
the scalars of `S`. -/
theorem Index.ringMap_scalarS (f : X ⟶ Y) (s : S) :
    (Index.ringMap f).hom (Y.scalarS s) = X.scalarS s := by
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  rw [Index.scalarS_apply, h, fractionalMap_coeff, hg, Index.scalarS_apply]
  exact congrArg (fun t => X.res (algebraMap _ _ t)) (MvPolynomial.rename_C _ s)

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55, equation (I.2.1.1.4). The maps of chart rings
are `ℋ`-linear: the square of `S/(a_r) → S/(a_{r'})` with `B^a_{U,V,r} → B^{a'}_{U',V',r'}`
commutes. -/
theorem Index.ringMap_scalar (f : X ⟶ Y) (x : Habiro) :
    (Index.ringMap f).hom (Y.scalar x) = X.scalar x := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (proj Y.chart.r.val x)
  have hle : X.chart.r.val ≤ Y.chart.r.val := f.chart.precision
  have hX : proj X.chart.r.val x = Ideal.Quotient.mk _ s := by
    rw [← proj_compat x hle, ← hs]
    rfl
  rw [Y.scalar_of_proj hs.symm, X.scalar_of_proj hX, Index.ringMap_scalarS]

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The map `B^a_{U,V,r} → B^{a'}_{U',V',r'}` as a map
of `ℋ`-algebras. -/
@[expose] def Index.algebraHom (f : X ⟶ Y) : Y.algebra ⟶ X.algebra :=
  CommAlgCat.ofHom (R := Habiro) (X := (Y.algebra : Type)) (Y := (X.algebra : Type))
    (show Y.algebra →ₐ[Habiro] X.algebra from
      { (Index.ringMap f).hom with commutes' := Index.ringMap_scalar f })

/-- The map of `ℋ`-algebras is the map of chart rings. -/
theorem Index.algebraHom_apply (f : X ⟶ Y) (x : Y.ring) :
    (Index.algebraHom f).hom x = (Index.ringMap f).hom x := by rfl

end Linear

variable (R) in
/-- Paper: Complete Definition I.2.1.1.1, p. 54. The diagram of `ℋ`-algebras `B^a_{U,V,r}` on the
index category of the `q`-crystalline site, in the direction of the ring maps. -/
@[expose] def indexAlgebras : (Index R)ᵒᵖ ⥤ CommAlgCat.{0} Habiro where
  obj X := X.unop.algebra
  map f := Index.algebraHom f.unop
  map_id X := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (Index.ringMap_id X.unop) x)
  map_comp f g := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom (Index.ringMap_comp g.unop f.unop) x)

variable (R) in
/-- The rings underlying the diagram of `ℋ`-algebras are the chart rings. -/
theorem indexAlgebras_forget :
    indexAlgebras R ⋙ forget₂ (CommAlgCat.{0} Habiro) CommRingCat.{0} = chartRings R := by rfl

end Masullo.Complete.Crystals
