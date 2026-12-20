module

public import Masullo.PartII.Chapter2.UncompletedCrystals.SiteCrystals
public import Masullo.PartII.Chapter2.Globalisation

/-! # The coefficient and cohomology models for Complete, Proposition II.2.2.1.1

These definitions occur in both sides of the proof of the comparison on
pp. 160–161. The statements and proofs are in `EtaleDeRham`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory

universe u

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-! ### The cohomology of a crystal -/

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The sheaf of `A`-modules underlying a finite
locally free crystal on `𝒫_fac(X/A)`. -/
@[expose] def crystalSheaf (F : (IsFacCrystal f N k).FullSubcategory) :
    Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A) :=
  (EtaleChart.scalarAction f N k).sheaf.obj ⟨F.obj, F.property.1⟩

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The cohomology `RΓ(𝒫_fac(X/A), ℱ)` of a crystal,
in `D⁺(A)`. -/
@[expose] def facCohomology (F : (IsFacCrystal f N k).FullSubcategory) :
    DerivedCategory.Plus (ModuleCat.{u} A) :=
  (derivedGlobalSections A (EtaleChart.topology f N k)).obj
    (DerivedCategory.Plus.Q.obj (inDegreeZero (crystalSheaf f N k F)))

/-- The structure crystal `O_fac`, the unit of the tensor category of crystals. -/
@[expose] def unitCrystal : (IsFacCrystal f N k).FullSubcategory :=
  ⟨𝟙_ _, isFacCrystal_unit f N k⟩

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. For `ℱ = O_fac` the cohomology of the crystal is
`C_A^fac(X) = RΓ(𝒫_fac(X/A), O_fac)` of Definition II.2.1.1.1, so that (II.2.2.1.2) specializes to
the comparison of Theorem II.2.3.2.1. -/
theorem facCohomology_unit :
    facCohomology f N k (unitCrystal f N k) = siteCohomology f N k := by rfl

/-! ### The module with connection on the étale site of `X` -/

open scoped TensorProduct

/-- Paper: Complete Proposition II.2.2.1.1 (c3), p. 160. The module of sections of a presheaf of
modules on the affine étale basis of `X` over the affine étale `U`. -/
@[expose] def fiber (M : PresheafOfModules.{u} (affineEtaleRings X ⋙ forget₂ CommRingCat RingCat))
    (U : X.AffineEtale) : ModuleCat.{u} U.left.unop := M.obj (op U)

/-- Paper: Complete Proposition II.2.2.1.1 (c3), p. 160. A finite locally free `O_X`-module `𝒩`
on the small étale site of `X`, with an integrable pd quasi-nilpotent connection `∇` over `A₀`:
`M` is a sheaf of modules on the affine étale basis with finite cartesian restriction; `D U` is an
`A₀`-connection on the sections over `U`, natural in `U`; and in every étale coordinate frame `t`
the operators `θ_i` of `∇` commute and, for each section and `n`, sufficiently high iterates lie in
`n!` times the module. -/
structure EtaleMIC where
  M : PresheafOfModules.{u} (affineEtaleRings X ⋙ forget₂ CommRingCat RingCat)
  sheaf : Presheaf.IsSheaf (Scheme.AffineEtale.topology X) M.presheaf
  cart : ADIV.FiniteCartesian (affineEtaleRings X) M
  D (U : X.AffineEtale) :
    letI := (chartScalars f U).toAlgebra
    TauCeti.ModuleConnection (KaehlerDifferential.D (A ⧸ G.I) U.left.unop) (fiber M U)
  natural {U V : X.AffineEtale} (g : V ⟶ U) :
    letI := (chartScalars f U).toAlgebra
    letI := (chartScalars f V).toAlgebra
    ∃ e : fiber M U ⊗[U.left.unop] KaehlerDifferential (A ⧸ G.I) U.left.unop →+
          fiber M V ⊗[V.left.unop] KaehlerDifferential (A ⧸ G.I) V.left.unop,
      (∀ m t, e (m ⊗ₜ[U.left.unop] KaehlerDifferential.D (A ⧸ G.I) U.left.unop t) =
        (show fiber M V from M.map g.op m) ⊗ₜ[V.left.unop]
          KaehlerDifferential.D (A ⧸ G.I) V.left.unop (g.left.unop t)) ∧
      ∀ m, e (D U m) = D V (M.map g.op m)
  flatPD (U : X.AffineEtale) (d : ℕ) (t : Fin d → U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    letI := (MvPolynomial.aeval (R := A ⧸ G.I) t).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin d) (A ⧸ G.I)) U.left.unop →
    ∃ θ : Fin d → (fiber M U →+ fiber M U),
      (∀ m, D U m = ∑ i, θ i m ⊗ₜ[U.left.unop] KaehlerDifferential.D (A ⧸ G.I) U.left.unop (t i)) ∧
      (∀ i j m, θ i (θ j m) = θ j (θ i m)) ∧
      ∀ (n : ℕ+) i m, ∃ l : ℕ, ∀ j ≥ l, ∃ y : fiber M U, ((θ i)^[j]) m = (n : ℕ).factorial • y

/-- Paper: Complete Proposition II.2.2.1.1 (c3), p. 161. The module with connection `E` is the one
induced by the crystal `F`: for every chart the level-one ring is identified with the sections `e`
(compatibly with the evaluation of presentation variables), the level-one module of the system of
`F` with the sections of `E` by `q` (semilinear over `e`, compatible with the base changes of
presentations, i.e. descending), and the connection of `E` is the first-order part of the
stratification: for some level `r > 1`, with `δ` taking the difference of the two positions to the
ordinary differential `d` and `∇ v = ∑ p(w_i) ⊗ δ(u_i)` whenever `∇ v = ∑ u_i ⊗ w_i`
in the diagonal ideal. -/
@[expose] def Induces (F : (IsFacCrystal f N k).FullSubcategory) (E : EtaleMIC f) : Prop :=
  let Y := ((facConnection f N k).obj F).obj
  let c := fun (C : Chart f) (r : ℕ+) => (C, OrderDual.toDual r)
  ∃ e : ∀ C : Chart f, degRing (levelRings f N k) (c C 1) 0 ≃+* C.U.left.unop,
    (∀ C (x : MvPolynomial (C.Variables 0) A),
      e C (Ideal.Quotient.mk _ (algebraMap _
        (ADIV.AllOrders.adams N (C.Variables 0) k (C.kernel 0)) x)) = C.evaluation 0 x) ∧
    ∃ q : ∀ C : Chart f, Y.system.value (c C 1) ≃+ fiber E.M C.U,
      (∀ C b m, q C (b • m) = e C b • q C m) ∧
      (∀ {C C' : Chart f} (g : C ⟶ C') m,
        q C' (Y.system.trans (c := c C 1) (c' := c C' 1) (g, 𝟙 _) m) = E.M.map g.base.op (q C m)) ∧
      ∀ C : Chart f, ∃ r : ℕ+, 1 < r ∧
        letI := (chartScalars f C.U).toAlgebra
        let O := levelRings f N k
        let h : c C r ⟶ c C 1 := (𝟙 C, homOfLE (show 1 ≤ r from one_le))
        let b := (e C).toRingHom.comp (degMap O h (𝟙 (SimplexCategory.mk 0)))
        let p := fun v => q C (Y.system.trans h v)
        let d := KaehlerDifferential.D (A ⧸ G.I) C.U.left.unop
        ∃ δ : diagIdeal O (c C r) →+ KaehlerDifferential (A ⧸ G.I) C.U.left.unop,
          (∀ a u, δ (a • u) = b (degenMap O (c C r) a) • δ u) ∧
          (∀ x, δ (diff O (c C r) x) = d (b x)) ∧
          ∀ v (n : ℕ) (u : Fin n → diagIdeal O (c C r)) (w : Fin n → Y.system.value (c C r)),
            Y.nabla (c C r) v = ∑ i, idealTmul (posMap O (c C r) 1 0) _ (u i) (w i) →
            E.D C.U (p v) = ∑ i, p (w i) ⊗ₜ[C.U.left.unop] δ (u i)

/-- Paper: Complete Proposition II.2.2.1.1 (c4), p. 160. The spanning monomial `m ⊗ dt₁ ∧ ⋯ ∧ dt_j`
of `𝒩 ⊗ Ω^j_{X/A₀}` over the affine étale `U`. -/
@[expose] def monoForm (E : EtaleMIC f) (U : X.AffineEtale) {j : ℕ}
    (m : fiber E.M U) (t : Fin j → U.left.unop) :=
  letI := (chartScalars f U).toAlgebra
  m ⊗ₜ[U.left.unop] exteriorPower.ιMulti U.left.unop j
    (fun i => KaehlerDifferential.D (A ⧸ G.I) U.left.unop (t i))

/-- Paper: Complete Proposition II.2.2.1.1 (c4), p. 160. A model of the twisted de Rham complex
`(𝒩 ⊗ Ω^•_{X/A₀}, d_∇)` as a complex of sheaves of `A₀`-modules on the affine étale site: the
sections `s` identify each term with `𝒩 ⊗ Ω^j` (`scalar`: `A₀`-linearly), compatibly with
restriction on monomials, with the differential `∇ ∧ -` specified on spanning monomials. -/
structure EtaleDR (E : EtaleMIC f) where
  K : CochainComplex (Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} (A ⧸ G.I))) ℕ
  s (U : X.AffineEtale) (j : ℕ) :
    letI := (chartScalars f U).toAlgebra
    (K.X j).obj.obj (op U) ≃+
      (fiber E.M U ⊗[U.left.unop] (⋀[U.left.unop]^j (KaehlerDifferential (A ⧸ G.I) U.left.unop)))
  scalar (U : X.AffineEtale) (j : ℕ) (a : A ⧸ G.I) (m : (K.X j).obj.obj (op U)) :
    letI := (chartScalars f U).toAlgebra
    s U j (a • m) = chartScalars f U a • s U j m
  res {U V : X.AffineEtale} (g : V ⟶ U) (j : ℕ) (m : fiber E.M U) (t : Fin j → U.left.unop) :
    s V j ((K.X j).obj.map g.op ((s U j).symm (monoForm f E U m t))) =
      monoForm f E V (E.M.map g.op m) (fun i => g.left.unop (t i))
  differential (U : X.AffineEtale) (j : ℕ) (t : Fin j → U.left.unop) :
    letI := (chartScalars f U).toAlgebra
    ∃ w : fiber E.M U ⊗[U.left.unop] KaehlerDifferential (A ⧸ G.I) U.left.unop →+
          (K.X (j+1)).obj.obj (op U),
      (∀ m b, s U (j+1) (w (m ⊗ₜ[U.left.unop] KaehlerDifferential.D (A ⧸ G.I) U.left.unop b)) =
        monoForm f E U m (Fin.cons b t)) ∧
      ∀ m, (K.d j (j+1)).hom.app (op U) ((s U j).symm (monoForm f E U m t)) = w (E.D U m)

/-- Paper: Complete Proposition II.2.2.1.1 (c4), p. 160. The hypercohomology `RΓ(X_ét, K)` of a
model `K` of the twisted de Rham complex, in `D(A₀)`. -/
@[expose] def etaleDRSections {E : EtaleMIC f} (T : EtaleDR f E) :
    DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  DerivedCategory.Plus.ι.obj ((derivedGlobalSections (A ⧸ G.I) (Scheme.AffineEtale.topology X)).obj
    (DerivedCategory.Plus.Q.obj ⟨T.K.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩))

end Masullo.PartII.Chapter2
