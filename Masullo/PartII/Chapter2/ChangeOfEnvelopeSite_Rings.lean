module

public import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.ChangeOfEnvelope
public import Masullo.PartII.Chapter2.Globalisation.ChartReduction

/-! # Change of envelope on the truncated diagrams of the charts

Complete, Part II, Corollary II.1.4.1.3, p. 147, last assertion. For a presentation `(U, V)` and
`a ≥ 0` the tensor product `D^a_{U,V} = ⨂_p F_p` of the primewise envelopes of the diagonal has the
filtration `b_r M_r`, on `D` itself and on `D / D[S-tors]`. The quotients form two diagrams of
`A`-algebras on the index category of the site `𝒫_fac(X/A)`:

* `reducedLevels f N`, with the rings `(D / D[S-tors]) / b_r M_r`;
* `tensorLevels f N`, with the rings `D / b_r M_r`.

Multiplication of fractions gives a map from each of them to the diagram `levelFunctor f N` of the
rings `F / G_r` (prime-power choice). The first map is an isomorphism (`reducedLevelsIso`), the
second is one if the divisors belonging to distinct primes are disjoint (`tensorLevelsIso`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory ADIV.AllOrders

universe u

variable {A : Type u} [CommRing A] {G : Prism A}

/-! ### One presentation -/

section Presentation

variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
  (U : ADIV.AllOrders.Presentation G R σ) (N : Normalized G)

/-- The structure map `A → D` of the tensor product of the primewise envelopes. -/
@[expose, instance_reducible] def tensorBase : Algebra A (U.tensor N) :=
  ((algebraMap (MvPolynomial σ A) (U.tensor N)).comp (algebraMap A (MvPolynomial σ A))).toAlgebra

attribute [local instance] tensorBase

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The truncation `D / b_r M_r` of the tensor product
of the primewise envelopes, as an `A`-algebra. -/
@[expose] def tensorLevel (r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (U.tensor N ⧸ U.tensorWeighted N r)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The truncation `(D / D[S-tors]) / b_r M_r`, as an
`A`-algebra. -/
@[expose] def reducedLevel (r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A ((U.tensor N ⧸ U.torsion N) ⧸ U.reducedWeighted N r)

/-- Two ring maps out of `D` are equal if they agree on every tensor factor `F_p`. -/
theorem tensor_ringHom_ext {B : Type u} [CommRing B] {φ ψ : U.tensor N →+* B}
    (h : ∀ p z, φ (U.tensorInclusion N p z) = ψ (U.tensorInclusion N p z)) : φ = ψ := by
  let _ : Algebra (MvPolynomial σ A) B :=
    (φ.comp (algebraMap (MvPolynomial σ A) (U.tensor N))).toAlgebra
  let φ' : U.tensor N →ₐ[MvPolynomial σ A] B := { φ with commutes' := fun _ => rfl }
  let ψ' : U.tensor N →ₐ[MvPolynomial σ A] B := { ψ with
    commutes' := fun x => by
      have hx := (U.tensorInclusion N ⟨2, Nat.prime_two⟩).commutes x
      exact ((congrArg ψ hx).symm.trans (h _ _).symm).trans (congrArg φ hx) }
  have he : CommAlgCat.ofHom φ' = CommAlgCat.ofHom ψ' :=
    Limits.Sigma.hom_ext _ _ fun p => CommAlgCat.hom_ext (AlgHom.ext fun z => h p z)
  exact congrArg (fun t : U.tensor N ⟶ CommAlgCat.of (MvPolynomial σ A) B =>
    t.hom.toRingHom) he

/-- The scalars `b_r` divide each other. -/
theorem b_dvd {r s : ℕ} (h : s ≤ r) : N.b s ∣ N.b r := by
  have hr := Prism.factorialIdeal_antitone G h
  rw [N.factorialIdeal_eq, N.factorialIdeal_eq] at hr
  exact Ideal.mem_span_singleton.mp (hr (Ideal.mem_span_singleton_self _))

/-- Vanishing to order `r` over `ℚ` implies vanishing to every smaller order. -/
theorem tensorEval_zero_of_le {r s : ℕ} (h : s ≤ r) (z : U.tensor N)
    (hz : U.tensorEval N r z = 0) : U.tensorEval N s z = 0 := by
  let q := (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ)
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := U.K) h)).toIntAlgHom).toRingHom
  have he : q.comp (U.tau N r) = U.tau N s := by
    refine IsLocalization.ringHom_ext
      (Algebra.algebraMapSubmonoid (MvPolynomial σ A) N.denoms) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, ADIV.AllOrders.Presentation.tau_algebraMap]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  rw [U.tensorEval_eq] at hz ⊢
  exact (RingHom.congr_fun he (U.tensorMul N z).val).symm.trans ((congrArg q hz).trans (map_zero q))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The ideals `b_r M_r` of `D` decrease with `r`. -/
theorem tensorWeighted_antitone : Antitone (U.tensorWeighted N) := fun _ _ h =>
  Ideal.mul_mono
    ((Ideal.span_singleton_le_span_singleton).mpr
      (map_dvd (algebraMap (MvPolynomial σ A) (U.tensor N))
        (map_dvd (algebraMap A (MvPolynomial σ A)) (b_dvd N h))))
    fun z hz => tensorEval_zero_of_le U N h z hz

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The ideals `b_r M_r` of `D / D[S-tors]` decrease
with `r`. -/
theorem reducedWeighted_antitone : Antitone (U.reducedWeighted N) := fun s r h => by
  rw [← U.changeEnvelope_weighted, ← U.changeEnvelope_weighted]
  exact Ideal.comap_mono (U.weighted_antitone N .primePower h)

end Presentation

/-! ### Substitutions -/

section Substitution

attribute [local instance] tensorBase

variable {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R'']
  [Algebra (A ⧸ G.I) R] [Algebra (A ⧸ G.I) R'] [Algebra (A ⧸ G.I) R'']
  {σ σ' σ'' : Type u} {U : ADIV.AllOrders.Presentation G R σ}
  {U' : ADIV.AllOrders.Presentation G R' σ'} {U'' : ADIV.AllOrders.Presentation G R'' σ''}
  (N : Normalized G) (s : Substitution U U')

/-- The map of tensor products induced by a substitution, on polynomials. -/
theorem tensorMap_algebraMap (x : MvPolynomial σ A) :
    s.tensorMap N (algebraMap _ (U.tensor N) x) = algebraMap _ (U'.tensor N) (s.hom x) := by
  let := s.tensorAlgebra N
  exact (Limits.Sigma.desc fun p : Nat.Primes => CommAlgCat.ofHom (s.primeMap N p)).hom.commutes x

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The map of tensor products induced by a
substitution, as a map of `A`-algebras. -/
@[expose] def tensorMapAlg : U.tensor N →ₐ[A] U'.tensor N where
  __ := s.tensorMap N
  commutes' a := (tensorMap_algebraMap N s _).trans
    (congrArg (algebraMap _ (U'.tensor N)) (s.hom.commutes a))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The map of the quotients by the `S`-torsion
induced by a substitution, as a map of `A`-algebras. -/
@[expose] def reducedMapAlg : (U.tensor N ⧸ U.torsion N) →ₐ[A] (U'.tensor N ⧸ U'.torsion N) where
  __ := s.reducedMap N
  commutes' a := congrArg (U'.reduce N) ((tensorMapAlg N s).commutes a)

/-- A substitution carries `b_r M_r` into `b_s M_s` for `s ≤ r`, on `D`. -/
theorem tensorMap_level {r t : ℕ+} (h : t ≤ r) :
    U.tensorWeighted N r ≤ (U'.tensorWeighted N t).comap (tensorMapAlg N s) :=
  (s.tensorWeighted_le_comap N r).trans (Ideal.comap_mono (tensorWeighted_antitone U' N h))

/-- A substitution carries `b_r M_r` into `b_s M_s` for `s ≤ r`, on `D / D[S-tors]`. -/
theorem reducedMap_level {r t : ℕ+} (h : t ≤ r) :
    U.reducedWeighted N r ≤ (U'.reducedWeighted N t).comap (reducedMapAlg N s) := by
  refine le_trans ?_ (Ideal.comap_mono (reducedWeighted_antitone U' N h))
  rw [← U.changeEnvelope_weighted, ← U'.changeEnvelope_weighted]
  intro z hz
  refine (congrArg (· ∈ U'.weighted N .primePower r.val) (s.changeEnvelope_map N z)).mpr ?_
  exact s.weighted_le_comap N .primePower r.val hz

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The map `D / b_r M_r → D' / b_t M_t` induced by a
substitution, for `t ≤ r`. -/
@[expose] def tensorLevelMap {r t : ℕ+} (h : t ≤ r) : tensorLevel U N r ⟶ tensorLevel U' N t :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (tensorMapAlg N s) (tensorMap_level N s h))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The map of the truncations of `D / D[S-tors]`
induced by a substitution, for `t ≤ r`. -/
@[expose] def reducedLevelMap {r t : ℕ+} (h : t ≤ r) : reducedLevel U N r ⟶ reducedLevel U' N t :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (reducedMapAlg N s) (reducedMap_level N s h))

/-- `tensorLevelMap` on classes. -/
theorem tensorLevelMap_mk {r t : ℕ+} (h : t ≤ r) (z : U.tensor N) :
    (tensorLevelMap N s h).hom (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (s.tensorMap N z) := by rfl

/-- `reducedLevelMap` on classes. -/
theorem reducedLevelMap_mk {r t : ℕ+} (h : t ≤ r) (z : U.tensor N) :
    (reducedLevelMap N s h).hom (Ideal.Quotient.mk _ (U.reduce N z)) =
      Ideal.Quotient.mk _ (U'.reduce N (s.tensorMap N z)) := by rfl

/-- The identity of the polynomial ring induces the identity of `D`. -/
theorem tensorMap_eq_id (e : Substitution U U) (h : e.hom = AlgHom.id A _) (z : U.tensor N) :
    e.tensorMap N z = z := by
  refine RingHom.congr_fun (g := RingHom.id _) (tensor_ringHom_ext U N fun p z => ?_) z
  refine (e.tensorMap_inclusion N p z).trans (congrArg (U.tensorInclusion N p) (Subtype.ext ?_))
  have he : (e.loc (N.primeDenoms p)).toRingHom = RingHom.id _ :=
    IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
      (RingHom.ext fun x => (e.loc_algebraMap _ x).trans (congrArg _ (DFunLike.congr_fun h x)))
  exact RingHom.congr_fun he z.val

/-- Composite substitutions induce composite maps of the tensor products. -/
theorem tensorMap_eq_comp (t : Substitution U' U'') (w : Substitution U U'')
    (h : w.hom = t.hom.comp s.hom) (z : U.tensor N) :
    w.tensorMap N z = t.tensorMap N (s.tensorMap N z) := by
  refine RingHom.congr_fun (g := (t.tensorMap N).comp (s.tensorMap N))
    (tensor_ringHom_ext U N fun p z => ?_) z
  refine (w.tensorMap_inclusion N p z).trans (Eq.trans ?_ (((congrArg (t.tensorMap N)
    (s.tensorMap_inclusion N p z)).trans (t.tensorMap_inclusion N p _)).symm))
  refine congrArg (U''.tensorInclusion N p) (Subtype.ext ?_)
  have he : (w.loc (N.primeDenoms p)).toRingHom =
      (t.loc (N.primeDenoms p)).toRingHom.comp (s.loc (N.primeDenoms p)).toRingHom :=
    IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid (MvPolynomial σ A) (N.primeDenoms p))
      (RingHom.ext fun x => (w.loc_algebraMap _ x).trans
        ((congrArg _ (DFunLike.congr_fun h x)).trans
        ((congrArg (t.loc _) (s.loc_algebraMap _ x)).trans (t.loc_algebraMap _ _)).symm))
  exact RingHom.congr_fun he z.val

end Substitution

/-! ### Multiplication of fractions at every precision -/

section Multiplication

attribute [local instance] tensorBase

variable {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {σ : Type u}
  (U : ADIV.AllOrders.Presentation G R σ) (N : Normalized G)

/-- The truncation `F / G_r` of the prime-power Adams algebra of a presentation. -/
@[expose] def adamsLevel (r : ℕ+) : CommAlgCat.{u} A :=
  CommAlgCat.of A (adams N σ .primePower U.K ⧸ N.factorialLevel .primePower U.base_le_K r)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Multiplication of fractions `μ : D → F` as a map
of `A`-algebras. -/
@[expose] def mulAlg : U.tensor N →ₐ[A] adams N σ .primePower U.K where
  __ := (U.tensorMul N).toRingHom
  commutes' a := (U.tensorMul N).commutes (algebraMap A _ a)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The identification `D / D[S-tors] ≅ F` as an
isomorphism of `A`-algebras. -/
@[expose] def changeAlg : (U.tensor N ⧸ U.torsion N) ≃ₐ[A] adams N σ .primePower U.K :=
  AlgEquiv.ofCommutes (U.changeEnvelope N).toRingEquiv
    fun a => (U.changeEnvelope N).commutes (algebraMap A _ a)

/-- `μ` carries `b_r M_r` on `D` into `G_r`. -/
theorem mulAlg_level (r : ℕ+) : U.tensorWeighted N r ≤
    (N.factorialLevel .primePower U.base_le_K r).comap (mulAlg U N) := by
  rw [← U.weighted_eq_factorialLevel]
  intro z hz
  obtain ⟨y, hy, rfl⟩ := (mem_weightedKernel_iff _ _ _).mp hz
  refine (mem_weightedKernel_iff _ _ _).mpr ⟨U.tensorMul N y, ?_, ?_⟩
  · exact (RingHom.congr_fun (U.tensorEval_eq N r) y).symm.trans hy
  · exact ((map_mul (U.tensorMul N) _ _).trans (congrArg (· * U.tensorMul N y)
      ((U.tensorMul N).commutes _))).symm

/-- The identification carries `b_r M_r` on `D / D[S-tors]` onto `G_r`. -/
theorem changeAlg_level (r : ℕ+) : N.factorialLevel .primePower U.base_le_K r =
    (U.reducedWeighted N r).map (changeAlg U N) := by
  rw [← U.weighted_eq_factorialLevel, ← U.changeEnvelope_weighted]
  exact (Ideal.map_comap_of_surjective (changeAlg U N) (changeAlg U N).surjective _).symm

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Multiplication of fractions
`D / b_r M_r → F / G_r`. -/
@[expose] def tensorLevelMul (r : ℕ+) : tensorLevel U N r ⟶ adamsLevel U N r :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _ (mulAlg U N) (mulAlg_level U N r))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. "Multiplying by the same `b_r` gives identical
quotients at every index": `(D / D[S-tors]) / b_r M_r ≅ F / G_r`. -/
@[expose] def reducedLevelIso (r : ℕ+) : reducedLevel U N r ≅ adamsLevel U N r :=
  CommAlgCat.isoMk (Ideal.quotientEquivAlg _ _ (changeAlg U N) (changeAlg_level U N r))

/-- `tensorLevelMul` on classes. -/
theorem tensorLevelMul_mk (r : ℕ+) (z : U.tensor N) :
    (tensorLevelMul U N r).hom (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (U.tensorMul N z) := by rfl

/-- `reducedLevelIso` on classes. -/
theorem reducedLevelIso_mk (r : ℕ+) (z : U.tensor N) :
    (reducedLevelIso U N r).hom.hom (Ideal.Quotient.mk _ (U.reduce N z)) =
      Ideal.Quotient.mk _ (U.tensorMul N z) := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. If the divisors belonging to distinct primes are
disjoint, `D / b_r M_r → F / G_r` is an isomorphism. -/
theorem tensorLevelMul_isIso (hs : G.Separated) (r : ℕ+) : IsIso (tensorLevelMul U N r) := by
  have hb := U.tensorMul_bijective N hs
  have hc : (N.factorialLevel .primePower U.base_le_K r).comap (mulAlg U N) =
      U.tensorWeighted N r := by
    rw [← U.weighted_eq_factorialLevel]
    exact U.tensorMul_weighted N hs r
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨Ideal.quotientMap_injective' (H := mulAlg_level U N r) hc.le, ?_⟩
  exact Ideal.quotientMap_surjective (f := (mulAlg U N).toRingHom)
    (H := mulAlg_level U N r) hb.2

end Multiplication

/-! ### The diagrams on the index category of the site -/

section Diagrams

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] (N : Normalized G)

/-- The underlying substitution of the identity of a presentation is the identity. -/
theorem chartSubst_id (C : Chart f) (a : SimplexCategory) :
    (Basis.chartSubst f (𝟙 C) (𝟙 a)).hom = AlgHom.id A _ :=
  MvPolynomial.rename_id

/-- The underlying substitutions compose. -/
theorem chartSubst_comp {C D E : Chart f} {a b c : SimplexCategory} (g : C ⟶ D) (h : D ⟶ E)
    (θ : a ⟶ b) (η : b ⟶ c) : (Basis.chartSubst f (g ≫ h) (θ ≫ η)).hom =
      (Basis.chartSubst f h η).hom.comp (Basis.chartSubst f g θ).hom :=
  AlgHom.ext fun x =>
    (MvPolynomial.rename_rename (Chart.substitute g θ) (Chart.substitute h η) x).symm

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The diagram
`(U, V, a, r) ↦ (D^a_{U,V} / D^a_{U,V}[S-tors]) / b_r M_r` on the indices of the site. -/
@[expose] def reducedLevels : Index f ⥤ CommAlgCat.{u} A where
  obj i := reducedLevel (Basis.chartPresentation f i.1.1 i.1.2.len) N (OrderDual.ofDual i.2)
  map g := reducedLevelMap N (Basis.chartSubst f g.1.1 g.1.2) (leOfHom g.2)
  map_id i := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun t => Ideal.Quotient.mk _ (ADIV.AllOrders.Presentation.reduce _ N t))
      (tensorMap_eq_id N _ (chartSubst_id f _ _) x)
  map_comp g h := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun t => Ideal.Quotient.mk _ (ADIV.AllOrders.Presentation.reduce _ N t))
      (tensorMap_eq_comp N _ _ _ (chartSubst_comp f _ _ _ _) x)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The diagram `(U, V, a, r) ↦ D^a_{U,V} / b_r M_r`
on the indices of the site, formed with `D` itself. -/
@[expose] def tensorLevels : Index f ⥤ CommAlgCat.{u} A where
  obj i := tensorLevel (Basis.chartPresentation f i.1.1 i.1.2.len) N (OrderDual.ofDual i.2)
  map g := tensorLevelMap N (Basis.chartSubst f g.1.1 g.1.2) (leOfHom g.2)
  map_id i := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) (tensorMap_eq_id N _ (chartSubst_id f _ _) x)
  map_comp g h := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _)
      (tensorMap_eq_comp N _ _ _ (chartSubst_comp f _ _ _ _) x)

/-- On the charts the map of Adams algebras of a substitution is `Normalized.adamsMap`. -/
theorem chartSubst_map {C D : Chart f} {a b : SimplexCategory} (g : C ⟶ D) (θ : a ⟶ b)
    (z : adams N (C.Variables a.len) .primePower (C.kernel a.len)) :
    (Basis.chartSubst f g θ).map N .primePower z =
      N.adamsMap .primePower (Chart.substitute g θ) (Chart.kernel_substitute g θ) z := by rfl

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Multiplication of fractions on the whole diagram:
the maps `D / b_r M_r → F / G_r = B^a_{U,V,r}`, naturally in `(U, V, a, r)`. -/
@[expose] def tensorLevelsMul : tensorLevels f N ⟶ levelFunctor f N .primePower where
  app i := tensorLevelMul (Basis.chartPresentation f i.1.1 i.1.2.len) N (OrderDual.ofDual i.2)
  naturality i j g := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk _) ((Basis.chartSubst f g.1.1 g.1.2).tensorMul_map N x)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. "The assertion follows by taking these quotients
on all the successive diagonals": the diagrams of the rings `(D / D[S-tors]) / b_r M_r` and
`B^a_{U,V,r} = F / G_r` are isomorphic, by multiplication of fractions. -/
@[expose] def reducedLevelsIso : reducedLevels f N ≅ levelFunctor f N .primePower :=
  NatIso.ofComponents
    (fun i => reducedLevelIso (Basis.chartPresentation f i.1.1 i.1.2.len) N (OrderDual.ofDual i.2))
    (fun {i j} g => by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (Ideal.Quotient.mk _)
        ((Basis.chartSubst f g.1.1 g.1.2).changeEnvelope_map N x))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. "If the divisors belonging to distinct primes are
disjoint, we may use `D` itself": the diagrams of the rings `D / b_r M_r` and `B^a_{U,V,r}` are
isomorphic, by multiplication of fractions. -/
@[expose] def tensorLevelsIso (hs : G.Separated) :
    tensorLevels f N ≅ levelFunctor f N .primePower :=
  haveI : ∀ i, IsIso ((tensorLevelsMul f N).app i) := fun _ => tensorLevelMul_isIso _ N hs _
  haveI : IsIso (tensorLevelsMul f N) := NatIso.isIso_of_isIso_app _
  asIso (tensorLevelsMul f N)

/-- The isomorphism for `D` is multiplication of fractions. -/
theorem tensorLevelsIso_hom (hs : G.Separated) :
    (tensorLevelsIso f N hs).hom = tensorLevelsMul f N := by rfl

/-- The isomorphism for `D / D[S-tors]` at an index, on the class of `z ∈ D`, is the class of
`μ(z)`. -/
theorem reducedLevelsIso_mk (i : Index f)
    (z : (Basis.chartPresentation f i.1.1 i.1.2.len).tensor N) :
    ((reducedLevelsIso f N).hom.app i).hom (Ideal.Quotient.mk _
        ((Basis.chartPresentation f i.1.1 i.1.2.len).reduce N z)) =
      Ideal.Quotient.mk (N.factorialLevel .primePower
        (Basis.chartPresentation f i.1.1 i.1.2.len).base_le_K (OrderDual.ofDual i.2))
        ((Basis.chartPresentation f i.1.1 i.1.2.len).tensorMul N z) := by rfl

/-- The isomorphism for `D` at an index, on the class of `z ∈ D`, is the class of `μ(z)`. -/
theorem tensorLevelsIso_mk (hs : G.Separated) (i : Index f)
    (z : (Basis.chartPresentation f i.1.1 i.1.2.len).tensor N) :
    ((tensorLevelsIso f N hs).hom.app i).hom (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk (N.factorialLevel .primePower
        (Basis.chartPresentation f i.1.1 i.1.2.len).base_le_K (OrderDual.ofDual i.2))
        ((Basis.chartPresentation f i.1.1 i.1.2.len).tensorMul N z) := by rfl

end Diagrams

end Masullo.PartII.Chapter2.ChangeOfEnvelope
