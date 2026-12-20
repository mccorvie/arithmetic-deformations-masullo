module

public import Masullo.PartII.Chapter2.UncompletedSite
public import Masullo.PartII.Chapter2.UncompletedCrystals.StratifyMonoidal

/-! # The rings `B^a_{U,V,r}` as a diagram for the stratification engine

Complete, Part II, §II.2.2.1, p. 160. The index category of the engine modules
`UncompletedCrystals/{Transport,Stratify,...}` is `K = Chart f × ℕ+ᵒᵈ`, the pairs `c = ((U, V), r)`,
and the diagram of rings is `(c, [a]) ↦ B^a_c = B^a_{U,V,r}`, a functor on
`((K × SimplexCategory)ᵒᵖ)ᵒᵖ`.

The diagram is built from the whole charts `T_i = Spec B^a_{U,V,r}` of the site
`𝒫_fac(X/A)` of `Masullo.PartII.Chapter2.UncompletedSite`, namely as the composite of the
reindexing `((U, V, r), [a]) ↦ ((U, V), [a], r)`, the functor `i ↦ T_i` of `Index f` into the site
(`EtaleChart.wholeMap` on arrows) and the structure presheaf `O_fac`. In this way the restriction of
crystals on `𝒫_fac(X/A)` to the whole charts is the pushforward of presheaves of modules along the
functor `levelSite`, which is what the stratification of
`Masullo.PartII.Chapter2.UncompletedCrystals.Stratify` is applied to (`SiteCrystals`).

Nothing about the base is redefined: `A`, `G`, `N`, `k` are those of
`Masullo.ADIV.AllOrders` (`Prism`, `Normalized`, `Choice`), and the rings are those of
`Chart.Level`. The characterizing lemmas `chartLevelRing_eq` and `chartLevelMap_eq` identify the
engine's `degRing` and `degMap` with `Chart.Level` and `Chart.levelMap`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open AlgebraicGeometry CategoryTheory Opposite

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete §II.2.2.1, p. 160. The index `((U, V, r), [a]) ↦ ((U, V), [a], r)` of the site,
from the pairs `c = ((U, V), r)` and the simplicial degrees used by the engine. -/
@[expose] def levelReindex : ((Chart f × ℕ+ᵒᵈ) × SimplexCategory) ⥤ Index f where
  obj c := ((c.1.1, c.2), c.1.2)
  map g := ((g.1.1, g.2), g.1.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The maps `T_{i'} → T_i` of whole charts preserve identities. -/
theorem wholeMap_id (i : Index f) : EtaleChart.wholeMap N k (𝟙 i) = 𝟙 _ := by
  refine EtaleChart.Hom.ext rfl ?_
  exact congrArg (fun t => CommRingCat.ofHom t.hom.toRingHom) ((levelFunctor f N k).map_id i)

/-- The maps `T_{i'} → T_i` of whole charts compose. -/
theorem wholeMap_comp {i j l : Index f} (g : i ⟶ j) (h : j ⟶ l) :
    EtaleChart.wholeMap N k (g ≫ h) = EtaleChart.wholeMap N k h ≫ EtaleChart.wholeMap N k g := by
  refine EtaleChart.Hom.ext rfl ?_
  exact congrArg (fun t => CommRingCat.ofHom t.hom.toRingHom) ((levelFunctor f N k).map_comp g h)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. The whole charts `i ↦ (i, T_i)` of the site
`𝒫_fac(X/A)`, as a functor on the opposite of the index category (the arrows of `Index f` point in
the direction of ring maps, those of the site in the direction of the maps of schemes). -/
@[expose] def wholeDiagram : (Index f)ᵒᵖ ⥤ EtaleChart f N k where
  obj i := EtaleChart.whole N k i.unop
  map g := EtaleChart.wholeMap N k g.unop
  map_id i := wholeMap_id f N k i.unop
  map_comp g h := wholeMap_comp f N k h.unop g.unop

/-- Paper: Complete §II.2.2.1, p. 160. The whole charts `T_{U,V,a,r}` indexed by the simplicial
degrees of the engine: the functor `(K × Δ)ᵒᵖ → 𝒫_fac(X/A)` along which crystals are restricted. -/
@[expose] def levelSite : ((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ ⥤ EtaleChart f N k :=
  (levelReindex f).op ⋙ wholeDiagram f N k

/-- Paper: Complete §II.2.2.1, p. 160. The diagram of rings `(c, [a]) ↦ B^a_c = B^a_{U,V,r}` for
`K = Chart f × ℕ+ᵒᵈ`, on which the engine modules are instantiated: the restriction of the structure
presheaf `O_fac` of `𝒫_fac(X/A)` to the whole charts. -/
@[expose] def levelRings : (((Chart f × ℕ+ᵒᵈ) × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  (levelSite f N k).op ⋙ EtaleChart.sections f N k

/-- Paper: Complete §II.2.2.1, p. 160. The ring `B^a_{U,V,r}` of the diagram `levelRings`, with
`c = ((U, V), r)`. -/
@[expose] def chartLevelRing (C : Chart f) (a : ℕ) (r : ℕ+) : CommRingCat.{u} :=
  degRing (levelRings f N k) (C, OrderDual.toDual r) a

/-- Characterizing lemma for `chartLevelRing`: it is the ring `B^a_{U,V,r} = F^a_{U,V}/G_r` of
Definition II.2.1.1.1. -/
theorem chartLevelRing_eq (C : Chart f) (a : ℕ) (r : ℕ+) :
    chartLevelRing f N k C a r = CommRingCat.of (C.Level N k a r) := by rfl

/-- Paper: Complete §II.2.2.1, p. 160. The map `B^a_{U,V,r} → B^b_{U',V',s}` given by an arrow
`(U, V) → (U', V')`, an inequality `s ≤ r` and a monotone map `θ : [a] → [b]`. -/
@[expose] def chartLevelMap {C C' : Chart f} (g : C ⟶ C') {r s : ℕ+} (h : s ≤ r) {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    chartLevelRing f N k C a r →+* chartLevelRing f N k C' b s :=
  degMap (levelRings f N k) (c := (C, OrderDual.toDual r)) (c' := (C', OrderDual.toDual s))
    (g, homOfLE h) θ

/-- Characterizing lemma for `chartLevelMap`: it is the map `Chart.levelMap` of
Definition II.2.1.1.1, `T_{j,v} ↦ T_{θ(j), g^* v}` followed by the reduction modulo `G_s`. -/
theorem chartLevelMap_eq {C C' : Chart f} (g : C ⟶ C') {r s : ℕ+} (h : s ≤ r) {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    chartLevelMap f N k g h θ = (Chart.levelMap N k g θ h).hom.toRingHom := by rfl

/-- The position maps of the diagram `levelRings` at `(U, V, r)` are the maps
`B^0 → B^a`, `T_{0,v} ↦ T_{i,v}`, of `Chart.levelMap` along the constant map `[0] → [a]` at `i`. -/
theorem posMap_levelRings_eq (C : Chart f) (r : ℕ+) (a : ℕ) (i : Fin (a + 1)) :
    posMap (levelRings f N k) (C, OrderDual.toDual r) a i =
      (Chart.levelMap N k (𝟙 C) (SimplexCategory.const (SimplexCategory.mk 0)
        (SimplexCategory.mk a) i) (le_refl r)).hom.toRingHom := by rfl

/-! ### Relabelling of positions

The substitutions `T_{j,v} ↦ T_{ρ(j), v}` for arbitrary (not necessarily order preserving) maps `ρ`
of positions preserve the kernel of evaluation, since the evaluation `T_{j,v} ↦ v` does not depend
on `j`; hence they induce ring maps `B^a_{U,V,r} → B^b_{U,V,r}` (`Normalized.adamsMap_level` accepts
arbitrary variable functions preserving the presentation ideals). They are used for the
substitutions of positions in the proof of Theorem II.2.2.2.2. -/

namespace Chart

variable {f N k}

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The substitution `T_{j,v} ↦ T_{ρ(j), v}` of
positions, for an arbitrary map `ρ : Fin (a + 1) → Fin (b + 1)`. -/
@[expose] def relabel (C : Chart f) {a b : ℕ} (ρ : Fin (a + 1) → Fin (b + 1)) :
    C.Variables a → C.Variables b :=
  fun i => (ρ i.1, i.2)

/-- Relabelling is compatible with evaluation on the diagonals. -/
theorem evaluation_relabel (C : Chart f) {a b : ℕ} (ρ : Fin (a + 1) → Fin (b + 1))
    (x : MvPolynomial (C.Variables a) A) :
    C.evaluation b (MvPolynomial.rename (relabel C ρ) x) = C.evaluation a x := by
  have h : (C.evaluation b).comp (MvPolynomial.rename (R := A) (relabel C ρ)).toRingHom =
      C.evaluation a := by
    refine MvPolynomial.ringHom_ext (fun y => ?_) (fun i => ?_)
    · change C.evaluation b (MvPolynomial.rename _ (MvPolynomial.C y)) =
        C.evaluation a (MvPolynomial.C y)
      rw [MvPolynomial.rename_C, evaluation, evaluation, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_C]
    · change C.evaluation b (MvPolynomial.rename _ (MvPolynomial.X i)) =
        C.evaluation a (MvPolynomial.X i)
      rw [MvPolynomial.rename_X, evaluation, evaluation, MvPolynomial.eval₂Hom_X',
        MvPolynomial.eval₂Hom_X']
      rfl
  exact RingHom.congr_fun h x

/-- Relabelling preserves the kernels of the presentations. -/
theorem kernel_relabel (C : Chart f) {a b : ℕ} (ρ : Fin (a + 1) → Fin (b + 1)) :
    C.kernel a ≤ (C.kernel b).comap (MvPolynomial.rename (R := A) (relabel C ρ)) := by
  intro x hx
  change C.evaluation b (MvPolynomial.rename _ x) = 0
  rw [evaluation_relabel, show C.evaluation a x = 0 from hx]

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The map `B^a_{U,V,r} → B^b_{U,V,r}` of the
substitution `T_{j,v} ↦ T_{ρ(j), v}`, for an arbitrary map `ρ` of positions. -/
@[expose] def levelRelabel (C : Chart f) {a b : ℕ} (ρ : Fin (a + 1) → Fin (b + 1)) (r : ℕ+) :
    C.Level N k a r ⟶ C.Level N k b r :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _
    (N.adamsMap k (relabel C ρ) (kernel_relabel C ρ))
    (N.adamsMap_level k (C.ideal_le_kernel a) (C.ideal_le_kernel b) _
      (kernel_relabel C ρ) (le_refl r)))

/-- Characterizing lemma for `levelRelabel` on classes. -/
theorem levelRelabel_mk (C : Chart f) {a b : ℕ} (ρ : Fin (a + 1) → Fin (b + 1)) (r : ℕ+)
    (x : ADIV.AllOrders.adams N (C.Variables a) k (C.kernel a)) :
    (levelRelabel (N := N) (k := k) C ρ r).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (N.adamsMap k (relabel C ρ) (kernel_relabel C ρ) x) := by rfl

private theorem ii22Fix_adamsMap_congr {σ τ : Type u} {K : Ideal (MvPolynomial σ A)}
    {K' : Ideal (MvPolynomial τ A)} {ρ ρ' : σ → τ} (h : ρ = ρ')
    (hρ : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ))
    (hρ' : K ≤ K'.comap (MvPolynomial.rename (R := A) ρ')) :
    N.adamsMap k ρ hρ = N.adamsMap k ρ' hρ' := by
  subst h
  rfl

/-- The relabelling of the position map of an order preserving map `θ` is the transition map
`Chart.levelMap` of the identity of the presentation. -/
theorem levelMap_id_eq_levelRelabel (C : Chart f) {a b : SimplexCategory} (θ : a ⟶ b) (r : ℕ+) :
    levelMap N k (𝟙 C) θ (le_refl r) =
      levelRelabel (N := N) (k := k) C (θ.toOrderHom : Fin (a.len + 1) → Fin (b.len + 1)) r := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (levelMap_mk N k _ _ _ x).trans ((congrArg (Ideal.Quotient.mk _) ?_).trans
    (levelRelabel_mk C _ r x).symm)
  exact congrArg (fun F => F x) (ii22Fix_adamsMap_congr (N := N) (k := k)
    (funext fun i => rfl) (kernel_substitute (𝟙 C) θ) (kernel_relabel C _))

/-- Relabellings compose. -/
theorem levelRelabel_comp (C : Chart f) {a b d : ℕ} (ρ : Fin (a + 1) → Fin (b + 1))
    (ρ' : Fin (b + 1) → Fin (d + 1)) (r : ℕ+) :
    levelRelabel (N := N) (k := k) C ρ r ≫ levelRelabel (N := N) (k := k) C ρ' r =
      levelRelabel (N := N) (k := k) C (ρ' ∘ ρ) r := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (congrArg (levelRelabel (N := N) (k := k) C ρ' r).hom
    (levelRelabel_mk C ρ r x)).trans ((levelRelabel_mk C ρ' r _).trans
    ((congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)).trans (levelRelabel_mk C _ r x).symm))
  exact (RingHom.congr_fun (N.renameLocalization_comp (relabel C ρ) (relabel C ρ')) x.val).symm

end Chart

variable {f N k} in
/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. The ring map `B^a_{U,V,r} → B^b_{U,V,r}` of
the substitution `T_{j,v} ↦ T_{ρ(j), v}` of positions, on the rings of the diagram `levelRings`. -/
@[expose] def levelRingsRelabel (C : Chart f) (r : ℕ+) {a b : ℕ}
    (ρ : Fin (a + 1) → Fin (b + 1)) :
    degRing (levelRings f N k) (C, OrderDual.toDual r) a →+*
      degRing (levelRings f N k) (C, OrderDual.toDual r) b :=
  (Chart.levelRelabel (N := N) (k := k) C ρ r).hom.toRingHom

variable {f N k} in
/-- Relabelling of the diagram rings composes. -/
theorem levelRingsRelabel_comp (C : Chart f) (r : ℕ+) {a b d : ℕ}
    (ρ : Fin (a + 1) → Fin (b + 1)) (ρ' : Fin (b + 1) → Fin (d + 1)) :
    (levelRingsRelabel (N := N) (k := k) C r ρ').comp (levelRingsRelabel (N := N) (k := k) C r ρ) =
      levelRingsRelabel (N := N) (k := k) C r (ρ' ∘ ρ) := by
  refine RingHom.ext fun x => ?_
  exact congrArg (fun F => F.hom x) (Chart.levelRelabel_comp (N := N) (k := k) C ρ ρ' r)

variable {f N k} in
/-- Relabelling by the identity is the identity. -/
theorem levelRingsRelabel_id (C : Chart f) (r : ℕ+) (a : ℕ) :
    levelRingsRelabel (N := N) (k := k) C r (id : Fin (a + 1) → Fin (a + 1)) = RingHom.id _ := by
  have h := Chart.levelMap_id N k C (SimplexCategory.mk a) r
  rw [Chart.levelMap_id_eq_levelRelabel] at h
  exact RingHom.ext fun x => congrArg (fun F => F.hom x) h

variable {f N k} in
/-- The maps of the diagram `levelRings` over the identity of the presentation and of the level are
the relabellings by the underlying maps of positions. -/
theorem degMap_levelRings_id_eq (C : Chart f) (r : ℕ+) {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    degMap (levelRings f N k) (𝟙 (C, OrderDual.toDual r)) θ =
      levelRingsRelabel (N := N) (k := k) C r (θ.toOrderHom : Fin (a + 1) → Fin (b + 1)) := by
  refine RingHom.ext fun x => ?_
  exact congrArg (fun F => F.hom x)
    (Chart.levelMap_id_eq_levelRelabel (N := N) (k := k) C θ r)

end Masullo.PartII.Chapter2
