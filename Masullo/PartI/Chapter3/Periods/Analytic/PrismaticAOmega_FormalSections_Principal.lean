module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Descent

/-!
# Principal formal opens and two-element coverings

Paper: BMS Proposition 9.14, pp. 77–80. The principal opens of an affine formal model form a
basis closed under finite intersections. A presheaf of modules on them whose sections are
determined on every two-element covering, and which vanishes on the empty open, is separated
for all coverings. Hence descent for complexes only has to be tested on two-element coverings.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TopologicalSpace
open Masullo.ADI.Scholze Analytification
open scoped NormedField Valued

section Basis

variable {X : Type} [TopologicalSpace X] (𝓑 : Set (Opens X))

/-- The category of the open subsets belonging to a given family. -/
@[expose] def BasisOpens : Type 1 := ObjectProperty.FullSubcategory fun U : FormalOpens X =>
    U.down ∈ 𝓑

instance basisOpensCategory : Category.{0} (BasisOpens 𝓑) :=
  inferInstanceAs (Category.{0} (ObjectProperty.FullSubcategory _))

/-- The inclusion of the family into all open subsets. -/
@[expose] def basisInclusion : BasisOpens 𝓑 ⥤ FormalOpens X := ObjectProperty.ι _

variable {𝓑}

/-- The open subset underlying an object of the family. -/
@[expose] def BasisOpens.open (b : BasisOpens 𝓑) : Opens X := b.obj.down

/-- Inclusions of open subsets are morphisms of the family. -/
@[expose] def basisHom {b c : BasisOpens 𝓑} (h : b.open ≤ c.open) : b ⟶ c :=
  ObjectProperty.homMk (homOfLE h : b.obj ⟶ c.obj)

theorem basis_le {b c : BasisOpens 𝓑} (f : b ⟶ c) : b.open ≤ c.open :=
  leOfHom ((formalEquiv X).inverse.map f.hom)

instance basisHomSubsingleton (b c : BasisOpens 𝓑) : Subsingleton (b ⟶ c) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim (α := (b.obj ⟶ c.obj)) _ _)⟩

variable (𝓑)

/-- Coverings of members of the family by members of the family, tested on points. -/
@[expose] def basisTopology (h : Opens.IsBasis 𝓑) : GrothendieckTopology (BasisOpens 𝓑) where
  sieves b := {S | ∀ x ∈ b.open, ∃ (V : BasisOpens 𝓑) (g : V ⟶ b), S g ∧ x ∈ V.open}
  top_mem' _ _ hx := ⟨_, 𝟙 _, trivial, hx⟩
  pullback_stable' b c S f hS y hy := by
    obtain ⟨U, g, hg, hu⟩ := hS y (basis_le f hy)
    obtain ⟨W, hW, hyW, hle⟩ := Opens.isBasis_iff_nbhd.mp h (U := U.open ⊓ c.open) ⟨hu, hy⟩
    let W' : BasisOpens 𝓑 := ⟨⟨W⟩, hW⟩
    refine ⟨W', basisHom (hle.trans inf_le_right), ?_, hyW⟩
    change S (_ ≫ f)
    rw [Subsingleton.elim (basisHom (b := W') (hle.trans inf_le_right) ≫ f)
      (basisHom (hle.trans inf_le_left) ≫ g)]
    exact S.downward_closed hg _
  transitive' b S hS R hR x hx := by
    obtain ⟨V, g, hg, hv⟩ := hS x hx
    obtain ⟨W, k, hk, hw⟩ := hR hg x hv
    exact ⟨W, k ≫ g, hk, hw⟩

variable {𝓑}

/-- The family is closed under finite intersections. -/
structure FiniteInter (𝓑 : Set (Opens X)) : Prop where
  top : ⊤ ∈ 𝓑
  inter : ∀ U ∈ 𝓑, ∀ V ∈ 𝓑, U ⊓ V ∈ 𝓑

theorem basisInclusion_flat (h𝓑 : FiniteInter 𝓑) : RepresentablyFlat (basisInclusion 𝓑) where
  cofiltered W := by
    have hs (a b : StructuredArrow W (basisInclusion 𝓑)) : Subsingleton (a ⟶ b) :=
      ⟨fun f g => StructuredArrow.hom_ext _ _ (Subsingleton.elim (α := (a.right ⟶ b.right)) _ _)⟩
    let t : StructuredArrow W (basisInclusion 𝓑) :=
      StructuredArrow.mk (Y := (⟨⟨⊤⟩, h𝓑.top⟩ : BasisOpens 𝓑))
        (homOfLE (show W.down ≤ ⊤ from le_top) : W ⟶ (⟨⊤⟩ : FormalOpens X))
    have : IsCofilteredOrEmpty (StructuredArrow W (basisInclusion 𝓑)) :=
      { cone_objs := fun a b => by
          let V : BasisOpens 𝓑 := ⟨⟨a.right.open ⊓ b.right.open⟩,
            h𝓑.inter _ a.right.property _ b.right.property⟩
          let c : StructuredArrow W (basisInclusion 𝓑) := StructuredArrow.mk (Y := V)
            (homOfLE (show W.down ≤ a.right.open ⊓ b.right.open from
              le_inf (leOfHom ((formalEquiv X).inverse.map a.hom))
                (leOfHom ((formalEquiv X).inverse.map b.hom))) : W ⟶ V.obj)
          exact ⟨c, StructuredArrow.homMk (basisHom (b := V) inf_le_left)
              (Subsingleton.elim (α := (W ⟶ a.right.obj)) _ _),
            StructuredArrow.homMk (basisHom (b := V) inf_le_right)
              (Subsingleton.elim (α := (W ⟶ b.right.obj)) _ _), trivial⟩
        cone_maps := fun a b f g => ⟨a, 𝟙 a, Subsingleton.elim _ _⟩ }
    exact { nonempty := ⟨t⟩ }

theorem basisInclusion_continuous (h : Opens.IsBasis 𝓑) (h𝓑 : FiniteInter 𝓑) :
    (basisInclusion 𝓑).IsContinuous (basisTopology 𝓑 h) (liftedTopology X) := by
  have := basisInclusion_flat h𝓑
  apply Functor.isContinuous_iff_coverPreserving.mpr
  constructor
  intro b S hS x hx
  obtain ⟨V, g, hg, hv⟩ := hS x hx
  exact ⟨V.obj, g.hom, ⟨V, g, 𝟙 _, hg, (Category.id_comp _).symm⟩, hv⟩

theorem basisInclusion_cocontinuous (h : Opens.IsBasis 𝓑) :
    (basisInclusion 𝓑).IsCocontinuous (basisTopology 𝓑 h) (liftedTopology X) where
  cover_lift {b S} hS := by
    intro x hx
    obtain ⟨U, g, hg, hu⟩ := hS x hx
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.mp h (U := U.down ⊓ b.open) ⟨hu, hx⟩
    let W' : BasisOpens 𝓑 := ⟨⟨W⟩, hW⟩
    refine ⟨W', basisHom (hle.trans inf_le_right), ?_, hxW⟩
    change S ((basisInclusion 𝓑).map _)
    have e : (basisInclusion 𝓑).map (basisHom (b := W') (c := b) (hle.trans inf_le_right)) =
        (homOfLE (hle.trans inf_le_left) : W'.obj ⟶ U) ≫ g :=
      Subsingleton.elim (α := (W'.obj ⟶ b.obj)) _ _
    rw [e]
    exact S.downward_closed hg (homOfLE (hle.trans inf_le_left) : W'.obj ⟶ U)

/-- The sieve of all members of the family contained in `V` or in `W`. -/
@[expose] def pairSieve (b V W : BasisOpens 𝓑) : Sieve b where
  arrows Z _ := Z.open ≤ V.open ∨ Z.open ≤ W.open
  downward_closed hf g := hf.imp (basis_le g).trans (basis_le g).trans

variable (𝓑) in
/-- Two-element coverings by members of the family, together with the empty covering of the
empty open. -/
@[expose] def pairCovers (b : BasisOpens 𝓑) : Set (Sieve b) :=
  {S | (∃ V W : BasisOpens 𝓑, V.open ≤ b.open ∧ W.open ≤ b.open ∧ b.open ≤ V.open ⊔ W.open ∧
    S = pairSieve b V W) ∨ (b.open = ⊥ ∧ S = ⊥)}

theorem pairCovers_covering (h : Opens.IsBasis 𝓑) (b : BasisOpens 𝓑) (S : Sieve b)
    (hS : S ∈ pairCovers 𝓑 b) :
    S ∈ basisTopology 𝓑 h b := by
  intro x hx
  rcases hS with ⟨V, W, hV, hW, hb, rfl⟩ | ⟨hb, rfl⟩
  · rcases hb hx with hx | hx
    · exact ⟨V, basisHom hV, Or.inl le_rfl, hx⟩
    · exact ⟨W, basisHom hW, Or.inr le_rfl, hx⟩
  · rw [hb] at hx
    exact hx.elim

/-- A section vanishes on a smaller open if it vanishes on a larger one. -/
theorem restrict_zero {A : Type 1} [CommRing A] {F : (BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A}
    {b U V : BasisOpens 𝓑} (x : F.obj (op b)) (f : U ⟶ b) (g : V ⟶ b) (hU : V.open ≤ U.open)
    (hx : F.map f.op x = 0) : F.map g.op x = 0 := by
  have e : g = basisHom hU ≫ f := Subsingleton.elim _ _
  have h := congrArg (fun q => q x) (F.map_comp f.op (basisHom hU).op)
  rw [e]
  refine h.trans ?_
  change F.map (basisHom hU).op (F.map f.op x) = 0
  rw [hx, map_zero]

end Basis

section Principal

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {R : Type} [CommRing R] (φ : 𝒪[K] →+* R)

/-- The principal open of the formal model defined by an element of the ring. -/
@[expose] def principalOpen (f : R) : Opens (formalSpace (Analytification.sp φ)) :=
  ⟨{y | f ∉ y.1.asIdeal}, (PrimeSpectrum.basicOpen f).isOpen.preimage continuous_subtypeVal⟩

/-- The family of the principal opens of an affine formal model. -/
@[expose] def principalOpens : Set (Opens (formalSpace (Analytification.sp φ))) :=
  Set.range (principalOpen φ)

variable {φ}

theorem mem_principalOpen {f : R} {y : formalSpace (Analytification.sp φ)} :
    y ∈ principalOpen φ f ↔ f ∉ y.1.asIdeal := Iff.rfl

theorem principalOpen_mul (f g : R) :
    principalOpen φ (f * g) = principalOpen φ f ⊓ principalOpen φ g := by
  ext y
  change f * g ∉ y.1.asIdeal ↔ f ∉ y.1.asIdeal ∧ g ∉ y.1.asIdeal
  rw [y.1.isPrime.mul_mem_iff_mem_or_mem, not_or]

variable (φ) in
theorem principalOpens_inter : FiniteInter (principalOpens φ) where
  top := ⟨1, by
    ext y
    exact iff_of_true (y.1.isPrime.one_notMem) trivial⟩
  inter := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    exact ⟨f * g, principalOpen_mul f g⟩

variable (φ) in
theorem principalOpens_basis : Opens.IsBasis (principalOpens φ) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U y hy
  obtain ⟨V, hV, hU⟩ := isOpen_induced_iff.mp U.isOpen
  have hy' : y.1 ∈ V := (Set.ext_iff.mp hU y).mpr hy
  obtain ⟨_, ⟨f, rfl⟩, hf, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy' hV
  exact ⟨principalOpen φ f, ⟨f, rfl⟩, hf, fun z hz => (Set.ext_iff.mp hU z).mp (hle hz)⟩

variable (φ) in
/-- A principal open as an object of the basis. -/
@[expose] def principalObj (f : R) : BasisOpens (principalOpens φ) :=
  ⟨⟨principalOpen φ f⟩, ⟨f, rfl⟩⟩

theorem principalObj_open (f : R) : (principalObj φ f).open = principalOpen φ f := rfl

/-- A presheaf on the principal opens which is separated for two-element coverings and
vanishes on the empty open is separated for all coverings. The elements on whose principal
opens a given section vanishes form an ideal. -/
theorem principal_generates (A : Type 1) [CommRing A] :
    Generates A (basisTopology (principalOpens φ) (principalOpens_basis φ))
      (pairCovers (principalOpens φ)) where
  covering := pairCovers_covering _
  separated F hF := by
    intro b S hS x hx
    obtain ⟨s, hs⟩ : ∃ s, principalOpen φ s = b.open := b.property
    have hle (f : R) : (principalObj φ (s * f)).open ≤ b.open := by
      rw [principalObj_open, principalOpen_mul, hs]
      exact inf_le_left
    have hz {f : R} (hf : F.map (basisHom (hle f)).op x = 0) {Z : BasisOpens (principalOpens φ)}
        (g : Z ⟶ b) (hZ : Z.open ≤ principalOpen φ f) : F.map g.op x = 0 := by
      refine restrict_zero x (basisHom (hle f)) g ?_ hf
      rw [principalObj_open, principalOpen_mul, hs]
      exact le_inf (basis_le g) hZ
    have hr {Y Z : BasisOpens (principalOpens φ)} (g : Y ⟶ b) (k : Z ⟶ Y) :
        F.map k.op (F.map g.op x) = F.map (k ≫ g).op x :=
      (congrArg (fun q => q x) (F.map_comp g.op k.op)).symm
    let I : Ideal R :=
      { carrier := {f | F.map (basisHom (hle f)).op x = 0}
        zero_mem' := by
          refine hF _ ⊥ (Or.inr ⟨?_, rfl⟩) _ fun V f hf => hf.elim
          rw [principalObj_open, mul_zero]
          ext y
          exact iff_of_false (fun h => h (Ideal.zero_mem _)) id
        add_mem' := by
          intro f g hf hg
          let c := principalObj φ (s * (f + g))
          refine hF c (pairSieve c (principalObj φ (s * (f + g) * f))
            (principalObj φ (s * (f + g) * g))) (Or.inl ⟨_, _, ?_, ?_, ?_, rfl⟩) _ ?_
          · rw [principalObj_open, principalOpen_mul (s * (f + g)) f]
            exact inf_le_left
          · rw [principalObj_open, principalOpen_mul (s * (f + g)) g]
            exact inf_le_left
          · intro y hy
            by_cases h : f ∈ y.1.asIdeal
            · refine Or.inr ?_
              change y ∈ principalOpen φ (s * (f + g) * g)
              rw [principalOpen_mul]
              refine ⟨hy, fun hg => hy ?_⟩
              exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ h hg)
            · refine Or.inl ?_
              change y ∈ principalOpen φ (s * (f + g) * f)
              rw [principalOpen_mul]
              exact ⟨hy, h⟩
          · intro Z k hk
            rw [hr]
            rcases hk with hk | hk
            · refine hz hf _ (hk.trans ?_)
              rw [principalObj_open, principalOpen_mul]
              exact inf_le_right
            · refine hz hg _ (hk.trans ?_)
              rw [principalObj_open, principalOpen_mul]
              exact inf_le_right
        smul_mem' := by
          intro r f hf
          refine hz hf _ ?_
          rw [principalObj_open, smul_eq_mul, principalOpen_mul, principalOpen_mul]
          exact inf_le_right.trans inf_le_right }
    have hI (f : R) (hf : f ∈ I) (Z : BasisOpens (principalOpens φ)) (g : Z ⟶ b)
        (hZ : Z.open ≤ principalOpen φ f) : F.map g.op x = 0 := hz hf g hZ
    by_contra hn
    have hd : Disjoint (I : Set R) (Submonoid.powers s) := by
      rw [Set.disjoint_left]
      rintro _ hf ⟨n, rfl⟩
      apply hn
      have h := hI (s ^ n) hf b (𝟙 b) (by
        rw [← hs]
        intro y hy h
        exact hy (y.1.isPrime.mem_of_pow_mem n h))
      exact (congrArg (fun q => q x) (F.map_id (op b))).symm.trans h
    obtain ⟨P, hP, hIP, hPs⟩ := Ideal.exists_le_prime_disjoint I _ hd
    let y : formalSpace (Analytification.sp φ) := ⟨⟨P, hP⟩, fun a ha => by
      change φ a ∈ P
      apply hIP
      refine hF _ ⊥ (Or.inr ⟨?_, rfl⟩) _ fun V f hf => hf.elim
      rw [principalObj_open, principalOpen_mul]
      ext z
      exact iff_of_false (fun h => h.2 (z.2 a ha)) id⟩
    have hy : y ∈ b.open := by
      rw [← hs]
      exact fun h => Set.disjoint_left.mp hPs h (Submonoid.mem_powers s)
    obtain ⟨V, g, hg, hv⟩ := hS y hy
    obtain ⟨f, hf⟩ : ∃ f, principalOpen φ f = V.open := V.property
    have hfI : f ∈ I := by
      refine restrict_zero x g (basisHom (hle f)) ?_ (hx g hg)
      rw [principalObj_open, principalOpen_mul, hf]
      exact inf_le_right
    rw [← hf] at hv
    exact hv (hIP hfI)

end Principal

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
