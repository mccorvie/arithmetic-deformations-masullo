module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Fibre
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

/-!
# The slice relative to a base

Let `p : X ⟶ S` be a map of simplicial sets and let `F : S ⊗ K ⟶ X` be a family of diagrams in the
fibres. A simplex of the relative slice over a simplex `β` of `S` is a cone over `F` whose
vertex part is parametrized by `β`. Maps to the relative slice over `z : Z ⟶ S` are the maps from
the relative join of `z` with `F`; in particular the sections of the relative slice are the cones
over `F` in the sections of `p`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section RelativeJoin

variable {K S X Y Y' Z Z' : SSet.{u}}

/-- The vertex part of `w` lies over the restriction of `y` to it. -/
@[expose] def Fits (z : Z ⟶ S) (y : Y ⟶ S) (w : Y ⟶ join Z K) : Prop :=
  ∀ ⦃T : SSet.{u}⦄ (a : T ⟶ Y) (n : T ⟶ Z), a ≫ w = n ≫ join.inl Z K → n ≫ z = a ≫ y

theorem Fits.comp {z : Z ⟶ S} {y : Y ⟶ S} {w : Y ⟶ join Z K} (h : Fits z y w) (a : Y' ⟶ Y) :
    Fits z (a ≫ y) (a ≫ w) := fun T b n hn ↦ by
  rw [← Category.assoc]
  exact h (b ≫ a) n (by rw [Category.assoc, hn])

theorem fits_of_simplices {z : Z ⟶ S} {y : Y ⟶ S} {w : Y ⟶ join Z K}
    (h : ∀ (m : SimplexCategory) (a : stdSimplex.obj m ⟶ Y), Fits z (a ≫ y) (a ≫ w)) :
    Fits z y w := fun T a n hn ↦ by
  ext ⟨m⟩ t
  have h₁ := h m (yonedaEquiv.symm t ≫ a) (𝟙 _) (yonedaEquiv.symm t ≫ n) (by
    rw [Category.id_comp, Category.assoc, hn, Category.assoc])
  have h₂ := congrArg yonedaEquiv h₁
  have h₃ : (n ≫ z).app _ t = (a ≫ y).app _ t := by
    simpa only [Category.id_comp, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      using h₂
  exact h₃

/-- A factorization of a map to a join through the vertex part of a map of joins. -/
theorem exists_vertex_part (g : Z ⟶ Z') {T : SSet.{u}} (w : T ⟶ join Z K) (n : T ⟶ Z')
    (h : w ≫ join.map g (𝟙 K) = n ≫ join.inl Z' K) :
    ∃ m : T ⟶ Z, w = m ≫ join.inl Z K ∧ m ≫ g = n := by
  have hw : w ≫ join.π Z K = SSet.const (stdSimplex.const 1 0 _) := by
    rw [← join.map_π g (𝟙 K), ← Category.assoc, h, Category.assoc, join.inl_π, comp_const]
  obtain ⟨m, rfl⟩ := join.exists_comp_inl_eq_iff.2 hw
  refine ⟨m, rfl, ?_⟩
  rw [← cancel_mono (join.inl Z' K), Category.assoc, ← h, Category.assoc, join.inl_map]

theorem Fits.map {z : Z ⟶ S} {z' : Z' ⟶ S} (g : Z ⟶ Z') (hg : g ≫ z' = z) {y : Y ⟶ S}
    {w : Y ⟶ join Z K} (h : Fits z y w) : Fits z' y (w ≫ join.map g (𝟙 K)) := fun T a n hn ↦ by
  obtain ⟨m, hm, rfl⟩ := exists_vertex_part g (a ≫ w) n (by rw [Category.assoc, hn])
  rw [Category.assoc, hg]
  exact h a m hm

theorem Fits.of_map {z : Z ⟶ S} {z' : Z' ⟶ S} (g : Z ⟶ Z') (hg : g ≫ z' = z) {y : Y ⟶ S}
    {w : Y ⟶ join Z K} (h : Fits z' y (w ≫ join.map g (𝟙 K))) : Fits z y w := fun T a n hn ↦ by
  rw [← hg, ← Category.assoc]
  exact h a (n ≫ g) (by rw [← Category.assoc, hn, Category.assoc, Category.assoc, join.inl_map])

theorem not_inl_inr {T : SSet.{u}} (n : T ⟶ Z) (k : T ⟶ K)
    (h : n ≫ join.inl Z K = k ≫ join.inr Z K) {W : SSet.{u}} (f g : T ⟶ W) : f = g := by
  have h₁ := congrArg (· ≫ join.π Z K) h
  rw [Category.assoc, Category.assoc, join.inl_π, join.inr_π, comp_const, comp_const] at h₁
  ext m t
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) t
  have h₃ := congrArg (fun x : (Δ[1] : SSet.{u}).obj m ↦ stdSimplex.objEquiv x) h₂
  exact absurd (congrArg (fun x : m.unop ⟶ ⦋1⦌ ↦ x.toOrderHom 0) h₃)
    (fun h ↦ (by decide : ¬ (0 : Fin 2) = 1) h)

theorem fits_inr (z : Z ⟶ S) (y : Y ⟶ S) (k : Y ⟶ K) : Fits z y (k ≫ join.inr Z K) :=
  fun T a n hn ↦ not_inl_inr n (a ≫ k) (by rw [Category.assoc, hn]) _ _

theorem fits_inl (z : Z ⟶ S) (n : Y ⟶ Z) : Fits z (n ≫ z) (n ≫ join.inl Z K) :=
  fun T a m hm ↦ by
    have h : a ≫ n = m := by
      rw [← cancel_mono (join.inl Z K), Category.assoc, hm]
    rw [← h, Category.assoc]

variable (K) in
/-- The relative join of `z : Z ⟶ S` with the constant family `K`. -/
def relJoin (z : Z ⟶ S) : (S ⊗ join Z K).Subcomplex where
  obj m := {x | Fits z (yonedaEquiv.symm x.1) (yonedaEquiv.symm x.2)}
  map {m m'} f x hx := by
    have h := Fits.comp hx (stdSimplex.map f.unop)
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at h
    exact h

/-- The map to the relative join with the given components. -/
def pair {z : Z ⟶ S} (y : Y ⟶ S) (w : Y ⟶ join Z K) (h : Fits z y w) : Y ⟶ relJoin K z :=
  Subcomplex.lift (lift y w) (by
    rintro ⟨m⟩ _ ⟨t, rfl⟩
    have h' := h.comp (yonedaEquiv.symm t)
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp] at h'
    exact h')

/-- The projection of the relative join to the base. -/
def relJoin.base (z : Z ⟶ S) : (relJoin K z : SSet) ⟶ S := (relJoin K z).ι ≫ fst _ _

/-- The projection of the relative join to the join. -/
def relJoin.toJoin (z : Z ⟶ S) : (relJoin K z : SSet) ⟶ join Z K := (relJoin K z).ι ≫ snd _ _

@[reassoc (attr := simp)]
theorem pair_base {z : Z ⟶ S} (y : Y ⟶ S) (w : Y ⟶ join Z K) (h : Fits z y w) :
    pair y w h ≫ relJoin.base z = y := by
  rw [pair, relJoin.base, Subcomplex.lift_ι_assoc, lift_fst]

@[reassoc (attr := simp)]
theorem pair_toJoin {z : Z ⟶ S} (y : Y ⟶ S) (w : Y ⟶ join Z K) (h : Fits z y w) :
    pair y w h ≫ relJoin.toJoin z = w := by
  rw [pair, relJoin.toJoin, Subcomplex.lift_ι_assoc, lift_snd]

theorem relJoin_ext {z : Z ⟶ S} {f g : Y ⟶ relJoin K z}
    (h₁ : f ≫ relJoin.base z = g ≫ relJoin.base z)
    (h₂ : f ≫ relJoin.toJoin z = g ≫ relJoin.toJoin z) : f = g := by
  rw [← cancel_mono (relJoin K z).ι]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa [relJoin.base] using h₁)
    (by simpa [relJoin.toJoin] using h₂)

theorem relJoin_fits {z : Z ⟶ S} (f : Y ⟶ relJoin K z) :
    Fits z (f ≫ relJoin.base z) (f ≫ relJoin.toJoin z) := by
  refine fits_of_simplices fun m a ↦ ?_
  have h : Fits z _ _ := ((a ≫ f).app _ (yonedaEquiv (𝟙 _))).property
  have h₁ (W : SSet.{u}) (g : (relJoin K z : SSet) ⟶ W) :
      yonedaEquiv.symm (g.app _ ((a ≫ f).app _ (yonedaEquiv (𝟙 _)))) = a ≫ f ≫ g := by
    rw [Equiv.symm_apply_eq, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.id_comp,
      Category.assoc]
  rw [← h₁, ← h₁]
  exact h

theorem pair_eta {z : Z ⟶ S} (f : Y ⟶ relJoin K z) :
    pair _ _ (relJoin_fits f) = f :=
  relJoin_ext (by simp) (by simp)

theorem comp_pair {z : Z ⟶ S} (a : Y' ⟶ Y) (y : Y ⟶ S) (w : Y ⟶ join Z K) (h : Fits z y w) :
    a ≫ pair y w h = pair (a ≫ y) (a ≫ w) (h.comp a) :=
  relJoin_ext (by simp) (by simp)

theorem pair_congr {z : Z ⟶ S} {y y' : Y ⟶ S} {w w' : Y ⟶ join Z K} (hy : y = y') (hw : w = w')
    (h : Fits z y w) : pair y w h = pair y' w' (by rwa [← hy, ← hw]) := by
  subst hy hw
  rfl

/-- The functoriality of the relative join in its first variable. -/
def relJoin.map {z : Z ⟶ S} {z' : Z' ⟶ S} (g : Z ⟶ Z') (hg : g ≫ z' = z) :
    (relJoin K z : SSet) ⟶ relJoin K z' :=
  pair (relJoin.base z) (relJoin.toJoin z ≫ join.map g (𝟙 K)) (by
    have h := (relJoin_fits (𝟙 (relJoin K z : SSet))).map g hg
    simpa only [Category.id_comp] using h)

@[reassoc (attr := simp)]
theorem relJoin.map_base {z : Z ⟶ S} {z' : Z' ⟶ S} (g : Z ⟶ Z') (hg : g ≫ z' = z) :
    relJoin.map (K := K) g hg ≫ relJoin.base z' = relJoin.base z := pair_base _ _ _

@[reassoc (attr := simp)]
theorem relJoin.map_toJoin {z : Z ⟶ S} {z' : Z' ⟶ S} (g : Z ⟶ Z') (hg : g ≫ z' = z) :
    relJoin.map (K := K) g hg ≫ relJoin.toJoin z' = relJoin.toJoin z ≫ join.map g (𝟙 K) :=
  pair_toJoin _ _ _

theorem pair_map {z : Z ⟶ S} {z' : Z' ⟶ S} (g : Z ⟶ Z') (hg : g ≫ z' = z) (y : Y ⟶ S)
    (w : Y ⟶ join Z K) (h : Fits z y w) :
    pair y w h ≫ relJoin.map g hg = pair y (w ≫ join.map g (𝟙 K)) (h.map g hg) :=
  relJoin_ext (by simp) (by simp)

theorem relJoin.map_id {z z' : Z ⟶ S} (h : 𝟙 Z ≫ z' = z) :
    relJoin.map (K := K) (𝟙 Z) h = pair (relJoin.base z) (relJoin.toJoin z) (by
      have h' := (relJoin_fits (𝟙 (relJoin K z : SSet))).map (𝟙 Z) h
      simpa only [Category.id_comp, join.map_id, Category.comp_id] using h') :=
  relJoin_ext (by simp) (by simp)

theorem relJoin.map_self {z : Z ⟶ S} (h : 𝟙 Z ≫ z = z) :
    relJoin.map (K := K) (𝟙 Z) h = 𝟙 _ :=
  relJoin_ext (by simp) (by simp)

@[reassoc]
theorem relJoin.map_map {Z'' : SSet.{u}} {z : Z ⟶ S} {z' : Z' ⟶ S} {z'' : Z'' ⟶ S} (g : Z ⟶ Z')
    (hg : g ≫ z' = z) (g' : Z' ⟶ Z'') (hg' : g' ≫ z'' = z') :
    relJoin.map (K := K) g hg ≫ relJoin.map g' hg' =
      relJoin.map (g ≫ g') (by rw [Category.assoc, hg', hg]) :=
  relJoin_ext (by simp) (by simp [← join.map_comp])

/-- The inclusion of the diagram part in the relative join. -/
def relJoin.side (z : Z ⟶ S) : S ⊗ K ⟶ relJoin K z :=
  pair (fst _ _) (snd _ _ ≫ join.inr _ _) (fits_inr z _ _)

@[reassoc (attr := simp)]
theorem relJoin.side_base (z : Z ⟶ S) : relJoin.side (K := K) z ≫ relJoin.base z = fst _ _ :=
  pair_base _ _ _

@[reassoc (attr := simp)]
theorem relJoin.side_toJoin (z : Z ⟶ S) :
    relJoin.side (K := K) z ≫ relJoin.toJoin z = snd _ _ ≫ join.inr _ _ :=
  pair_toJoin _ _ _

@[reassoc (attr := simp)]
theorem relJoin.side_map {z : Z ⟶ S} {z' : Z' ⟶ S} (g : Z ⟶ Z') (hg : g ≫ z' = z) :
    relJoin.side (K := K) z ≫ relJoin.map g hg = relJoin.side z' :=
  relJoin_ext (by simp) (by simp [join.inr_map])

theorem pair_inr {z : Z ⟶ S} (y : Y ⟶ S) (k : Y ⟶ K) (h) :
    pair (z := z) y (k ≫ join.inr _ _) h = lift y k ≫ relJoin.side z :=
  relJoin_ext (by simp) (by simp)

end RelativeJoin

section RelativeSlice

variable {K S X Z Z' : SSet.{u}} (p : X ⟶ S) (F : S ⊗ K ⟶ X)

/-- The cones over the family `F` whose vertex part is parametrized by `z : Z ⟶ S`. -/
@[expose] def Cones (z : Z ⟶ S) : Type u :=
  {c : (relJoin K z : SSet) ⟶ X // c ≫ p = relJoin.base z ∧ relJoin.side z ≫ c = F}

variable {p F}

/-- The restriction of a family of cones. -/
@[expose] def Cones.pull {z : Z ⟶ S} {z' : Z' ⟶ S} (c : Cones p F z') (g : Z ⟶ Z')
    (hg : g ≫ z' = z) : Cones p F z :=
  ⟨relJoin.map g hg ≫ c.val, by rw [Category.assoc, c.property.1, relJoin.map_base],
    by rw [relJoin.side_map_assoc, c.property.2]⟩

@[simp]
theorem Cones.pull_val {z : Z ⟶ S} {z' : Z' ⟶ S} (c : Cones p F z') (g : Z ⟶ Z')
    (hg : g ≫ z' = z) : (c.pull g hg).val = relJoin.map g hg ≫ c.val := rfl

theorem sigma_ext {β β' : Z ⟶ S} {c : Cones p F β} {c' : Cones p F β'} (h : 𝟙 Z ≫ β' = β)
    (hc : c.val = relJoin.map (𝟙 Z) h ≫ c'.val) :
    (⟨β, c⟩ : Σ β : Z ⟶ S, Cones p F β) = ⟨β', c'⟩ := by
  have h' : β' = β := by rwa [Category.id_comp] at h
  subst h'
  rw [relJoin.map_self, Category.id_comp] at hc
  rw [Subtype.ext hc]

variable (p F) in
/-- The slice of `X` over the family of diagrams `F`, relative to the base `S`. -/
def relSlice : SSet.{u} where
  obj m := Σ β : stdSimplex.obj m.unop ⟶ S, Cones p F β
  map f := ↾fun c ↦ ⟨stdSimplex.map f.unop ≫ c.1, c.2.pull (stdSimplex.map f.unop) rfl⟩
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    refine sigma_ext (β' := c.1) (c' := c.2) (by
      rw [unop_id, CategoryTheory.Functor.map_id]) ?_
    rw [Cones.pull_val]
    exact congrArg (· ≫ c.2.val) (relJoin_ext (by simp) (by simp))
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    refine sigma_ext (β' := stdSimplex.map g.unop ≫ stdSimplex.map f.unop ≫ c.1)
      (c' := (c.2.pull (stdSimplex.map f.unop) rfl).pull (stdSimplex.map g.unop) rfl) (by
        rw [unop_comp, CategoryTheory.Functor.map_comp, Category.id_comp, Category.assoc]) ?_
    rw [Cones.pull_val, Cones.pull_val, Cones.pull_val, relJoin.map_map_assoc,
      relJoin.map_map_assoc]
    exact congrArg (· ≫ c.2.val) (relJoin_ext (by simp) (by simp))

variable (p F) in
/-- The simplices of the relative slice are the cones parametrized by a simplex of the base. -/
noncomputable def relSliceEquiv {m : SimplexCategoryᵒᵖ} :
    (relSlice p F).obj m ≃ Σ β : stdSimplex.obj m.unop ⟶ S, Cones p F β := Equiv.refl _

variable (p F) in
/-- The projection of the relative slice to the base. -/
noncomputable def relSlice.π : relSlice p F ⟶ S where
  app m := ↾fun c ↦ yonedaEquiv (relSliceEquiv p F c).1
  naturality m m' f := by
    ext c
    exact (SSet.yonedaEquiv_naturality f.unop (relSliceEquiv p F c).1).symm

variable (p F) in
/-- The cone classified by a map from a simplex to the relative slice. -/
private noncomputable def coneAt (φ : Z ⟶ relSlice p F) {m : SimplexCategory}
    (g : stdSimplex.obj m ⟶ Z) :
    Σ β : stdSimplex.obj m ⟶ S, Cones p F β :=
  relSliceEquiv p F (φ.app _ (yonedaEquiv g))

private theorem at_fst (φ : Z ⟶ relSlice p F) {m : SimplexCategory}
    (g : stdSimplex.obj m ⟶ Z) : (coneAt p F φ g).1 = g ≫ φ ≫ relSlice.π p F := by
  apply yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, NatTrans.comp_app_apply]
  rfl

private theorem at_comp (φ : Z ⟶ relSlice p F) {m m' : SimplexCategory}
    (e : stdSimplex.obj m' ⟶ stdSimplex.obj m) (g : stdSimplex.obj m ⟶ Z) :
    coneAt p F φ (e ≫ g) = ⟨e ≫ (coneAt p F φ g).1, (coneAt p F φ g).2.pull e rfl⟩ := by
  obtain ⟨f, rfl⟩ : ∃ f : m' ⟶ m, e = stdSimplex.map f := ⟨_, (Functor.map_preimage stdSimplex e).symm⟩
  rw [coneAt, ← SSet.yonedaEquiv_naturality, NatTrans.naturality_apply]
  rfl

/-- The value of a classified cone on a simplex of the relative join. -/
private def ev (c : Σ β : Z ⟶ S, Cones p F β) (y : Z' ⟶ S) (t : Z' ⟶ join Z K)
    (h : Fits c.1 y t) : Z' ⟶ X :=
  pair y t h ≫ c.2.val

private theorem ev_congr {c c' : Σ β : Z ⟶ S, Cones p F β} (hc : c = c') {y : Z' ⟶ S}
    {t t' : Z' ⟶ join Z K} (ht : t = t') (h : Fits c.1 y t) :
    ev c y t h = ev c' y t' (by rwa [← hc, ← ht]) := by
  subst hc ht
  rfl

private theorem ev_pull {Z'' : SSet.{u}} (c : Σ β : Z ⟶ S, Cones p F β) (e : Z'' ⟶ Z)
    (y : Z' ⟶ S) (t : Z' ⟶ join Z'' K) (h : Fits (e ≫ c.1) y t) :
    ev ⟨e ≫ c.1, c.2.pull e rfl⟩ y t h = ev c y (t ≫ join.map e (𝟙 K)) (h.map e rfl) := by
  rw [ev, ev, Cones.pull_val, ← Category.assoc, pair_map]

private theorem ev_inr (c : Σ β : Z ⟶ S, Cones p F β) (y : Z' ⟶ S) (k : Z' ⟶ K) (h) :
    ev c y (k ≫ join.inr _ _) h = lift y k ≫ F := by
  rw [ev, pair_inr, Category.assoc, c.2.property.2]

/-- The value of a classified cone depends only on the simplex of the relative join, not on the
way in which its vertex part is extended to the whole simplex. -/
private theorem ev_unique (φ : Z ⟶ relSlice p F) {m : ℕ} {j j' : SimplexCategory}
    (y : Δ[m] ⟶ S) (t : Δ[m] ⟶ join (stdSimplex.obj j) K) (g : stdSimplex.obj j ⟶ Z)
    (t' : Δ[m] ⟶ join (stdSimplex.obj j') K) (g' : stdSimplex.obj j' ⟶ Z)
    (h : t ≫ join.map g (𝟙 K) = t' ≫ join.map g' (𝟙 K)) (ht) (ht') :
    ev (coneAt p F φ g) y t ht = ev (coneAt p F φ g') y t' ht' := by
  obtain ⟨⟨q, l, r⟩, rfl⟩ := join.homEquiv.symm.surjective t
  obtain ⟨⟨q', l', r'⟩, rfl⟩ := join.homEquiv.symm.surjective t'
  have hd := congrArg join.homEquiv h
  rw [join.homEquiv_comp_map, join.homEquiv_comp_map, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, JoinData.postcomp_mk, JoinData.postcomp_mk, Category.comp_id,
    Category.comp_id] at hd
  injection hd with h₁ h₂ h₃
  subst h₁
  have h₂ := eq_of_heq h₂
  have h₃ := eq_of_heq h₃
  subst h₃
  by_cases h₀ : yonedaEquiv q 0 = 0
  · let k := join.homEquiv.symm ⟨q, (joinFiber q 0).ι, r⟩
    have hk := join.homEquiv_symm_eq_comp_map ⟨q, l, r⟩ h₀
    have hk' := join.homEquiv_symm_eq_comp_map ⟨q, l', r⟩ h₀
    dsimp only at hk hk'
    have e₁ (n : SimplexCategory) (l : (joinFiber q 0 : SSet) ⟶ stdSimplex.obj n)
        (g : stdSimplex.obj n ⟶ Z) (hk : join.homEquiv.symm ⟨q, l, r⟩ =
          k ≫ join.map (joinFiberZeroRetraction q h₀ ≫ l) (𝟙 K)) (ht) :
        ∃ h, ev (coneAt p F φ g) y (join.homEquiv.symm ⟨q, l, r⟩) ht =
          ev (coneAt p F φ ((joinFiberZeroRetraction q h₀ ≫ l) ≫ g)) y k h := by
      have hf : Fits ((joinFiberZeroRetraction q h₀ ≫ l) ≫ (coneAt p F φ g).1) y k :=
        Fits.of_map _ rfl (by rw [← hk]; exact ht)
      have hc := at_comp φ (joinFiberZeroRetraction q h₀ ≫ l) g
      refine ⟨by rw [hc]; exact hf, ?_⟩
      rw [ev_congr hc rfl, ev_pull]
      exact ev_congr rfl hk _
    obtain ⟨h₄, h₅⟩ := e₁ _ l g hk ht
    obtain ⟨h₆, h₇⟩ := e₁ _ l' g' hk' ht'
    rw [h₅, h₇]
    exact ev_congr (by rw [Category.assoc, h₂, Category.assoc]) rfl _
  · obtain ⟨k, hk⟩ := join.exists_eq_comp_inr (join.homEquiv.symm ⟨q, l, r⟩)
      (by rwa [Equiv.apply_symm_apply])
    obtain ⟨k', hk'⟩ := join.exists_eq_comp_inr (join.homEquiv.symm ⟨q, l', r⟩)
      (by rwa [Equiv.apply_symm_apply])
    have hkk : k = k' := by
      rw [← cancel_mono (join.inr Z K)]
      rw [hk, hk', Category.assoc, Category.assoc, join.inr_map, join.inr_map,
        Category.id_comp] at h
      exact h
    rw [ev_congr rfl hk, ev_congr rfl hk', ev_inr, ev_inr, hkk]

/-- A map out of a simplicial set, prescribed on maps from simplices. -/
private noncomputable def ofSimplices {A W : SSet.{u}} (v : ∀ {m : SimplexCategory},
    (stdSimplex.obj m ⟶ A) → (stdSimplex.obj m ⟶ W))
    (hv : ∀ {m m' : SimplexCategory} (f : m' ⟶ m) (x : stdSimplex.obj m ⟶ A),
      v (stdSimplex.map f ≫ x) = stdSimplex.map f ≫ v x) : A ⟶ W where
  app m := ↾fun x ↦ yonedaEquiv (v (yonedaEquiv.symm x))
  naturality m m' f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change yonedaEquiv (v (yonedaEquiv.symm (A.map f x))) =
      W.map f (yonedaEquiv (v (yonedaEquiv.symm x)))
    have h : yonedaEquiv.symm (A.map f x) = stdSimplex.map f.unop ≫ yonedaEquiv.symm x :=
      (SSet.yonedaEquiv_symm_naturality_left _ _).symm
    rw [h, hv]
    exact (SSet.yonedaEquiv_naturality _ _).symm

private theorem comp_ofSimplices {A W : SSet.{u}} (v : ∀ {m : SimplexCategory},
    (stdSimplex.obj m ⟶ A) → (stdSimplex.obj m ⟶ W)) (hv) {m : SimplexCategory}
    (x : stdSimplex.obj m ⟶ A) : x ≫ ofSimplices v hv = v x := by
  apply yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  change yonedaEquiv (v (yonedaEquiv.symm (yonedaEquiv x))) = _
  rw [Equiv.symm_apply_apply]

private theorem hom_ext_simplices {A W : SSet.{u}} {f g : A ⟶ W}
    (h : ∀ (m : ℕ) (x : Δ[m] ⟶ A), x ≫ f = x ≫ g) : f = g := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m
  have h₁ := congrArg yonedaEquiv (h m (yonedaEquiv.symm x))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h₁
  exact h₁

private theorem exists_value (φ : Z ⟶ relSlice p F) {m : SimplexCategory}
    (x : stdSimplex.obj m ⟶ relJoin K (φ ≫ relSlice.π p F)) :
    ∃ v : stdSimplex.obj m ⟶ X,
      (∀ k, x ≫ relJoin.toJoin _ = k ≫ join.inr Z K → v = lift (x ≫ relJoin.base _) k ≫ F) ∧
      ∀ (j : SimplexCategory) (t : stdSimplex.obj m ⟶ join (stdSimplex.obj j) K)
        (g : stdSimplex.obj j ⟶ Z), x ≫ relJoin.toJoin _ = t ≫ join.map g (𝟙 K) →
          ∀ h, v = ev (coneAt p F φ g) (x ≫ relJoin.base _) t h := by
  induction m using SimplexCategory.rec with | _ m
  rcases join.exists_eq_comp_inr_or_exists_eq_comp_map (x ≫ relJoin.toJoin _) with
    ⟨k, hk⟩ | ⟨t, g, ht⟩
  · refine ⟨lift (x ≫ relJoin.base _) k ≫ F, fun k' hk' ↦ ?_, fun j t g ht h ↦ ?_⟩
    · rw [hk, cancel_mono] at hk'
      rw [hk']
    · have h₁ : yonedaEquiv (join.homEquiv t).p 0 ≠ 0 := by
        rw [join.homEquiv_p, ← join.map_π g (𝟙 K), ← Category.assoc, ← ht, hk, Category.assoc,
          join.inr_π, comp_const]
        exact (by decide : (1 : Fin 2) ≠ 0)
      obtain ⟨k', rfl⟩ := join.exists_eq_comp_inr t h₁
      rw [ev_inr]
      rw [hk, Category.assoc, join.inr_map, Category.id_comp, cancel_mono] at ht
      rw [ht]
  · have hf : Fits (coneAt p F φ g).1 (x ≫ relJoin.base _) t := by
      rw [at_fst]
      exact Fits.of_map g rfl (by rw [← ht]; exact relJoin_fits x)
    refine ⟨ev (coneAt p F φ g) (x ≫ relJoin.base _) t hf, fun k hk ↦ ?_, fun j t' g' ht' h ↦ ?_⟩
    · have h₁ : yonedaEquiv (join.homEquiv t).p 0 ≠ 0 := by
        rw [join.homEquiv_p, ← join.map_π g (𝟙 K), ← Category.assoc, ← ht, hk, Category.assoc,
          join.inr_π, comp_const]
        exact (by decide : (1 : Fin 2) ≠ 0)
      obtain ⟨k', rfl⟩ := join.exists_eq_comp_inr t h₁
      rw [ev_inr]
      rw [hk, Category.assoc, join.inr_map, Category.id_comp, cancel_mono] at ht
      rw [ht]
    · exact ev_unique φ _ _ _ _ _ (by rw [← ht, ht']) _ _

/-- The value on a simplex of the family of cones classified by `φ`. -/
private noncomputable def value (φ : Z ⟶ relSlice p F) {m : SimplexCategory}
    (x : stdSimplex.obj m ⟶ relJoin K (φ ≫ relSlice.π p F)) : stdSimplex.obj m ⟶ X :=
  (exists_value φ x).choose

private theorem value_inr (φ : Z ⟶ relSlice p F) {m : SimplexCategory}
    (x : stdSimplex.obj m ⟶ relJoin K (φ ≫ relSlice.π p F)) (k)
    (hk : x ≫ relJoin.toJoin _ = k ≫ join.inr Z K) :
    value φ x = lift (x ≫ relJoin.base _) k ≫ F :=
  (exists_value φ x).choose_spec.1 k hk

private theorem value_map (φ : Z ⟶ relSlice p F) {m : SimplexCategory}
    (x : stdSimplex.obj m ⟶ relJoin K (φ ≫ relSlice.π p F)) (j : SimplexCategory)
    (t : stdSimplex.obj m ⟶ join (stdSimplex.obj j) K) (g : stdSimplex.obj j ⟶ Z)
    (ht : x ≫ relJoin.toJoin _ = t ≫ join.map g (𝟙 K)) (h) :
    value φ x = ev (coneAt p F φ g) (x ≫ relJoin.base _) t h :=
  (exists_value φ x).choose_spec.2 j t g ht h

private theorem value_natural (φ : Z ⟶ relSlice p F) {m m' : SimplexCategory} (f : m' ⟶ m)
    (x : stdSimplex.obj m ⟶ relJoin K (φ ≫ relSlice.π p F)) :
    value φ (stdSimplex.map f ≫ x) = stdSimplex.map f ≫ value φ x := by
  induction m using SimplexCategory.rec with | _ m
  rcases join.exists_eq_comp_inr_or_exists_eq_comp_map (x ≫ relJoin.toJoin _) with
    ⟨k, hk⟩ | ⟨t, g, ht⟩
  · rw [value_inr φ x k hk, value_inr φ _ (stdSimplex.map f ≫ k) (by
      rw [Category.assoc, hk, Category.assoc]), ← Category.assoc, comp_lift, Category.assoc]
  · have hf : Fits (coneAt p F φ g).1 (x ≫ relJoin.base _) t := by
      rw [at_fst]
      exact Fits.of_map g rfl (by rw [← ht]; exact relJoin_fits x)
    have hf' : Fits (coneAt p F φ g).1 ((stdSimplex.map f ≫ x) ≫ relJoin.base _)
        (stdSimplex.map f ≫ t) := by
      rw [Category.assoc]
      exact hf.comp _
    rw [value_map φ x _ t g ht hf, value_map φ _ _ (stdSimplex.map f ≫ t) g (by
      rw [Category.assoc, ht, Category.assoc]) hf', ev, ev, ← Category.assoc, comp_pair]
    exact congrArg (· ≫ (coneAt p F φ g).2.val) (pair_congr (Category.assoc _ _ _) rfl _)

private noncomputable def realizeHom (φ : Z ⟶ relSlice p F) :
    (relJoin K (φ ≫ relSlice.π p F) : SSet) ⟶ X :=
  ofSimplices (value φ) (value_natural φ)

private theorem comp_realizeHom (φ : Z ⟶ relSlice p F) {m : SimplexCategory}
    (x : stdSimplex.obj m ⟶ relJoin K (φ ≫ relSlice.π p F)) :
    x ≫ realizeHom φ = value φ x := comp_ofSimplices _ _ _

/-- The family of cones classified by a map to the relative slice. -/
noncomputable def realize (hF : F ≫ p = fst _ _) (φ : Z ⟶ relSlice p F) {z : Z ⟶ S}
    (hz : φ ≫ relSlice.π p F = z) :
    Cones p F z := by
  refine Cones.pull (z' := φ ≫ relSlice.π p F) ⟨realizeHom φ, ?_, ?_⟩ (𝟙 Z)
    (by rw [Category.id_comp, hz])
  · refine hom_ext_simplices fun m x ↦ ?_
    rw [← Category.assoc, comp_realizeHom]
    rcases join.exists_eq_comp_inr_or_exists_eq_comp_map (x ≫ relJoin.toJoin _) with
      ⟨k, hk⟩ | ⟨t, g, ht⟩
    · rw [value_inr φ x k hk]
      rw [Category.assoc, hF, lift_fst]
    · have hf : Fits (coneAt p F φ g).1 (x ≫ relJoin.base _) t := by
        rw [at_fst]
        exact Fits.of_map g rfl (by rw [← ht]; exact relJoin_fits x)
      rw [value_map φ x _ t g ht hf, ev, Category.assoc, (coneAt p F φ g).2.property.1, pair_base]
  · refine hom_ext_simplices fun m x ↦ ?_
    rw [← Category.assoc, comp_realizeHom, value_inr φ _ (x ≫ snd _ _) (by simp)]
    congr 1

/-- Families of cones are equal when they agree on every simplex of the parameter space. -/
theorem Cones.ext_simplices {z : Z ⟶ S} {c c' : Cones p F z}
    (h : ∀ (m : ℕ) (g : Δ[m] ⟶ Z), relJoin.map g rfl ≫ c.val = relJoin.map g rfl ≫ c'.val) :
    c = c' := by
  refine Subtype.ext (hom_ext_simplices fun m x ↦ ?_)
  rw [← pair_eta x]
  rcases join.exists_eq_comp_inr_or_exists_eq_comp_map (x ≫ relJoin.toJoin _) with
    ⟨k, hk⟩ | ⟨t, g, ht⟩
  · rw [pair_congr rfl hk, pair_inr, Category.assoc, Category.assoc, c.property.2, c'.property.2]
  · have hf : Fits (g ≫ z) (x ≫ relJoin.base _) t :=
      Fits.of_map g rfl (by rw [← ht]; exact relJoin_fits x)
    rw [pair_congr rfl ht, ← pair_map g rfl _ _ hf, Category.assoc, Category.assoc, h]

private theorem map_realize (hF : F ≫ p = fst _ _) (φ : Z ⟶ relSlice p F) {z : Z ⟶ S}
    (hz : φ ≫ relSlice.π p F = z) {m : ℕ} (g : Δ[m] ⟶ Z) :
    relJoin.map g rfl ≫ (realize hF φ hz).val =
      relJoin.map (𝟙 _) (by rw [Category.id_comp, at_fst, hz]) ≫ (coneAt p F φ g).2.val := by
  subst hz
  have h₀ : (realize hF φ rfl).val = realizeHom φ := by
    change relJoin.map (𝟙 Z) _ ≫ realizeHom φ = _
    rw [relJoin.map_self, Category.id_comp]
  refine hom_ext_simplices fun n x ↦ ?_
  rw [h₀, ← Category.assoc, comp_realizeHom]
  have hf : Fits (coneAt p F φ g).1 ((x ≫ relJoin.map g rfl) ≫ relJoin.base _)
      (x ≫ relJoin.toJoin _) := by
    rw [at_fst, Category.assoc, relJoin.map_base]
    exact relJoin_fits x
  rw [value_map φ _ _ (x ≫ relJoin.toJoin _) g (by simp) hf, ev]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ (coneAt p F φ g).2.val) (relJoin_ext (by simp) (by simp))

private theorem natural_of_simplices {A W : SSet.{u}} (v : ∀ {m : SimplexCategory},
    (stdSimplex.obj m ⟶ A) → W.obj (op m))
    (hv : ∀ {m m' : SimplexCategory} (f : m' ⟶ m) (x : stdSimplex.obj m ⟶ A),
      v (stdSimplex.map f ≫ x) = W.map f.op (v x)) {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m')
    (x : A.obj m) : v (yonedaEquiv.symm (A.map f x)) = W.map f (v (yonedaEquiv.symm x)) := by
  have h := hv f.unop (yonedaEquiv.symm x)
  rw [SSet.yonedaEquiv_symm_naturality_left] at h
  exact h

/-- The map to the relative slice classifying a family of cones. -/
noncomputable def classify {z : Z ⟶ S} (c : Cones p F z) : Z ⟶ relSlice p F where
  app m := ↾fun n ↦ (relSliceEquiv p F).symm ⟨yonedaEquiv.symm n ≫ z,
    c.pull (yonedaEquiv.symm n) rfl⟩
  naturality m m' f := by
    refine ConcreteCategory.hom_ext _ _ fun n ↦ ?_
    refine natural_of_simplices (W := relSlice p F)
      (fun {m} (x : stdSimplex.obj m ⟶ Z) ↦ (relSliceEquiv p F).symm ⟨x ≫ z, c.pull x rfl⟩)
      (fun {m m'} f x ↦ ?_) f n
    refine sigma_ext (β' := stdSimplex.map f ≫ x ≫ z)
      (c' := (c.pull x rfl).pull (stdSimplex.map f) rfl) (by
        rw [Category.id_comp, Category.assoc]) ?_
    rw [Cones.pull_val, Cones.pull_val, Cones.pull_val, relJoin.map_map_assoc,
      relJoin.map_map_assoc]
    exact congrArg (· ≫ c.val) (relJoin_ext (by simp) (by simp))

private theorem at_classify {z : Z ⟶ S} (c : Cones p F z) {m : SimplexCategory}
    (g : stdSimplex.obj m ⟶ Z) : coneAt p F (classify c) g = ⟨g ≫ z, c.pull g rfl⟩ := by
  change (⟨yonedaEquiv.symm (yonedaEquiv g) ≫ z, c.pull (yonedaEquiv.symm (yonedaEquiv g)) rfl⟩ :
    Σ β : stdSimplex.obj m ⟶ S, Cones p F β) = _
  rw [Equiv.symm_apply_apply]

theorem hom_ext_relSlice {φ ψ : Z ⟶ relSlice p F}
    (h : ∀ (m : ℕ) (g : Δ[m] ⟶ Z), relSliceEquiv p F (φ.app _ (yonedaEquiv g)) =
      relSliceEquiv p F (ψ.app _ (yonedaEquiv g))) : φ = ψ := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m
  have h₁ := h m (yonedaEquiv.symm x)
  rw [Equiv.apply_symm_apply] at h₁
  exact h₁

@[reassoc (attr := simp)]
theorem classify_π {z : Z ⟶ S} (c : Cones p F z) : classify c ≫ relSlice.π p F = z := by
  refine hom_ext_simplices fun m g ↦ ?_
  rw [← at_fst, at_classify]

theorem comp_classify {z : Z ⟶ S} {z' : Z' ⟶ S} (c : Cones p F z') (i : Z ⟶ Z')
    (hi : i ≫ z' = z) : i ≫ classify c = classify (c.pull i hi) := by
  refine hom_ext_relSlice fun m g ↦ ?_
  have h₁ : relSliceEquiv p F ((i ≫ classify c).app _ (yonedaEquiv g)) =
      coneAt p F (classify c) (g ≫ i) := by
    rw [coneAt, SSet.yonedaEquiv_comp, NatTrans.comp_app_apply]
  refine h₁.trans ?_
  change _ = coneAt p F (classify (c.pull i hi)) g
  rw [at_classify, at_classify]
  refine sigma_ext (by rw [Category.id_comp, Category.assoc, hi]) ?_
  rw [Cones.pull_val, Cones.pull_val, Cones.pull_val, relJoin.map_map_assoc,
    relJoin.map_map_assoc]
  exact congrArg (· ≫ c.val) (relJoin_ext (by simp) (by simp))

theorem classify_realize (hF : F ≫ p = fst _ _) (φ : Z ⟶ relSlice p F) {z : Z ⟶ S}
    (hz : φ ≫ relSlice.π p F = z) : classify (realize hF φ hz) = φ := by
  refine hom_ext_relSlice fun m g ↦ ?_
  change coneAt p F (classify (realize hF φ hz)) g = coneAt p F φ g
  rw [at_classify]
  exact sigma_ext (β' := (coneAt p F φ g).1) (c' := (coneAt p F φ g).2)
    (by rw [Category.id_comp, at_fst, hz]) (map_realize hF φ hz g)

theorem realize_classify (hF : F ≫ p = fst _ _) {z : Z ⟶ S} (c : Cones p F z)
    (h : classify c ≫ relSlice.π p F = z) : realize hF (classify c) h = c := by
  refine Cones.ext_simplices fun m g ↦ ?_
  rw [map_realize]
  have key (a : Σ β : Δ[m] ⟶ S, Cones p F β) (ha : a = ⟨g ≫ z, c.pull g rfl⟩)
      (h' : 𝟙 _ ≫ a.1 = g ≫ z) :
      relJoin.map (𝟙 _) h' ≫ a.2.val = relJoin.map g rfl ≫ c.val := by
    subst ha
    rw [relJoin.map_self, Category.id_comp, Cones.pull_val]
  exact key _ (at_classify c g) _

/-- Realization is compatible with restriction of the parameter space. -/
theorem realize_pull (hF : F ≫ p = fst _ _) (φ : Z' ⟶ relSlice p F) {z' : Z' ⟶ S}
    (hz : φ ≫ relSlice.π p F = z') (i : Z ⟶ Z') {z : Z ⟶ S} (hi : i ≫ z' = z) :
    (realize hF φ hz).pull i hi = realize hF (i ≫ φ) (by rw [Category.assoc, hz, hi]) := by
  rw [← realize_classify hF ((realize hF φ hz).pull i hi) (classify_π _)]
  congr 1
  rw [← comp_classify, classify_realize]

end RelativeSlice

end Masullo.Complete.EInfinity.SectionLimit
