module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCoker_Kernel
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticImage_Killing

/-!
# Classes of degree one and the cokernel of a map from a constant sheaf

Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. Let `L` be a constant sheaf on a
site, `j : L ⟶ G` a monomorphism of abelian sheaves and `φ : G ⟶ G'` a map with kernel `j`. Let
`M = coker j`.

* `cokerMap`: the map `i : M ⟶ G'` with `q ≫ i = φ`, where `q : G ⟶ M`. `cokerMap_mono`: it is a
  monomorphism. `shortExact_cokernel`: the sequence `0 ⟶ L ⟶ G ⟶ M ⟶ 0` is exact.
* `exists_boundary`: a class in `H¹(L)` which is killed in `H¹(G)` is the boundary of a section
  of `M`.
* `restrictOver_boundary_eq_zero`: the restriction of a boundary to the slice over `f : U ⟶ V`
  vanishes exactly if the section of `M` lifts to `G` over `f`.
* `symbol`: the section `i(m)` of `G'` over `V` given by a section `m` of `M` on the slice over `V`.
* `restrictOver_boundary_iff`: for `f : U ⟶ V` the restriction along `f` of the boundary of `m` is
  zero exactly if the restriction of `i(m)` to `U` is of the form `φ(s)` with `s` in `G(U)`.
* `exists_lift`: a class on the slice over `V` which is killed by `H¹(j)` is such a boundary.

Scope: `φ` is not assumed to be an epimorphism, and no exactness of sections is assumed.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf KummerCircle
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Coker
variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {L G G' : Sheaf J Ab₁}
  (j : L ⟶ G) (φ : G ⟶ G')

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map `i : M ⟶ G'` from the
cokernel of `j` given by `φ`. -/
@[expose] def cokerMap (w : j ≫ φ = 0) : cokernel j ⟶ G' := cokernel.desc j φ w

/-- The defining property `q ≫ i = φ`. -/
theorem cokerMap_fac (w : j ≫ φ = 0) : cokernel.π j ≫ cokerMap j φ w = φ := cokernel.π_desc j φ w

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map `i` is a monomorphism
if `j` is the kernel of `φ`. -/
theorem cokerMap_mono (w : j ≫ φ = 0) (h : (ShortComplex.mk j φ w).Exact) : Mono (cokerMap j φ w) :=
  (ShortComplex.exact_iff_mono_cokernel_desc _).mp h

/-- A class which is killed by `j` is the boundary of a section of the quotient. -/
theorem exists_boundary {S : ShortComplex (Sheaf J Ab₁)} (hS : S.ShortExact)
    (y : Sheaf.H.{2} S.X₁ 1) (hy : Sheaf.H.map.{2} S.f 1 y = 0) :
    ∃ m : (constantSheaf J Ab₁).obj ℤ₁ ⟶ S.X₃, boundary hS m = y := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ hS y hy (zero_add 1)
  obtain ⟨m, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  exact ⟨m, (boundary_def hS m).trans hx⟩

end Coker

section Functor
variable {C E : Type 1} [Category.{0} C] [Category.{0} E] (J : GrothendieckTopology C)
  (L : GrothendieckTopology E) (i : C ⥤ E) [i.IsContinuous J L] [i.IsCocontinuous J L] {A : Ab₁}

/-- The restriction of a boundary vanishes exactly if the section of the quotient lifts over the
image of the terminal object. -/
theorem restrictH_boundary_eq_zero {t : C} (ht : IsTerminal t) {P Q : Sheaf L Ab₁}
    {f : (constantSheaf L Ab₁).obj A ⟶ P} {g : P ⟶ Q} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (q : (constantSheaf L Ab₁).obj ℤ₁ ⟶ Q) :
    restrictH.{2} J L i 1 A (boundary hS q) = 0 ↔
      ∃ s : P.obj.obj (op (i.obj t)), g.hom.app (op (i.obj t)) s = valueAt q (i.obj t) := by
  obtain ⟨w', hT⟩ := restricted_exact (J := J) (i := i) (A := A) hS
  have h₀ := restrictH_boundary J L i hS hT (𝟙 _) (𝟙 _)
    (by rw [Iso.inv_hom_id_app_assoc, Category.comp_id])
    ((Category.comp_id _).trans (Category.id_comp _).symm) q
  rw [Category.comp_id] at h₀
  have hv := valueAt_restrict J L i q t
  rw [h₀, boundary_eq_zero hT ht]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.trans hv⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.trans hv.symm⟩⟩

variable {G G' : Sheaf L Ab₁} (j : (constantSheaf L Ab₁).obj A ⟶ G) (φ : G ⟶ G')

/-- The restriction of a map from a constant sheaf, as a map from the constant sheaf of the other
site. -/
@[expose] def restrictUnit : (constantSheaf J Ab₁).obj A ⟶ (siteRestrict J L i).obj G :=
  (constantRestrict J L i).hom.app A ≫ (siteRestrict J L i).map j

theorem restrictUnit_comp (w : j ≫ φ = 0) :
    restrictUnit J L i j ≫ (siteRestrict J L i).map φ = 0 := by
  rw [restrictUnit, Category.assoc, ← Functor.map_comp, w, Functor.map_zero, comp_zero]

theorem restrictUnit_mono [Mono j] : Mono (restrictUnit J L i j) := by
  have : Mono ((siteRestrict J L i).map j) := inferInstance
  exact mono_comp _ _

/-- Restriction along a functor of sites preserves the exactness of `L ⟶ G ⟶ G'`. -/
theorem restrictUnit_exact (w : j ≫ φ = 0) (h : (ShortComplex.mk j φ w).Exact) :
    (ShortComplex.mk (restrictUnit J L i j) ((siteRestrict J L i).map φ)
      (restrictUnit_comp J L i j φ w)).Exact := by
  let e : (ShortComplex.mk j φ w).map (siteRestrict J L i) ≅
      ShortComplex.mk _ _ (restrictUnit_comp J L i j φ w) :=
    ShortComplex.isoMk ((constantRestrict J L i).app A).symm (Iso.refl _) (Iso.refl _)
      (by
        change (constantRestrict J L i).inv.app A ≫ (constantRestrict J L i).hom.app A ≫
          (siteRestrict J L i).map j = (siteRestrict J L i).map j ≫ 𝟙 _
        rw [Iso.inv_hom_id_app_assoc, Category.comp_id])
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact ShortComplex.exact_of_iso e (h.map (siteRestrict J L i))

end Functor

section Slices
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {A : Ab₁} {V : C}

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The restriction of a
boundary.** Let `m` be a section over `V` of the quotient in an exact sequence `0 ⟶ L ⟶ G ⟶ M ⟶ 0`
on the slice over `V`, where `L` is constant. The restriction along `f : U ⟶ V` of the boundary of `m`
vanishes exactly if `m` lifts to `G` over `f`. -/
theorem restrictOver_boundary_eq_zero {P Q : Sheaf (J.over V) Ab₁}
    {j : (constantSheaf (J.over V) Ab₁).obj A ⟶ P} {g : P ⟶ Q} {w : j ≫ g = 0}
    (hS : (ShortComplex.mk j g w).ShortExact)
    (m : (constantSheaf (J.over V) Ab₁).obj ℤ₁ ⟶ Q) {U : C} (f : U ⟶ V) :
    restrictOver.{2} J f 1 A (boundary hS m) = 0 ↔
      ∃ s : P.obj.obj (op (Over.mk f)), g.hom.app (op (Over.mk f)) s = valueAt m (Over.mk f) := by
  refine (restrictH_boundary_eq_zero (J.over U) (J.over V) (Over.map f)
    (Over.mkIdTerminal (X := U)) hS m).trans ?_
  let e : (Over.map f).obj (Over.mk (𝟙 U)) ≅ Over.mk f :=
    Over.isoMk (Iso.refl U) ((Category.id_comp f).trans (Category.id_comp f).symm)
  have move {a b : Over V} (k : a ⟶ b) :
      (∃ s : P.obj.obj (op b), g.hom.app (op b) s = valueAt m b) →
        ∃ s : P.obj.obj (op a), g.hom.app (op a) s = valueAt m a := by
    rintro ⟨s, hs⟩
    exact ⟨res P k s, (res_app g k s).symm.trans ((congrArg (res Q k) hs).trans (res_valueAt m k))⟩
  exact ⟨move e.inv, move e.hom⟩

variable {G G' : Sheaf J Ab₁} (j : (constantSheaf J Ab₁).obj A ⟶ G) (φ : G ⟶ G') (V)

/-- The map `L ⟶ G` on the slice over `V`. -/
@[expose] def sliceUnit : (constantSheaf (J.over V) Ab₁).obj A ⟶
    (siteRestrict (J.over V) J (Over.forget V)).obj G :=
  restrictUnit (J.over V) J (Over.forget V) j

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The map `i : M ⟶ G'` on the
slice over `V`, where `M` is the cokernel of `L ⟶ G`. -/
@[expose] def sliceMap (w : j ≫ φ = 0) : cokernel (sliceUnit J V j) ⟶
    (siteRestrict (J.over V) J (Over.forget V)).obj G' :=
  cokerMap (sliceUnit J V j) ((siteRestrict (J.over V) J (Over.forget V)).map φ)
    (restrictUnit_comp (J.over V) J (Over.forget V) j φ w)

/-- The defining property `q ≫ i = φ` on the slice. -/
theorem sliceMap_fac (w : j ≫ φ = 0) :
    cokernel.π (sliceUnit J V j) ≫ sliceMap J V j φ w =
    (siteRestrict (J.over V) J (Over.forget V)).map φ := cokerMap_fac _ _ _

theorem sliceMap_mono (w : j ≫ φ = 0) (h : (ShortComplex.mk j φ w).Exact) :
    Mono (sliceMap J V j φ w) :=
  cokerMap_mono _ _ _ (restrictUnit_exact (J.over V) J (Over.forget V) j φ w h)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The exact sequence
`0 ⟶ L ⟶ G ⟶ M ⟶ 0` on the slice over `V`. -/
theorem slice_shortExact [Mono j] : (ShortComplex.mk (sliceUnit J V j)
    (cokernel.π (sliceUnit J V j)) (cokernel.condition _)).ShortExact :=
  have : Mono (sliceUnit J V j) := restrictUnit_mono _ _ _ j
  shortExact_cokernel (sliceUnit J V j)

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. The section `i(m)` of `G'`
over `V` given by a section `m` of `M` over `V`. -/
@[expose] def symbol (w : j ≫ φ = 0)
    (m : (constantSheaf (J.over V) Ab₁).obj ℤ₁ ⟶ cokernel (sliceUnit J V j)) :
    G'.obj.obj (op V) := valueAt (m ≫ sliceMap J V j φ w) (Over.mk (𝟙 V))

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The restriction of a class
and its symbol.** Let `j : L ⟶ G` be a monomorphism from a constant sheaf, which is the kernel of
`φ : G ⟶ G'`, and `m` a section of `M = coker j` over `V`. The restriction along `f : U ⟶ V` of the
boundary of `m` vanishes exactly if the restriction of `i(m)` is `φ(s)` for a section `s` of `G` over
`U`. -/
theorem restrictOver_boundary_iff [Mono j] (w : j ≫ φ = 0)
    (h : (ShortComplex.mk j φ w).Exact)
    (m : (constantSheaf (J.over V) Ab₁).obj ℤ₁ ⟶ cokernel (sliceUnit J V j)) {U : C} (f : U ⟶ V) :
    restrictOver.{2} J f 1 A (boundary (slice_shortExact J V j) m) = 0 ↔
      ∃ s : G.obj.obj (op U), φ.hom.app (op U) s = res G' f (symbol J V j φ w m) := by
  have hi := sliceMap_mono J V j φ w h
  refine (restrictOver_boundary_eq_zero J (slice_shortExact J V j) m f).trans ?_
  let k : Over.mk f ⟶ Over.mk (𝟙 V) := Over.homMk f (Category.comp_id f)
  have hz : res G' f (symbol J V j φ w m) =
      (sliceMap J V j φ w).hom.app (op (Over.mk f)) (valueAt m (Over.mk f)) :=
    (res_valueAt (m ≫ sliceMap J V j φ w) k).trans (valueAt_comp m _ _)
  have hq := app_congr (sliceMap_fac J V j φ w) (Over.mk f)
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (hq s).symm.trans ((congrArg _ hs).trans hz.symm)⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, mono_sections (sliceMap J V j φ w) (Over.mk f) ((hq s).trans (hs.trans hz))⟩

/-- Paper: Complete Theorem I.3.5.3.2–3, pp. 103–104; Sch1 Theorem 9.3. **The lift of a class.** A
class in `H¹(V, L)` which is killed in `H¹(V, G)` is the boundary of a section of `M = coker j`. -/
theorem exists_lift [Mono j] (y : Sheaf.H.{2} ((constantSheaf (J.over V) Ab₁).obj A) 1)
    (hy : Sheaf.H.map.{2} (sliceUnit J V j) 1 y = 0) :
    ∃ m, boundary (slice_shortExact J V j) m = y :=
  exists_boundary (slice_shortExact J V j) y hy

end Slices
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCoker
