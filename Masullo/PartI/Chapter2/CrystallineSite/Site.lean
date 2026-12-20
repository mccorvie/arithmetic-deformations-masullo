module

public import Masullo.PartI.Chapter2.CrystallineSite.AlgebraSheaf
public import Masullo.PartI.Chapter2.CrystallineSite.Diagram
public import Masullo.PartI.Chapter2.CrystallineSite.Residue
import Masullo.PartI.Chapter2.CrystallineSite.Site_Imports

/-!
# The `q`-crystalline site `Cris_q(X)` (Complete Definition I.2.1.1.1, pp. 54–55)

For `X` smooth over `ℤ` the site `CrisQ X` is the site of étale charts
(`Masullo.Foundations.ChartSite`) over the diagram `B^a_{U,V,r} = B^a_V / G_r B^a_V` of `ℋ`-algebras
(`Crystals.chartAlgebras`), where `U` runs over the affine étale charts of `X` and `V` over the finite
generating sets of `A_U`. The rings are those constructed in Part I from the primewise fractions.

* `CrisQ X`, `topology X`: the category and the coverings;
* `structureAlgebras X`, `structureSheaf X`: the sheaf of `ℋ`-algebras `O_{q,X}` (I.2.1.1.5);
* `U i`, `T i`, `immersion i`: the schemes of an index `i = (U, V, a, r)` and `U ↪ T_i`.

The diagrams (I.2.1.1.2) and (I.2.1.1.4) are in `CrystallineSite/Squares.lean`.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals

local notation "S" => Polynomial ℤ
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

variable (X : SmSch)

/-! ### The site -/

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The diagram `i = (U, V, a, r) ↦ B^a_{U,V,r}` of
`ℋ`-algebras attached to `X`. Here `U` runs over a small model of the affine étale charts of `X`, with
the maps over `X`. -/
@[expose] def diagram :
    (Label (etaleRings X) × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro :=
  chartAlgebras (etaleRings X)

/-- The diagram is `chartAlgebras` at the affine étale charts of `X`. -/
theorem diagram_def : diagram X = chartAlgebras (etaleRings X) := by rfl

/-- Paper: Complete Definition I.2.1.1.1, pp. 54–55. The `q`-crystalline site `Cris_q(X)`. An object
is an index `i = (U, V, a, r)` with an étale map `W → T_i = Spec(B^a_{U,V,r})`. A morphism
from `W'` over `T_j` to `W` over `T_i` is an arrow of indices (I.2.1.1.3) with a map `W' → W` over
the resulting `T_j → T_i`.

Deviation: `W` is affine ("We can work with affine `W` throughout", p. 55). -/
@[expose] def CrisQ : Type 1 := ChartSite.EtaleChart (diagram X)

instance instCategoryCrisQ : Category.{0} (CrisQ X) :=
  inferInstanceAs (Category (ChartSite.EtaleChart (diagram X)))

/-- The site is essentially small, so it has derived global sections. -/
instance instEssentiallySmallCrisQ : EssentiallySmall.{0} (CrisQ X) :=
  inferInstanceAs (EssentiallySmall.{0} (ChartSite.EtaleChart (diagram X)))

/-- `CrisQ X` is the category of étale charts over `diagram X`. -/
theorem CrisQ_def : CrisQ X = ChartSite.EtaleChart (diagram X) := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The topology of `Cris_q(X)`: "A covering at `i`
consists of a jointly surjective family of étale morphisms `W_α → W` with index map the identity
of `i`." -/
@[expose] def topology : GrothendieckTopology (CrisQ X) :=
  ChartSite.EtaleChart.topology (diagram X)

variable {X}

/-- Paper: Complete Definition I.2.1.1.1, p. 55. A sieve on `(i, W)` is covering when its members with
index map the identity of `i` are jointly surjective onto `W`. -/
theorem mem_topology (W : CrisQ X) (s : Sieve W) :
    s ∈ topology X W ↔ ∀ x : Spec W.W.left.unop,
      ∃ (W' : (ChartSite.chartScheme (diagram X) W.index).AffineEtale) (v : W' ⟶ W.W),
        s (ChartSite.EtaleChart.vertical W v) ∧ x ∈ Set.range (Spec.map v.left.unop) := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 55. A jointly surjective family of étale morphisms
`W_α → W` over a fixed `T_i` generates a covering sieve. -/
theorem family_mem_topology (W : CrisQ X) {ι : Type*}
    (W' : ι → (ChartSite.chartScheme (diagram X) W.index).AffineEtale) (v : ∀ α, W' α ⟶ W.W)
    (h : ∀ x : Spec W.W.left.unop, ∃ α, x ∈ Set.range (Spec.map (v α).left.unop)) :
    Sieve.generate (Presieve.ofArrows (fun α => (⟨W.index, W' α⟩ : CrisQ X))
      (fun α => ChartSite.EtaleChart.vertical W (v α))) ∈ topology X W := by
  intro x
  obtain ⟨α, hα⟩ := h x
  exact ⟨W' α, v α, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk α), hα⟩

variable (X)

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.5). The structure sheaf
`O_{q,X}(W) = Γ(W, O_W)` as a presheaf of `ℋ`-algebras, the action of `ℋ` being that of
`ℋ → S/(a_r) → B^a_{U,V,r}`. -/
@[expose] def structureAlgebras : (CrisQ X)ᵒᵖ ⥤ CommAlgCat.{0} Habiro :=
  ChartSite.EtaleChart.algebraSections (diagram X)

/-- Paper: Complete §I.2.1.1, p. 55. "Ordinary étale descent makes `O_{q,X}` a sheaf of
`ℋ`-algebras": the presheaf of rings is a sheaf. -/
theorem structureAlgebras_isSheaf_rings : Presheaf.IsSheaf (topology X)
    ((structureAlgebras X ⋙ forget₂ (CommAlgCat.{0} Habiro) CommRingCat.{0}) ⋙
      forget₂ CommRingCat.{0} RingCat.{0}) :=
  ChartSite.EtaleChart.sections_isSheaf (diagram X)

/-- Paper: Complete §I.2.1.1, p. 55. "Ordinary étale descent makes `O_{q,X}` a sheaf of
`ℋ`-algebras": the presheaf of `ℋ`-modules is a sheaf. -/
theorem structureAlgebras_isSheaf : Presheaf.IsSheaf (topology X)
    (structureAlgebras X ⋙ forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
      forget₂ _ (ModuleCat.{0} Habiro)) :=
  ChartSite.EtaleChart.algebraModules_isSheaf (diagram X)

/-- Paper: Complete Definition I.2.1.1.1, p. 55. "Ordinary étale descent makes `O_{q,X}` a sheaf of
`ℋ`-algebras": `O_{q,X}` is a sheaf with values in the category of `ℋ`-algebras, that is, the presheaf
`structureAlgebras X` itself satisfies the sheaf condition for `topology X`. -/
theorem structureAlgebras_isSheaf_algebras : Presheaf.IsSheaf (topology X) (structureAlgebras X) :=
  ChartSite.EtaleChart.algebraSections_isSheaf (diagram X)

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The structure sheaf `O_{q,X}` as a sheaf of rings. -/
@[expose] def ringSheaf : Sheaf (topology X) RingCat.{0} := ChartSite.EtaleChart.ringSheaf (diagram X)

/-- Paper: Complete Definition I.2.1.1.1, p. 55. The structure sheaf `O_{q,X}` as a sheaf of
`ℋ`-modules. -/
@[expose] def structureSheaf : Sheaf (topology X) (ModuleCat.{0} Habiro) :=
  ChartSite.EtaleChart.structureSheaf (diagram X)

/-- The sheaf of `ℋ`-modules `structureSheaf X` underlies the presheaf of `ℋ`-algebras
`structureAlgebras X`. -/
@[expose] def structureSheafIso :
    structureAlgebras X ⋙ forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
      forget₂ _ (ModuleCat.{0} Habiro) ≅ (structureSheaf X).obj :=
  ChartSite.EtaleChart.algebraModulesIso (diagram X)

/-! ### The schemes `T_i` and the closed subschemes `U ↪ T_i` -/

variable {X}

/-- The index `(U, V, a, r)` of an object of the site. -/
@[expose] def CrisQ.idx (W : CrisQ X) : Index (etaleRings X) :=
  ⟨⟨W.index.1.1, OrderDual.ofDual W.index.2⟩, W.index.1.2⟩

/-- The arrow of indices of a morphism of the site, in the direction of schemes. -/
@[expose] def CrisQ.idxMap {W' W : CrisQ X} (g : W' ⟶ W) : W'.idx ⟶ W.idx :=
  Index.ofTowerMap g.indices

theorem CrisQ.idx_toTower (W : CrisQ X) : W.idx.toTower = W.index := by rfl

theorem CrisQ.toTowerMap_idxMap {W' W : CrisQ X} (g : W' ⟶ W) :
    Index.toTowerMap (CrisQ.idxMap g) = g.indices := by rfl

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.5). The scalar `x ∈ ℋ` acts on
`O_{q,X}(W) = Γ(W, O_W)` through its residue in `S/(a_r)` and `S/(a_r) → B^a_{U,V,r} → Γ(W, O_W)`. -/
theorem structureAlgebras_algebraMap (W : CrisQ X) (x : Habiro) :
    algebraMap Habiro ((structureAlgebras X).obj (op W)) x =
      (Spec.preimage W.W.hom).hom (W.idx.scalarLevel (proj W.idx.chart.r.val x)) := by rfl

/-- The affine étale `X`-scheme `U` of a pair `(U, V)`. -/
@[expose] def labelChart (ℓ : Label (etaleRings X)) : X.obj.AffineEtale :=
  ((equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.obj ℓ.chart).unop

/-- The affine étale `X`-scheme `U` of an index `(U, V, a, r)`. -/
@[expose] def affineChart (i : Index (etaleRings X)) : X.obj.AffineEtale := labelChart i.chart.label

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The scheme `U = Spec(A_U)` of an index
`(U, V, a, r)`. -/
@[expose] def U (i : Index (etaleRings X)) : Scheme.{0} := Spec (affineChart i).left.unop

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The étale map `U → X`. -/
@[expose] def toX (i : Index (etaleRings X)) : U i ⟶ X.obj := (affineChart i).hom

/-- The map `U → X` is étale. -/
instance instEtaleToX (i : Index (etaleRings X)) : Etale (toX i) := (affineChart i).prop

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.3). The map `u : U' → U` of a
morphism of indices. -/
@[expose] def uMap {j i : Index (etaleRings X)} (f : j ⟶ i) : U j ⟶ U i :=
  Spec.map ((etaleRings X).map f.chart.arrow.base).hom

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.3). "`u : U' → U` over `X`". -/
theorem uMap_toX {j i : Index (etaleRings X)} (f : j ⟶ i) : uMap f ≫ toX i = toX j :=
  ChartSite.EtaleChart.affineEtale_w
    ((equivSmallModel.{0} (X.obj.AffineEtaleᵒᵖ)).inverse.map f.chart.arrow.base).unop

/-- Paper: Complete Definition I.2.1.1.1, p. 54, equation (I.2.1.1.1). The scheme
`T_i = T^a_{U,V,r} = Spec(B^a_{U,V,r})`. -/
@[expose] def T (i : Index (etaleRings X)) : Scheme.{0} := Spec i.ring

/-- Paper: Complete Definition I.2.1.1.1, p. 54. The map `f_{ji} : T_j → T_i` of a morphism of
indices. -/
@[expose] def tMap {j i : Index (etaleRings X)} (f : j ⟶ i) : T j ⟶ T i :=
  Spec.map (Index.ringMap f)

/-- Paper: Complete §I.2.1.1, p. 54. "The augmentation at `q = 1` gives a closed immersion
`U ↪ T^a_{U,V,r}`." -/
@[expose] def immersion (i : Index (etaleRings X)) : U i ⟶ T i :=
  Spec.map (CommRingCat.ofHom i.augmentation)

/-- Paper: Complete §I.2.1.1, p. 54. The map `U → T^a_{U,V,r}` is a closed immersion. -/
instance instIsClosedImmersionImmersion (i : Index (etaleRings X)) :
    IsClosedImmersion (immersion i) :=
  IsClosedImmersion.spec_of_surjective _ i.augmentation_surjective

/-- Paper: Complete Definition I.2.1.1.1, p. 55, equation (I.2.1.1.4). The closed immersions `U ↪ T_i`
are compatible with the morphisms of indices. -/
theorem immersion_tMap {j i : Index (etaleRings X)} (f : j ⟶ i) :
    immersion j ≫ tMap f = uMap f ≫ immersion i := by
  refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _))
  exact CommRingCat.hom_ext (RingHom.ext fun y => Index.augmentation_ringMap f y)

/-- Paper: Complete §I.2.1.1, p. 54. The map `T_i → Spec(S/(a_r))` given by the scalars. -/
@[expose] def toScalars (i : Index (etaleRings X)) :
    T i ⟶ Spec (CommRingCat.of (S ⧸ habiroSystem.level i.chart.r.val)) :=
  Spec.map (CommRingCat.ofHom i.scalarLevel)

end Masullo.Complete.CrystallineSite
