module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibreExact_Derivation

/-! Reduction of cosimplicial algebras with a chart action. A chart map in
degree zero factors through the equalizer of the two cofaces if the generators
lift to elements whose differences vanish on the fibre. -/

noncomputable section
namespace Masullo.ADIII.HTCups
open CategoryTheory SimplexCategory
open Masullo.ADII.Scholze
open scoped Simplicial TensorProduct ChangeOfRings

variable {O T S : Type} [CommRing O] [CommRing T] [CommRing S] [Algebra O T]
  {R : Type} (coord : R → T)

private theorem maps_agree (Z : CosimplicialObject (CommAlgCat.{0} O))
    (j : T →ₐ[O] Z.obj ⦋0⦌)
    (he : ∀ x, Z.map (δ 0) (j x) = Z.map (δ 1) (j x))
    {n : SimplexCategory} (g : ⦋0⦌ ⟶ n) (x : T) :
    Z.map g (j x) = Z.map (SimplexCategory.const ⦋0⦌ n 0) (j x) := by
  let θ := mkOfLe 0 (g.toOrderHom 0) (Fin.zero_le _)
  have h := congrArg (fun y => Z.map θ y) (he x)
  have h₀ : δ 0 ≫ θ = g := (eq_const_of_zero _).trans (eq_const_of_zero g).symm
  have h₁ : δ 1 ≫ θ = SimplexCategory.const ⦋0⦌ n 0 := eq_const_of_zero _
  change Z.map g (j x) = Z.map (SimplexCategory.const ⦋0⦌ n 0) (j x)
  rw [← h₀, ← h₁, Z.map_comp, Z.map_comp]
  exact h

section
variable (Z : CosimplicialObject (CommAlgCat.{0} O))
  (j : T →ₐ[O] Z.obj ⦋0⦌)
local notation "J" => ModuleCat.restrictScalars (algebraMap O T)
local notation "U" => RelativeAlgebra.underlying

private theorem upgrade (he : ∀ x, Z.map (δ 0) (j x) = Z.map (δ 1) (j x)) :
    ∃ (Y : CosimplicialObject (CommAlgCat.{0} T)) (e : Y ⋙ U T ⋙ J ≅ Z ⋙ U O),
      ∃ ι : ∀ n : ℕ, Z.obj ⦋n⦌ →+* Y.obj ⦋n⦌,
        (∀ (n : ℕ) x, e.hom.app ⦋n⦌ (ι n x) = x) ∧
        ∀ x, ι 0 (j x) = algebraMap T (Y.obj ⦋0⦌) x := by
  let a (n : SimplexCategory) := (Z.map (SimplexCategory.const ⦋0⦌ n 0)).hom.comp j
  let (n : SimplexCategory) : Algebra T (Z.obj n) := (a n).toRingHom.toAlgebra
  let Y : CosimplicialObject (CommAlgCat.{0} T) :=
    { obj := fun n => CommAlgCat.of T (Z.obj n)
      map := fun {m n} g => CommAlgCat.ofHom
        { (Z.map g).hom.toRingHom with
          commutes' := fun x => by
            have h := maps_agree Z j he (SimplexCategory.const ⦋0⦌ m 0 ≫ g) x
            rw [Z.map_comp] at h
            exact h }
      map_id := fun m => by ext x; exact ConcreteCategory.congr_hom (Z.map_id m) x
      map_comp := fun g h => by ext x; exact ConcreteCategory.congr_hom (Z.map_comp g h) x }
  let r (n : SimplexCategory) : ((Y ⋙ U T ⋙ J).obj n) ≅ (Z ⋙ U O).obj n :=
    (AddEquiv.toLinearEquiv (R := O)
      (M := ↑((Y ⋙ U T ⋙ J).obj n)) (M₂ := ↑((Z ⋙ U O).obj n))
      (AddEquiv.refl (Z.obj n)) (fun c x => by
        change (a n (algebraMap O T c)) * (show Z.obj n from x) = c • (show Z.obj n from x)
        rw [AlgHom.commutes, Algebra.smul_def])).toModuleIso
  refine ⟨Y,NatIso.ofComponents r (fun g => by rfl),fun n => RingHom.id _,fun _ _ => rfl,?_⟩
  intro x
  change j x = Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (j x)
  rw [const_eq_id, Z.map_id]
  rfl
end

section
variable [Algebra S O] (E : CosimplicialObject (CommAlgCat.{0} S))
local notation "Z" => (E ⋙ htAlgebraBaseChange S O)
local notation "U" => RelativeAlgebra.underlying
local notation "G" => ModuleCat.extendScalars (algebraMap S O)
local notation "ρ" m:arg => (Algebra.TensorProduct.includeRight (R := S) (A := O) (B := E.obj ⦋m⦌))

private theorem base_cmp :
    ∃ e : Z ⋙ U O ≅ E ⋙ U S ⋙ G, ∀ (n : ℕ) x,
      e.hom.app ⦋n⦌ ((ρ n) x) = (1 : O) ⊗ₜ[S,algebraMap S O] x := by
  let L := (ModuleCat.restrictScalars (algebraMap S O)).obj (ModuleCat.of O O)
  have : IsScalarTower S O L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let c : L ≃ₗ[O] O := LinearEquiv.refl O O
  let e (n : SimplexCategory) : (Z ⋙ U O).obj n ≅ (E ⋙ U S ⋙ G).obj n :=
    (TensorProduct.AlgebraTensorModule.congr c (LinearEquiv.refl S (E.obj n))).symm.toModuleIso
  refine ⟨NatIso.ofComponents e ?_,fun _ _ => rfl⟩
  intro m n g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change O ⊗[S] E.obj m at z
  induction z using TensorProduct.inductionOn with
  | tmul s x => rfl
  | add _ _ hx hy => erw [map_add, map_add, hx, hy]

private theorem base_smul (s : S) (n : ℕ) (x : E.obj ⦋n⦌) :
    (ρ n) (s • x) = algebraMap S O s • (ρ n) x := by
  rw [map_smul, IsScalarTower.algebraMap_smul O s]

private theorem chart_faces (j : T →ₐ[O] (Z).obj ⦋0⦌) (hs : Submodule.span O (Set.range coord) = ⊤)
    (v : R → E.obj ⦋0⦌) (hv : ∀ i, j (coord i) = (ρ 0) (v i))
    (t : S) (ht : algebraMap S O t = 0)
    (hd : ∀ i, ∃ b : E.obj ⦋1⦌, E.map (δ 0) (v i) - E.map (δ 1) (v i) = t • b) :
    ∀ x, (Z).map (δ 0) (j x) = (Z).map (δ 1) (j x) := by
  let u (i : Fin 2) := (((Z).map (δ i)).hom.comp j).toLinearMap
  suffices h : u 0 = u 1 from fun x => LinearMap.congr_fun h x
  apply LinearMap.ext_on_range hs
  intro i
  have he (k : Fin 2) : u k (coord i) = (ρ 1) (E.map (δ k) (v i)) := by
    change ((Z).map _).hom (j _) = _
    rw [hv]
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  rw [he, he]
  obtain ⟨b,hb⟩ := hd i
  apply sub_eq_zero.mp
  erw [← map_sub, hb, base_smul, ht, zero_smul]
  rfl

/-- A chart action on the fibre in degree zero is compatible with every
simplex map if it sends spanning generators to powers with divisible boundary. -/
public theorem reduction (hs : Submodule.span O (Set.range coord) = ⊤)
    (v : R → E.obj ⦋0⦌) (t : S) (ht : algebraMap S O t = 0)
    (hd : ∀ i, ∃ b : E.obj ⦋1⦌, E.map (δ 0) (v i) - E.map (δ 1) (v i) = t • b)
    (h : ∀ (A : CommAlgCat.{0} O) (u : E.obj ⦋0⦌ →+* A),
      (∀ s x, u (s • x) = algebraMap S O s • u x) → ∃ j : T →ₐ[O] A, ∀ i, j (coord i) = u (v i)) :
    ∃ (Y : CosimplicialObject (CommAlgCat.{0} T)) (d : Reduction (algebraMap S O) E Y),
      ∀ i, d.ρ 0 (v i) = algebraMap T (Y.obj ⦋0⦌) (coord i) := by
  obtain ⟨j,hj⟩ := h ((Z).obj ⦋0⦌) (ρ 0).toRingHom (fun s x => base_smul E s 0 x)
  obtain ⟨Y,e,ι,hi,ha⟩ := upgrade Z j (chart_faces coord E j hs v hj t ht hd)
  obtain ⟨g,hg⟩ := base_cmp (O := O) E
  refine ⟨Y,⟨e ≪≫ g, fun n => (ι n).comp (ρ n).toRingHom, ?_⟩,?_⟩
  · intro n x
    exact (congrArg (g.hom.app ⦋n⦌) (hi n ((ρ n) x))).trans (hg n x)
  · intro i
    exact (congrArg (ι 0) (hj i).symm).trans (ha _)

end
end Masullo.ADIII.HTCups
