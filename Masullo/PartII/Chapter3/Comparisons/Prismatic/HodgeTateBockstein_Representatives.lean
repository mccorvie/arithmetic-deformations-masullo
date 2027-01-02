module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Cocycles
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Cohomology

/-!
# The Bockstein on representing cocycles

Complete, Theorem II.3.8.3.1, pp. 209–210. Let `K` be a complex of `R`-modules on whose terms the
generator `d` is injective. If `a` is a cochain of `K` with `δ a = d b`, then the Bockstein of the
class of `1 ⊗ a` in `T ⊗ᴸ K` is the class of `1 ⊗ b` tensored with the class `e` of `d` in the
conormal module. There is no sign.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {c : ConormalData R S T}

/-- The termwise reduction of a complex. -/
@[expose] def reducedComplex (c : ConormalData R S T)
    (K : CochainComplex (ModuleCat.{u+1} R) ℤ) : CochainComplex (ModuleCat.{u+1} T) ℤ :=
  letI : (ModuleCat.extendScalars.{u,u,u+1} c.ρ).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{u+1} c.ρ).left_adjoint_additive
  ((ModuleCat.extendScalars.{u,u,u+1} c.ρ).mapHomologicalComplex (.up ℤ)).obj K

/-- The comparison of the cohomology of the derived reduction with the termwise reduction. -/
@[expose] def reducedCohomologyComparison (c : ConormalData R S T)
    (K : CochainComplex (ModuleCat.{u+1} R) ℤ) (j : ℕ) :
    reducedCohomology c (DerivedCategory.Q.obj K) j ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) (j : ℤ)).obj
        (DerivedCategory.Q.obj (reducedComplex c K)) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) (j : ℤ)).map
    ((totalDerivedExtensionScalars.{u,u,u+1} c.ρ).comparison.app K)

private theorem reducedComplex_d (K : CochainComplex (ModuleCat.{u+1} R) ℤ) (n n' : ℤ)
    (a : K.X n) : (reducedComplex c K).d n n' (reduceTerm c.ρ (K.X n) a) =
      reduceTerm c.ρ (K.X n') (K.d n n' a) := by rfl

/-- Every class of the termwise reduction is represented by a cochain `a` with `δ a = d b`. -/
theorem reducedComplex_representative {d : R} {e : c.L} (g : c.Generated d e)
    (K : CochainComplex (ModuleCat.{u+1} R) ℤ) (n : ℤ)
    (γ : (DerivedCategory.homologyFunctor (ModuleCat.{u+1} T) n).obj
      (DerivedCategory.Q.obj (reducedComplex c K))) :
    ∃ (a : K.X n) (b : K.X (n + 1)), K.d n (n + 1) a = d • b ∧
      Represents (reducedComplex c K) n (reduceTerm c.ρ (K.X n) a) γ := by
  obtain ⟨x, hx, h⟩ := Represents.exists_rep γ
  obtain ⟨a, rfl⟩ := reduceTerm_surjective c.ρ c.surjective_quot (K.X n) x
  obtain ⟨b, hb⟩ := reduceTerm_eq_zero c.ρ c.surjective_quot g.ker _ _ h
  exact ⟨a, b, hb, hx⟩

private theorem reduceTerm_generator {d : R} {e : c.L} (g : c.Generated d e)
    (M : ModuleCat.{u+1} R) (m : M) : reduceTerm c.ρ M (d • m) = 0 := by
  rw [← c.proj_reduceTerm, ← g.incl_twistTerm M m]
  exact ConcreteCategory.congr_hom (c.incl_proj M) _

private theorem paste_connecting {C : Type*} [Category* C] {a a' b b' b₂ f f₁ f₂ k k' : C}
    {r : a ⟶ a'} {i : a ⟶ b} {i' : a' ⟶ b'} {q₃ : b ⟶ b'} {f₃ : b' ⟶ b₂} {s : b ⟶ f}
    {q₁ : f ⟶ f₁} {g : f₁ ⟶ f₂} {g' : f₂ ⟶ f₁} {δ : b₂ ⟶ f₂} {t : f ⟶ k} {t' : f₁ ⟶ k'}
    {m : k ⟶ k'} (h₁ : r ≫ i' = i ≫ q₃) (h₂ : s ≫ q₁ ≫ g = (q₃ ≫ f₃) ≫ δ) (hg : g ≫ g' = 𝟙 f₁)
    (h₃ : q₁ ≫ t' = t ≫ m) : (i ≫ s ≫ t) ≫ m = r ≫ i' ≫ f₃ ≫ δ ≫ g' ≫ t' := by
  have h : s ≫ q₁ = q₃ ≫ f₃ ≫ δ ≫ g' := by
    rw [← Category.assoc, ← Category.assoc, ← h₂]
    simp only [Category.assoc, hg, Category.comp_id]
  rw [reassoc_of% h₁, Category.assoc, Category.assoc, ← h₃, reassoc_of% h]

/-- The connecting map of the conormal sequence computed on the termwise sequence. -/
private theorem moduleBockstein_model (hc : c.Principal)
    (K : CochainComplex (ModuleCat.{u+1} R) ℤ) (hS : ((moduleData c hc).complexes K).ShortExact)
    (j : ℕ) (hj : (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ)) :
    moduleBockstein c hc (DerivedCategory.Q.obj K) j ≫
        c.twist.map (reducedCohomologyComparison c K (j + 1)) =
      (ModuleCat.restrictScalars.{u+1} c.τ).map (reducedCohomologyComparison c K j) ≫
        ((ModuleCat.restrictScalars.{u+1} c.τ).mapDerivedCategoryHomologyIso (j : ℤ)).inv.app
          (DerivedCategory.Q.obj (reducedComplex c K)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)).map
          ((ModuleCat.restrictScalars.{u+1} c.τ).mapDerivedCategoryFactors.hom.app
            (reducedComplex c K)) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) 0).shiftMap
          (DerivedCategory.triangleOfSESδ hS) (j : ℤ) ((j + 1 : ℕ) : ℤ) hj ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) ((j + 1 : ℕ) : ℤ)).map
          (c.twist.mapDerivedCategoryFactors.inv.app (reducedComplex c K)) ≫
        (c.twist.mapDerivedCategoryHomologyIso ((j + 1 : ℕ) : ℤ)).hom.app
          (DerivedCategory.Q.obj (reducedComplex c K)) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) 0
  let q := (totalDerivedExtensionScalars.{u,u,u+1} c.ρ).comparison.app K
  let H₀ := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) (j : ℤ)
  let H₁ := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) ((j + 1 : ℕ) : ℤ)
  have hconn := (moduleData c hc).sequence.conn_app K hS
  have h₂ := (H.shiftMap_comp ((moduleData c hc).sequence.conn.app (DerivedCategory.Q.obj K))
    ((moduleData c hc).sequence.c₁.app K) _ _ hj).symm.trans
      ((congrArg (fun t => H.shiftMap (show ShiftedHom _ _ (1 : ℤ) from t) (j : ℤ)
        ((j + 1 : ℕ) : ℤ) hj) hconn).trans (H.shiftMap_comp' _ _ _ _ hj))
  refine paste_connecting (((ModuleCat.restrictScalars.{u+1} c.τ).mapDerivedCategoryHomologyIso
    (j : ℤ)).inv.naturality q)
    ((congrArg (_ ≫ ·) (H₁.map_comp _ _).symm).trans (h₂.trans
      (congrArg (· ≫ _) (H₀.map_comp _ _))))
    ((H₁.map_comp _ _).symm.trans ((congrArg H₁.map
      (c.twist.mapDerivedCategoryFactors.hom_inv_id_app _)).trans (H₁.map_id _)))
    ((c.twist.mapDerivedCategoryHomologyIso ((j + 1 : ℕ) : ℤ)).hom.naturality q)

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The Bockstein on representing cocycles. -/
theorem moduleBockstein_represents (hc : c.Principal) {d : R} {e : c.L} (g : c.Generated d e)
    (K : CochainComplex (ModuleCat.{u+1} R) ℤ) (hK : ∀ n, Mono (d • 𝟙 (K.X n))) (j : ℕ)
    (a : K.X (j : ℤ)) (b : K.X ((j + 1 : ℕ) : ℤ)) (hb : K.d _ _ a = d • b)
    (γ : reducedCohomology c (DerivedCategory.Q.obj K) j)
    (h : Represents (reducedComplex c K) (j : ℤ) (reduceTerm c.ρ (K.X (j : ℤ)) a)
      (reducedCohomologyComparison c K j γ)) :
    ∃ β, Represents (reducedComplex c K) ((j + 1 : ℕ) : ℤ) (reduceTerm c.ρ (K.X _) b) β ∧
      c.twist.map (reducedCohomologyComparison c K (j + 1))
        (moduleBockstein c hc (DerivedCategory.Q.obj K) j γ) = c.twistTerm e _ β := by
  let 𝒞 := moduleData c hc
  have hr : 𝒞.Reg K := ⟨d, e, g, hK⟩
  have hS : (𝒞.complexes K).ShortExact := 𝒞.sequence.exact K hr
  have hj : (1 : ℤ) + j = ((j + 1 : ℕ) : ℤ) := by lia
  have hj' : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by lia
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u+1} S) 0
  let C := reducedComplex c K
  have hd : C.d (j : ℤ) ((j : ℤ) + 1) (reduceTerm c.ρ (K.X (j : ℤ)) a) = 0 :=
    (congrArg (reduceTerm c.ρ (K.X ((j + 1 : ℕ) : ℤ))) hb).trans (reduceTerm_generator g _ b)
  have hd' : C.d ((j + 1 : ℕ) : ℤ) (((j + 1 : ℕ) : ℤ) + 1) (reduceTerm c.ρ (K.X _) b) = 0 := by
    have hi : Function.Injective fun m : K.X (((j + 1 : ℕ) : ℤ) + 1) => d • m :=
      (ModuleCat.mono_iff_injective _).mp (hK _)
    have h₀ : K.d ((j + 1 : ℕ) : ℤ) (((j + 1 : ℕ) : ℤ) + 1) b = 0 := by
      refine hi (Eq.trans ?_ (smul_zero d).symm)
      refine ((K.d _ _).hom.map_smul d b).symm.trans ((congrArg (K.d _ _) hb.symm).trans ?_)
      exact ConcreteCategory.congr_hom (K.d_comp_d _ _ _) a
    exact (congrArg (reduceTerm c.ρ _) h₀).trans (reduceTerm_zero c.ρ _)
  obtain ⟨β, hβ⟩ := Represents.of_cocycle hd'
  refine ⟨β, hβ, ?_⟩
  -- the class in the third term
  have h₃ := Represents.functor_inv (ModuleCat.restrictScalars.{u+1} c.τ) (fun _ m => m)
    (fun _ _ => rfl) hd h
  -- the connecting map
  have h₁ := Represents.connecting hS hj' hj (reduceTerm c.σ (K.X (j : ℤ)) a)
    (c.twistTerm e _ (reduceTerm c.ρ (K.X _) b))
    ((g.incl_twistTerm (K.X _) b).trans (congrArg (reduceTerm c.σ (K.X _)) hb.symm))
    ((congrArg (fun t => Represents _ (j : ℤ) t _) (c.proj_reduceTerm (K.X (j : ℤ)) a)).mpr h₃)
  have h₂ := hβ.functor c.twist (c.twistTerm e) (fun _ _ => rfl) h₁
  exact (ConcreteCategory.congr_hom (moduleBockstein_model hc K hS j hj) γ).trans h₂

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
