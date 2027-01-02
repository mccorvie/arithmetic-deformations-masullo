module

public import Masullo.PartI.Chapter3.Periods.Analytic.ContinuousKoszulComparison_Resolution
public import Masullo.PartI.Chapter1.DoubleComplex.Augmentations

/-!
# From the starred Taylor complex to Koszul cochains

Paper: Complete, I.1.7.1.1, p. 47, and I.3.5.3.1, p. 102.
A coefficient calculation on the starred column is enough to compare
the two augmentations. The signed differential and the comparison
from the continuous resolution are the existing ones.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred

open CategoryTheory TopRep PeriodChart Masullo.ADII Masullo.ADII.ToricPresentation
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "π" => ComplexShape.up ℕ
attribute [local instance] affineTensorSigns

variable {k G : Type} [CommRing k] [TopologicalSpace k] [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] {r : ℕ} (g : Fin r → G) (X : TopRep.{0} k G) (s : S →+* k)
  {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

local notation "W" b:max => TopRep.V (resolutionX X (b+1))
local notation "K" => koszul (generatorDiff g X) (generatorDiff_commute g X)
local notation "T" => ModuleCat.restrictScalars s
local notation "C" => U.affineTotal

/-- Values of starred forms, in homogeneous coordinates at the ordinary
vertices. Only the two separate differential identities are needed. -/
structure Evaluation where
  value (b a : ℕ) : (U.column b).X a →ₛₗ[s] ((Fin a ↪o Fin r) → W b)
  face (b a : ℕ) (x : (U.column b).X a) :
    value (b+1) a ((U.columnStep b).f a x) = fun I => (d X (b+1)).hom (value b a x I)
  star (b a : ℕ) (x : (U.column b).X a) :
    value b (a+1) ((U.column b).d a (a+1) x) =
      differential (generatorDiff g (resolutionX X (b+1))) a (value b a x)

namespace Evaluation

variable {g X s U} (z : Evaluation g X s U)

/-- Evaluation on a single summand, followed by the resolution comparison. -/
def component (b a m : ℕ) (hm : b+a = m) : (U.column b).X a ⟶ (T).obj ((K).X m) :=
  ModuleCat.ofHom (R := S) (X := (U.column b).X a) (Y := (T).obj ((K).X m))
    { toFun := fun x => resolutionStep g X b a m hm (z.value b a x)
      map_add' := by intros; rw [map_add, map_add]; rfl
      map_smul' := fun c x => by
        rw [LinearMap.map_smulₛₗ, map_smul]
        rfl }

/-- Evaluation on each diagonal of the original affine total. -/
def atDegree (m : ℕ) : (C).X m ⟶ (T).obj ((K).X m) :=
  U.bicomplex.totalDesc (c₁₂ := π) (fun b a hm => z.component b a m hm)

theorem atDegree_ι (b a m : ℕ) (hm : b+a = m) (x : (U.column b).X a) :
    z.atDegree m (U.bicomplex.ιTotal π b a m hm x) =
      resolutionStep g X b a m hm (z.value b a x) :=
  ConcreteCategory.congr_hom (U.bicomplex.ι_totalDesc (c₁₂ := π)
    (fun u v h => z.component u v m h) b a hm) x

private theorem d_inclusion (K₀ : HomologicalComplex₂ (ModuleCat.{0} S) π π)
    (a n m : ℕ) (hm : a+n = m) (hh : a+1+n = m+1) (hv : a+(n+1) = m+1)
    (x : (K₀.X a).X n) :
    (K₀.total π).d m (m+1) (K₀.ιTotal π a n m hm x) =
      (ComplexShape.ε₁ π π π (a,n) : ℤ) • K₀.ιTotal π (a+1) n (m+1) hh ((K₀.d a (a+1)).f n x) +
      (ComplexShape.ε₂ π π π (a,n) : ℤ) • K₀.ιTotal π a (n+1) (m+1) hv ((K₀.X a).d n (n+1) x) := by
  have he : K₀.ιTotal π a n m hm ≫ (K₀.total π).d m (m+1) =
      ComplexShape.ε₁ π π π (a,n) • ((K₀.d a (a+1)).f n ≫ K₀.ιTotal π (a+1) n (m+1) hh) +
      ComplexShape.ε₂ π π π (a,n) • ((K₀.X a).d n (n+1) ≫ K₀.ιTotal π a (n+1) (m+1) hv) := by
    rw [HomologicalComplex₂.total_d, Preadditive.comp_add, K₀.ι_D₁, K₀.ι_D₂,
      K₀.d₁_eq π (show (π).Rel a (a+1) from rfl) n (m+1) hh,
      K₀.d₂_eq π a (show (π).Rel n (n+1) from rfl) (m+1) hv]
  exact ConcreteCategory.congr_hom he x

private theorem ofColumns_d (X : ℕ → CochainComplex (ModuleCat.{0} S) ℕ)
    (d : ∀ a, X a ⟶ X (a+1)) (sq : ∀ a, d a ≫ d (a+1) = 0) (a : ℕ) :
    (ofColumns X d sq).d a (a+1) = d a := CochainComplex.of_d X d a

private theorem d_ι (U : ToricPresentation r R) (a n m : ℕ) (hm : a+n = m) (hh : a+1+n = m+1) (hv : a+(n+1) = m+1)
    (x : (U.column a).X n) :
    U.affineTotal.d m (m+1) (U.bicomplex.ιTotal π a n m hm x) =
      (ComplexShape.ε₁ π π π (a,n) : ℤ) •
        U.bicomplex.ιTotal π (a+1) n (m+1) hh ((U.columnStep a).f n x) +
      (ComplexShape.ε₂ π π π (a,n) : ℤ) •
        U.bicomplex.ιTotal π a (n+1) (m+1) hv ((U.column a).d n (n+1) x) := by
  have he : U.bicomplex.d a (a+1) = U.columnStep a :=
    ofColumns_d U.column U.columnStep U.columnStep_sq a
  have hd := d_inclusion U.bicomplex a n m hm hh hv x
  rw [he] at hd
  exact hd

private theorem over_d (m : ℕ) (x : (Fin m ↪o Fin r) → X.V) :
    (T).map ((K).d m (m+1)) x = differential (generatorDiff g X) m x := by
  have hd : (K).d m (m+1) = ModuleCat.ofHom (differential (generatorDiff g X) m) :=
    CochainComplex.of_d
      (fun i => ModuleCat.of k ((Fin i ↪o Fin r) → X.V))
      (fun i => ModuleCat.ofHom (differential (generatorDiff g X) i)) m
  exact congrArg (fun q : (K).X m ⟶ (K).X (m+1) => (T).map q x) hd

theorem atDegree_comm (m : ℕ) :
    z.atDegree m ≫ (T).map ((K).d m (m+1)) =
      (C).d m (m+1) ≫ z.atDegree (m+1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro b a hm
  have eq : b + a = m := hm
  have hh : b+1+a = m+1 := by omega
  have hv : b+(a+1) = m+1 := by omega
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (T).map ((K).d m (m+1)) (z.atDegree m (U.bicomplex.ιTotal π b a m hm x)) =
    z.atDegree (m+1) ((C).d m (m+1) (U.bicomplex.ιTotal π b a m hm x))
  have h₁ : (ComplexShape.ε₁ π π π (b,a) : ℤ) = 1 := rfl
  have h₂ : (ComplexShape.ε₂ π π π (b,a) : ℤ) = (-1 : ℤ)^b := by
    change ((↑((-1 : ℤˣ)^b)) : ℤ) = _
    rw [Units.val_pow_eq_pow_val]
    rfl
  erw [z.atDegree_ι b a m eq x, over_d, resolutionStep_d, d_ι U b a m eq hh hv x,
    map_add, map_zsmul, map_zsmul, h₁, one_smul, h₂, z.atDegree_ι, z.atDegree_ι, z.face, z.star]
  rfl

/-- Total comparison built using the signed differential of the manuscript. -/
def total : C ⟶ ((T).mapHomologicalComplex π).obj K :=
  CochainComplex.ofHom z.atDegree (fun m => (z.atDegree_comm m).symm)

/-- Formula on the augmentation from normalized Taylor cochains.
Homogenization is taken in the chosen continuous resolution. -/
theorem total_iota (h : Continuous fun u : G × X.V => X.ρ u.1 u.2)
    (b : ℕ) (x : normalizedCoeff U.cech b) (f : C(Fin b → G, X.V))
    (hf : ∀ I, z.value b 0
      (fun _ => ⟨U.blockMap Fin.castSucc x.val, U.includeOld_mem b x⟩) I =
        homogenization X h b f) :
    (U.iota ≫ z.total).f b x = ((continuousKoszulMap g X h).f b).hom f := by
  change z.atDegree b (U.iota.f b x) = _
  erw [iota_apply, z.atDegree_ι, funext hf]
  exact resolutionStep_start g X h b f

/-- Formula on the augmentation from the Jackson complex.
Only the constant tuple is used at this end. -/
theorem total_eta (a : ℕ) (x : U.K.X a) (I : Fin a ↪o Fin r) :
    (U.eta ≫ z.total).f a x I =
      z.value 0 a (fun J => ⟨U.includeStar (x J), Submodule.mem_top⟩) I 1 := by
  change z.atDegree a (U.eta.f a x) I = _
  erw [eta_apply, z.atDegree_ι]
  exact congrFun (resolutionStep_zero g X a _) I

/-- Formula on every summand of the total, including positive bidegrees. -/
theorem total_ι (b a m : ℕ) (hm : b+a = m) (x : (U.column b).X a) :
    z.total.f m (U.bicomplex.ιTotal π b a m hm x) =
      resolutionStep g X b a m hm (z.value b a x) :=
  z.atDegree_ι b a m hm x

end Evaluation
end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred
