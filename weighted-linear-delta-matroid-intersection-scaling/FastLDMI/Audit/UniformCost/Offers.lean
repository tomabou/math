import FastLDMI.Audit.UniformCost.Frame
import FastLDMI.Global.Concrete.Ordinary
import FastLDMI.TS2.Rates.Supply

/-! # A single finite table and one uniform cost for all implementations

The ordinary witness is chosen before the reader. The weighted tariff uses
only the matrix programs and the public schedule. In particular its definition
does not build or execute the weighted compiler. -/

open Matrix Finset LDMI Sum
namespace FastLDMI.UniformCost
open Global Global.Finder Global.Concrete Blocking.Tree Blocking.Tree.Tier
open Blocking.Tree.BandInput.Swift (Reader Available)
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000

def OrdinaryAt (r : Regular) (C a : ℝ) : Prop :=
  ∀ ω : Reader, Available ω → Compressed.Uniform (r.catalog ω) C a

theorem one_regular {a : ℝ} (h : 0 < a) :
    ∃ (r : Regular) (C : ℝ), 0 < C ∧ OrdinaryAt r C a := by
  obtain ⟨_,v⟩ := Format.fine h
  obtain ⟨y,C,L,e,b⟩ := Wide.Blueprint.exists_valid v.1
  obtain ⟨k,E,D,F,i,j⟩ := Epoch.Schedule.obtain_supply v.1
  let c₀ := y.constant C L a
  let c₁ := Epoch.Schedule.constant k.depth D F a
  have p : 0 < c₀ := Epoch.Schedule.positive ..
  have q : 0 < c₁ := Epoch.Schedule.positive ..
  refine ⟨⟨y,k,E⟩,c₀+c₁+1001,by positivity,?_⟩
  intro ω sw
  have z : Wide.Mounted.Uniform (Wide.Mounted.catalog ω y) c₀ a :=
    ⟨p,Wide.Mounted.det sw y,by
      intro T I K _ _ _ _ _ _ tt ll s H B live G n m w
      exact Wide.Mounted.served sw h y (Wide.Blueprint.fine_from h v e) b tt ll live⟩
  have u : Epoch.Mounted.Uniform (Epoch.Mounted.catalog k E) c₁ a :=
    ⟨q,Epoch.Mounted.det k E,by
      intro T I K _ _ _ _ _ _ tt ll s H B live G n m w
      exact Epoch.Mounted.served h k E (i.symm ▸ v) j tt ll live⟩
  exact Wide.Combined.join z u h Wide.Combined.tested

open Global.Spiral TS2
variable {a : ℝ}

def tariff (q : Global.Arithmetic (a/2)) (n : ℕ) :=
  Rates.total n (Rates.Growth.allowance q pitch n)

theorem tariff_series (q : Global.Arithmetic (a/2)) : Series (tariff q) a :=
  (Rates.Growth.billing (Rates.Growth.allowance_ok q pitch_profile)).extend (by linarith)

/-- One common specification for the two subordinate procedures. -/
structure Offer (a : ℝ) where
  frame : Frame a
  ordinary : Regular
  tied : Global.Arithmetic (a/2)
  regular : OrdinaryAt ordinary frame.constant a
  service : frame.service = tariff tied

theorem offer {a : ℝ} (h : 0 < a) : Nonempty (Offer a) := by
  obtain ⟨k,b,d,e,f,y⟩ := MM.matrix_kernels (show 0 < a/2 by positivity)
  let q : Global.Arithmetic (a/2) := ⟨k,b,d,e,f,y⟩
  obtain ⟨r,C,p,z⟩ := one_regular h
  obtain ⟨w,i,j⟩ := Frame.exists_for h p (tariff_series q)
  exact ⟨⟨w,r,q,i.symm ▸ z,j⟩⟩

end
end FastLDMI.UniformCost
