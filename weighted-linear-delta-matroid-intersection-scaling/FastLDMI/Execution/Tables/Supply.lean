import FastLDMI.Execution.Tables.Search

/-! # Choosing a regular family while retaining the certificate for its actual tables -/

open Matrix Finset LDMI
namespace FastLDMI.CheckedTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Audit.MatrixLoops
open Audit.Coefficients (fee)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3800
set_option maxHeartbeats 310000

open Blocking.Tree.BandInput.Swift (Reader Available)

theorem regular {a : ℝ} (h : 0 < a) :
    ∃ (r : Regular) (C : ℝ), 0 < C ∧ Search r ∧ OrdinaryAt r C a := by
  obtain ⟨_,v⟩ := Format.fine h
  obtain ⟨y,C,L,e,b⟩ := Wide.Blueprint.exists_valid v.1
  obtain ⟨k,E,D,F,i,j⟩ := Epoch.Schedule.obtain_supply v.1
  let c₀ := y.constant C L a
  let c₁ := Epoch.Schedule.constant k.depth D F a
  have p : 0 < c₀ := Epoch.Schedule.positive ..
  have q : 0 < c₁ := Epoch.Schedule.positive ..
  refine ⟨⟨y,k,E⟩,c₀+c₁+1001,by positivity,search b j,?_⟩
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

theorem with_tables {a : ℝ} (h : 0 < a) : ∃ l : Offer a, Search l.ordinary := by
  obtain ⟨k,b,d,e,f,y⟩ := MM.matrix_kernels (show 0 < a/2 by positivity)
  let q : Global.Arithmetic (a/2) := ⟨k,b,d,e,f,y⟩
  obtain ⟨r,C,p,c,z⟩ := regular h
  obtain ⟨w,i,j⟩ := Frame.exists_for h p (tariff_series q)
  exact ⟨⟨w,r,q,i.symm ▸ z,j⟩,c⟩

end
end FastLDMI.CheckedTables
