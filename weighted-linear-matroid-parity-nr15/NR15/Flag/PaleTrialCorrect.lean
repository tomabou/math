import NR15.Flag.PaleTrial

/-! The second scan uses the determinant against precisely the
first selected address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale
open NR53 NR15.Root Finset NR15.Run
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {r : I → ℕ} {a b : I → F} {f : I → Prop} {e : I → ℕ} {i j k : I}

namespace Trial
variable {x : Trial F} (t : Stored x e r f a b)
include t

theorem picks : ∃ i j, f i ∧ f j ∧ choose x = (e i,e j) ∧ Picked r f a b i j := by
  obtain ⟨i,u,c,w⟩ := finds t (starts x) (live a b) (fun i m => by
    simp [starts,live,t.first i m,t.second i m])
  obtain ⟨j,v,g,s⟩ := finds t (next x (e i)) (fun j => det a b i j ≠ 0) (fun j n => by
    simp [next,det,t.first i u,t.second i u,t.first j n,t.second j n])
  exact ⟨i,j,u,v,by simp [choose,c,g],w,s⟩
end Trial
end NR15.Flag.Ordered.Pale
