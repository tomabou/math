import FastLDMI.Blocking.Pipe.Scalar.CommitPrice

/-! Commit one successful physical pivot, applying the charge to all selected axes. The retained factor references allow updating smaller internal tables. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

def approve (θ : MM.Kernels) (q : ℕ) (x : Physical N K) (f : Fin k → Fin N) :
    Result (Physical N K × Update K N k) :=
  let d := action θ.wide x f
  let t := buffer θ q x.table d.value.terms
  ⟨(⟨t.value,x.coeff⟩,d.value),fields 2+fetch1+callWith 3+d.cost+fetch1+
      callWith 4+t.cost+produce 2+produce 2⟩

theorem exact_size (v : Permit θ N q C) (e : 0 < k)
    (p : x.table.pending.length ≤ q) (l : k ≤ N) (f : Fin k → Fin N) :
    (x.table.add (action θ.wide x f).value.terms).pending.length ≤ 2*N := by
  have h : q ≤ N := (Nat.le_mul_of_pos_right q v.root_pos).trans v.root.le
  simp only [Buffer.add,action_value v.square e,build,List.length_append,bundle_len]
  omega

theorem approve_valid (g : Permit θ N q C) (e : 0 < k)
    (p : x.table.pending.length ≤ q) (a : MM.Schur.Chosen mask₀ f) (h : x.Represents A)
    (v : x.Own f) (d : Reg A (MM.Schur.mask mask₀)) :
    let y := (approve θ q x f).value
    Valid x A f y.2 ∧ y.1.coeff = x.coeff ∧ y.1.table.pending.length ≤ q ∧
    y.1.Represents (correction A f y.2.inverse) ∧
    Pivot A (MM.Schur.mask mask₀) (correction A f y.2.inverse) := by
  have z := action_valid h v a e g.square d
  have u := buffered (k:=q) g g.positive (exact_size g e p a.le f)
  refine ⟨z,rfl,u.2,?_,z.swap a⟩
  simp only [approve,Represents,u.1]
  exact z.holds

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
