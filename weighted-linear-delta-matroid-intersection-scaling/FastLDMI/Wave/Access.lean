import FastLDMI.Wave.Limit

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
namespace Turn
variable (e : Turn C A p k s x b y J ψ P v)
include e


theorem access : Permit (insert k (cells A s)) (P.deck [] (p,k)) := by
  rw [←e.start_eq];exact e.cull.access

theorem quiet (u : Fits A s ρ) (g : Good y c) :
    QuietList (next k ρ c) v.keep ↔ P.Silent (next k ρ c) := by
  rw [← Script.quiet (marks := []) (tag := (p,k)),
    (e.access.shrink e.cull.sub).transfer (u.agree c),e.access.transfer (u.agree c)]
  exact e.cull.quiet _ (allowed limit_allowed g)

theorem first (u : Fits A s ρ) (g : Good y c) {a : Label I K}
    (j : Leading (next k ρ c) a v.keep) :
    Leading (next k ρ c) a (P.deck [] (p,k)) :=
  e.access.leading (fun i h => (u.agree c i h).symm)
    (e.cull.first _ (allowed limit_allowed g) _
      ((e.access.shrink e.cull.sub).leading (u.agree c) j))

theorem stored (u : Fits A s ρ) (g : Good y c)
    (m : QuietList (next k ρ c) v.keep) :
    QuietList (next k (limit s.free ρ) c) v.keep :=
  ((e.access.shrink e.cull.sub).transfer (u.agree c)).mp m

theorem forward (u : Printed C A k s ρ) (g : Good y c)
    (m : QuietList (next k ρ c) v.keep) :
    Printed C A k (result k J ψ v) ρ := by
  refine ⟨e.keep u.1 ((e.quiet u.2 g).mp m),fun i n d => ?_⟩
  have a := e.cull.zero _ (allowed limit_allowed g) (e.stored u.2 g m)
    i (e.end_eq.symm ▸ n) d
  exact (e.start.fresh (ρ := ρ) (c := c) i (e.subset n)).symm.trans
    ((u.2.agree c i (mem_insert_of_mem (e.subset n))).trans a)

theorem ratio (u : Fits A s ρ) (g : Good y c)
    (m : QuietList (next k ρ c) v.keep) (d : i ∈ A) :
    ρ (s.rep i) = v.ratio (s.rep i) * ρ (ψ i) := by
  have a := e.cull.ratio _ (allowed limit_allowed g) (e.stored u g m)
    _ (insert_root e.dock (e.start.zero.paint.fixed _ d))
  rw [e.rep d,e.start.fresh _ (e.start.root d),e.valid.fresh (ψ i) (e.valid.root d),
    ←u.eq _ (e.start.root d),←u.eq (ψ i) (e.subset (e.valid.root d))] at a
  exact a


end Turn
end
end FastLDMI.Wave
