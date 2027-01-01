import FastLDMI.Window.Spool.Motion

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session Arms.Dag
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}namespace Twin
variable {t t' : Twin V K}

structure Output (V K : Type) where
  main : Matrix V V K
  forms : Matrix V V K
  act : Session.Capsule V K

def stop (v : Axis V) (d : MM.Bank) (h : 0 < b) (s : Twin V K) :=
  let a := Session.discharge true v d h s.contact
  let x := Session.discharge false v d h s.echo
  (⟨⟨a.value.1,x.value.1,a.value.2⟩,a.cost+x.cost+steps [.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.write,.write,.write,.write]⟩ : Result (Output V K))

theorem stop_ok (q : Still c m v.len b t) (cfg : Batched.Batch d ε α N v.len b)
    (w : t.turns b ≤ b*b) (h : t.events.length ≤ 10*(v.len+1)) :
    let z := stop v d cfg.pos t
    let r := Session.rate α ε N
    z.value.main = t.main ∧ z.value.forms = t.forms ∧
      t.paid v.len b r + z.cost ≤ 128*r*(v.len+1)^2*b+25 ∧
      ∀ X, (z.value.act X).Ensures (· = X*(Queue.forward t.events)⁻¹)
        (4+32*r*(v.len+1)^2*b) := by
  obtain ⟨a,i,f⟩ := q.left.end_ok cfg w h true
  obtain ⟨l,j,-⟩ := q.right.end_ok cfg (by rw [q.clock]; exact w) (by rw [q.track]; exact h) false
  refine ⟨a,l,?_,f⟩
  simp only [stop,paid,steps,List.length_cons,List.length_nil]
  rw [show 128*Session.rate α ε N*(v.len+1)^2*b =
    64*Session.rate α ε N*(v.len+1)^2*b + 64*Session.rate α ε N*(v.len+1)^2*b by ring]
  omega

end Twin

end Spool

end
end FastLDMI.Gliding
