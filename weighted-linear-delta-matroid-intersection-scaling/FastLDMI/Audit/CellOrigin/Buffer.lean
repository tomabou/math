import FastLDMI.Audit.CellOrigin.Slots
import FastLDMI.Thaw.Init

/-!
# Independence of all pending terms from later matrix updates

The two pending terms contributed by an event contain three actual tabulations,
one of them shared. In particular an occurrence of the matrix A in the
definition of a factor describes its construction, not a postponed read
from A in the subsequent scatter.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Shear Thaw

namespace Buffer

def dirTable (v : Axis V) (o : Event V K) := tab v fun i => do
  let a ← equal v i o.hub
  test a (fun _ => ref 0) fun _ => do
    let z ← read o.row i
    test false (fun _ => fneg z) (fun _ => ref z)

def column (v : Axis V) (A : Matrix V V K) (o : Event V K) (L : List (Term V V K)) :=
  someCells v o.scope fun i => evalCell A L i o.hub

def row (v : Axis V) (A : Matrix V V K) (o : Event V K) (L : List (Term V V K)) :=
  someCells v o.scope fun i => evalCell A L o.hub i

/-- The constructors are restricted to the three tabulations above.
The 39 includes 7 loop instructions, 4 loads with 4 sequencing edges,
3 more binds, 2 pairs plus their binds, and 2 conses with one bind. -/
inductive Ready (v : Axis V) (A : Matrix V V K) :
    List (Event V K) → List (Term V V K) → ℕ → Prop
  | empty : Ready v A [] [] 3
  | add {r L t} (o : Event V K) (h : Ready v A r L t) :
      Ready v A (o::r)
        (((row v A o L).val,(dirTable v o).val) ::
          ((dirTable v o).val,(column v A o L).val) :: L)
        (t + 39 + (dirTable v o).time + (column v A o L).time + (row v A o L).time)

/-- Every pair of arrays available to a later block is already populated.
The direction vector is written once and reused by the two terms. -/
theorem Ready.read {v : Axis V} {A : Matrix V V K} {r L t} (h : Ready v A r L t)
    (x : Term V V K) (hx : x ∈ L) :
    ∃ p q : Pulse (V → K), Written v p ∧ Written v q ∧
      x = (p.val,q.val) ∧ p.time + q.time ≤ t := by
  induction h with
  | empty => simp at hx
  | @add r L t o h ih =>
    simp only [List.mem_cons] at hx
    rcases hx with e|e|e
    · exact ⟨row v A o L,dirTable v o,tab_written _ _,tab_written _ _,e,by omega⟩
    · exact ⟨dirTable v o,column v A o L,tab_written _ _,tab_written _ _,e,by omega⟩
    · obtain ⟨p,q,a,b,f,u⟩ := ih e
      exact ⟨p,q,a,b,f,by omega⟩

theorem insert (v : Axis V) (A : Matrix V V K) (o : Event V K) (L : List (Term V V K)) :
    let p := insertRows v A o L
    p.val = ((row v A o L).val,(dirTable v o).val) ::
        ((dirTable v o).val,(column v A o L).val) :: L ∧
    p.time = 32 + (dirTable v o).time + (column v A o L).time + (row v A o L).time := by
  constructor
  · rfl
  simp only [insertRows,Shear.delta,dirTable,column,row,bind_time,ref_time,ref_val,
    Pulse.join,Pulse.cons]
  omega

theorem pending_ready (v : Axis V) (A : Matrix V V K) (r : List (Event V K)) :
    Ready v A r (pending v A r).val (pending v A r).time := by
  induction r with
  | nil => exact .empty
  | cons o r ih =>
    let p := pending v A r
    change Ready v A (o :: r) (insertRows v A o p.val).val
      (4+1+1+p.time+1+(insertRows v A o p.val).time)
    obtain ⟨e,t⟩ := insert v A o p.val
    rw [e,t,show 4+1+1+p.time+1+(32+(dirTable v o).time+
      (column v A o p.val).time+(row v A o p.val).time) =
       p.time+39+(dirTable v o).time+(column v A o p.val).time+(row v A o p.val).time by omega]
    exact .add o ih

end Buffer

end
end FastLDMI.Audit.CellOrigin
