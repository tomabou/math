import FastLDMI.Audit.PrivateBatch.Positive

/-! # Returning the packet and updating the search cache -/

open LDMI LDMI.Check Matrix
namespace FastLDMI.Audit.PrivateBatch
open Global Global.Marked Polar Numeric Numeric.Dynamic Arbor CellOrigin
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 2000
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Field K]

variable [DecidableEq K]

def swap (w : Worker T I K) (c : Controller T I K) (α : I → ℤ)
    (x : Packet T I K) (t : Finset T) (d : Finset I) := do
  let r ← paid (openBand x)
  let e ← paid (Pulse.snd x)
  let C ← paid (Pulse.snd e)
  let y ← positive w c α r t d
  let U ← paid (readTree y)
  let k ← paid (c.side.next U t d C)
  paid (attach y k)

def answer (w : Worker T I K) (c : Controller T I K) (α : I → ℤ)
    (x : Packet T I K) (p : Answer T I) :=
  branch p (fun _ => paid (Pulse.join x 0)) (fun z => do
    let t ← paid (Pulse.fst z)
    let u ← paid (Pulse.snd z)
    let d ← paid (Pulse.fst u)
    let g ← paid (Pulse.snd u)
    let y ← swap w c α x t d
    paid (Pulse.join y g))

theorem swap_correct {w : Worker T I K} {c : Controller T I K}
    (ok : Sound c.positive w) (α : I → ℤ) (x : Packet T I K)
    (t : Finset T) (d : Finset I) :
    Correct (discount c.positive w) (swap w c α x t d) (Marked.exchange c α x t d) := by
  unfold swap Marked.exchange
  apply Correct.seq (kept _); intro r
  apply Correct.seq (kept _); intro e
  apply Correct.seq (kept _); intro C
  apply Correct.seq (positive_correct ok _ _ _ _); intro y
  apply Correct.seq (kept _); intro U
  apply Correct.seq (kept _); intro k
  exact kept _

theorem answer_correct {w : Worker T I K} {c : Controller T I K}
    (ok : Sound c.positive w) (α : I → ℤ) (x : Packet T I K)
    (p : Answer T I) :
    Correct (discount c.positive w) (answer w c α x p) (Marked.respond c α x p) := by
  unfold answer Marked.respond
  apply cases_correct _ (kept _)
  intro z
  apply Correct.seq (kept _); intro t
  apply Correct.seq (kept _); intro u
  apply Correct.seq (kept _); intro d
  apply Correct.seq (kept _); intro g
  apply Correct.seq (swap_correct ok _ _ _ _); intro y
  exact kept _

theorem miss (w : Worker T I K) (c : Controller T I K) (α : I → ℤ)
    (x : Packet T I K) :
    (answer w c α x none).calls = [] := rfl

/-- Every hit, even one ultimately yielding zero gain, accounts for exactly
one physical exchange. Both matrices and both price vectors come from the
specific packet, query and positive pivot. -/
theorem hit (w : Worker T I K) (c : Controller T I K) (α : I → ℤ)
    (x : Packet T I K) (t : Finset T) (d : Finset I) (g : ℕ) :
    let A := x.2.1.2
    let L := (Marked.pivot c.axes c.kernel A t d).val
    let y := (Marked.load c.pairs α x.band).val.1
    let z := (Marked.change c.terminals c.pairs L t d y).val
    (answer w c α x (some (t,d,g))).calls =
      [⟨x.1.snap.tree,x.2.1.1,A,x.1.active,(pay c.axes y.chart).val,L,t,d,
        (pay c.axes z.chart).val⟩] := rfl


end
end FastLDMI.Audit.PrivateBatch
