import NR15.Flag.RotorFrame

/-! Build the numerical correction metadata from the local
roster and the packet with its issued names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Rotor
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {U V : Bundle.Packet}

abbrev Input (F : Type) := Bundle.Job F × (ℤ × ℤ × ℤ) × Mem F × ℕ
def due (a : Input F) := (a.1.1,a.2.1.2.2,a.2.2.1)
def stamp (a : Input F) : Lane.Meta F :=
  (a.1.1,Roster.pivot (due a),a.2.1)

def sheet (a : Input F) (e : Bool) : Issue.Input F := Bundle.sheet a.1 e

def clipped (a : Input F) (e : Bool) :=
  NR15.Flag.Aux.Core.View.clip a.1.1.1.1 a.2.2.1 a.2.2.2 a.2.1.2.2
    (Bundle.name (Bundle.issued a.1)) e

def make (a : Input F) (e : Bool) : Frame F :=
  (Bundle.stage a.1 e,(stamp a, Issue.keyOf (sheet a e),fun _ _ => 0,fun _ => 0),
    Clipped.query (clipped a e))

variable {A : ι → Input F} (b₀ : Budget T)
    (rows : ∀ i, ((A i).1.1.1.1.1.1:ℝ) ≤ T i)
    (span : ∀ i, (Wires.len (Bundle.wires (A i).1).1:ℝ) ≤ T i)
    (plain : ∀ i, ((Wires.plain (Bundle.wires (A i).1)).1.1:ℝ) ≤ T i)
    (outer : ∀ i, ((Wires.outside (Bundle.wires (A i).1)).1:ℝ) ≤ T i)
    (cost : ∀ i, Clipped.cost (clipped (A i) e) ≤ T i)


include b₀ rows plain in
theorem paid_stamp : Paid F A (stamp ∘ A) T := by
  have v := (show Fixed F (@due F) by circuit).paid A b₀
  exact Paid.input.fst.fst.pair ((v.seq (Roster.pay_pivot b₀ rows plain)).pair Paid.input.snd.fst)

include b₀ rows span outer in
theorem paid_clipped (e₀ : Bool) : Paid F A (fun i => clipped (A i) e₀) T := by
  have id := Paid.input (F:=F) (a:=A) (T:=T)
  have w := id.fst.seq (Bundle.paid_issued b₀ rows span)
  have b := show Fixed F (fun v : Input F => Bundle.wires v.1) by circuit
  have y := (b.paid A b₀).seq (Numerical.Packet.pay_intersect b₀ outer)
  have p : Paid F A (fun i => ((A i,Bundle.issued (A i).1),
      Numerical.Packet.intersect (Bundle.wires (A i).1))) T := (id.pair w).pair y
  let f := fun z : (Input F × Bundle.Packet) × Ids =>
    let a := z.1.1
    let r := Bundle.wires a.1
    let v := if e₀ then (Wires.dense r, Numerical.Choice.some z.2)
      else (Wires.plain r, Numerical.Choice.some (Wires.outside r))
    (((v,(Wires.complete r.1,a.2.2.1),a.2.2.2,Bundle.name z.1.2),
        a.2.1.2.2,Wires.rates r.1) : Clipped F)
  have r : Fixed F f := by unfold f; cases e₀ <;> circuit
  have eq : (fun i => clipped (A i) e₀) = (fun i =>
      f ((A i,Bundle.issued (A i).1),Numerical.Packet.intersect (Bundle.wires (A i).1))) := by
    cases e₀ <;> rfl
  rw [eq]
  exact p.seq (r.paid _ b₀)

end NR15.Flag.Rotor

