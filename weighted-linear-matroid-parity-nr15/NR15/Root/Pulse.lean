import NR15.Root.M1Arrows

/-! Directed edges between the physical marks of reached components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew NR53.Skew.Hubs Finset Matrix NR15.Run
namespace M1
open NR15.Root.Flag.Topology NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}
  {a b : ℕ}

abbrev Arg (F : Type) := MapData F × ℕ
def fired (p : MapData F × ℕ × ℕ) : Punch :=
  (Path.lamp p.1 p.2.1 p.2.2,markAt p.1 p.2.1,markAt p.1 p.2.2)

set_option maxHeartbeats 500000 in
theorem paid_fired : Fixed F (fired (F:=F)) := by circuit

theorem paid_hit (b : Bool) :
    Fixed F (fun v : Arg F => hit v.1 b v.2) :=
  (show Fixed F (fun v : Arg F => (v.1,Path.pair b (len v.1) v.2)) by circuit).seq paid_fired

theorem fixed_pulse : Fixed F (fun v : Arg F => pulse v.1 v.2) := by
  let y := fun z : Arg F => (decide (rateAt z.1 z.2 ≠ 0),len z.1,markAt z.1 z.2)
  have w := (show Fixed F (fun z : Arg F => decide (z.2 < len z.1)) by circuit)
  have t := (show Fixed F (fun z : Arg F => decide (z.2 < len z.1 + size z.1)) by circuit)
  have m := (show Fixed F (fun z : Arg F => (z.1,z.2-len z.1)) by circuit)
  have n := (show Fixed F (fun z : Arg F => (z.1,z.2-(len z.1+size z.1))) by circuit)
  exact (w.branch (show Fixed F y by unfold y; circuit)
    (t.branch (m.seq (paid_hit false)) (n.seq (paid_hit true)))).congr
    fun z => by simp only [y,pulse,decide_eq_true_eq]

theorem paid_order {J : Type} {v : J → MapData F} {T : J → ℝ} (d : Budget T)
    (b : ∀ i, ((ticks (v i)+len (v i)+1:ℕ):ℝ) ≤ T i) :
    Paid F v (fun i => order (v i)) T := by
  exact pay_sorted (a:=v) (n:=ticks) (m:=len) (f:=fun w => pulse w.1 w.2) (show Fixed F (ticks (F:=F)) by circuit)
    (show Fixed F (len (F:=F)) by circuit) fixed_pulse d b

end M1
end NR15.Root.Flag
