import WLMI.ThreadBits.SparseDispatch

/-! # Stack depth pays for the number of committed dictionary steps -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c : ℕ}
    {J : Kit K r n h l} {A B : Mat K r n}

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def load : Ticket r n → ℕ
  | .inl none => 0
  | .inl (some u) => depth u
  | .inr (.inl u) => depth (resumeAt u.2)
  | .inr (.inr (.inl (_,u))) => depth (some u)
  | .inr (.inr (.inr s)) => s.length

theorem piv_le (g : Ticket r n) : piv g ≤ load g := by
  rcases g with (_ | _ | _ | _) <;> simp [piv,load]

theorem ticket_le (d : ℕ) (g : Info r n) (x : Fin r → Option (Fin n))
    (y : Fin n → Option (Fin r)) (v : Mode r n) :
    load (ticket d g x y v) ≤ depth v + 1 := by
  cases v with
  | none =>
    simp only [ticket,startTicket,depth]
    cases WLMI.Layer.first g.2.2.1 (fun i => g.1.1 i = none ∧ d ≤ g.2.2.1 i) <;>
      simp [load,depth]
  | some u =>
    unfold ticket
    dsimp only
    cases x u.1 with
    | none =>
      simp only [load,resumeAt]
      cases H : u.2 <;> simp [depth, H]
    | some e =>
      dsimp only
      cases y e with
      | none => simp [testTicket,load]
      | some j =>
        simp only [testTicket,hitTicket]
        cases g.1.2 j <;> simp [load,depth]

theorem Reached.unwind (d t : ℕ) (F : Shapes) (x : RewindIn J) (s : Stack r n)
    {z : Sparse.State J} (hz : Reached A B z c) :
    Reached A B (unwindRun (Sparse.popRun J d t F x) s z).1 (c+s.length) := by
  induction s generalizing z c with
  | nil => exact hz
  | cons u us ih =>
    rw [List.length_cons,← add_assoc,add_right_comm c]
    simp only [unwindRun,addCost]
    exact ih (z:=(Sparse.popRun J d t F x u us z).1) (c:=c+1) (hz.pop d t F x u us)

theorem Reached.undo (d t : ℕ) (F : Shapes) (x : RewindIn J) (hz : Reached A B x.2.2 c) :
    Reached A B ((Sparse.undoCode J d t F).run x).1 (c+x.2.1.length) :=
  by
    simp only [Sparse.undoCode,Cmd.run,Atom.ticks,addCost]
    exact hz.unwind d t F x x.2.1

def Good (A B : Mat K r n) (c : ℕ) (z : Job J) : Prop :=
  ∃ i, Reached A B z.1 i ∧ i+depth z.2.2 ≤ c

def Result (A B : Mat K r n) (c : ℕ) : Return J → Prop
  | .inl z => Good A B c z
  | .inr z => Reached A B z c

end WLMI.ThreadBits.SparseChecks
end
