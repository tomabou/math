import Rank2.Normal.Load
import Rank2.Normal.Emit

/-! One output bit costs three steps, including address and store. A
gate costs at most sixteen, including the reads of both operands. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Normal
open Run Audit

variable {A B C : Wire} {n p m l d b w : ℕ} {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

open Code

variable {v : Sources A d} {x : A K} {y : Fin d → K} {z : K}

theorem cell {q : Code A Scalar} (hq : Meets (q.run h x) z 14 (h z)) :
    Meets ((Code.tab (fun _ : Fin 1 => q)).run h x) (fun _ => z) 16 (h z) := by
  simpa using Code.tab_meets (fun _ : Fin 1 => hq)

theorem constant (c : Bool) :
    let z : K := if c then 1 else 0
    Meets ((Code.tab (fun _ : Fin 1 => Code.lit c)).run h x) (fun _ => z) 16 (h z) :=
  cell ⟨rfl,show 1 ≤ 14 by decide,le_rfl⟩

theorem binary (hv : Ready h v x y) (o : Arith) (i j : Fin d) :
    let z := o.eval (y i) (y j)
    Meets ((Code.tab (fun _ : Fin 1 => Code.op o (v i) (v j))).run h x)
      (fun _ => z) 16 (h z) := by
  apply cell
  exact (op_meets o (hv i) (hv j) (Nat.zero_le _) (Nat.zero_le _) le_rfl).weaken
    (by cases o <;> decide) le_rfl

theorem finish_ok (r : Report n p m) :
    Meets ((finish A r).run h x) (decode r) (1+3*m) 0 := by
  have ha : Meets ((Code.number r.1.val).run h x) r.1.val 1 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb (i : Fin m) : Meets ((Code.flag (r.2 i)).run h x) (r.2 i) 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets ha (Code.tab_meets hb)).weaken
    (by rw [Fintype.card_fin,Nat.mul_comm]) le_rfl

def budget (w m : ℕ) := 16*w+(1+3*m)

theorem pay (w m : ℕ) (o : Arith) : 16+budget w m ≤ budget (o.cost+w) m := by
  cases o <;> simp only [budget,Arith.cost] <;> omega

end Rank2.Normal
