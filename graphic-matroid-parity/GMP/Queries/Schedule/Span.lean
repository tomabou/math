import GMP.Queries.Schedule.Height
import GMP.Time.Lookup

/-!
# Interval widths at a fixed level
-/

namespace GMP.Queries.Schedule

open GMP.Cost Levels
open Keys (Bit)

def lesser (a b : ℕ) := branch (Cost.le a b) (fun _ => ret a) (fun _ => ret b)

theorem lesser_eq (a b : ℕ) : lesser a b = (min a b,2) := by
  by_cases e : a ≤ b
  · simp [lesser,branch,Cost.le,ret,e]
  · simp [lesser,branch,Cost.le,ret,e,min_eq_right (le_of_not_ge e)]

def endpoints (v : Kind) (t u : ℕ) : ℕ × ℕ :=
  match v with
  | .upper => (u,t)
  | .lower => (0,u)
  | _ => (0,t)

def level (v : Kind) (j : ℕ) (x : Packet) : Run ℕ :=
  Cost.bind (Cost.add x.2.1 1) fun t =>
  Cost.bind (Cost.div t 2) fun u =>
  let a := endpoints v x.2.1 u
  Cost.bind (Cost.mul x.2.2.1 j) fun gap =>
  Cost.bind (Cost.add a.1 gap) fun d =>
  lesser a.2 d

theorem level_eq (s : Frame) (v : Kind) (j L h : ℕ) :
    level v j (packet s L h) = ((s.path v).atDepth j,10) := by
  simp only [level,packet,Cost.add,Cost.div,Cost.mul,Cost.bind,lesser_eq]
  cases v <;> rfl

theorem level_expr (v : Kind) (j : ℕ) : Expr Bit (level v j) := by
  cases v <;> unfold level lesser <;> simp only [endpoints] <;> certify_cost

/-- All three variable powers are measured by the same doubling loop. -/
def factors (v : Kind) (j : ℕ) (x : Packet) : Run (ℕ × ℕ × ℕ) :=
  Cost.bind (level v j x) fun b =>
  Cost.bind (Chunk.scale b) fun a =>
  Cost.bind (Chunk.scale x.2.2.1) fun c =>
  Cost.bind (Chunk.scale x.2.1) fun d =>
  ret (a.2,c.2,d.2)

theorem factors_checked (v : Kind) (j : ℕ) : Checked Bit (factors v j) := by
  certify_cost [level_expr v j,Chunk.scale_checked (F := Bit)]

theorem factors_spec (s : Frame) (v : Kind) (j L h : ℕ) :
    let p := factors v j (packet s L h)
    p.1 = (s.W v j,s.A,s.T) ∧ p.2 ≤ 17+8*s.top+4*s.step := by
  have a : (s.path v).atDepth j ≤ s.top := by
    apply le_trans (min_le_left _ _)
    cases v <;> first | exact le_rfl | exact half_lt _
  dsimp only [factors]
  rw [level_eq]
  simp only [Cost.bind,Chunk.scale_eq,packet,ret]
  exact ⟨rfl,by omega⟩

end GMP.Queries.Schedule
