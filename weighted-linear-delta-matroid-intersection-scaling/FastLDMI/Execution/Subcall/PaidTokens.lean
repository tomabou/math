import FastLDMI.Execution.Subcall.PaidList
import FastLDMI.Execution.Subcall.Realize
import FastLDMI.Execution.Boundary.Lower

/-! # Every listed instruction contributes at least one unit -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

def Charged (l : List Token) := ∀ u ∈ l, 0 < u.ticks

theorem Charged.append {l k : List Token} (a : Charged l) (b : Charged k) :
    Charged (l ++ k) := by
  intro u h
  exact (List.mem_append.mp h).elim (a u) (b u)

theorem charged_one {u : Token} (h : 0 < u.ticks) : Charged [u] := by
  intro a e
  obtain rfl := List.mem_singleton.mp e
  exact h

theorem Live.charged {v : Tape} (h : Live v) : Charged (v.map token) := by
  intro a e
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp e
  have s := h _ k
  cases u <;> exact s

theorem Charged.length_le {l : List Token} (h : Charged l) : l.length ≤ clock l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have p := h a (List.mem_cons_self ..)
    have b := ih fun u e => h u (List.mem_cons_of_mem _ e)
    change l.length + 1 ≤ a.ticks + clock l
    omega

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {e : Boundary.Op m i K} {t : Boundary.Stream m i K} {l : List Token}
  {w : List CallTree.Piece}


theorem Detail.charged (d : Detail b e l) (v : b.Funded) (s : Boundary.Ready p) :
    Charged l := by
  cases d with
  | outer => exact charged_one Nat.zero_lt_one
  | localRun y =>
    cases y with
    | unit => exact charged_one Nat.zero_lt_one
    | method g => exact charged_one (s.positive g)
  | serve h => exact (h.live v).charged

theorem Display.charged (d : Display b t l) (v : b.Funded) (s : Boundary.Ready p) :
    Charged l := by
  induction d with
  | nil => intro u h;cases h
  | cons h _ ih => exact (h.charged v s).append ih

theorem Realize.charged (r : Realize b w l) (v : b.Funded) (s : Boundary.Ready p) :
    Charged l := by
  obtain ⟨_,_,d⟩ := r
  exact d.charged v s

end
end FastLDMI.Subcalls
