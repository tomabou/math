import FastLDMI.Global.Seek.Shape
import FastLDMI.Global.Seek.Charge

/-! # Bottom-up pass for the surviving subtree bits -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def step (v : Axis V) (D : Finset V) (w : Book V K)
    (b : Entry V W K) (keep : Mask V) := do
  let a ← query v D w b keep
  let i ← ref b.hub
  let n ← ref b.n
  Slate.record keep i n a

def run (v : Axis V) (D : Finset V) (w : Book V K) (s : Script V W K) := do
  let z ← Slate.empty v false
  roll s ref z (step v D w)

def out (v : Axis V) (D : Finset V) (w : Book V K) (s : Script V W K) :=
  s.foldr (fun b y => (step v D w b y).val) (fun _ _ => false)

theorem run_val (v : Axis V) (D : Finset V) (w : Book V K) (s : Script V W K) :
    (run v D w s).val = out v D w s := by simp [run,out,roll_val,Slate.empty_val]

theorem each (f : Form v γ d Q b) :
    (step v D w b keep).time ≤ 235+159*v.len+166*mass b := by
  have := query_time (D:=D) (keep:=keep) (w:=w) f
  simp only [step,bind_time,ref_time,record_time];omega

theorem roll_time (f : ∀ b ∈ S, Form v γ d Q b) :
    (roll S ref keep (step v D w)).time ≤ 3+(242+159*v.len)*S.length+166*score S := by
  induction S with
  | nil => simp [roll,score]
  | cons b s ih =>
    have t := ih (fun i p => f i (List.mem_cons_of_mem b p))
    have z := each (D:=D) (w:=w) (keep:=(roll s ref keep (step v D w)).val) (f b List.mem_cons_self)
    rw [roll]
    simp only [score,List.map_cons,List.sum_cons,List.length_cons,mul_add,mul_one,
      ref_time,ref_val] at t z ⊢
    omega

theorem run_time (g : Whole v γ d C T S) (r : Forest Q (inside C) T M) :
    (run v D w S).time ≤ 510*(v.len+1)^2 := by
  have a := Slate.empty_time v false
  have y := roll_time (D:=D) (w:=w) (keep:=(Slate.empty v false).val) (fun _ => spec g r)
  rw [run,bind_time]
  have z := (g.length r).trans (Nat.mul_le_mul_left 2 ((card_le_univ C).trans (Axis.length_eq v).symm.le))
  have u := (script_score g r).trans (Nat.pow_le_pow_left ((card_le_univ C).trans (Axis.length_eq v).symm.le) 2)
  nlinarith only [a,y,Nat.mul_le_mul_left (242+159*v.len) z,u,Nat.zero_le v.len,Nat.zero_le (v.len^2)]

end
end FastLDMI.Global.Seek
