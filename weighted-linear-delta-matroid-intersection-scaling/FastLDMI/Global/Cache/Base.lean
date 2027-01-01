import FastLDMI.Global.Lineup.Total

/-! # Initializing live contacts and the empty archive -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage Lineup
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}

open Windowed

def putEntry (d : Depot.Grid V W) (A : Matrix V V K) (i j : W) := do
  let y ← Pulse.read d.tier i
  let z ← Pulse.read d.tier j
  let a ← Pulse.plus y z
  let b ← Pulse.le a 0
  Pulse.test b (fun _ => do
    let u ← Pulse.read d.owner i
    let v ← Pulse.read d.owner j
    Pulse.cell A u v) (fun _ => ref 0)

theorem put_val (d : Depot.Grid V W) (A : Matrix V V K) (i j : W) :
    (putEntry d A i j).val = Tape.table (initial d K) A i j := by
  simp only [putEntry,bind_val,Pulse.read,Pulse.plus,Pulse.le,test_val,
    decide_eq_true_eq,Pulse.cell_val,ref_val]
  by_cases t : d.tier i = 0
  · by_cases u : d.tier j = 0
    · simp [Tape.table,Matrix.mul_apply,Windowed.initial,Windowed.base,t,u,one_apply,
        transpose_apply]
    simp [Tape.table,Matrix.mul_apply,Windowed.initial,Windowed.base,t,u,one_apply,transpose_apply]
  have f : ¬ d.tier i + d.tier j ≤ 0 := by omega
  simp [Tape.table,Matrix.mul_apply,Windowed.initial,Windowed.base,t,f,one_apply,transpose_apply]

def fresh (q : Device V W) (A : Matrix V V K) : Pulse (Cot.Physical V W K) := do
  let R ← Slate.empty q.c.v none
  let B ← Pulse.fill q.ω q.ω (putEntry q.c.d A)
  let C ← Pulse.flip q.ω q.ω B
  let D ← Pulse.join B C
  Pulse.join R D

theorem fresh_val (q : Device V W) (P : Input V K) :
    (fresh q P.mat).val = Cot.display P (fun _ _ => none) (initial q.c.d K) := by
  have v : (Pulse.fill q.ω q.ω (putEntry q.c.d P.mat)).val =
      Tape.table (initial q.c.d K) P.mat := Matrix.ext fun _ _ => put_val ..
  simp only [fresh,bind_val,v,Slate.empty_val,Pulse.flip_val,Pulse.join,Cot.display]

theorem fresh_time (q : Device V W) (A : Matrix V V K) (p : q.c.v.len ≤ q.ω.len) :
    (fresh q A).time ≤ 90*(q.ω.len+1)^2 := by
  have f := Pulse.fill_time q.ω q.ω (p:=putEntry q.c.d A) (n:=33) (by
    intro i j
    simp only [putEntry,bind_time,Pulse.read,Pulse.plus,Pulse.le,test_time,Pulse.cell_time,ref_time]
    split <;> decide)
  have r := Pulse.flip_time q.ω q.ω (Pulse.fill q.ω q.ω (putEntry q.c.d A)).val
  have s := Slate.empty_time q.c.v (none : Option (Item V W K))
  simp only [fresh,bind_time,Pulse.join]
  nlinarith only [p,f,r,s,Nat.pow_le_pow_left p 2,Nat.zero_le q.ω.len,Nat.zero_le (q.ω.len^2)]

end
end FastLDMI.Global.Cache
