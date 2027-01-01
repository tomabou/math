import FastLDMI.Global.Strip.Group

/-! # A linear scan forms all the blocks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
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


abbrev Carry (V W K : Type) := Script V W K × List (Script V W K)

def prepend (b : Entry V W K) (y : Carry V W K) := do
  let a ← Pulse.fst y
  let z ← Pulse.snd y
  let v ← Pulse.cons b a
  let q ← ref b.follow
  test q
    (fun _ => Pulse.join v z)
    (fun _ => do
      let t ← Pulse.cons v z
      Pulse.join [] t)

theorem prepend_val (b : Entry V W K) (y : Carry V W K) :
    (prepend b y).val = push b y := by
  simp [prepend,push,bind_val,test_val,Pulse.fst,Pulse.snd,Pulse.cons,Pulse.join]

theorem prepend_time (b : Entry V W K) (y : Carry V W K) :
    (prepend b y).time ≤ 30 := by
  simp only [prepend,bind_time,test_time,Pulse.fst,Pulse.snd,Pulse.cons,Pulse.join,ref_time]
  split <;> decide

def make (S : Script V W K) := do
  let z ← Pulse.join ([] : Script V W K) ([] : List (Script V W K))
  let y ← roll S ref z prepend
  Pulse.snd y

theorem make_val (S : Script V W K) : (make S).val = (split S).2 := by
  simp [make,roll_val,Pulse.join,Pulse.snd,prepend_val,split]

theorem make_time (S : Script V W K) : (make S).time ≤ 11+S.length*37 := by
  have t := roll_le S (p:=ref) ([],[]) prepend (n:=1) (fun _ => le_rfl) prepend_time
  simp only [make,bind_time,Pulse.join,Pulse.snd]
  omega

theorem make_ok (p : Whole v γ d C T S) :
    (make S).Ensures (Blocks v S) (11+S.length*37) :=
  ⟨by rw [make_val];exact grouped (entire p),make_time S⟩

theorem Blocks.flatten (z : Blocks v S blocks) : blocks.flatten = S := by
  induction z with
  | nil => rfl
  | cons _ _ ih => rw [List.flatten_cons,ih]

theorem Blocks.length (z : Blocks v S blocks) : blocks.length ≤ S.length := by
  induction z with
  | nil => exact le_rfl
  | cons _ _ ih => rw [List.length_cons,List.length_append,List.length_cons];omega

end
end FastLDMI.Global.Strip
