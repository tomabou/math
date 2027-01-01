import FastLDMI.Blocking.Pipe.Tier.ChordPalette

/-! # Uniform scalar access to resident and deferred column handles -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}


/-- A stored column uses its own entry as the base and two scalar zero
registers as the deferred factors. This loop needs no list allocation. -/
def zeros (x : K) : ℕ → Result K
  | 0 => ⟨x,test1 + produce 1⟩
  | n+1 =>
    let z := zeros x n
    ⟨z.value + 0*0, readNode 2 + fields 4 + 2*arith1 + callWith 4 + z.cost + produce 1⟩

theorem zeros_eq (x : K) (n : ℕ) :
    zeros x n = ⟨x,test1+produce 1+n*dotStep⟩ := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    simp only [zeros,ih,Result.mk.injEq,zero_mul,add_zero,Nat.succ_mul]
    unfold dotStep
    refine ⟨trivial,?_⟩
    scalar_charges

def addressCost := fields 3 + fields 2 + callWith 3 + 3*fetch1 + 3*test1 + pass1 + produce 1

def inspect (δ : ℕ) (x : I → K) (i : I) : Result K :=
  let z := zeros (x i) δ
  ⟨z.value, addressCost + (fields 4+callWith 4+z.cost+produce 1)⟩

/-- A delayed column view retains one buffer, the row-port array and
one query. It has the same exact clock as a resident column. -/
def delayed (u : Buffer α β K) (v : I → Port α) (b : Numeric.Query β) (i : I) :
    Result K :=
  let p := v i
  let z := u.probe p.site b.site
  ⟨if opens p b then z.value else 0,addressCost + z.cost⟩

theorem inspect_eq (δ : ℕ) (x : I → K) (i : I) :
    inspect δ x i = ⟨x i,addressCost + accessCost δ⟩ := by
  simp only [inspect,zeros_eq,accessCost]

theorem inspect_delayed (u : Buffer α β K) (v : I → Port α) (b : Numeric.Query β) (i : I) :
    inspect u.pending.length (fun j => Numeric.cell u (v j) b) i = delayed u v b i := by
  rw [inspect_eq,delayed,Power.probe]
  rfl

theorem inspect_value (δ : ℕ) (x : I → K) (i : I) : (inspect δ x i).value = x i := by
  rw [inspect_eq]

theorem inspect_cost (δ : ℕ) (x : I → K) (i : I) : (inspect δ x i).cost ≤ 80*(δ+1) := by
  simp only [inspect_eq,addressCost,accessCost,dotStep]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
