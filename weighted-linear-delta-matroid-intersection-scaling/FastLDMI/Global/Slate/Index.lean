import FastLDMI.Global.Slate.Start

/-! # Directory addressed by a hub and a component size -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


/-- Only indices 0,...,v.len are used. The row is totalized by a default
value outside that range so updates can use the ordinary integer index. -/
abbrev Index (V A : Type) := V → ℕ → A

section
variable {A : Type}
def emptyRow (x : A) (n : ℕ) := do
  let m ← plus n 1
  let g ← tab (fin m) fun _ => ref x
  ref (fun i => if h : i < m then g ⟨i,h⟩ else x)

def empty (v : Axis V) (x : A) := tab v fun _ => emptyRow x v.len

theorem empty_val (v : Axis V) (x : A) : (empty v x).val = fun _ _ => x := by
  funext i j
  simp [empty,emptyRow,tab_val,plus]

theorem empty_time (v : Axis V) (x : A) :
    (empty v x).time ≤ 4+v.len*(19+v.len*5) := by
  apply le_trans (tab_le v (n:=10+(v.len+1)*5) ?_)
  · ring_nf;omega
  intro i
  have z := tab_le (fin (v.len+1)) (p:=fun _ => ref x) (n:=1) (fun _ => le_rfl)
  rw [Axis.length_eq (fin (v.len+1)),Fintype.card_fin] at z
  simp only [emptyRow,bind_time,ref_time,plus];omega

def find (x : Index V A) (h : V) (n : ℕ) := do
  let g ← Pulse.read x h
  Pulse.read g n

def change (x : Index V A) (h : V) (n : ℕ) (y : A) :=
  Function.update x h (Function.update (x h) n y)

def record (x : Index V A) (h : V) (n : ℕ) (y : A) := do
  let g ← Pulse.read x h
  let t ← Pulse.put g n y
  Pulse.put x h t

theorem find_val (x : Index V A) (h : V) (n : ℕ) : (find x h n).val = x h n := rfl
theorem find_time (x : Index V A) (h : V) (n : ℕ) : (find x h n).time = 7 := rfl

theorem record_val (x : Index V A) (h : V) (n : ℕ) (y : A) :
    (record x h n y).val = change x h n y := rfl
theorem record_time (x : Index V A) (h : V) (n : ℕ) (y : A) :
    (record x h n y).time = 13 := rfl

theorem same (x : Index V A) (h : V) (n : ℕ) (y : A) : change x h n y h n = y := by simp [change]

theorem other (x : Index V A) (y : A) {m n : ℕ}
    (p : i ≠ h ∨ m ≠ n) : change x h n y i m = x i m := by
  by_cases g : i = h
  · subst i;simp [change,p.resolve_left (not_not.mpr rfl)]
  simp [change,Function.update_of_ne g]

end

structure Item (V W K : Type) where
  cell : Spoke.Cell V K
  pair : Option (Delivery.Stage W K × Delivery.Stage W K)

abbrev Register (V W K : Type) := Index V (Option (Item V W K))

def save (t : Gift V W K) : Item V W K := ⟨t.child,some (t.up,t.down)⟩

end
end FastLDMI.Global.Slate
