import NR15.Root.DisplayRaw

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {X O : Type} {ar : Mem O} {f₀ : ℕ → O}

def write (d : Mem O) (a n : ℕ) (f : ℕ → O) :=
  scan d (fun i b => store b (a+i) (f (a+i))) n

theorem write_at : write ar a n f₀ i = if a ≤ i ∧ i < a+n then f₀ i else ar i := by
  induction n with
  | zero => simp [write,scan]
  | succ n ih =>
    change store (write ar a n f₀) (a+n) (f₀ (a+n)) i = _
    by_cases h : i = a+n
    · rw [h,store_same,ite_eq_left (by omega)]
    rw [store_other _ _ h,ih]
    split_ifs <;> first | rfl | omega

theorem write_in (h : a ≤ i ∧ i < a+n) : write ar a n f₀ i = f₀ i := by
  rw [write_at,ite_eq_left h]
theorem write_before (h : i < a) : write ar a n f₀ i = ar i := by
  rw [write_at,ite_eq_right (fun x => h.not_ge x.1)]

theorem quick_write {init : X → Mem O} {a n : X → ℕ} {f : X → ℕ → O}
    (u : Fixed F init) (h : Fixed F a) (p : Fixed F n)
    (y : Fixed F (fun x : X × ℕ => f x.1 x.2)) :
    Quick F n (fun x => write (init x) (a x) (n x) (f x)) := by
  let r := fun v : (X × ℕ) × Mem O =>
    store v.2 (a v.1.1 + v.1.2) (f v.1.1 (a v.1.1 + v.1.2))
  have d : Fixed F r := by
    have g : Fixed F (fun v : (X × ℕ) × Mem O => a v.1.1 + v.1.2) :=
      ((Fixed.left.fst.seq h).pair Fixed.left.snd).seq
        (show Fixed F (fun x : ℕ × ℕ => x.1+x.2) by circuit)
    exact Fixed.right.put g ((Fixed.left.fst.pair g).seq y)
  exact Quick.loop (s:=fun x k => write (init x) (a x) k (f x)) (r:=r)
    p (Quick.fixed _ u) (d:=fun _ => 0) (Quick.fixed _ d)
    (fun _ _ _ => rfl) (fun _ => by simp)

end NR15.Root.Display
