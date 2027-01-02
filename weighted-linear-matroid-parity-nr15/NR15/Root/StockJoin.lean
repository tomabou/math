import NR15.Root.PhaseBill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}


section Paint
variable {X Y : Type}

def paintOn (x : Bool × ℕ × Y) (s : Mem Y) :=
  if x.1 then store s x.2.1 x.2.2 else s

def paintAll (f : ℕ → Bool × ℕ × Y) (s : Mem Y) :=
  NR53.scan s (fun j t => paintOn (f j) t)

theorem paint_hit {n k : ℕ} {f : ℕ → Bool × ℕ × Y} {s : Mem Y} {y : Y}
    (good : ∀ i < n, (f i).1 = true → (f i).2.1 = k → (f i).2.2 = y)
    (hit : s k = y ∨ ∃ i < n, (f i).1 = true ∧ (f i).2.1 = k) :
    paintAll f s n k = y := by
  induction n with
  | zero => change s k = y; simpa using hit
  | succ n ih =>
    change paintOn (f n) (paintAll f s n) k = _
    by_cases h : (f n).1 = true ∧ (f n).2.1 = k
    · rw [paintOn,ite_eq_left h.1,h.2,store_same,good n (Nat.lt_succ_self n) h.1 h.2]
    have t : paintOn (f n) (paintAll f s n) k = paintAll f s n k := by
      rw [paintOn]
      split
      next e => exact store_other _ _ (Ne.symm fun u => h ⟨e,u⟩)
      rfl
    rw [t]
    apply ih (fun i hi => good i (by omega))
    rcases hit with x|⟨i,hi,a,b⟩
    · exact .inl x
    have : i ≠ n := by rintro rfl; exact h ⟨a,b⟩
    exact .inr ⟨i,by omega,a,b⟩

theorem quick_paint {u : X → ℕ} {p : X → Mem Y} {f : X → ℕ → Bool × ℕ × Y}
    (h : Fixed F u) (a : Fixed F p) (b : Fixed F (fun x : X × ℕ => f x.1 x.2)) :
    Quick F u (fun x => paintAll (f x) (p x) (u x)) := by
  let r (v : (X × ℕ) × Mem Y) := paintOn (f v.1.1 v.1.2) v.2
  apply Quick.loop (s:=fun x => paintAll (f x) (p x)) (r:=r)
    h (Quick.fixed _ a) (d:=fun _ => 0) _ (fun _ _ _ => rfl) (by simp)
  exact Quick.fixed _ (((Fixed.left.seq b).pair Fixed.right).seq
    (show Fixed F (fun x : (Bool × ℕ × Y) × Mem Y => paintOn x.1 x.2) by circuit))

end Paint

def note (v : View F) (w : Mem Bool) (i : ℕ) :=
  (w i && decide (kind v i = 2),own v i,i+1)
def settle (v : View F) (y : Answer) (w : Mem Bool) : Answer :=
  (y.1+1,paintAll (note v w) y.2.1 (total v),
    tab false (total v) (fun i => y.2.2 i && !(w i)))

theorem quick_settle : Quick F (fun x : View F × Answer × Mem Bool => total x.1)
    (fun x => settle x.1 x.2.1 x.2.2) :=
  (Quick.fixed _ (show Fixed F (fun x : View F × Answer × Mem Bool => x.2.1.1+1) by circuit)).pair
    ((quick_paint (show Fixed F (fun x : View F × Answer × Mem Bool => total x.1) by circuit)
      (show Fixed F (fun x : View F × Answer × Mem Bool => x.2.1.2.1) by circuit)
      (f:=fun x => note x.1 x.2.2) (by circuit)).pair
    (Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : (View F × Answer × Mem Bool) × ℕ =>
         x.1.2.1.2.2 x.2 && !(x.1.2.2 x.2)) by circuit)))

end NR15.Root.Board
