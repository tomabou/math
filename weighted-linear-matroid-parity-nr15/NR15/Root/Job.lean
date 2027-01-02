import NR15.Root.Quiet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

/-- A uniform operation with a monotone work bound. -/
structure Job (F : Type) [Field F] [DecidableEq F] (α β : Type) where
  Runs : α → β → ℕ → Prop
  pos : ∀ {x y n}, Runs x y n → 0 < n
  mono : ∀ {x y n m}, Runs x y n → n ≤ m → Runs x y m
  pay : Bill F (fun x y b => ∃ n, Runs x y n ∧ (n:ℝ) ≤ b)

namespace Job
variable {F α β γ δ : Type} [Field F] [DecidableEq F] {x x₁ : α} {y : β} {z : γ}
  {m n p q : ℕ} {A : Job F α β} {B : Job F β γ}

/-- A single bounded calculation. -/
def step (f : α → β) (h : Fixed F f) : Job F α β where
  Runs x y n := y = f x ∧ 0 < n
  pos w := w.2
  mono w v := ⟨w.1,w.2.trans_le v⟩
  pay := Bill.fit f h fun ⟨_,⟨p,t⟩,l⟩ =>
    ⟨p.symm,le_trans (by exact_mod_cast t) l⟩

def fast (e : α → ℕ) (f : α → β) (h : Quick F e f) : Job F α β where
  Runs x y n := y = f x ∧ e x + 1 ≤ n
  pos w := Nat.zero_lt_succ _ |>.trans_le w.2
  mono w v := ⟨w.1,w.2.trans v⟩
  pay := by
    apply Bill.uniform
    intro J a b T w
    choose n p v using w
    exact ((Paid.pull h a).mono fun i => le_trans (by exact_mod_cast (p i).2) (v i)).congr
      (fun i => (p i).1.symm)

def seq (A : Job F α β) (B : Job F β γ) : Job F α γ where
  Runs x z n := ∃ y, A.Runs x y n ∧ B.Runs y z n
  pos := fun ⟨_,h,_⟩ => A.pos h
  mono := fun ⟨y,h,l⟩ v => ⟨y,A.mono h v,B.mono l v⟩
  pay := A.pay.chain B.pay fun ⟨n,⟨y,h,l⟩,v⟩ => ⟨y,⟨n,h,v⟩,⟨n,l,v⟩⟩

def along (A : Job F β γ) (f : α → β) (h : Fixed F f) : Job F α (α × γ) where
  Runs x t n := t.1 = x ∧ A.Runs (f x) t.2 n
  pos w := A.pos w.2
  mono w v := ⟨w.1,A.mono w.2 v⟩
  pay := by
    apply Bill.uniform
    intro J a b T w
    choose n p v using w
    have t : Budget T := fun i => le_trans (by exact_mod_cast A.pos (p i).2) (v i)
    have e := (h.paid a t).seq (A.pay.paid (b:=fun i => (b i).2)
      (fun i => ⟨n i,(p i).2,v i⟩))
    exact (Paid.input.pair e).congr (fun i => Prod.ext (p i).1.symm rfl)

def toggle (f : α → Bool) (h : Fixed F f) (A B : Job F α β) : Job F α β where
  Runs x y n := if f x then A.Runs x y n else B.Runs x y n
  pos := by intro x y n; split; exact A.pos; exact B.pos
  mono := by intro x y n m; split; exact A.mono; exact B.mono
  pay := by
    apply Bill.by_flag f h A.pay B.pay
    rintro x y b ⟨n,w,v⟩
    split at w
    next t => exact ⟨le_trans (by exact_mod_cast A.pos w) v,fun _ => ⟨_,w,v⟩,
      fun h => False.elim (h t)⟩
    next t => exact ⟨le_trans (by exact_mod_cast B.pos w) v,fun h => False.elim (t h),
      fun _ => ⟨_,w,v⟩⟩

end Job
end NR15.Root.Index
