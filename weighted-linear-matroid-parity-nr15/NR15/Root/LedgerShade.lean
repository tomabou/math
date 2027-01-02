import NR15.Root.LedgerInk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Ledger
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Vault
variable {X Y F : Type} [Field F] [DecidableEq F]

variable {n j k i : ℕ} {q : Stack} {f : ℕ → ℕ → Y}
  {a : Ink F} {v : Mem Y} {w : Mem (Ink F)}

def spread (a : Ink F) (j : ℕ) (f : ℕ → ℕ → Y) :=
  Board.paintAll (fun i => (decide (i < a.1.1),front a i,f j (front a i)))

def mirror (a : Ink F) (j : ℕ) (f : ℕ → ℕ → Y) :=
  Board.paintAll (fun i => (decide (i < a.1.1),back a i,f j (back a i)))

def shade (a : Ink F) (j n : ℕ) (f : ℕ → ℕ → Y) (v : Mem Y) :=
  mirror a j f (spread a j f v n) n

theorem shade_on (p : a.1.1 ≤ n) (u : covers a k) :
    shade a j n f v k = f j k := by
  apply Board.paint_hit
  · intro i _ _ h
    exact congrArg (f j) h
  obtain ⟨i,q,h|h⟩ := u
  · left
    apply Board.paint_hit
    · intro i _ _ t
      exact congrArg (f j) t
    exact .inr ⟨_,q.trans_le p,decide_eq_true q,h.symm⟩
  exact .inr ⟨_,q.trans_le p,decide_eq_true q,h.symm⟩

theorem shade_off (u : ¬covers a k) :
    shade a j n f v k = v k := by
  apply Board.paint_hit _ (.inl ?_)
  · intro i _ t h
    exact (u ⟨i,of_decide_eq_true t,.inr (Eq.symm h)⟩).elim
  apply Board.paint_hit _ (.inl rfl)
  intro i _ t h
  exact (u ⟨i,of_decide_eq_true t,.inl (Eq.symm h)⟩).elim

def pass (n : ℕ) (q : Stack) (w : Mem (Ink F)) (f : ℕ → ℕ → Y) (v : Mem Y) :=
  NR53.scan v (fun i b => shade (w (q.2 i)) (q.2 i) n f b)
def fill (n : ℕ) (q : Stack) (w : Mem (Ink F)) (f : ℕ → ℕ → Y) (s : Y) :=
  pass n q w f (fun _ => s) q.1

theorem pass_on {y : Y}
    (e : ∀ j < i, covers (w (q.2 j)) k → (w (q.2 j)).1.1 ≤ n ∧ f (q.2 j) k = y)
    (u : ∃ j < i, covers (w (q.2 j)) k) :
    pass n q w f v i k = y := by
  induction i with
  | zero => simp at u
  | succ i ih =>
    change shade _ _ _ _ (pass n q w f v i) _ = _
    by_cases p : covers (w (q.2 i)) k
    · obtain ⟨a,b⟩ := e _ (Nat.lt_succ_self _) p
      rw [shade_on a p,b]
    rw [shade_off p]
    obtain ⟨j,g,h⟩ := u
    have : i ≠ j := by rintro rfl; exact p h
    exact ih (fun j l => e _ (by omega)) ⟨j,by omega,h⟩

theorem pass_off (e : ∀ j < i, ¬covers (w (q.2 j)) k) :
    pass n q w f v i k = v k := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change shade _ _ _ _ (pass n q w f v i) _ = _
    rw [shade_off (e _ (Nat.lt_succ_self _)),ih (fun _ l => e _ (by omega))]

end NR15.Root.Ledger
