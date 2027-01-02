import NR15.Root.Duty
import NR15.Root.WirePaint
import NR15.Root.Honors

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

abbrev Lamp := ℕ × Bool × ℤ
abbrev Cable := Mem Lamp
abbrev Program (F : Type) := Cable × Wires.Code F

def empty (F : Type) [Field F] : Wires.Code F := (0,fun _ => (0,0,0,0))
def put (C : Wires.Code F) (e : Wires.Gate F) : Wires.Code F :=
  (C.1+1,store C.2 C.1 e)
def Guard (a b : ℕ) (C : Wires.Code F) :=
  ∀ i < C.1, a ≤ (C.2 i).1 ∧ (C.2 i).1 < b

theorem guard_empty (a b : ℕ) : Guard a b (empty F) :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Guard.extend (g : Guard a b C) (w : b ≤ n) : Guard a n C :=
  fun i m => ⟨(g i m).1,(g i m).2.trans_le w⟩

theorem Guard.put (g : Guard a b C) (l : a ≤ b) (e : o.1 = b) :
    Guard a (b+1) (put C o) := by
  intro i t
  change i < C.1+1 at t
  by_cases z : i = C.1
  · subst i; simp [Loom.put,e,l]
  simp only [Loom.put,store_other _ _ z]
  exact (g.extend (Nat.le_succ _)) i (by omega)

@[simp] theorem eval_empty (x : Mem F) : evaluate (empty F) x = x := rfl

theorem eval_same (t : C.1 = C'.1) (e : ∀ i < C.1, C.2 i = C'.2 i) (x : Mem F) :
    evaluate C x = evaluate C' x := by
  have h : ∀ n ≤ C.1, scan x (fun i y => write y (C.2 i)) n =
      scan x (fun i y => write y (C'.2 i)) n := by
    intro n p
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [scan,scan,e _ p,ih (by omega)]
  unfold evaluate; rw [← t]; exact h _ le_rfl

@[simp] theorem eval_put (C : Wires.Code F) (v : Wires.Gate F) (x : Mem F) :
    evaluate (put C v) x = write (evaluate C x) v := by
  have p : evaluate (C.1,store C.2 C.1 v) x = evaluate C x :=
    eval_same (C:=(C.1,store C.2 C.1 v)) (C':=C) rfl (fun _ m => store_other _ _ (ne_of_lt m)) x
  unfold evaluate at *
  simp only [put,scan,store_same,p]

def Lit (u d : Bool) : Prop := u = true → d = true
def lit (u d : Bool) := (!u) || d
theorem lit_iff (u d : Bool) : lit u d = true ↔ Lit u d := by
  cases u <;> cases d <;> simp [lit,Lit]

def lamp (p : Cable) (b : ℕ) (t : Tag F) : Lamp :=
  ((if t.2.2 = 0 then (p t.1).1 else b),(p t.1).2)
def gate (p : Cable) (b : ℕ) (t : Tag F) : Wires.Gate F :=
  (b,(p t.1).1,(p t.2.1).1,t.2.2)
def use (p : Cable) (u : Bool) (t : Tag F) :=
  lit u (p t.1).2.1 && !decide (t.2.2 = 0)
def extend (C : Wires.Code F) (p : Cable) (b : ℕ) (u : Bool) (t : Tag F) :=
  if use p u t then put C (gate p b t) else C

end NR15.Root.Loom
