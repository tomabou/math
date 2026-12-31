import NR53.ReserveAllowance
import NR53.ReserveAction

/-! Activation records the pin and the time of its earliest parent. The stack receives the address of its hub. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}

def arouse (z : Queue F) (i t : ℕ) : Queue F :=
  (enable z.1 i t,pushId (room z.1.1 i) z.2.1,z.2.2)

theorem fixed_arouse (z : Fixed F w₂) (i : Fixed F i₁) (t : Fixed F j₁) :
    Fixed F (fun a => arouse (w₂ a) (i₁ a) (j₁ a)) :=
  ((fixed_activate z.fst.fst i t).pair z.fst.snd).pair
    (((fixed_room z.fst.fst i).pushId z.snd.fst).pair z.snd.snd)

theorem reserve_arouse (p : Policy F) (z : Queue F) (i t : ℕ) :
    reserveTime p (arouse z i t) = reserveTime p z + (p.1.2.2.2+1) := by
  simp only [arouse,reserveTime,backlog,pushId]
  ring

end

/-! One pass for the least active rank at each old part, and one for bucketing all axes into ranks. The default rank is the unrestricted last cut. -/
section
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {c₁ : Config F} {r : Mem ℕ}

def note (c : Config F) (r : Mem ℕ) (i : ℕ) (s : Mem ℕ) :=
  let g := markAt c.1 i
  if oldAt c.1 i && decide (r i < s g) then store s g (r i) else s

def dates (c : Config F) (r : Mem ℕ) := scan (fun _ => c.2.2.1) (note c r)
def whenTo (c : Config F) (r s : Mem ℕ) (i : ℕ) :=
  if oldAt c.1 i then r i else s (markAt c.1 i)
def clockOf (c : Config F) (r : Mem ℕ) := whenTo c r (dates c r c.2.2.1)
def calendar (c : Config F) (r : Mem ℕ) := bins (clockOf c r) c.2.2.1

theorem note_lt {a : Mem ℕ} :
    note c₁ r i a j < k ↔ a j < k ∨
      oldAt c₁.1 i = true ∧ r i < k ∧ markAt c₁.1 i = j := by
  by_cases e : j = markAt c₁.1 i
  · subst j
    simp only [note,Bool.and_eq_true,decide_eq_true_eq]
    split
    · rw [store_same];grind
    · grind
  simp only [note,Ne.symm e,and_false,or_false]
  split
  · rw [store_other _ _ e]
  rfl

theorem dates_lt (h : k ≤ c₁.2.2.1) :
    dates c₁ r m j < k ↔ ∃ i < m, oldAt c₁.1 i = true ∧ r i < k ∧ markAt c₁.1 i = j := by
  induction m with
  | zero => simp [dates,scan,Nat.not_lt.mpr h]
  | succ m ih =>
    change note c₁ r m (dates c₁ r m) j < k ↔ _
    rw [note_lt,ih,Nat.exists_lt_succ_right]

theorem dates_le : dates c₁ r m j ≤ c₁.2.2.1 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    apply Nat.le_of_lt_succ
    change note c₁ r m (dates c₁ r m) j < c₁.2.2.1+1
    exact note_lt.mpr (.inl (Nat.lt_succ_of_le ih))

end

/-! Two charged passes suffice for the calendar. No pointwise comparison of arrays is required. -/
section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}

theorem fixed_note (c : Fixed F c₂) (r : Fixed F r₂) (a : Fixed F i₁)
    (s : Fixed F s₂) : Fixed F (fun x => note (c₂ x) (r₂ x) (i₁ x) (s₂ x)) := by
  have v := mark_cost c.fst a
  exact ((fixed_oldAt c.fst a).both ((r.get a).lt (s.get v))).branch (s.put v (r.get a)) s

theorem fixed_when (c : Fixed F c₂) (r : Fixed F r₂) (s : Fixed F s₂)
    (a : Fixed F i₁) : Fixed F (fun x => whenTo (c₂ x) (r₂ x) (s₂ x) (i₁ x)) :=
  (fixed_oldAt c.fst a).branch (r.get a) (s.get (mark_cost c.fst a))

theorem paid_dates (c : Paid F x C T) (r : Paid F x A₁ T)
    (h : Budget T) (b : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => dates (C i) (A₁ i) (C i).2.2.1) T := by
  apply (c.pair r).seq
  have n := (Fixed.left (F:=F) (X:=Config F) (Y:=Mem ℕ)).snd.snd.fst
  exact n.payScan n.empty (fixed_note Fixed.left.fst.fst Fixed.left.fst.snd
    Fixed.left.snd Fixed.right) _ h b

theorem paid_calendar (c : Paid F x C T) (r : Paid F x A₁ T)
    (h : Budget T) (b : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => calendar (C i) (A₁ i)) T := by
  apply (c.pair (r.pair (paid_dates c r h b))).seq
  have n := (Fixed.left (F:=F) (X:=Config F) (Y:=Mem ℕ × Mem ℕ)).snd.snd.fst
  have p := Fixed.var (F:=F) (X:=((Config F × Mem ℕ × Mem ℕ) × ℕ) × Bins)
  have j := fixed_when p.fst.fst.fst p.fst.fst.snd.fst p.fst.fst.snd.snd p.fst.snd
  exact n.payScan fixed_nil.empty (p.snd.put j (p.fst.snd.pushId
    (p.snd.get j))) _ h b

end

end NR53.Reserve
