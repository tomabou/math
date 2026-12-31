import NR53.ReserveArouse
import NR53.ReserveSelectable

/-! Granting a rank sets one flag and inserts one pending notice per axis in that bucket. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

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

def markAll (y : Mem Bool) (d : Ids) :=
  NR53.Tape.fold (fun a j => store a j true) y d

def enqueue (z : Queue F) (d : Ids) : Queue F :=
  (z.1,loadBin z.2.1 d,z.2.2)

theorem mark_iff : markAll Y₀ d j = true ↔ Y₀ j = true ∨ occurs d j := by
  obtain ⟨m,f⟩ := d
  induction m with
  | zero => change Y₀ j = true ↔ Y₀ j = true ∨ ∃ k < 0, f k = j
            simp
  | succ m ih =>
    change store (markAll Y₀ (m,f)) (f m) true j = true ↔
      Y₀ j = true ∨ ∃ k < m+1, f k = j
    rw [Nat.exists_lt_succ_right]
    by_cases e : j = f m
    · subst j; simp
    rw [store_other _ _ e,ih];simp [Ne.symm e,occurs]

def Enlarges (A B : Set (Fin n)) (d : Ids) :=
  ∀ i, i ∈ B ↔ i ∈ A ∨ occurs d (Fin.val i)

theorem Enlarges.mark (g : Enlarges A B d) (h : Allows A Y₀) :
    Allows B (markAll Y₀ d) :=
  fun i => by rw [mark_iff,h,g i]

theorem Enlarges.enqueued (g : Enlarges A B d) (h : Obligations R v A w₀) :
    Obligations R v B (enqueue w₀ d) := by
  have u : Pending R v.M (openSet A v.L) (w₀.2.1,w₀.2.2) := h
  apply u.grant (d₂:=loadBin w₀.2.1 d)
  · intro i e
    rcases (g i).mp e.1 with a|a
    · exact .inl ⟨a,e.2⟩
    exact .inr (load_iff.mpr (.inr a))
  · exact fun _ q => load_iff.mpr (.inl q)

theorem reserve_enqueue (p : Policy F) (z : Queue F) (d : Ids) :
    reserveTime p (enqueue z d) = reserveTime p z + d.1*(p.1.2.2.2+1) := by
  simp only [reserveTime,backlog,enqueue,load_size]
  ring

end

/-! The code for releasing a rank reads each bucket twice, once for the grant bits and once for the pending queue. -/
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

abbrev Work (F : Type) := Mem Bool × Queue F

theorem paid_markAll {A : I → Mem Bool} (a : Paid F x A T) (d : Paid F x D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => markAll (A i) (D i)) T := by
  apply NR53.Tape.paid_fold (f:=fun _ s j => store s j true)
    (U:=fun _ => 1) h (fun _ => le_rfl) d a (by simpa using b)
  exact (Fixed.right.fst.put Fixed.right.snd (Fixed.bit true)).paid _ (fun _ => le_rfl)

theorem paid_enqueue (w : Paid F x W T) (d : Paid F x D T)
    (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => enqueue (W i) (D i)) T :=
  w.fst.pair ((paid_load w.snd.fst d h b).pair w.snd.snd)

end

/-! A dormant-axis test uses only a directory record and the paired reservation list. Presence of a contact and the earliest timestamp are derived from the same query. -/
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

def dormant (w : Queue F) (k i : ℕ) : Bool := decide ((card w.1.1 k i).2.1 = 0)
def heardAt (w : Queue F) (i : ℕ) : ℕ := (raw w.1.1.1.1 w.1.2 i).1.1

def listen (w : Queue F) (k i : ℕ) : ℕ :=
  if dormant w k i then heardAt w i else 0

def queryFee (w : Queue F) (k i : ℕ) := degree w.1.2 (i+1) + k + 1

namespace Implements
variable (h : Implements R w₀.1.1 k v)
include h

theorem dormant_iff (a : Fin n) :
    dormant w₀ k a.val = true ↔ ¬(v.M (R.ofAxis a)).live := by
  simp only [dormant,h.card_eq,title,Cell.live,decide_eq_true_eq,not_lt,Nat.le_zero]

theorem awake_iff (g : Covers D w₀.1.2 v.L a (axis F a)) :
    listen w₀ k a.val ≠ 0 ↔ ¬(v.M (R.ofAxis a)).live ∧ Heard D v.L v.order a := by
  simp only [listen,h.dormant_iff,h.writes.toCurrent.heard g,heardAt]
  split <;> simp_all

theorem awaken (g : Covers D w₀.1.2 v.L a (axis F a)) (l : listen w₀ k a.val ≠ 0) :
    ∃ y, First D v.L v.order a (listen w₀ k a.val) y := by
  have q := (h.awake_iff g).mp l
  rw [listen,ite_eq_left ((h.dormant_iff a).mpr q.1)]
  exact ⟨_,h.writes.toCurrent.wake_line g ((h.writes.toCurrent.heard g).mp q.2)⟩

end Implements

end

/-! Charge the directory lookup, one scalar test and all the reservations of the tested axis. -/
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

theorem paid_dormant (w : Paid F x W T) (k : Paid F x K T) (a : Paid F x N T)
    (h : Budget T) (b : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => dormant (W i) (K i) (N i)) T :=
  (paid_card w.fst.fst k a h b).thenFixed (Fixed.var.snd.fst.eq (.num 0)) h

theorem paid_heard (w : Paid F x W T) (a : Paid F x N T)
    (h : Budget T) (b : ∀ i, (degree (W i).1.2 (N i+1):ℝ) ≤ T i) :
    Paid F x (fun i => heardAt (W i) (N i)) T := by
  have v := Fixed.var (F:=F) (X:=Queue F × ℕ)
  exact ((w.pair a).seq (paid_ask v.fst.fst.fst.fst.fst v.fst.fst.snd
    (fixed_unit v.snd) v.snd h b)).fst.fst

theorem paid_listen (w : Paid F x W T) (k : Paid F x K T) (a : Paid F x N T)
    (b : ∀ i, (queryFee (W i) (K i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => listen (W i) (K i) (N i)) T := by
  have h : Budget T := fun i => le_trans (by simp [queryFee];positivity) (b i)
  have d := paid_dormant w k a h
    (fun i => le_trans (Nat.cast_le.mpr (by unfold queryFee;omega)) (b i))
  have t := paid_heard w a h
    (fun i => le_trans (Nat.cast_le.mpr (by unfold queryFee;omega)) (b i))
  exact (d.pair t).thenFixed (Fixed.left.branch Fixed.right (.num 0)) h

end

end NR53.Reserve
