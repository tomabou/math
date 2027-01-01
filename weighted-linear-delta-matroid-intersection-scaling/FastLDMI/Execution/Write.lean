import FastLDMI.Execution.Ordinal

/-! # Tabulating by a counter

A write to the current position uses arbitrary storage. All untouched
positions stay unchanged. For a mask the value put in one slot is
a single bit. Set membership in the specification is a view of those bits. -/

open LDMI
namespace FastLDMI.Cursor
open MM (Result)
variable {I J A B : Type} {n i : ℕ}

open Scan.Machine.Code

def write (f : ℕ → Pulse A) : ℕ → ℕ → (ℕ → Option A) → Result (ℕ → Option A)
  | _,0,c => ⟨c,1⟩
  | i,n+1,c =>
    let u := f i
    let r := write f (i+1) n (Function.update c i (some u.val))
    ⟨r.value,1+u.time+1+1+1+r.cost⟩

theorem write_at (f : ℕ → Pulse A) (n i : ℕ) (c : ℕ → Option A) (j : ℕ) :
    (write f i n c).value j =
      if i ≤ j ∧ j < i+n then some (f j).val else c j := by
  induction n generalizing i c with
  | zero => simp [write]
  | succ n ih =>
    simp only [write,ih,Function.update_apply]
    split_ifs <;> first | rfl | (subst j; rfl) | omega

theorem write_time (f : ℕ → Pulse A) (n i : ℕ) (c : ℕ → Option A) :
    (write f i n c).cost = 1 + visits (fun j => (f j).time) (List.range' i n) := by
  induction n generalizing i c with
  | zero => rfl
  | succ n ih =>
    simp only [write,List.range',visits,ih]
    omega

theorem map_time (g : I → ℕ) (F : ℕ → ℕ) (l : List I) :
    visits F (l.map g) = visits (F ∘ g) l := by
  induction l <;> simp_all [visits]

def fill (f : ℕ → Pulse A) (m : ℕ) (old : ℕ → Option A) :=
  let w := write f 0 m old
  Result.mk w.value (1+1+1+w.cost)

variable {a : Axis I}

theorem table_exact (p : I → Pulse A) (f : ℕ → Pulse A)
    (code : ∀ j, f (number a j) = p j) (old : ℕ → Option A) :
    let u := fill f (width a) old
    (∀ i, u.value (number a i) = some ((Pulse.tab a p).val i)) ∧
      u.cost = (Pulse.tab a p).time := by
  simp only [fill]
  constructor
  · intro i
    rw [write_at,if_pos ⟨Nat.zero_le _,by rw [Nat.zero_add]; exact number_lt a i⟩,code]
    rfl
  rw [write_time,← counter,map_time]
  simp only [Pulse.tab,Function.comp_def,code]
  omega

theorem bits_exact [DecidableEq I] (p : I → Pulse Bool) (f : ℕ → Pulse Bool)
    (code : ∀ j, f (number a j) = p j) (old : ℕ → Option Bool) :
    let u := fill f (width a) old
    (∀ i, u.value (number a i) = some (Pulse.bit (Pulse.mask a p).val i).val) ∧
      u.cost = (Pulse.mask a p).time := by
  obtain ⟨v,t⟩ := table_exact p f code old
  refine ⟨fun i => (v i).trans ?_,t⟩
  simp [Pulse.bit,Pulse.tab_val,Pulse.mask_val,Axis.mem_bits]

end FastLDMI.Cursor
