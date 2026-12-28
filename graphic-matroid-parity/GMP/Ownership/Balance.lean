import GMP.Ownership.Labels

/-!
# Name accounting

Fresh names form a half-open interval. Balancing its two endpoints
lets us compose name bounds without taking unions of sets. A charge
is always the length of the scalar log of the execution being checked.
-/

namespace GMP.Execution.Ownership

open Bundle

variable {F X Y Z W : Type}

structure Bank where
  owners : Bundle
  next : ℕ

def issued (j n : ℕ) := if j < n then 1 else 0

def Bank.Unique (s : Bank) : Prop := ∀ j, count j s.owners ≤ issued j s.next

def Bank.pair (s : Bank) (u : Bundle) : Bank := ⟨.pair u s.owners,s.next⟩
def Bank.as (s : Bank) (u : Bundle) : Bank := ⟨u,s.next⟩
def Bank.blank (s : Bank) : Bank := s.as .empty
def Bank.new (s : Bank) : Bank := ⟨.header s.next .empty,s.next+1⟩
def Bank.left (s : Bank) := s.as s.owners.left
def Bank.right (s : Bank) := s.as s.owners.right

structure Balance (s t : Bank) (n : ℕ) : Prop where
  monotone : s.next ≤ t.next
  paid : t.next ≤ s.next + n
  total : ∀ j, count j t.owners + issued j s.next ≤ count j s.owners + issued j t.next

variable {s t u : Bank} {n m d : ℕ}

namespace Balance

theorem safe (h : Balance s t n) (init : s.Unique) : t.Unique := by
  intro j
  have := h.total j
  have := init j
  omega

theorem old (h : Balance s t n) {j : ℕ} (e : j < s.next) :
    count j t.owners ≤ count j s.owners := by
  have p := h.total j
  simpa only [issued,e,e.trans_le h.monotone,ite_true,Nat.add_le_add_iff_right] using p

theorem mono (h : Balance s t n) (le : n ≤ m) : Balance s t m :=
  ⟨h.monotone,h.paid.trans (Nat.add_le_add_left le _),h.total⟩

theorem trans (h : Balance s t n) (g : Balance t u m) :
    Balance s u (n+m) := by
  refine ⟨h.monotone.trans g.monotone,?_,?_⟩
  · have := h.paid
    have := g.paid
    omega
  intro j
  have := h.total j
  have := g.total j
  omega

theorem frame (h : Balance s t n) (w : Bundle) :
    Balance (s.pair w) (t.pair w) n := by
  refine ⟨h.monotone,h.paid,fun j => ?_⟩
  have := h.total j
  simp only [Bank.pair,count]
  omega

theorem reindex {a : Bank} (h : Balance t u n) (e : a.next = t.next)
    (p : ∀ i, count i t.owners ≤ count i a.owners) : Balance a u n := by
  refine ⟨e.le.trans h.monotone,by rw [e]; exact h.paid,fun i => ?_⟩
  rw [e]
  exact (h.total i).trans (Nat.add_le_add_right (p i) _)

theorem project (h : Balance s t n) {o : Bundle}
    (p : ∀ i, count i o ≤ count i t.owners) : Balance s (t.as o) n :=
  ⟨h.monotone,h.paid,fun i => (Nat.add_le_add_right (p i) _).trans (h.total i)⟩

theorem move (s : Bank) {o : Bundle} (le : ∀ i, count i o ≤ count i s.owners) :
    Balance s (s.as o) n :=
  ⟨le_rfl,Nat.le_add_right _ _,fun i => Nat.add_le_add_right (le i) _⟩

theorem same (s : Bank) : Balance s s n := move s (fun _ => le_rfl)

theorem make (s : Bank) (h : 0 < n) : Balance s s.new n := by
  refine ⟨Nat.le_succ _,Nat.add_le_add_left h _,fun j => ?_⟩
  simp only [Bank.new,count,issued]
  by_cases h₁ : j < s.next+1 <;> simp only [h₁,ite_true,ite_false] <;> split_ifs <;> omega

theorem extend (s : Bank) (h : 0 < n) : Balance s (s.new.pair s.owners) n := by
  exact ((make s.blank h).frame s.owners).reindex rfl
    (by intro i; simp [Bank.blank,Bank.as,Bank.pair,count])

theorem dispatch (h : Balance s.blank t n) :
    Balance s (t.pair s.owners) n :=
  (h.frame s.owners).reindex rfl (by intro i; simp [Bank.blank,Bank.as,Bank.pair,count])

theorem second (h : Balance s.right t n) :
    Balance s (t.pair s.owners.left) n :=
  (h.frame s.owners.left).reindex rfl (fun i => (split_count i s.owners).le)

theorem index (h : Balance (s.pair .empty) t n) : Balance s t n :=
  h.reindex rfl (by intro i; simp [Bank.pair,count])

theorem flag (h : Balance s t n) : Balance s t.left n :=
  h.project (fun j => (Nat.le_add_right _ _).trans_eq (split_count j t.owners))

end Balance

end GMP.Execution.Ownership
