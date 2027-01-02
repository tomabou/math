import NR15.DP.Source

/-! Repeated black output rows become white unit rows followed by
one black relay position. The lifted order is the old order, even
when new positions have gaps in their numerical IDs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Relay
open DP Finset
variable {F : Type} [Field F] {P Q R V D : Finset ℕ} {A : Columns F} {a b x : Col F}
  {i j h k : ℕ}

theorem distinct_row (w : Pair V A a b P) (hi : i ∈ P) (hj : j ∈ P)
    (same : ∀ k ∈ P ∩ V, A k i = A k j) (t : a i = a j) (s : b i = b j) :
    i = j := by
  by_contra e
  let x : Col F := Pi.single i 1 - Pi.single j 1
  have r (u : Col F) (v : u i = u j) : read P x u = 0 := by
    have s : read P x u = read P (Pi.single i 1) u - read P (Pi.single j 1) u := by
      simp [DP.read,x,sub_mul,sum_sub_distrib]
    rw [s,read_single hi,read_single hj,v,sub_self]
  have z := w.inject x (fun k hk => r _ (same k hk)) (r _ t) (r _ s) i hi
  simp [x,Pi.single_eq_of_ne e] at z

theorem distinct_col (w : Pair V A a b P) (hi : i ∈ P ∩ V) (hj : j ∈ P ∩ V)
    (same : ∀ k ∈ P, A i k = A j k) : i = j := by
  by_contra e
  obtain ⟨x,t,_,_⟩ := w.interpolate (Pi.single i 1) 0 0
  have eq := read_congr (x := x) (fun _ _ => rfl) same
  rw [t _ hi,t _ hj,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm e)] at eq
  exact one_ne_zero eq

theorem present (w : Pair V A a b P) (hi : i ∈ P ∩ V) : Present P (A i) := by
  by_contra! e
  obtain ⟨x,t,_,_⟩ := w.interpolate (Pi.single i 1) 0 0
  have z := t _ hi
  rw [(not_present.mp e).right _,Pi.single_eq_same] at z
  exact zero_ne_one z

theorem change (_small : P ⊆ R) {V' : Finset ℕ} {A' : Columns F} {a' b' : Col F}
    (set : ∀ j ∈ P, j ∈ V ↔ j ∈ V')
    (cross : ∀ k ∈ P ∩ V, ∀ i ∈ P, A k i = A' k i)
    (top : ∀ i ∈ P, a i = a' i) (bot : ∀ i ∈ P, b i = b' i) :
    Pair V A a b P → Pair V' A' a' b' P := by
  intro h
  have eq : P \ V' = P \ V := by
    ext i
    rw [mem_sdiff,mem_sdiff]
    exact and_congr_right fun hi => not_congr (set i hi).symm
  refine ⟨eq ▸ h.two,?_⟩
  intro x y z w
  have copy (c d : Col F) (same : ∀ i ∈ P, c i = d i) (e : read P x d = 0) :
      read P x c = 0 := (read_congr (x := x) (fun _ _ => rfl) same).trans e
  exact h.inject x (fun j hj => copy _ _ (cross j hj) (y _ (mem_inter.mpr
    ⟨(mem_inter.mp hj).1,(set _ (mem_inter.mp hj).1).mp (mem_inter.mp hj).2⟩)))
    (copy _ _ top z) (copy _ _ bot w)

structure Block (R V D : Finset ℕ) (h k : ℕ) : Prop where
  live : D ⊆ R
  transit : D ⊆ V
  base : k ∈ D
  fresh : h ∉ R
  later : ∀ j ∈ D, j < h
  gap : ∀ i ∈ D, ∀ j ∈ R, i < j → j < h → j ∈ D

def Copy (D : Finset ℕ) (k : ℕ) (a : Col F) := ∀ j ∈ D, a j = a k

def lift (D : Finset ℕ) (h : ℕ) (P : Finset ℕ) :=
  if (P ∩ D).Nonempty then insert h P else P

def carry (D : Finset ℕ) (h k : ℕ) (a : Col F) : Col F :=
  fun i => if i = h then a k else if i ∈ D then 0 else a i

def wire (D : Finset ℕ) : Col F := fun i => if i ∈ D then 1 else 0

def move (D : Finset ℕ) (h k : ℕ) (A : Columns F) : Columns F :=
  fun j => if j = h then wire D else carry D h k (A j)

theorem Block.ne (u : Block R V D h k) (hi : i ∈ R) : i ≠ h :=
  fun e => u.fresh (e ▸ hi)

theorem Block.after (u : Block R V D h k) (hd : i ∈ D) (hj : j ∈ R)
    (q : j ∉ D) (lt : i < j) : h < j :=
  lt_of_le_of_ne (Nat.le_of_not_gt (fun t => q (u.gap _ hd _ hj lt t))) (u.ne hj).symm

theorem Block.mem (u : Block R V D h k) :
    i ∈ lift D h P ↔ i ∈ P ∨ (i = h ∧ (P ∩ D).Nonempty) := by
  unfold lift
  split
  · rw [mem_insert]; tauto
  tauto

theorem Block.sub (u : Block R V D h k) (s : P ⊆ R) : lift D h P ⊆ insert h R := by
  intro i hi
  rcases u.mem.mp hi with z | ⟨rfl,_⟩
  · exact mem_insert_of_mem (s z)
  simp

theorem Block.erase (u : Block R V D h k) (s : P ⊆ R) : (lift D h P).erase h = P := by
  ext i
  rw [mem_erase,u.mem]
  have : i ∈ P → i ≠ h := fun v => u.ne (s v)
  tauto

end NR15.Root.Relay
