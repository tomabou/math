import NR15.Root.Pending

/-! Executable pending demand queues and their table entries. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}

abbrev Work := (ℕ × Mem Bool) × (Spool × Forest.Data) × Mem Cell
abbrev Notice := (Work × ℕ) × Mem Cell
def dest (z : Notice) := ((z.1.1.2.1.2,(z.1.1.2.1.1.2 z.1.2).2),z.1.1.1.1)
def write (z : Notice) (k : ℕ) :=
  if z.1.1.1.2 (dest z).1.2 then append z.2 k (z.1.1.2.1.1.2 z.1.2).1 else z.2

def Notify : Row Notice (Mem Cell) := fun z y t =>
  1 ≤ t ∧ ∃ k, Forest.Lookup (dest z) k t ∧ y = write z k

def Batch : Row Work (Mem Cell) := Pass (fun z => z.2.1.1.1) (fun z => z.2.2) Notify

theorem pay_notify : Bill F Notify := by
  apply Bill.uniform
  intro J a b T h
  choose k p y using fun j => (h j).2
  have g : Budget T := fun j => (h j).1
  have l := ((show Fixed F dest by circuit).paid a g).seq (Forest.paid_lookup.paid p)
  exact ((Paid.input.pair l).thenFixed
    (show Fixed F (fun z : Notice × ℕ => write z.1 z.2) by circuit)
    g).congr (fun j => (y j).symm)

theorem pay_batch : Bill F Batch := pay_pass (by circuit) (by circuit) pay_notify

theorem pay_pending (d : Bound E A e z) (g : Forest.Good (names e) f r)
    (b : (names e).card ≤ n) (m : Mem Bool) (q : Mem Cell) :
    Batch ((n,m),(z,f),q) (queued m r z q) (Engine.time n (z.1+1)) := by
  have a := Engine.time_pos n (by decide : 0 < 1)
  refine ⟨Engine.time_pos _ (Nat.succ_pos _),batch m r z q,
    fun _ => Engine.time n 1,rfl,rfl,?_,?_⟩
  · intro i t
    change i < z.1 at t
    obtain ⟨j,u,l,w,v⟩ := d.get t
    have b₁ : (logFactor n:ℝ) ≤ Engine.time n 1 := by simp [Engine.time,ticks]
    have h₂ : (z.2 i).2 ∈ names e := by rw [← v]; exact named e l
    exact ⟨a,a,r (z.2 i).2,⟨_,_,g,h₂,rfl,b,b₁⟩,rfl⟩
  simp [Engine.time]
  nlinarith [Nat.cast_nonneg (α:=ℝ) (ticks n)]

theorem quiet (p : Clean (edges K δ) (core (edges K δ) A) e r)
    (l : Links L δ) (s : Symmetric (edges K δ))
    (c : Joined (edges K δ) (core (edges K δ) A) e r)
    (g : Function.Injective e) (y : Rest e (core (edges K δ) A) q)
    (d : Bound (edges K δ) A e z) (h : Flag e (core (edges K δ) A) m)
    (u : r (e i) = e i) (b : i ∉ rim (edges K δ) A) :
    Cell.Good (sparseTrial K L A) δ e (fib e r (e i)) (queued m r z q (e i)) := by
  let C := queued m r z q (e i)
  have e₁ : C.1 = decide (i ∈ core (edges K δ) A) := (flags _).1.trans (by rw [y])
  have e₂ : C.2.1 = 0 := (flags _).2.trans (by rw [y])
  have q₁ := names_pending (r:=r) d h g y i
  rw [show queued m r z q (e i) = (decide (i ∈ core (edges K δ) A),0,C.2.2) from
    Prod.ext e₁ (Prod.ext e₂ rfl)]
  by_cases w : i ∈ core (edges K δ) A
  · rw [decide_eq_true w]
    have a := interior (m:=C.2.2) p l s c w (by rw [u]; exact q₁)
    rwa [u] at a
  have a := p.singleton w
  rw [u] at a
  have t : pending (edges K δ) A e r (e i) = ∅ := by
    ext k
    simp [pending,a]
    exact fun _ _ u v => (w (mem_core.mpr ⟨u,v⟩)).elim
  have v : i ∉ A := fun m => w (mem_sdiff.mpr ⟨m,b⟩)
  rw [t] at q₁
  rw [a,decide_eq_false w]
  exact ⟨none,rfl,∅,.atom_banned v,q₁,by simp⟩

end NR15.Root.DNS.Layers
