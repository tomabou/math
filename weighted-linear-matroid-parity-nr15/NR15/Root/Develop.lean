import NR15.Root.UnionLow

/-! Executable union operations and their aggregate bound. -/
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
  {x : Indexing}

abbrev UnionInput := (ℕ × Mem Bool) × Spool × Forest.Data
abbrev Slot := ((UnionInput × ℕ) × Forest.Data)
def pair (z : Slot) := z.1.1.2.1.2 z.1.2
def left (z : Slot) := ((z.2,(pair z).1),z.1.1.1.1)
def right (z : Slot) := ((z.2,(pair z).2),z.1.1.1.1)
def act (z : Slot) (a b : ℕ) :=
  if z.1.1.1.2 (pair z).2 then Forest.merge z.2 a b else z.2

def Two : Row Slot Forest.Data := fun z y t =>
  1 ≤ t ∧ ∃ a b, Forest.Lookup (left z) a t ∧ Forest.Lookup (right z) b t ∧
    y = act z a b
def Develop : Row UnionInput Forest.Data := Pass (fun z => z.2.1.1) (fun z => z.2.2) Two

theorem pay_two : Bill F Two := by
  apply Bill.uniform
  intro I a b T h
  choose i j p q y using fun k => (h k).2
  have g : Budget T := fun k => (h k).1
  have l := ((show Fixed F left by circuit).paid a g).seq (Forest.paid_lookup.paid p)
  have r := ((show Fixed F right by circuit).paid a g).seq (Forest.paid_lookup.paid q)
  let f := fun z : Slot × ℕ × ℕ => act z.1 z.2.1 z.2.2
  exact ((Paid.input.pair (l.pair r)).thenFixed (show Fixed F f by unfold f; circuit)
    g).congr (fun k => (y k).symm)

theorem pay_develop : Bill F Develop := pay_pass (by circuit) (by circuit) pay_two

theorem pay (d : Bound E A e z) (s : Symmetric E) (h : Flag e A m)
    (p : Clean E (core E A) e x.2) (g : Forest.Good (names e) x.1 x.2)
    (b : (names e).card ≤ n) :
    Develop ((n,m),z,x.1) (develop x m z z.1).1 (Engine.time n (z.1+1)) := by
  have a := Engine.time_pos n (by decide : 0 < 1)
  refine ⟨Engine.time_pos _ (Nat.succ_pos _),fun i => (develop x m z i).1,
    fun _ => Engine.time n 1,rfl,rfl,?_,?_⟩
  · intro i t
    change i < z.1 at t
    obtain ⟨j,u,l,w,v⟩ := d.get t
    let y := develop x m z i
    have q := (develop_ok (x:=x) d s h (p.lift (core_sub ..)) g t.le).2.1
    have b₁ : (logFactor n:ℝ) ≤ Engine.time n 1 := by simp [Engine.time,ticks]
    have h₁ : (z.2 i).1 ∈ names e := by rw [← v]; exact named e j
    have h₂ : (z.2 i).2 ∈ names e := by rw [← v]; exact named e l
    refine ⟨a,a,y.2 (z.2 i).1,y.2 (z.2 i).2,⟨_,_,q,h₁,rfl,b,b₁⟩,⟨_,_,q,h₂,rfl,b,b₁⟩,?_⟩
    change (glue y m (z.2 i)).1 = if m (z.2 i).2 then _ else _
    unfold glue
    split <;> rfl
  simp [Engine.time]
  nlinarith [Nat.cast_nonneg (α:=ℝ) (ticks n)]

end NR15.Root.DNS.Layers
