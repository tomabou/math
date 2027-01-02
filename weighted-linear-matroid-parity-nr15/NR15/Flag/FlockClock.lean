import NR15.Flag.FlockTrunk
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier.Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K i j k l n o r₀ : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ r u z : Slot x}
    {a : Fin N} {c d : Bool}
namespace Flock

open NR15.Tier.Fold (book slots pay_slots unit unit_budget unit_slots)
def parentAt (d : Data F) (i j : ℕ) :=
  d.2.2.1 j && below d.1.1 d.1.2 j i
def originOf (d : Data F) (i : ℕ) :=
  (NR53.enumerate (parentAt d i) d.1.1.2.1).2 0
def lineage (d : Data F) := tab 0 d.1.1.2.1 (originOf d)

theorem lineage_at (p : Level.Sound N x) (q : Slot x) :
    lineage (index x) q.val = (high p q).val := by
  let t := parentAt (index x) q.val
  have a : NR53.Lists t (extentCount x) (NR53.enumerate t (extentCount x)) := enumerate_spec ..
  have b (r : Slot x) : t r.val = true ↔ root p r ∧ under p r q := by
    rw [show t r.val = ((index x).2.2.1 r.val &&
      below (book x) (levelsAt (book x)) r.val q.val) from rfl,
      Bool.and_eq_true,index_root p,below_eq p]
  obtain ⟨j,m,_⟩ := a.all _ (high p q).isLt ((b _).mpr (high_spec p q))
  obtain ⟨l,g⟩ := a.valid 0 (by omega)
  let r : Slot x := ⟨_,l⟩
  have y := (b r).mp g
  rw [lineage,tab_in _ _ (show q.val < (index x).1.1.2.1 from q.isLt)]
  exact congrArg Fin.val (high_eq y.1 y.2).symm

theorem first_cell (h : root p q) :
    lineage (index x) (cell p q 0).val = q.val := by
  rw [lineage_at p,high_eq h (current (Nat.zero_le _)).1]

abbrev ClockArgs (F : Type) := Data F × Mem ℕ × ℕ × Mem ℕ × Mem ℕ

def assign (s : ClockArgs F) (i : ℕ) :=
  if s.2.2.2.1 i = 0 then s.2.2.1 + reservation s.1.1.1.2.1 (s.1.1.2 i)
    (s.2.1 i) (s.1.2.1 i-1)
  else s.2.2.2.2 (s.2.2.2.1 i-1)
def stamps (s : ClockArgs F) := tab 0 s.1.1.1.2.1 (assign s)
def clocked (x : Cabinet F) (n : ℕ) (link old : Mem ℕ) :=
  stamps (index x,lineage (index x),n,link,old)

theorem assign_at (p : Level.Sound N x) (q : Slot x) (n : ℕ) (link old : Mem ℕ) :
    clocked x n link old q.val =
      if link q.val = 0 then n + slotNo p q else old (link q.val-1) := by
  rw [clocked,stamps,tab_in _ _ (show q.val < (index x).1.1.2.1 from q.isLt)]
  dsimp only [assign]
  rw [index_level p,index_len p,lineage_at p,Nat.add_sub_cancel]
  rfl
theorem initial_clock (p : Level.Sound N x) (q : Slot x) (u : Mem ℕ) :
    clocked x 0 (fun _ => 0) u q.val = slotNo p q := by simp [assign_at p]

variable {M : ℕ} {y : Cabinet F} {σ : Fin N → Fin M} {evt : Log} {Z : Set (Fin N)}
    (p₀ : Level.Sound N x) (p₁ : Level.Sound M y)
    (g₀ : Ordered.Growing N x 0) (m : Retained x y evt σ Z)
    (e₀ : Complete p₀) (e₁ : Complete p₁)

include g₀ m e₀ e₁ in
theorem moved_clock (z : Slot y) {t : Slot x → ℕ} {u : Mem ℕ}
    (h : ∀ q : Slot x, u q.val = t q) :
    clocked y n (create x y evt).1 u z.val = move p₀ p₁ evt σ n t z := by
  rw [assign_at p₁,move]
  split
  next g =>
    rw [dite_eq_right (show ¬ Retold p₀ p₁ evt σ z from (absent p₀ p₁ g₀ m e₀ e₁).mp g)]
  next g =>
    have w : Retold p₀ p₁ evt σ z :=
      Classical.byContradiction fun c => g ((absent p₀ p₁ g₀ m e₀ e₁).mpr c)
    rw [dite_eq_left w,(reverse p₀ p₁ g₀ m e₀ e₁).mpr w.choose_spec,Nat.add_sub_cancel,h]

variable {I : Type} {X : I → Cabinet F} {size : I → ℕ}
variable (p₀' : ∀ i, Level.Sound (size i) (X i))
include p₀'

theorem paid_lineage :
    Paid F (fun i => index (X i)) (fun i => lineage (index (X i)))
      (fun i => Level.rate (X i)) := by
  have b : Budget (fun i => Level.rate (X i)) := fun _ => Level.rate_ge _
  apply pay_slots (z:=fun i => index (X i)) (f:=fun i => originOf (index (X i)))
    p₀' (.num 0) (Fixed.var.fst.fst.snd.fst.paid _ b)
  have h : Fixed F (fun z : (Data F × ℕ) × ℕ => parentAt z.1.1 z.1.2 z.2) := by circuit
  have v : Budget (fun j : Tick (slots X) => unit (X j.1)) := fun _ => unit_budget _
  exact (Fixed.enumerate Fixed.var.fst.fst.fst.snd.fst h
    (fun j : Tick (slots X) => (index (X j.1),j.2.val)) v
    (fun j => unit_slots (p₀' j.1))).thenFixed
      (show Fixed F (fun u : Ids => u.2 0) by circuit) v

theorem paid_clocked {n : I → ℕ} {a b : I → Mem ℕ} :
    Paid F (fun i => (index (X i),n i,a i,b i))
      (fun i => clocked (X i) (n i) (a i) (b i)) (fun i => Level.rate (X i)) := by
  let x := fun i => (index (X i),n i,a i,b i)
  have p : Budget (fun i => Level.rate (X i)) := fun _ => Level.rate_ge _
  have y := Fixed.var.paid (F:=F) x p
  exact (y.fst.pair ((y.fst.seq (paid_lineage p₀')).pair y.snd)).seq
    (Fixed.var.fst.fst.fst.snd.fst.payTab (.num 0)
      (show Fixed F (fun s : ClockArgs F × ℕ => assign s.1 s.2) by circuit) _ p
      (fun i => Fold.rate_slots (p₀' i)))
end Flock
end NR15.Flag.Aux.Ridge
