import NR53.UncutLocalBack
import NR53.GuardPaid
import NR53.UncutRecorded
import NR53.VisitLength

/-! One autonomous stop, including the observation for the next stop. The execution takes only the public console value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical

section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}
namespace Legal
variable {L : Legal J A₃ p₁ g₃ δ j₃ T}
variable (h : Legal J A₃ p₁ g₃ δ j₃ T)

include h

theorem next_input :
    Paid F (ready A₃ p₁ g₃ j₃) (fun i => (A₃ i).stepArg p₁ g₃ (j₃ i)) T := by
  have q := console_base A₃ p₁ g₃ j₃ T
  have f := (h.metadata.pair h.next_desk.snd).seq
    (read_dock h.funds (fun i => h.state_len i (j₃ i+1)))
  have o := q.fst.snd.snd.fst
  have p := h.desk_input.pair (f.pair (h.head_input.pair h.next_row.snd.fst))
  have a := p.pair (o.fst.pair (o.snd.pair h.next_row.snd.snd.snd))
  exact ((a.pair q.snd.snd.snd.snd.snd.snd).pair q.fst.fst.snd).pair q.fst.fst.fst

theorem next_pocket :
    Paid F (ready A₃ p₁ g₃ j₃) (fun i => (A₃ i).stored p₁ g₃ (j₃ i+1)) T := by
  have m (i : I) := next_direct (a₃:=A₃ i) (p₁:=p₁) (i₀:=j₃ i) h.direct
  exact (h.next_input.seq (available g₃.step (fun i =>
    (Nat.cast_le.mpr (m i).2).trans (h.prices i).reading))).congr (fun i => (m i).1)

theorem step :
    Paid F (ready A₃ p₁ g₃ j₃) (ready A₃ p₁ g₃ (fun i => j₃ i+1)) T := by
  have q := console_base A₃ p₁ g₃ j₃ T
  have t := q.snd.fst.thenFixed (Fixed.var.inc (.num 1)) h.funds
  have b := h.block.fst.congr fun i => update_cache (A₃ i) (j₃ i)
  exact q.fst.pair (t.pair (h.metadata.pair (b.pair
    (h.next_desk.pair (h.next_row.pair h.next_pocket)))))

end Legal
end Track
end Timeline
end Uncut
end

/-! A residual cost invariant for the loop which tests the remaining dual time. Only this test and the local step are executed. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}
variable {a₀ : Batch R z P} {i₀ i₁ : ℕ} {q q' : Command F} {g : Mem Bool}
variable {K₀ N₀ T₀ s₀ : ℕ}
open Alarm.Pilot (fetch message)
variable {δ : ℝ}
namespace Timeline
open Alarm
variable {p₁ : Alarm.Relay.Scan F} {c₀ : ℕ}

namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

def balance (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : Device F) (δ : ℝ) (i : ℕ) : ℝ :=
  1 + ∑ k ∈ Finset.range (a.stops-i), a.charge J p g δ (i+k)

def debit (a : Track F) (J : Issuer F) (p : Relay.Scan F) (g : Device F) (δ : ℝ) (i : ℕ) : ℝ :=
  if i < a.stops then a.charge J p g δ i else 1

theorem debit_one : 1 ≤ a₃.debit J p₁ g₃ δ i₀ := by
  unfold debit
  split
  · exact (funded ‹_›).one
  · exact le_rfl

theorem balance_one : 1 ≤ a₃.balance J p₁ g₃ δ i₀ := by
  refine le_add_of_nonneg_right (sum_nonneg ?_)
  intro j v
  have r := mem_range.mp v
  exact zero_le_one.trans (funded (show i₀+j < a₃.stops by omega)).one

theorem balance_step (s : i₀ < a₃.stops) :
    a₃.debit J p₁ g₃ δ i₀ + a₃.balance J p₁ g₃ δ (i₀+1) =
    a₃.balance J p₁ g₃ δ i₀ := by
  rw [balance,balance,show a₃.stops - i₀ = a₃.stops-(i₀+1)+1 by omega,
    sum_range_succ',debit,ite_eq_left s]
  simp only [Nat.add_zero,show ∀ k, i₀+1+k = i₀+(k+1) by intro k;omega]
  ring

theorem can_pay : a₃.debit J p₁ g₃ δ i₀ ≤ a₃.balance J p₁ g₃ δ i₀ := by
  by_cases r : i₀ < a₃.stops
  · rw [← balance_step r]
    exact le_add_of_nonneg_right (zero_le_one.trans balance_one)
  · rw [debit,ite_eq_right r];exact balance_one

def on (q : Console F) := decide (0 < leftTime q.2.2.1)

theorem on_fixed : Fixed F (on (F:=F)) := by
  have q := Fixed.var (F:=F) (X:=Console F)
  exact (Fixed.num 0).lt q.snd.snd.fst.fst.fst.snd.snd.fst

end Track

/-! A requested cut is an external loop limit. Its actual length is uniquely determined by the executed clock tests. -/
def ClosedAt (a : Track F) (c : ℕ) :=
  a.stops ≤ c ∧ (a.stops < c → leftTime (hopBack^[a.stops] a.start) = 0)

/-! An extra scalar comparison guards every stop. A failed run may be discarded once the requested number of stops has been performed. -/
namespace Track
variable {a₃ : Track F}
variable {g₃ : Device F}
variable {I : Type*} {A₃ : I → Track F} {j₃ k₃ : I → ℕ} {q₃ : I → Tape F} {T : I → ℝ}

def under (s : Console F × ℕ) := if s.1.2.1 < s.2 then on s.1 else false

theorem fixed_under : Fixed F (under (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Console F × ℕ)
  exact Fixed.by_test (a.fst.snd.fst.lt a.snd) (a.fst.seq on_fixed) (.bit false)

theorem under_iff {c : ℕ} (x : Recorded J a₃) (q : ClosedAt a₃ c) (l : i₀ ≤ a₃.stops) :
    under (a₃.console p₁ g₃ i₀,c) = true ↔ i₀ < a₃.stops := by
  change (if i₀ < c then decide (0 < leftTime (hopBack^[i₀] a₃.start)) else false) = true ↔ _
  by_cases p : i₀ < a₃.stops
  · rw [ite_eq_left (p.trans_le q.1),decide_eq_true (positive_steps x.script _ p)]
    exact iff_of_true rfl p
  obtain rfl : i₀ = a₃.stops := by omega
  split
  next h => simp [q.2 h]
  simp

theorem execute_capped (v : ∀ i, Recorded J (A₃ i)) (c : I → ℕ)
    (q : ∀ i, ClosedAt (A₃ i) (c i)) (d : 0 < δ)
    (e : Relay.Performs p₁ c₀) (h : Direct g₃) :
    Paid F (fun i => ((A₃ i).console p₁ g₃ 0,c i))
      (fun i => (A₃ i).console p₁ g₃ (A₃ i).stops)
      (fun i => (A₃ i).balance J p₁ g₃ δ 0) := by
  let S := Σ i, Fin ((A₃ i).stops+1)
  let a := fun s : S => A₃ s.1
  let j := fun s : S => s.2.val
  let r := fun s : S => (a s).stops - j s
  let X := fun s : S => ((a s).console p₁ g₃ (j s),c s.1)
  let Y := fun s : S => ((a s).console p₁ g₃ (a s).stops,c s.1)
  let T := fun s : S => (a s).balance J p₁ g₃ δ (j s)
  let U := fun s : S => (a s).debit J p₁ g₃ δ (j s)
  let Z := {s : S // under (X s) = true}
  have ok (s : S) : under (X s) = true ↔ j s < (a s).stops :=
    under_iff (v s.1) (q s.1) (Nat.le_of_lt_succ s.2.isLt)
  have l (s : Z) := (ok s.val).mp s.property
  let next := fun s : Z => (⟨s.val.1,⟨j s.val+1,Nat.succ_lt_succ (l s)⟩⟩ : S)
  have legal : Legal J (fun s : Z => a s.val) p₁ g₃ δ (fun s => j s.val) (fun s => U s.val) := by
    refine ⟨fun s => v s.val.1,l,?_,d,⟨_,e⟩,h⟩
    intro s
    dsimp only [U,debit]
    rw [ite_eq_left (l s)]
    exact funded (l s)
  have b : Budget U := fun _ => debit_one
  have z (s : S) (w : under (X s) = false) : Y s = X s := by
    have m : ¬j s < (a s).stops := fun t => by rw [(ok s).mpr t] at w;contradiction
    have q : j s ≤ (a s).stops := Nat.le_of_lt_succ s.2.isLt
    exact Prod.ext (congrArg ((a s).console p₁ g₃) (le_antisymm (le_of_not_gt m) q)) rfl
  have k (s : Z) : r (next s) < r s.val ∧ Y s.val = Y (next s) ∧
      U s.val + T (next s) ≤ T s.val := by
    refine ⟨?_,rfl,(balance_step (l s)).le⟩
    change (a s.val).stops - (j s.val+1) < (a s.val).stops - j s.val
    have := l s
    omega
  have w := Paid.input (F:=F) (a:=fun s : Z => X s.val) (T:=fun s => U s.val)
  have t := Paid.guarded r next b (T:=T) (fun _ => can_pay) z k (fixed_under.paid X b)
    ((w.fst.seq legal.step).pair w.snd)
  let init : I → S := fun i => ⟨i,⟨0,Nat.succ_pos _⟩⟩
  have p := t.pull fun i =>
    ⟨init i,c i,by simpa only [r,a,init,j,tsub_zero] using (q i).1⟩
  have f := Fixed.var (F:=F) (X:=Console F × ℕ)
  exact (((f.pair f.snd).paid _ (fun _ => balance_one)).seq p).fst

end Track

end Timeline
end Uncut
end

end NR53.Phys
