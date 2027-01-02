import NR15.Flag.TransferArms
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


namespace Recycling
open Ramp.Rack
abbrev Job (F : Type) := (Ridge.Data F × Borders × Mem ℕ) × ListAt
abbrev Item (F : Type) := Job F × ℕ
def amount (v : Job F) := v.1.1.1.1.2.1
def check (u : Item F) := u.1.1.1.2.2.1 u.2 && decide (0 < u.1.1.2.1.2 u.2)
def key (u : Item F) := u.1.1.2.2 (u.1.1.2.1.1 (u.1.1.1.2.2.2 u.2 0)-1)
def source (u : Item F) := if check u then atIds u.1.2 (key u) else Flock.blank
def next (u : Item F) := if check u then Mix.union (source u) (source u) else Flock.blank
def fill (x : Job F) : ListAt :=
  (Torch.table amount (fun _ => Flock.blank.1) (fun u => (next u).1) x,
   Torch.table amount (fun _ => Flock.blank.2) (fun u => (next u).2) x)
def debit (u : Item F) := max (source u).1.1 (source u).2.1
def total (v : Job F) := ∑ i ∈ range (amount v), (debit (v,i)+1)
def call (x₂ x : Cabinet F) (evt : Log) (M : ListAt) : Job F :=
  ((index x,create x₂ x evt,Flock.lineage (index x₂)),M)

theorem next_eq (x : Job F) (h : i < amount x) :
    atIds (fill x) i = next (x,i) := by
  rw [atIds,fill]
  simp only [Torch.table,tab_in _ _ h]

theorem quick : Quick F debit (next (F:=F)) := by
  have b := Quick.unit (debit (F:=F))
  have t := (show Fixed F (source (F:=F)) by circuit).paid id b
  have w (i : Item F) (c : Bool) :
      ((Mix.get (source i) c).1:ℝ) ≤ (debit i:ℝ)+1 := by
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    apply Nat.cast_le.mpr
    cases c
    · exact le_max_left ..
    exact le_max_right ..
  have y := (t.pair t).seq (Mix.union_paid b w w)
  exact (Paid.input.pair y).thenFixed (show Fixed F
    (fun u : Item F × Mix.Shelf => if check u.1 then u.2 else Flock.blank) by circuit) b

theorem paid {I : Type} {u : I → Job F} {T : I → ℝ}
    (b : Budget T) (w : ∀ i, (total (u i):ℝ) ≤ T i) : Paid F u (fill ∘ u) T := by
  have a : Fixed F (amount (F:=F)) := by circuit
  exact (Torch.paid_table a (show Fixed F (fun _ : Job F => Flock.blank.1) by circuit)
    (show Quick F debit (fun u : Item F => (next u).1) from Paid.fst quick) b w).pair
    (Torch.paid_table a (show Fixed F (fun _ : Job F => Flock.blank.2) by circuit)
      (show Quick F debit (fun u : Item F => (next u).2) from Paid.snd quick) b w)

end Recycling

namespace Change
open Recycling Ramp.Rack

variable (g : Change e₂ e evt hits α π) (c₂ : Complete e₂.p) (c₁ : Complete e.p)
    (D : Ledger e₂ v₂) (j₀ : e₂.J ≤ e.J)
    (u₀ : (D.keep g.old_cache).describes 0 M)
include g c₂ c₁

theorem check (q : Slot x) :
    Recycling.check (call x₂ x evt M,q.val) = true ↔ root e.p q ∧ 0 < priorB e₂ e evt α q := by
  change ((index x).2.2.1 q.val && decide (0 < (create x₂ x evt).2 q.val)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,index_root e.p,created e₂.p e.p e₂.env.inc g.kept c₂ c₁]
  rfl

theorem key (r₀ : root e₂.p q₂) (p₀ : Ridge.paired e₂.p e.p evt α q₂ q) :
    Recycling.key (call x₂ x evt M,q.val) = q₂.val := by
  change Flock.lineage (index x₂) ((create x₂ x evt).1 ((index x).2.2.2 q.val 0) - 1) = _
  rw [Ridge.read (Nat.zero_le (pos e.p q)),
    (Ridge.reverse e₂.p e.p e₂.env.inc g.kept c₂ c₁).mpr p₀,Nat.add_sub_cancel,Flock.first_cell r₀]

include u₀
include j₀ in
theorem moved :
    (g.retain D).describes 0 (fill (call x₂ x evt M)) := by
  constructor
  · intro q r
    have h : q.val < amount (call x₂ x evt M) := q.isLt
    rw [next_eq _ h,Recycling.next,Contour.present,Flock.lineUp,
      ite_eq_right (Nat.not_lt_zero _)]
    by_cases k : 0 < priorB e₂ e evt α q
    · have b := (g.check (M:=M) c₂ c₁ q).mpr ⟨r,k⟩
      obtain ⟨z,z₁,p⟩ := g.before k
      rw [ite_eq_left b,Recycling.source,ite_eq_left b,g.key c₂ c₁ z₁ p]
      have y := u₀.branch z z₁
      rw [Contour.present,Flock.lineUp,ite_eq_right (Nat.not_lt_zero _)] at y
      exact g.relocated z₁ r p D j₀ y
    have b := mt (g.check (M:=M) c₂ c₁ q).mp (fun s => k s.2)
    rw [ite_eq_right b,(g.vacant D r (Nat.eq_zero_of_not_pos k)).2]
    exact Flock.empty .. 
  intro q r
  have h : q.val < amount (call x₂ x evt M) := q.isLt
  rw [next_eq _ h,Recycling.next,ite_eq_right (mt (g.check (M:=M) c₂ c₁ q).mp (fun s => r s.1))]
end Change
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Change
open Recycling Ramp.Rack
variable (g : Change e₂ e evt hits α π) (c₂ : Complete e₂.p) (c₁ : Complete e.p)
    (D : Ledger e₂ v₂)
    (u₀ : (D.keep g.old_cache).describes 0 M)
include g c₂ c₁ u₀

theorem debit (q : Slot x) :
    Recycling.debit (call x₂ x evt M,q.val) ≤ (18*e₂.J+2)*e₂.K := by
  unfold Recycling.debit Recycling.source
  split
  next h =>
    obtain ⟨z,z₁,p⟩ := g.before (((g.check c₂ c₁ q).mp h).2)
    rw [g.key c₂ c₁ z₁ p]
    have m (c) : (Mix.get (atIds M z.val) c).1 ≤ (18*e₂.J+2)*e₂.K :=
      ((u₀.branch z z₁).length c).trans
        (Nat.mul_le_mul_left _ ((card_le_univ _).trans ((Fintype.card_fin N₂).le.trans e₂.fit.dim)))
    exact max_le (m false) (m true)
  exact Nat.zero_le _

theorem work :
    total (call x₂ x evt M) ≤ 7*e.R*((18*e₂.J+2)*e₂.K+1) := by
  unfold total
  change ∑ i ∈ range (extentCount x), _ ≤ _
  refine (sum_le_sum (g:=fun _ => (18*e₂.J+2)*e₂.K+1) ?_).trans ?_
  · intro i h
    exact Nat.succ_le_succ (g.debit c₂ c₁ D u₀ (⟨i,mem_range.mp h⟩))
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ e.fit.slots
end Change
end NR15.Flag.Aux.Vessel.Win
