import NR15.Flag.VirtualRoster
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Queue
variable {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin n)} {jv : V → Fin n} {door wt bot key : V → ℕ}
  {top : ℕ → ℕ} {time : V → ℤ} {g : V} {S : Finset V}
  {η : Archive F (Fin n)} {ν : Replace.Packet F}

variable {B : Base V n} {D : V → Act F n} {f : Fin n → Fin n}
local notation "emb" => Function.Embedding.refl (Fin n)

open Upper.Align NR15.Root.Mid NR15.Flag.Lobby NR53.Branched.Refill
variable {relation : Fin n → Fin n → Prop} {z : Shelf F} {fee : Mem ℤ}
    {χ : Fin n → Bool} {K : Form F (Fin n → F)}

open NR15.Flag.Glass NR53.Branched.UpperFile
namespace Registry
variable {a : Ids} {i₀ : ℕ}


abbrev Notes := Ids × Mem (ℕ × ℕ)

def fill (z : Shelf F) (r : ℕ) (u : Ids) (k : ℕ) (a : Mem (ℕ × ℕ)) :=
  store a (u.2 k) (search z.old r (u.2 k))

def noted (z : Shelf F) (r : ℕ) : Notes :=
  (roster z,scan (fun _ => (0,0)) (fill z r (roster z)) (roster z).1)

def q₀ (μ : Replace.Packet F) (r : ℕ) (i : Fin n) := r - allowance μ i.val
def gate (μ : Replace.Packet F) (r : ℕ) (jv : V → Fin n) (g : V) :=
  (search μ r (code jv g)).1

theorem first (μ : Replace.Packet F) (r : ℕ) (jv : V → Fin n) :
    Ledger.Columns.First (orderTag n μ) jv (gate μ r jv) := by
  intro g
  obtain ⟨a,b,c,_⟩ := find_spec μ r (code jv g)
  exact ⟨a,b,c⟩

theorem write (z : Shelf F) (r : ℕ) (i : ℕ) (e : i < (roster z).1) :
    (noted z r).2 ((roster z).2 i) = search z.old r ((roster z).2 i) := by
  have calc₀ (u : ℕ) (y : u ≤ (roster z).1) (x : i < u) :
      scan (fun _ => (0,0)) (fill z r (roster z)) u ((roster z).2 i) =
        search z.old r ((roster z).2 i) := by
    induction u with
    | zero => omega
    | succ u h =>
      rw [scan,fill]
      by_cases b : i = u
      · subst i; exact store_same _ _ _
      have w : (roster z).2 i ≠ (roster z).2 u :=
        fun v => b ((enumerate_spec (eligible z) z.width).inject i e u (by exact y) v)
      rw [store,ite_eq_right w]
      exact h (by omega) (by omega)
  exact calc₀ _ le_rfl e

theorem Valid.slot (u : Valid Γ (roster z) jv z) (g : V) (r : ℕ) :
    (noted z r).2 (code jv g) = (gate z.old r jv g,q₀ z.old r (jv g)) := by
  obtain ⟨e,h⟩ := u.listing
  obtain ⟨i,rfl⟩ := e.surjective g
  have w := write z r _ i.isLt
  rw [h i] at w
  unfold code
  rw [w]
  exact Prod.ext rfl (find_spec z.old r (code jv (e i))).2.2.2

def before (k i d j : ℕ) : Prop := d < k ∨ d = k ∧ j < i
instance (k i d j : ℕ) : Decidable (before k i d j) := by unfold before;infer_instance

def tick (a : Notes) (k i j t : ℕ) :=
  let p := a.1.2 j
  if 0 < (a.2 p).2 ∧ before k i (a.2 p).1 p then t+1 else t

def rank (a : Notes) (k i : ℕ) := scan k (tick a k i) a.1.1

theorem rank_eq (a : Notes) (k i : ℕ) :
    rank a k i = k + ∑ j ∈ range a.1.1,
      if before k i (a.2 (a.1.2 j)).1 (a.1.2 j) then
        (if (a.2 (a.1.2 j)).2 = 0 then 0 else 1) else 0 := by
  have eq (t : ℕ) : scan k (tick a k i) t = k + ∑ j ∈ range t,
      if before k i (a.2 (a.1.2 j)).1 (a.1.2 j) then
        (if (a.2 (a.1.2 j)).2 = 0 then 0 else 1) else 0 := by
    induction t with
    | zero => simp [scan]
    | succ t h =>
      rw [scan,h,sum_range_succ,← add_assoc]
      unfold tick
      dsimp
      by_cases w : before k i (a.2 (a.1.2 t)).1 (a.1.2 t)
      · by_cases m : (a.2 (a.1.2 t)).2 = 0
        · simp [w,m]
        simp [w,m,Nat.pos_of_ne_zero m]
      simp [w]
  exact eq _

theorem Valid.rank (u : Valid Γ (roster z) jv z) (r k i : ℕ) :
    Registry.rank (noted z r) k i =
    k + ∑ g with before k i (gate z.old r jv g) (code jv g), bead (q₀ z.old r) jv g := by
  obtain ⟨e,h⟩ := u.listing
  rw [rank_eq,← Fin.sum_univ_eq_sum_range,sum_filter,← Equiv.sum_comp e]
  apply congrArg (k+·)
  apply sum_congr rfl
  intro o _
  have y : (noted z r).1.2 o.val = code jv (e o) := h o
  rw [y,u.slot]
  rfl
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

