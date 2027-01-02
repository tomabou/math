import NR15.Root.MdSightline
import NR15.Root.MdWatch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L


variable {b₀ : Mem Bool} {R : Grid F}

def process (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (b m : Mem Bool) (R : Grid F) :=
  scheduled (levelData n κ p₀ (intervals κ.1 D m) b m) (blank R)

structure Survey (κ : Replace.Packet F) (pick : ℕ → Prop) (K : Matrix (Fin n) (Fin n) F)
    (χ : Fin n → Bool) (U : Frame F) : Prop where
  found : ∀ i j t, χ i = true → Meeting κ pick i j t →
    U.2.2 i.val j.val = true ∧ U.2.1 i.val j.val = through κ pick K t i j
  absent : ∀ i j, χ i = true → ¬ Shared κ pick i j → U.2.2 i.val j.val = false

theorem surveyed (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
    (g : ∀ t < κ.1, m t = true ↔ pick t)
    (c : ∀ i : Fin n, b₀ i.val = χ i)
    (a : Alt K) (b : Match.Lined χ K R) :
    Survey κ pick K χ (scheduled (levelData n κ p₀ L b₀ m) (blank R)) := by
  let x := levelData n κ p₀ L b₀ m
  let V := scan (blank R) x.next
  have e (k) (w : k ≤ L.1) : Complete κ pick K χ L k (V k) := by
    induction k with
    | zero => exact opening b a
    | succ k ih => exact (ih (Nat.le_of_succ_le w)).progress z₀ h g c w
  constructor
  · intro i j t r v
    apply (e _ le_rfl).stored i j t r v
    obtain ⟨k,w,_,p⟩ := z₀.covers h v.bound v.chosen
    have y : L.1 ≠ 0 := by omega
    rw [runAt,ite_eq_right y]
    rcases (Nat.le_sub_one_of_lt w).eq_or_lt with d|d
    · rw [d] at p;omega
    exact Nat.lt_succ_of_le (p.trans ((z₀.ordered h d (by omega)).le.trans
      (z₀.nonempty _ (by omega))))
  intro i j r v
  suffices y : ∀ k ≤ L.1, (V k).2.2 i.val j.val = false from y _ le_rfl
  intro k w
  induction k with
  | zero => rfl
  | succ k ih =>
    have u := ih (Nat.le_of_succ_le w)
    have y : together (window κ p₀ L k) i.val j.val = false := by
      refine Bool.eq_false_iff.mpr fun t => ?_
      obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp t
      exact v ⟨_,z₀.bound h w,(z₀.last w).2.2,a,b⟩
    change (peek (proceed n κ p₀ L b₀ m k (V k)) i.val j.val).2.2 = false
    rw [proceeded,mixed]
    split <;> simp [peek,writeCell,u,y]

theorem survey (h : Raw n χ κ D p₀)
    (g : Picked κ.1 D pick m) (c : ∀ i : Fin n, b₀ i.val = χ i)
    (a : Alt K) (b : Match.Lined χ K R) :
    Survey κ pick K χ (process n κ D p₀ b₀ m R) :=
  surveyed g.partition h g.reads c a b

def Safe (n N : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (b m : Mem Bool) :=
  ∃ (_ : NeZero n) (pick : ℕ → Prop), Raw n (fun i => b i.val) κ D p₀ ∧ Picked κ.1 D pick m ∧
    n ≤ N ∧ κ.1 ≤ N ∧ Small n N κ b pick

namespace Safe
omit [NeZero n]
variable (u₀ : Safe n N κ D p₀ b₀ m)
include u₀

theorem within : Within (levelData n κ p₀ (intervals κ.1 D m) b₀ m) N := by
  obtain ⟨s,_,h,g,a,b,x⟩ := u₀
  exact g.partition.within h g.reads a b x

theorem le : (intervals κ.1 D m).1 ≤ D.1 := by
  obtain ⟨s,_,h,g,_⟩ := u₀
  exact g.partition.le

end Safe

abbrev Recipe (F : Type) := (ℕ × Table F) × Mem Bool × Grid F

def surveyCode (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (b m : Mem Bool) (R : Grid F) : Recipe F :=
  ((n,(κ,D,p₀),m),b,R)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}

theorem paid_process (z : ∀ i, Safe (n₀ i) (N₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i))
    (V : ι → Grid F) (b : Budget S)
    (r : ∀ i, ((f i).1:ℝ) * ((N₀ i+1:ℕ):ℝ) ≤ S i) :
    Paid F (fun i => surveyCode (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i) (V i))
      (fun i => process (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i) (V i)) S := by
  let A := fun i => surveyCode (n₀ i) (a₀ i) (f i) (p i) (l₀ i) (m₀ i) (V i)
  have x := Paid.input (F:=F) (a:=A) (T:=S)
  have g := x.fst.snd.fst
  have k := x.fst.snd.snd
  have v := (g.fst.fst.pair (g.snd.fst.pair k)).seq (paid_intervals _ b
    (fun i => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.add_le_add_right (z i).within.count 1)) (Nat.cast_nonneg _)).trans (r i)))
  have h := ((x.fst.fst.pair g.fst).pair (g.snd.snd.pair v)).pair (x.snd.fst.pair k)
  have y : Fixed F (fun x : Grid F => blank x) := by circuit
  exact (h.pair (x.snd.snd.thenFixed y b)).seq (paid_scheduled _ N₀ b
    (fun i => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (z i).le)
      (Nat.cast_nonneg _)).trans (r i)) (fun i => (z i).within))

end NR15.Root.Slice
