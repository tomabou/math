import NR15.Root.MdSortTime
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


variable {p : Index} {χ : Fin n → Bool} {V : Grid F} {e : Bool}

structure Stage (n N H M : ℕ) [NeZero n] (m : Mem Bool) (κ : Replace.Packet F) : Prop where
  laws : Straight n (fun i => m i.val) κ
  rows : Compact.Size m n ≤ H*H
  tall : κ.1 ≤ H*H
  cols : n ≤ N
  count : κ.1 ≤ N
  active : 0 < M
  short : M ≤ H
  depth : ∀ i : Fin n, (Perch.stack κ i).card ≤ M*M

def Legal (n N H M : ℕ) (m : Mem Bool) (κ : Replace.Packet F) : Prop :=
  ∃ _ : NeZero n, Stage n N H M m κ

def send (n H M : ℕ) (p : Index) (κ : Replace.Packet F) (e : Bool) (V : Grid F) :=
  unspool n p (Perch.evaluate n (count p.1) H M (convert n p κ) e (spool n p V))

def move (n H M : ℕ) (m : Mem Bool) (κ : Replace.Packet F) (e : Bool) (V : Grid F) :=
  send n H M (index n m) κ e V

namespace Stage
variable (h : Stage n N H M m κ)
include h

theorem ordered : Perch.Tree n (Compact.count (index n m).1) N H M (convert n (index n m) κ) := by
  have z := sorted n m
  refine ⟨z.sound h.laws (fun _ => rfl),⟨h.active.trans_le h.short,z.dark.bound,
    z.dark.size.trans_le h.rows,h.tall,h.cols,h.count⟩,h.active,h.short,?_⟩
  intro i
  rw [z.stack_eq i]
  exact h.depth _

theorem moved (v : Lined (fun i => m i.val) K V) :
    Lined (fun i => m i.val) (Repair.transport (drive e (Spur.series
      (Reel.step n κ) κ.1)) K) (move n H M m κ e V) := by
  have z := sorted n m
  have w := h.ordered.sent (e:=e) (z.spooled (fun _ => rfl) v)
  rw [z.move_eq h.laws] at w
  exact z.unspooled (fun _ => rfl) w

end Stage

namespace Legal
omit [NeZero n]
variable (h : Legal n N H M m κ)
include h

theorem admit :
    Perch.Admits n (Compact.count (index n m).1) N H M (convert n (index n m) κ) := by
  obtain ⟨s,w⟩ := h
  exact ⟨s,w.ordered⟩

theorem positive : 0 < n := by
  obtain ⟨s,_⟩ := h
  exact NeZero.pos n

theorem funded (a : 0 ≤ δ) (q : ℕ) (x : q ≤ N) (b : q ≤ H*H) :
    Room n q (Perch.budget δ N H M) := by
  obtain ⟨s,w⟩ := h
  have y := NeZero.pos n
  have t := base_total a (y.trans_le w.cols) (w.active.trans_le w.short) 0
  have u := t.trans (le_mul_of_one_le_left (zero_le_one.trans
    ((one_base N).trans (base_total_le a (y.trans_le w.cols)
      (w.active.trans_le w.short) 0))) (Nat.one_le_cast.mpr w.active))
  have j : (H:ℝ)*H ≥ 1 := by
    exact_mod_cast (show 1 ≤ H*H from Nat.mul_pos (w.active.trans_le w.short) (w.active.trans_le w.short))
  have g := (le_mul_of_one_le_left (zero_le_one.trans (one_base N)) j).trans u
  exact ⟨(base_nat w.cols).trans g,(base_nat x).trans g,
    (mul_le_mul (by exact_mod_cast b) (base_nat w.cols) (by positivity) (by positivity)).trans u⟩

theorem sheets (a : 0 ≤ δ) : Room n κ.1 (Perch.budget δ N H M) := by
  obtain ⟨s,v⟩ := h
  exact funded ⟨s,v⟩ a _ v.count v.tall

theorem grid (a : 0 ≤ δ) : Room n (Compact.count (index n m).1) (Perch.budget δ N H M) := by
  obtain ⟨s,v⟩ := h.admit
  exact h.funded a _ (v.rows.trans v.cols) v.rank

end Legal

abbrev Order (F : Type) := (ℕ × ℕ × ℕ) × Mem Bool × Replace.Packet F × Bool × Grid F

def order (n H M : ℕ) (m : Mem Bool) (κ : Replace.Packet F) (e : Bool) (V : Grid F) :
    Order F := ((n,H,M),m,κ,e,V)

variable {a₀ : ι → Replace.Packet F}
  {M₀ n₀ h₀ N₀ : ι → ℕ} {l₀ : ι → Mem Bool}

theorem paid_move (δ₀ : 0 < δ)
    (z : ∀ i, Legal (n₀ i) (N₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i))
    (e : ι → Bool) (V : ι → Grid F) :
    Paid F (fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (e i) (V i))
      (fun i => move (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (e i) (V i))
      (fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)) := by
  let T := fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)
  let A := fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (e i) (V i)
  have b : Budget T := fun i => (z i).admit.large δ₀.le
  have r := Paid.input (F:=F) (a:=A) (T:=T)
  have y := (r.fst.fst.pair r.snd.fst).seq
    (pay_index _ b (fun i => ((z i).grid δ₀.le).1))
  have g := (r.fst.fst.pair (y.pair r.snd.snd.fst)).seq (pay_convert _ b
    (fun i => (z i).positive) (fun i => (z i).sheets δ₀.le))
  have v := (r.fst.fst.pair (y.pair r.snd.snd.snd.snd)).seq
    (pay_spool _ b (fun i => (z i).grid δ₀.le))
  have t := (((r.fst.fst.pair y.fst.fst.fst.fst).pair r.fst.snd.fst).pair
    ((g.pair r.fst.snd.snd).pair (r.snd.snd.snd.fst.pair v))).seq
    (Perch.paid δ₀ (fun i => (z i).admit) e _)
  exact (r.fst.fst.pair (y.pair t)).seq (pay_unspool _ b (fun i => (z i).grid δ₀.le))

end NR15.Root.Match
