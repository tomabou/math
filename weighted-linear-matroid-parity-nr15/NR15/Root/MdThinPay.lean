import NR15.Root.MdThinPick
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Thin
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

variable {X Y : Grid F} {j₀ : ℕ} {M : ℕ}

open NR15.Root.Tidy
variable {b₀ m₀ : Mem Bool} {L : Hull.Layers}
local notation "pick₀" => unmarked n κ μ b₀ N H a
local notation "χ₀" => fun i : Fin n => b₀ i.val
omit [NeZero n]
abbrev Board (F : Type) := Replace.Packet F × Mem Bool × Ids

theorem paid_screen (a : ι → Board F) (w : Budget S)
    (h : ∀ i, ((a i).1.1:ℝ)*((a i).2.2.1+1:ℕ) ≤ S i) :
    Paid F a (fun i => screen (a i).1 (a i).2.1 (a i).2.2) S := by
  let B := fun i => (a i).1.1
  let U := fun i => (((a i).2.2.1+1:ℕ):ℝ)
  have u : Budget U := Budget.of_nat fun _ => Nat.succ_pos _
  have y : Fixed F (fun _ : Board F => false) := by circuit
  refine Paid.tabulate (n:=B) w u 1 (by simpa [B,U] using h)
    Paid.input.fst.fst (y.paid _ w) ?_
  have f : Fixed F (fun x : (Board F × ℕ) × ℕ =>
    (x.1.1.1.2.1.2 x.1.2).2.2.2.2 (x.1.1.2.2.2 x.2)) := by circuit
  let d := fun j : Tick B => (a j.1,j.2.val)
  have v := u.pull (fun j : Tick B => j.1)
  have z := Fixed.left.snd.snd.fst.enumerate f d v
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _))
  have g : Fixed F (fun x : (Board F × ℕ) × Ids =>
      x.1.1.2.1 x.1.2 && decide (x.2.1 = 0)) := by circuit
  exact (Paid.input.pair z).thenFixed g v

def Ready (n N H a M d : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b m₀ : Mem Bool) :=
  ∃ _ : NeZero n, Maid n N H a M κ D p₀ b ∧ (enumerate m₀ n).1 ≤ d

namespace Ready
variable (u₀ : Ready n N H a M d κ D p₀ b₀ m₀)
include u₀

theorem exact : Exact n N H H M κ D p₀ b₀ := by
  obtain ⟨h,v,_⟩ := u₀
  exact ⟨h,v.toLayout⟩

theorem stack (i : Fin n) : (Perch.stack (path n N H a κ D p₀ b₀ m₀) i).card ≤ 4*a+14 := by
  obtain ⟨h,v,_⟩ := u₀
  let μ := fun i : Fin n => m₀ i.val = true
  have f := fresh (N:=N) (H:=H) (a:=a) (b₀:=b₀) (μ:=μ) v.raw (fun _ => Iff.rfl)
  exact (charged v.raw v.nearby v.pos f.partition i)

def Price (δ : ℝ) (N H a M d : ℕ) :=
  Slice.tally δ N H (2*H*M) + budget N d (H*H) (4*a+14)

theorem screenCost : (κ.1:ℝ)*((enumerate m₀ n).1+1:ℕ) ≤ budget N d (H*H) (4*a+14) := by
  obtain ⟨h,v,z⟩ := u₀
  apply le_trans _ (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ ↑(H*H)+1))
  refine mul_le_mul (Nat.cast_le.mpr v.slots) ?_ (by positivity) (by positivity)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul H H]
  exact add_le_add ((Nat.cast_le.mpr z).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr (show 1 ≤ 4*a+14 by omega)))) (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr v.highPos) (Nat.one_le_cast.mpr v.highPos))

theorem pathCost :
    budget n d (path n N H a κ D p₀ b₀ m₀).1 (4*a+14) ≤ budget N d (H*H) (4*a+14) := by
  obtain ⟨h,v,_⟩ := u₀
  have b := (Thin.length n N H a κ D p₀ b₀ m₀).trans v.runs
  unfold budget
  gcongr
  exact v.cols

end Ready
variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ M₀ d₀ : ι → ℕ} {l₀ g : ι → Mem Bool}

theorem paid_trace (δ : ℝ)
    (v : ∀ i, Ready (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (d₀ i) (a₀ i)
      (f i) (p i) (l₀ i) (g i))
    (V : ι → Grid F) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),g i,d₀ i)) (fun i => trace (n₀ i) (N₀ i) (H₀ i) (k₀ i) (d₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (g i) (V i)) (fun i => Ready.Price δ (N₀ i) (H₀ i) (k₀ i) (M₀ i) (d₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (k₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),g i,d₀ i)
  let T := fun i => Ready.Price δ (N₀ i) (H₀ i) (k₀ i) (M₀ i) (d₀ i)
  let U := fun i => Slice.tally δ (N₀ i) (H₀ i) (2*H₀ i*M₀ i)
  have z (i) := (v i).exact.estimate δ 0
  have y : Budget U := fun i => (z i).high.one
  have h (i) : U i ≤ T i := le_add_of_nonneg_right (by unfold budget; positivity)
  have c (i) : budget (N₀ i) (d₀ i) (H₀ i*H₀ i) (4*k₀ i+14) ≤ T i :=
    le_add_of_nonneg_left (zero_le_one.trans (y i))
  have k : Budget T := fun i => (y i).trans (h i)
  have b := fun i => (z i).high.base_time.trans (h i)
  have col (i) := (base_nat (z i).cols).trans (b i)
  have q (i) : ((f i).1:ℝ)*rate (N₀ i) ≤ T i := (v i).exact.funds.trans (h i)
  have m (i) {j : ℕ} (s : j ≤ N₀ i) :
      ((f i).1:ℝ)*((j+1:ℕ):ℝ) ≤ T i := by
    apply le_trans _ (q i)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans (one_base _))
      (Nat.one_le_cast.mpr (logFactor_pos _)))
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.cast_le.mpr s) _
  have put (i) : Match.Room (n₀ i) (f i).1 (T i) := by
    have g := m i (z i).cols
    refine ⟨col i,?_,?_⟩
    · exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr
        (Nat.succ_pos _))).trans g
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _))
      (Nat.cast_nonneg _)).trans g
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have p₁ := x.fst.seq (paid_mask (k₀:=k₀) (fun i => (v i).exact) V b q)
  have g₁ : Fixed F (fun x : (ℕ × Mem Bool) × ℕ => x.1.2 x.2) := by circuit
  have w := x.fst.fst.fst.fst
  have field := x.fst.fst.snd.snd
  have p₂ := (w.pair x.snd.fst).seq (Fixed.left.enumerate g₁ _ k col)
  have p₃ := (field.fst.pair (p₁.pair p₂)).seq
    (paid_screen _ k (fun i => (v i).screenCost.trans (c i)))
  have p₄ := (w.pair (field.pair p₃)).seq
    (paid_compressed _ k (fun i => m i (z i).length) put)
  have p₅ := ((w.pair x.snd.snd).pair p₄).pair x.fst.snd
  exact p₅.seq ((paid_apply _ (fun i => 4*k₀ i+14) (fun i => (v i).stack)).mono
    (fun i => (v i).pathCost.trans (c i)))

end NR15.Root.Thin
