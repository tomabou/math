import NR15.Root.MdThreshold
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
  {n d N H Q b c k l a t q s u r z x y : ℕ} [NeZero n]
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


theorem paid_pieces (a : ι → Parts) (v : Budget S)
    (t : ∀ i, ((a i).2.1.1:ℝ) * ((a i).1+1:ℕ) ≤ S i) :
    Paid F a (fun i => pieces (a i).1 (a i).2.1 (a i).2.2) S := by
  let B := fun i => (a i).2.1.1
  let U := fun i => (((a i).1+1:ℕ):ℝ)
  have u : Budget U := Budget.of_nat fun _ => Nat.succ_pos _
  have x := Paid.input (F:=F) (a:=a) (T:=S)
  have y : Fixed F (fun _ : Parts => ((0,(fun _ => 0)) : Ids)) := by circuit
  refine Paid.tabulate (n:=B) v u 1 (by simpa [B,U] using t) x.snd.fst.fst (y.paid _ v) ?_
  have f : Fixed F (fun x : (Parts × ℕ) × ℕ =>
    decide (cut x.1.1.2.1 x.1.2 ≤ x.2) &&
      decide (x.2 < cut x.1.1.2.1 (x.1.2+1)) && x.1.1.2.2 x.2) := by circuit
  exact Fixed.left.fst.enumerate f (fun j : Tick B => (a j.1,j.2.val))
    (u.pull (fun j : Tick B => j.1)) (fun _ => Nat.cast_le.mpr (Nat.le_succ _))

theorem paid_groups (a : ι → Mem Ids × ℕ) (v : Budget S) (t : ∀ i, ((a i).2:ℝ) ≤ S i) :
    Paid F a (fun i => groups (a i).1 (a i).2) S := by
  have x := Paid.input (F:=F) (a:=a) (T:=S)
  have f : Fixed F (fun x : (Mem Ids × ℕ) × ℕ => held x.1.1 x.2) := by circuit
  have y := Fixed.right.enumerate f a v t
  let U := Mem Ids × Ids
  have b : Fixed F (fun _ : U => ((0,0,0) : Piece)) := by circuit
  have g : Fixed F (fun x : U × ℕ =>
    let j := x.1.2.2 x.2
    (j,(x.1.1 j).2 0,(x.1.1 j).2 ((x.1.1 j).1-1))) := by circuit
  exact y.fst.pair ((x.fst.pair y).seq (Fixed.right.fst.payTab b g _ v
    (fun i => (Nat.cast_le.mpr (Compact.built _ _).bound).trans (t i))))

theorem paid_intervals (a : ι → Parts) (v : Budget S)
    (t : ∀ i, ((a i).2.1.1:ℝ) * ((a i).1+1:ℕ) ≤ S i) :
    Paid F a (fun i => intervals (a i).1 (a i).2.1 (a i).2.2) S :=
  ((paid_pieces _ v t).pair Paid.input.snd.fst.fst).seq (paid_groups _ v
    (fun i => (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.mpr (Nat.succ_pos _))).trans (t i)))

abbrev Table (F : Type) := Splice.Strip F × Mem Bool

def compressed (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (m : Mem Bool) :=
  Hull.compact n κ (intervals κ.1 D m) p₀

theorem paid_compressed (a : ι → ℕ × Table F) (v : Budget S)
    (t : ∀ i, ((a i).2.1.2.1.1:ℝ) * ((a i).2.1.1.1+1:ℕ) ≤ S i)
    (w : ∀ i, Match.Room (a i).1 (a i).2.1.2.1.1 (S i)) :
    Paid F a (fun i => compressed (a i).1 (a i).2.1.1 (a i).2.1.2.1 (a i).2.1.2.2 (a i).2.2) S := by
  have b := Paid.input (F:=F) (a:=a) (T:=S)
  have g := b.snd.fst
  have l := (g.fst.fst.pair (g.snd.fst.pair b.snd.snd)).seq (paid_intervals _ v t)
  refine ((b.fst.pair g.fst).pair (l.pair g.snd.snd)).seq (Hull.pay_compact _ v ?_)
  intro i
  have y : (intervals (a i).2.1.1.1 (a i).2.1.2.1 (a i).2.2).1 ≤ (a i).2.1.2.1.1 :=
    (Compact.built _ _).bound
  exact ⟨(Nat.cast_le.mpr y).trans (w i).2.1,(w i).1,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr y) (Nat.cast_nonneg _)).trans (w i).2.2⟩

structure Model (n N H M : ℕ) [NeZero n] (b : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (pick : ℕ → Prop) (m : Mem Bool) : Prop where
  raw : Raw n (fun i => b i.val) κ D p₀
  chosen : Picked κ.1 D pick m
  rank : Compact.Size b n ≤ H*H
  tall : D.1 ≤ H*H
  cols : n ≤ N
  count : D.1 ≤ N
  len : κ.1 ≤ N
  active : 0 < M
  short : M ≤ H
  depth : Relaxed n κ (Bands.colors n b) D pick (M*M)

def material (n H M : ℕ) (b : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) :=
  Match.move n H M b (compressed n κ D p₀ m) e V

variable {M : ℕ} {b₀ : Mem Bool}
namespace Model
variable (z₀ : Model n N H M b₀ κ D p₀ pick m)
include z₀

theorem stage : Match.Stage n N H M b₀ (compressed n κ D p₀ m) := by
  have v := z₀.chosen.partition
  refine ⟨v.straight z₀.raw,z₀.rank,v.le.trans z₀.tall,z₀.cols,v.le.trans z₀.count,
    z₀.active,z₀.short,fun i => ?_⟩
  rcases z₀.depth with d|⟨_,d⟩
  · exact v.stack_card z₀.raw i d
  · unfold Perch.stack
    exact (card_filter_le _ _).trans (by rw [card_range]; exact v.le.trans (le_trans (Nat.le_succ _) d))

theorem moved {V : Grid F} {e : Bool} (w : Match.Lined (fun i => b₀ i.val) K V) :
    Match.Lined (fun i => b₀ i.val)
      (Repair.transport (drive e (chain (Reel.step n κ) pick κ.1)) K)
      (material n H M b₀ κ D p₀ m e V) := by
  rw [z₀.chosen.partition.compressed z₀.raw]
  exact z₀.stage.moved w
end Model


def Bounds (n N H M : ℕ) (b : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (m : Mem Bool) : Prop :=
  ∃ (_ : NeZero n) (pick : ℕ → Prop), Model n N H M b κ D p₀ pick m

namespace Bounds
omit [NeZero n]
variable (v : Bounds n N H M b₀ κ D p₀ m)
include v

theorem legal : Match.Legal n N H M b₀ (compressed n κ D p₀ m) := by
  obtain ⟨s,_,z⟩ := v
  exact ⟨s,z.stage⟩

theorem costly (δ₀ : 0 ≤ δ) :
    1 ≤ Perch.budget δ N H M ∧ (D.1:ℝ)*((κ.1+1:ℕ):ℝ) ≤ Perch.budget δ N H M ∧
    Match.Room n D.1 (Perch.budget δ N H M) := by
  have y := v.legal
  obtain ⟨s,_,z⟩ := v
  refine ⟨y.admit.large δ₀,?_,y.funded δ₀ _ z.count z.tall⟩
  have e := (NeZero.pos n).trans_le z.cols
  have g := z.active.trans_le z.short
  have j : (((κ.1+1:ℕ):ℝ)) ≤ base N := by
    simpa only [base,Nat.cast_add_one] using (Nat.cast_le (α:=ℝ)).mpr
      (Nat.add_le_add_right z.len 1)
  refine (mul_le_mul (by exact_mod_cast z.tall : (D.1:ℝ) ≤ H*H) j
    (by positivity) (by positivity)).trans ((base_total δ₀ e g 0).trans ?_)
  exact le_mul_of_one_le_left (zero_le_one.trans
    ((one_base N).trans (base_total_le δ₀ e g 0))) (Nat.one_le_cast.mpr z.active)

end Bounds

abbrev Job (F : Type) := (ℕ × ℕ × ℕ) × Mem Bool × Table F × Bool × Grid F

def order (n H M : ℕ) (b : Mem Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) : Job F :=
  ((n,H,M),b,((κ,D,p₀),m),e,V)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {M₀ n₀ h₀ N₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}

theorem paid_material (δ₀ : 0 < δ)
    (z : ∀ i, Bounds (n₀ i) (N₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i))
    (e : ι → Bool) (V : ι → Grid F) :
    Paid F (fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i)
      (e i) (V i))
      (fun i => material (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i) (e i) (V i))
      (fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)) := by
  let T := fun i => Perch.budget δ (N₀ i) (h₀ i) (M₀ i)
  let A := fun i => order (n₀ i) (h₀ i) (M₀ i) (l₀ i) (a₀ i) (f i) (p i) (m₀ i) (e i) (V i)
  have w (i) := (z i).costly δ₀.le
  have q : Budget T := fun i => (w i).1
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have c := (x.fst.fst.pair x.snd.snd.fst).seq
    (paid_compressed _ q (fun i => (w i).2.1) (fun i => (w i).2.2))
  exact (x.fst.pair (x.snd.fst.pair (c.pair x.snd.snd.snd))).seq
    (Match.paid_move δ₀ (fun i => (z i).legal) e V)

end NR15.Root.Slice
