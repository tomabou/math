import GMP.Panels.Shell

/-!
# Equal populations at each wired level

At every valid depth each rectangle contributes two indices per committed
choice. The number of released singletons and the legal range of shell
steps therefore need not be stipulated by a decoder.
-/

namespace GMP.Panels

open Matrix Sum UMP.Shell.Chain

namespace Program

theorem packet_width (n : ℕ) (ds : List ℕ) (a : Matrices n ds) (ps : List (Pick n ds))
    (j : ℕ) (hj : j < ds.length) :
    (∑ i : (packet n ds a ps).Index, if (packet n ds a ps).grade i = j then 1 else 0) =
      2*ps.length := by
  induction ds generalizing n with
  | nil => simp at hj
  | cons r ds ih =>
    change j < ds.length + 1 at hj
    let P := packet r ds a.2 (ps.map Prod.snd)
    have hd : P.depth = ds.length := packet_depth _ _ _ _
    change (∑ i : Minor.Sites (ps.map firstBlock) ⊕ P.Index,
      if Sum.elim (fun _ => P.depth) P.grade i = j then 1 else 0) = _
    rw [Fintype.sum_sum_type]
    by_cases top : ds.length = j
    · have low (i : P.Index) : P.grade i ≠ j := by
        have := P.low i
        omega
      simp [hd,top,low,Minor.Sites,Nat.mul_comm]
    · have prev : (∑ i : P.Index, if P.grade i = j then 1 else 0) = 2*ps.length := by
        have r := ih r a.2 (ps.map Prod.snd) (by omega)
        erw [List.length_map Prod.snd] at r
        exact r
      simp [hd,top,prev]

end Program

namespace Packet.Wiring

variable {X : Type} {P : Packet} {k : ℕ} {L : X → ℕ} {M : Matrix X X Bit}
    (w : P.Wiring k L M)
include w

theorem bound (x : X) : L x ≤ 2*k+1 := by
  obtain ⟨i,rfl⟩ := w.place.surjective x
  cases i with
  | inl i =>
    rw [w.left]
    have := P.low i
    have := w.depth
    omega
  | inr i =>
    have := w.right i
    omega

theorem right_high (j : P.Index) : k < L (w.place (.inr j)) := by
  have := P.low j
  have := w.depth
  have := w.right j
  omega

theorem count_low [Fintype X] (j : ℕ) (hj : j ≤ k) :
    (∑ x : X, if L x = j then 1 else 0) =
      ∑ i : P.Index, if P.grade i = j then 1 else 0 := by
  rw [← Equiv.sum_comp w.place,Fintype.sum_sum_type]
  have hi (i : P.Index) := (hj.trans_lt (w.right_high i)).ne'
  simp [hi,w.left]

end Packet.Wiring

namespace Shell

open UMP UMP.Augment UMP.HI UMP.HI.Face.Stair Program
open scoped symmDiff

variable {I E : Type} [DecidableEq I] [Fintype I] {r m k n : ℕ}
  {h : I → ℕ} {start : I → ℕ} {D : Finset (Fin r)} {w : Display h E}
  {B : Face.Stair.Table I E Bit r} {g : Fin m → I} {x : I → Selection m → E}
  {Q : Selection m} {ds : List ℕ} {a : Matrices n ds} {ps : List (Pick n ds)}
  {P : Packet}

omit [Fintype I] in
theorem fits (wire : P.Wiring k (levels start (2*k+1) h D) (selected B D w))
    (j : Slots h) : start j.1 + j.2.val < 2*k+1 :=
  wire.bound (inr (inl j))

theorem released (wire : (packet n ds a ps).Wiring k
    (levels start (2*k+1) h D) (selected B D w)) : D.card = 2*ps.length := by
  have hd := wire.depth
  rw [packet_depth] at hd
  have e := (wire.count_low 0 (Nat.zero_le _)).trans
    (packet_width n ds a ps 0 (by omega))
  have left (j : Slots h) : levels start (2*k+1) h D (inl j) ≠ 0 := by
    change 2*k+1 - (start j.1 + j.2.val) ≠ 0
    have := fits wire j
    omega
  have right (j : Slots h) : levels start (2*k+1) h D (inr (inl j)) ≠ 0 :=
    Nat.succ_ne_zero _
  have single (s : ↥D) : levels start (2*k+1) h D (inr (inr s)) = 0 := rfl
  simpa only [Frame,V,Fintype.sum_sum_type,left,right,single,ite_false,ite_true,
    Finset.sum_const_zero,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    smul_eq_mul,mul_one] using e

open GMP.Certificate

/-- A complete check from a wired set of actual slots. The release count,
the range of occupied steps and the input-pair distance are all derived. -/
theorem decode {A : PairMatrix Bit r m} {s : Selection m} {Z W : Finset (Fin r)}
    {hZ : Completed A s Z} [AddCommGroup E] [Module Bit E]
    (contract : Contracts B g x hZ k) (law : Law B)
    (tight : Complementary (2*k+1) (Layout.stage start (2*k+1)) B)
    (sub : W ⊆ Z) (eq : size g Q = h) (last : Terminal g x Q w)
    (wire : (packet n ds a ps).Wiring k (levels start (2*k+1) h (Z \ W))
      (selected B (Z \ W) w)) (regular : Cumulative n ds a ps) :
    Exchange hZ (s ∆ Q) W ps.length (2*k+1) :=
  exchange contract law tight sub (released wire) eq (fits wire) last wire regular

end Shell
end GMP.Panels
