import NR53.PostCost
import NR53.PadNew

/-! Charge the gather and masking of all target rows, including every intermediate product. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Nested
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {x : Job F} {z : ι → Job F} {s : ℝ}
namespace Job

section

theorem paid_signed (z : ι → Job F) :
    Paid F z (fun i => (z i).signed) (fun i => (z i).overhead) := by
  have a := Fixed.var (F:=F) (X:=Job F)
  have v := Fixed.var (F:=F) (X:=Job F × ℕ)
  have p := v.fst.snd.fst.get v.snd
  exact a.fst.snd.fst.fst.payTab (.int 0)
    ((v.fst.snd.snd.fst.get v.snd).branch ((Fixed.int 0).minus p) p)
    z (enough z) (fun i => (le_add_of_nonneg_right zero_le_one).trans (sizes _).2)

theorem paid_vectors (z : ι → Job F) :
    Paid F (fun i => (z i,(z i).table)) (fun i => (z i).vectors)
      (fun i => (z i).overhead) := by
  have a := Fixed.var (F:=F) (X:=Job F × Grid F)
  have v := Fixed.var (F:=F) (X:=((Job F × Grid F) × ℕ) × ℕ)
  have p := (v.fst.fst.fst.fst.snd.fst.snd.get v.fst.snd).snd.snd.snd.snd.get v.snd
  apply a.fst.fst.fst.payRect a.fst.fst.snd.fst.fst
    (p.branch ((v.fst.fst.snd.get v.fst.snd).get v.snd) (.lit 0)) _ (enough z)
  intro i
  refine ⟨(le_add_of_nonneg_right zero_le_one).trans (sizes _).1,
    (le_add_of_nonneg_right zero_le_one).trans (sizes _).2,?_⟩
  exact le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)) (product _)

omit [DecidableEq F] [Field F] in
theorem positive (g : x.shape.Sound) (h : 0 < x.count) : 0 < x.width :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_range.mp (mem_filter.mp (g.has _ h)).1)

theorem paid_table (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Job F) (pos : ∀ i, 0 < (z i).count)
    (good : ∀ i, (z i).shape.Sound) :
    Paid F z (fun i => (z i).table) (fun i => (z i).cost s) := by
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => (z i).cost s)
  have a := (paid_shape z).mono (fun _ => (bridge _ hs.le).1)
  have m := y.fst.seq ((Replace.paid_more true P hs (fun i => (z i).1) pos
    (fun i => positive (good i) (pos i))).mono
    (fun _ => (bridge _ hs.le).2))
  exact (a.pair (y.snd.snd.snd.pair m.snd.snd)).seq
    (Grove.paid P hs (fun i => ((z i).shape,(z i).rows,(z i).previous)) good)

theorem paid_bids (z : ι → Job F) :
    Paid F z (fun i => (z i).bids) (fun i => (z i).overhead) := by
  have w := paid_shape z
  refine (w.fst.pair w.snd.snd.fst).seq (((Heavy.paid (F:=F)
    (fun i => (z i).rankInput)).snd.snd).grow 2 ?_)
  intro i
  change (((z i).count:ℝ)+1)*(2*(z i).width+1:ℝ) ≤ _
  push_cast
  nlinarith [(z i).product,Nat.cast_nonneg (α:=ℝ) (z i).count]

theorem paid_arg (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Job F) (pos : ∀ i, 0 < (z i).count)
    (good : ∀ i, (z i).shape.Sound) :
    Paid F z (fun i => (z i).arg) (fun i => (z i).cost s) := by
  have m (i) := ((z i).bridge hs.le).1
  have b := (enough z).grow m
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => (z i).cost s)
  have a := (paid_actions z).mono m
  have g := ((paid_signed z).mono m).pair ((Fixed.bit false).empty.paid z b)
  have v := (y.pair (paid_table P hs z pos good)).seq ((paid_vectors z).mono m)
  exact (y.fst.fst.pair (y.fst.snd.fst.fst.pair (a.pair ((paid_bids z).mono m)))).pair (g.pair v)

end

end Job

end NR53.Postorder
