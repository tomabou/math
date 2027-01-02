import NR15.Flag.LeafAdvice
import NR53.WideLabMasksPay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass.Tally
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

open NR53.Branched NR53.Branched.Refill NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Postorder.Split NR53.Contacts.Remap NR53.Branched.Restitch
open NR53.Heavy.Group Sheet
variable {z : Fast.Input F} {r : Refill.File F}
local notation "pt" => Postorder.Split.cut

def slides (z : Fast.Input F) : Sheet :=
  ((z.1.count,z.1.width),z.2.1,z.2.2.1)

def final (n : ℕ) (r : Refill.File F) :=
  (Heavy.prefixAt n (masksOf r.tape) r.count).2.1

theorem numbered [NeZero n] (w : Vote.Rated r n) : Numbered r n (final n r) := by
  have q := Heavy.order n (masksOf r.tape) r.count
  exact ⟨⟨q.inj,fun i => q.small _ i.isLt⟩,Vote.rank r n,w.fair,fun _ _ _ _ h => h⟩

theorem valid (h : Fast.Good z.1 z.2) : Correct (slides z) :=
  ⟨⟨h.partition.zero,h.partition.last,h.partition.step,fun _ _ _ _ _ => rfl⟩,h.inside⟩

theorem part (h : Fast.Good z.1 z.2) (g : k < z.2.1.1) :
    Chain ((slides z).sectionAt k) (masksOf z.1.tape) := by
  refine ⟨(h.partition.step _ g).le,h.partition.upper g,?_⟩
  intro t q f i p
  rw [masksOf,tab_in _ _ (f.trans_le (h.partition.upper g))]
  exact h.live _ g t q f i p

theorem values_eq (h : Fast.Good z.1 z.2) (g : k ≤ z.2.1.1) :
    values ((slides z).ranking k) =
      values (Heavy.prefixAt z.1.width (masksOf z.1.tape) (pt z.2.1 k)) := by
  induction k with
  | zero => rw [h.partition.zero]; rfl
  | succ k ih =>
    have v : k < z.2.1.1 := g
    change ((slides z).sectionAt k).move (values ((slides z).ranking k)) = _
    rw [ih (by omega)]
    exact (part (z:=z) h v).exact (h.partition.step _ v)

theorem finish (h : Fast.Good z.1 z.2) :
    ((slides z).ranking (slides z).plan.1).2.1 = final z.1.width z.1 := by
  have v := values_eq (z:=z) h le_rfl
  rw [h.partition.last] at v
  exact congrArg Prod.snd v

theorem paid_end (q : ι → Sheet) (p₀ : ∀ i, Correct (q i)) :
    Paid F q (fun i => (ranking (q i) (q i).plan.1).2.1) (fun i => rankBill (q i)) := by
  let n := fun i => (q i).plan.1
  let h := fun i => rankUnit (q i)
  have v : Budget h := fun _ => unit_budget _
  have r (i) : h i ≤ rankBill (q i) :=
    le_mul_of_one_le_left (v.nonneg _) (le_add_of_nonneg_left (by positivity))
  have b := v.grow r
  have u := Fixed.var (F:=F) (X:=Sheet)
  have d (i) := (unit_width _).trans (r i)
  have l := ((Fixed.num 2).empty.paid q b).pair
    ((u.fst.snd.payTab (.num 0) Fixed.right q b d).pair ((Fixed.int 0).empty.empty.paid q b))
  suffices Paid F q (fun i => ranking (q i) (n i)) (fun i => rankBill (q i)) from this.snd.fst
  refine Paid.loop (s:=fun i => ranking (q i)) (n:=n) b v 1 ?_
    (u.snd.fst.fst.paid q b) l (paid_rank_step _ ?_)
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (v.nonneg _)
  intro j
  exact (p₀ j.1).blocks.upper j.2.isLt

end NR15.Flag.Glass.Tally
