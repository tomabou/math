import NR53.AgeOrder
import NR53.PinCost

/-! Pay for the actual scan and its age sort, and construct the per-group starts and parent cells by scalar programs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Reserve Reserve.Recall Windows Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : I → X} {A : I → Data F} {C : I → Reserve.Config F} {P : I → RankMap}
  {V : I → Mem ℕ}

theorem paid_byAge (d : Paid F x A T) (v : Budget T)
    (b : ∀ i, aspect (A i) ≤ T i)
    (h : ∀ i, ((2+Front.count (A i)+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => byAge (A i)) T := by
  have n (i) : ((A i).1.1:ℝ) ≤ T i := by
    apply le_trans _ (b _)
    unfold aspect; nlinarith
  have a := d.seq (scan_paid A v b)
  have y := Fixed.var (F:=F) (X:=(Data F × Desk F) × ℕ)
  have r := (d.pair a).seq (Fixed.var.fst.fst.fst.payTab (.num 0)
    (lookup_cost y.fst.fst y.fst.snd y.snd).fst.snd.fst _ v n)
  have u := Fixed.var (F:=F) (X:=Data F)
  have g := (Fixed.num 2).inc ((((Fixed.num 3).times u.fst.snd).inc (.num 1)).times
    (u.fst.fst.inc u.fst.fst))
  exact ((d.fst.fst.pair (d.thenFixed g v)).pair r).seq (stable_paid _ v n h)

theorem paid_seedOrder (d : Paid F x A T) (v : Budget T)
    (b : ∀ i, aspect (A i) ≤ T i)
    (h : ∀ i, ((2+Front.count (A i)+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => seedOrder (A i)) T := by
  have y := paid_byAge d v b h
  exact ((Fixed.bit true).empty.paid _ v).pair (y.fst.pair y)

theorem paid_seedPane (c : Paid F x C T) (r : Paid F x V T) (v : Budget T)
    (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => seedPane (C i) (V i)) T := by
  have a := Fixed.var (F:=F) (X:=Reserve.Config F × ℕ)
  have z := (Fixed.num (F:=F) (X:=Reserve.Config F) 0).pair (.lit 0)
  have f := (fixed_oldAt a.fst.fst a.snd).pair ((Fixed.num 0).pair (.lit 0))
  exact c.fst.fst.pair ((c.seq (Fixed.var.snd.snd.fst.payTab
    ((Fixed.bit false).pair z) f _ v e)).pair r)

theorem paid_seedMemo (d : Paid F x A T) (c : Paid F x C T) (p : Paid F x P T)
    (v : Budget T) (e : ∀ i, ((C i).2.2.1:ℝ) ≤ T i)
    (b : ∀ i, (tableWork (C i) (P i):ℝ) ≤ T i) :
    Paid F x (fun i => seedMemo (A i) (C i) (P i)) T := by
  have g := paid_groupStarts c (paid_seedPane c p.snd.fst v e) v e
  have y := paid_table c p v b
  apply (d.pair (c.pair (g.pair y))).seq
  let X' := Data F × Reserve.Config F × Mem ℕ × Mem Label
  have a := Fixed.var (F:=F) (X:=X')
  have r := Fixed.var (F:=F) (X:=X' × ℕ)
  have j := mark_cost r.fst.snd.fst.fst r.snd
  have u := r.fst.snd.snd.snd.get r.snd
  have t := (r.fst.snd.snd.fst.get j).inc (.num 2)
  have l := Fixed.by_test (u.fst.lt t) u fixed_none
  exact a.snd.fst.snd.snd.fst.payTab (.num 0)
    (.by_test (r.fst.fst.snd.snd.snd.get r.snd).isZero l.snd (.num 1)) _ v e

/-! The complete initialization, including repeated evaluations of any shared subexpressions in the constructed program, is paid within the rectangular input area. -/
theorem seed_width (d : Data F) (β : ℕ) :
    tableWork (seedConfig d β) (seedOrder d) ≤ 2*(d.1.1+1)*(d.1.2+1) := by
  let n := d.1.1
  let m := d.1.2
  have l : #(small n m) ≤ m := by
    rcases le_total m n with h|h
    · exact (small_card h).le
    exact (card_le_univ _).trans (by simpa using h)
  have q := full_price (n:=n) m (fun _ => True)
  simp only [filter_true,card_univ,Fintype.card_fin] at q
  change (∑ i ∈ range n, (Recall.width _ _ i+1)) ≤ 2*(n+1)*(m+1)
  rw [Finset.sum_range]
  refine le_trans (b:=fanWork m (univ : Finset (Fin n))) ?_ (q.trans ?_)
  · apply sum_le_sum
    intro i _
    change (if _ then (if i.val < m then n else m) else 0) + 1 ≤ Reserve.count m n i.val
    unfold Reserve.count n m
    split_ifs <;> omega
  nlinarith [Nat.mul_le_mul_right (n+1) l]

theorem seed_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Data F × ℕ) (Look.Carried F)) (C : ℕ), ∀ d : Data F, ∀ β : ℕ,
      ∃! y : Look.Carried F × ℕ, Returns p (d,β) y.1 y.2 ∧ y.1 = Front.seed d β ∧
        y.2 ≤ C*((d.1.1+1)*(d.1.2+1)) := by
  let I := Data F × ℕ
  let T := fun i : I => 8*aspect i.1
  have h (i : I) : aspect i.1 ≤ T i := by
    unfold T
    linarith [aspect_bound i.1]
  have v : Budget T := fun i => (aspect_bound _).trans (h i)
  have a := Paid.input (a:=fun i : I => i) (F:=F) (T:=T)
  have g := a.fst.seq ((guided_cost _).mono h)
  have r := paid_seedOrder a.fst v h (fun i => by
    simp only [T,aspect,Front.count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    nlinarith)
  have c : Paid F (fun i : I => i) (fun i => seedConfig i.1 i.2) T :=
    g.pair (a.fst.fst.snd.pair (a.fst.fst.fst.pair a.snd))
  have m := paid_seedMemo a.fst c r v (fun i => by
    change (i.1.1.1:ℝ) ≤ _
    apply le_trans _ (h i)
    unfold aspect; nlinarith) (fun i => by
      have b := Nat.cast_le (α:=ℝ) |>.mpr (seed_width i.1 i.2)
      push_cast at b
      unfold T aspect
      nlinarith)
  obtain ⟨p,K,t⟩ := c.pair (r.pair m)
  refine ⟨p,K*8,fun d β => ⟨p.run (d,β),⟨rfl,(t (d,β)).1,?_⟩,fun _ b => b.1.symm⟩⟩
  have b := (t (d,β)).2
  simp only [T,aspect,← mul_assoc] at b
  rw [mul_assoc K 8]
  exact_mod_cast (show ((p.run (d,β)).2:ℝ) ≤ K*(8*((d.1.1+1:ℝ)*(d.1.2+1:ℝ))) by
    simpa only [← mul_assoc] using b)

end NR53.Front
