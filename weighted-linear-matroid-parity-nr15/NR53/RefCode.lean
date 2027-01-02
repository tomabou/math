import NR53.RefTree

/-! A general executable comparison bound, with no assumption on a search
oracle. This exponential reference bound is separate from the target. -/
set_option autoImplicit false
namespace NR53.Reference
variable {F : Type} [Field F] [DecidableEq F]

theorem fixed_prefer : Fixed F (fun y : (Bool × ℕ × ℤ) × Result × Result =>
    prefer y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) := by
  have u := Fixed.var (F := F) (X := (Bool × ℕ × ℤ) × Result × Result)
  have a := u.snd.fst
  have b := u.snd.snd
  have k := u.fst.snd.fst
  have val := b.snd.plus u.fst.snd.snd
  have out := (b.fst.put k (.bit true)).pair val
  exact u.fst.fst.branch (Fixed.by_test (a.snd.le val) out a) a

theorem paid_without :
    Paid F (fun i : Branch F => i.val.val) (fun i => (without i.val).val) per := by
  have z := Fixed.var (F := F) (X := Input F)
  exact ((z.fst.fst.pair (z.fst.snd.dec (.num 1))).pair z.snd).paid _
    ((paid_local F).pull Subtype.val)

theorem paid_with :
    Paid F (fun i : Branch F => (i.val.val,valueAt (without i.val)))
      (fun i => (withPair i.val).val) per := by
  have u := Paid.input (F := F) (T := per)
    (a := fun i : Branch F => (i.val.val,valueAt (without i.val)))
  exact (u.fst.seq paid_without).fst.pair
    ((u.fst.seq paid_gate).snd.pair u.fst.snd.snd)

theorem paid_prefer :
    Paid F (fun i : Branch F => ((i.val.val,valueAt (without i.val)),valueAt (withPair i.val)))
      (fun i => valueAt i.val) per := by
  have u := Paid.input (F := F) (T := per)
    (a := fun i : Branch F => ((i.val.val,valueAt (without i.val)),valueAt (withPair i.val)))
  have h : Budget (per (F := F)) := (paid_local F).pull Subtype.val
  have x := Fixed.var (F := F) (X := Input F)
  have m := x.fst.snd.dec (.num 1)
  have z := u.fst.fst.thenFixed (m.pair (x.snd.snd.get m)) h
  have a := ((u.fst.fst.seq paid_gate).fst.pair z).pair (u.fst.snd.pair u.snd)
  exact (a.thenFixed fixed_prefer h).congr (fun i => (value_eq _ i.property).symm)

theorem compiled :
    Paid F (fun i : Task F => i.val) valueAt time := by
  have e : Fixed F (fun _ : Input F => empty) :=
    (Fixed.bit false).empty.pair (Fixed.int 0)
  have u : Paid F Subtype.val (fun x : Task F => (x.val,x.val.pairs)) time :=
    Paid.input.pair Paid.input.fst.snd
  apply u.seq
  refine (tree F).charge (by norm_num : (0:ℝ) < 1) (paid_tree F) localTime (paid_local F) e
    (fun x h => ⟨Nat.sub_add_cancel h,Nat.sub_add_cancel h⟩) balance ?_
    paid_without paid_with paid_prefer
  let I := {x : Task F // x.val.pairs = 0}
  apply (e.paid (fun i : I => i.val.val) ((paid_tree F).pull (fun i : I => i.val))).congr
  intro i
  change empty = valueAt i.val
  rw [valueAt,i.property,solve]

noncomputable def bound (x : Active F) : ℝ := (x.val.rows:ℝ)*2^x.val.pairs

omit [Field F] [DecidableEq F] in
theorem budget (F : Type) : Budget (bound (F := F)) := by
  intro x
  have h : (1:ℝ) ≤ x.val.rows := by exact_mod_cast x.property.1
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))

theorem paid : Paid F Subtype.val (fun i : Active F => answer i.val) bound := by
  let u := fun i : Active F => (⟨i.val,i.property.1⟩ : Task F)
  apply (compiled.fst.pull u).grow 8
  intro i
  have le : (work i.val.pairs:ℝ) ≤ 4 * 2^i.val.pairs := by
    exact_mod_cast (show work i.val.pairs ≤ 4 * 2^i.val.pairs from by
      have := work_eq i.val.pairs; omega)
  change 2 * (i.val.rows:ℝ) * work i.val.pairs ≤ (8:ℕ)*((i.val.rows:ℝ)*2^i.val.pairs)
  exact (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2*i.val.rows)).trans
    (le_of_eq (by push_cast; ring))

/-- Complete deterministic solver on arbitrary inputs. For p pair IDs the
proven cost here is O(r 2^p). No exponential index is formed at runtime. -/
theorem all_inputs (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Input F) (Mem Bool)) (C : ℕ), 0 < C ∧
      ∀ x : Input F, ∃! y : Mem Bool × ℕ, Returns p x y.1 y.2 ∧ x.correct y.1 ∧
        (if x.rows = 0 ∨ x.pairs = 0 then y.2 ≤ C else y.2 ≤ C*x.rows*2^x.pairs) := by
  obtain ⟨p,C,h⟩ := paid_positive (budget F) (paid (F := F))
  refine ⟨p,C+1,by omega,fun x => ⟨p.run x,⟨rfl,?_,?_⟩,fun _ e => Eq.symm e.1⟩⟩
  · rw [(h x).1]
    exact correct_positive (fun i : Active F => correct i.val) x
  · have t := (h x).2
    dsimp only [totalTime,onActive] at t
    by_cases e : 0 < x.rows ∧ 0 < x.pairs
    · rw [dite_eq_left e] at t
      rw [ite_eq_right (by omega : ¬(x.rows = 0 ∨ x.pairs = 0))]
      change ((p.run x).2:ℝ) ≤ C*((x.rows:ℝ)*2^x.pairs) at t
      rw [← mul_assoc] at t
      have g : (p.run x).2 ≤ C*x.rows*2^x.pairs := by exact_mod_cast t
      apply g.trans
      gcongr
      omega
    · rw [dite_eq_right e,mul_one] at t
      rw [ite_eq_left (by omega : x.rows = 0 ∨ x.pairs = 0)]
      exact (Nat.cast_le.mp t).trans (Nat.le_succ C)

end NR53.Reference
