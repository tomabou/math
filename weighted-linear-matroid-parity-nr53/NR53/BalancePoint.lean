import NR53.RapidNormalize
import NR53.PageSparseSeek

/-! Use cumulative positive lengths to locate old pile boundaries. All comparisons concern a single elapsed length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Balance
open Roll Finset Front Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] {n k m e j q b : ℕ}
  {z : Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}
open Front.Pile

def age (h : Pile F) (q : ℕ) : ℤ := (total h : ℤ) - total (sliceAt h q)

def mark (h : Pile F) (s : ℤ) (q : ℕ) :=
  if decide (q < h.2.1) then decide (s ≤ age h q) else true

def index (h : Pile F) (s : ℤ) := Bisect.boundary (mark h s) h.2.1

def probe (h : Pile F) (s : ℤ) := factor h - factor (sliceAt h (index h s))

theorem age_zero (h : Pile F) : age h 0 = 0 := by simp [age,slice_zero]

theorem age_step (a : Sums j h) (b : 0 < h.2.1) (q : ℕ) :
    age h (q+1) = h.1 + age (Pile.pop h) q := by
  rw [age,age,slice_step,a.total_pop b]
  push_cast
  ring

theorem age_le (a : Sums j h) (d : TrueDepth h) (c : k < q) (l : q ≤ h.2.1) :
    age h k < age h q := by
  induction q generalizing h k with
  | zero => omega
  | succ q ih =>
    have b : 0 < h.2.1 := by omega
    have w : q ≤ (Pile.pop h).2.1 := Nat.le_sub_one_of_lt l
    rw [age_step a b]
    cases k with
    | zero =>
      have z : 0 < h.1 := Nat.pos_of_ne_zero (mt d.head.mp b.ne')
      have m : 0 ≤ age (Pile.pop h) q := by
        rcases Nat.eq_zero_or_pos q with u|u
        · rw [u,age_zero]
        simpa only [age_zero] using (ih a.pop (d.below.pop b) u w).le
      rw [age_zero];omega
    | succ k =>
      rw [age_step a b]
      exact add_lt_add_right (ih a.pop (d.below.pop b) (Nat.succ_lt_succ_iff.mp c) w) _

theorem point (a : Sums j h) (d : TrueDepth h) (l : q ≤ h.2.1) :
    probe h (age h q) = factor h - factor (sliceAt h q) := by
  have g : index h (age h q) = q := by
    apply Postorder.Split.Pages.Compressed.at_first l
    intro k
    simp only [mark,decide_eq_true_eq]
    split
    next g =>
      simp only [decide_eq_true_eq]
      rcases lt_trichotomy k q with c|c|c
      · exact iff_of_false (age_le a d c l).not_ge c.not_ge
      · rw [c];simp
      · exact iff_of_true (age_le a d c g.le).le c.le
    next g => simp [show q ≤ k by omega]
  rw [probe,g]

/-! Two total-length reads per search comparison, then a difference of two field prefixes. -/
section
variable [DecidableEq F]

theorem paid_probe (a : ι → Pile F × ℤ) :
    Paid F a (fun i => probe (a i).1 (a i).2) (fun i => (logFactor (a i).1.2.1:ℝ)) := by
  have u := Fixed.var (F:=F) (X:=Pile F × ℤ)
  have r := Fixed.var (F:=F) (X:=(Pile F × ℤ) × ℕ)
  have p := r.fst.fst
  have c := (r.snd.lt p.snd.fst).branch
    (r.fst.snd.le ((fixed_total p).asInt.minus (fixed_total (fixed_slice p r.snd)).asInt)) (.bit true)
  have k := Bisect.paid (a:=a) (f:=fun i => mark (a i).1 (a i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) u.fst.snd.fst
    (c.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  exact (Paid.input.pair k).thenFixed
    ((fixed_factor p).sub (fixed_factor (fixed_slice p r.snd)))
    (Budget.of_nat (fun _ => logFactor_pos _))

end

end NR53.Phys.Reader.Collect.Balance
