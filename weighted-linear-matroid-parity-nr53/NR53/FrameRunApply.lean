import NR53.FrameRunRead
import NR53.SlotRunFixed
import NR53.Magnitude

/-! Build the scalar array and row directory with one calculation per entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast.Frozen
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}
variable {v : Ranges}

section
open Restitch.Slim (fix_size fix_records)

theorem fix_node : Fixed F (fun y : Cache F × ℕ × ℕ => node y.1 y.2.1 y.2.2) := by
  have w := Fixed.var (F:=F) (X:=Cache F × ℕ × ℕ)
  have q := w.fst
  have k := w.snd.fst
  have i := w.snd.snd
  have x := q.fst.fst.fst
  have v := q.fst.fst.snd
  have p := (v.snd.snd.get k).get i
  exact ((q.snd.get k).get i).pair ((fixed_peak x (Runs.fixed_tip v.fst k)).pair
    (((v.snd.fst.get k).get i).pair (p.pair (fixed_delta x p i))))

theorem fix_row : Fixed F (fun y : Cache F × ℕ => row y.1 y.2) := by
  have w := Fixed.var (F:=F) (X:=Cache F × ℕ)
  exact (fixed_len w.fst.fst.fst.fst (w.snd.dec (.num 1))).clip.pair (w.fst.fst.snd.get w.snd)

def cost (q : Cache F) := timing q.1.1

theorem pay_bank (a : ι → Cache F) :
    Paid F a (fun i => bank (a i)) (fun i => cost (a i)) := by
  have b : Budget (fun i => cost (a i)) := fun _ => time_pos _
  have z := Fixed.var (F:=F) (X:=Cache F)
  have w := fix_size z.fst.fst.fst
  have n := z.fst.fst.snd.fst.fst
  have base : Fixed F (fun _ : Cache F => (zero F,0,0,0,(0:F))) :=
    fix_zero.pair ((Fixed.num 0).pair ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0))))
  have t := Flat.copy (f:=node) a base (n.inc (.num 1)) w fix_node b (fun i => by
    rw [Nat.cast_add,Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _))
  have r := (fix_records z.fst.fst.fst).payTab
    ((Fixed.num 0).pair ((Fixed.int 0).pair (.num 0))) fix_row a b (fun i => (time_room _).1)
  exact ((w.pair n).paid a b).pair (t.pair r)

/-! Tabulate opaque data references by record number and compute the query reserve by repeated halving. -/
section

theorem size_le (q : Cache F) : (extent q:ℝ)+1 ≤ cost q := by
  unfold extent cost timing visit
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) q.1.1.2.1.1]

theorem speed_le (q : Cache F) : (speed q:ℝ) ≤ cost q := by
  have r : speed q < q.1.1.2.1.1+2 := by unfold speed; exact Nat.log_lt_self _ (by omega)
  have t : (speed q:ℝ) ≤ (q.1.1.2.1.1:ℝ)+1 := by exact_mod_cast Nat.le_of_lt_succ r
  exact t.trans ((le_mul_of_one_le_right (by positivity) (visit_pos _)).trans
    (le_add_of_nonneg_left (by positivity)))

variable {X : Type} {y : X → File F} {n : X → ℕ}

theorem fix_data (t : Fixed F y) (w : Fixed F n) :
    Fixed F (fun z => (y z).data (n z)) :=
  ((fix_size t).pair t.fst.fst.fst).pair
    ((Fixed.num 0).empty.pair ((t.fst.snd.get w).pair (Fixed.lit 0).empty))

theorem pay_pack (a : ι → Cache F) :
    Paid F a (fun i => pack (a i)) (fun i => cost (a i)) := by
  have b : Budget (fun i => cost (a i)) := fun _ => time_pos _
  have z := Fixed.var (F:=F) (X:=Cache F)
  have t := z.fst.fst.fst
  have y := Fixed.var (F:=F) (X:=Cache F × ℕ)
  have n := z.fst.fst.snd.fst.fst
  have f := fix_records t
  have r := fix_data t (.num 0)
  have d := f.payTab r (fix_data y.fst.fst.fst.fst y.snd) a b (fun _ => (time_room _).1)
  have u := ((fix_size t).times (n.inc (.num 1))).inc f
  have w := (n.asInt.paid a b).seq
    (paid_log F (fun i => (a i).1.1.2.1.1) b (fun i => speed_le (a i)))
  exact ((pay_bank a).pair d).pair ((r.paid a b).pair ((u.paid a b).pair w))

end

end

/-! Install the stack once and pay for every later access. The external value is the complete original tower array. -/
theorem build (a : ι → Cache F) :
    Paced F a (fun i => stack (refs (a i)) (locked (a i)))
      (fun i => cost (a i)) (fun i => speed (a i)) := by
  refine ((pay_pack a).paced _).seq ?_
  refine Paced.install (schema F) (fun i => pack (a i)) ?_ (fun i => size_le (a i)) (fun _ => le_rfl)
  exact make_stack (fun j : ι × ℕ => (locked (a j.1),j.2)) (fun j => refs (a j.1))

theorem build_towers (a : ι → Input F) (g : ∀ i, Good (a i).1 (a i).2) :
    Paced F (fun i => cache (a i).1 (a i).2) (fun i => (a i).1.towers)
      (fun i => timing (a i)) (fun i => logFactor (a i).2.1.1) :=
  (build (fun i => cache (a i).1 (a i).2)).congr
    (fun i => (stack_eq (g i)).trans (g i).pile_eq)

theorem from_file (a : ι → Input F) (g : ∀ i, Good (a i).1 (a i).2) :
    Paced F a (fun i => (a i).1.towers) (fun i => timing (a i))
      (fun i => logFactor (a i).2.1.1) :=
  ((paid_cache a).paced _).seq (build_towers a g)

end NR53.Branched.Refill.Fast.Frozen
