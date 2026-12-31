import NR53.StackRunSamples
import NR53.StackRunQuery

/-! Compute the boundary summaries with one pass over lengths and one scalar update per axis per interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

abbrev Visit (F : Type) := (Panel F × ℕ) × Index F

theorem fix_zero {X : Type} : Fixed F (fun _ : X => zero F) :=
  ((Fixed.num 0).pair (.int 0)).pair (((Fixed.num 0).pair (.num 0)).pair
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0))))

theorem fix_seed : Fixed F (fun j : File F × ℕ => initial j.1 j.2) := by
  have y := Fixed.var (F:=F) (X:=File F × ℕ)
  exact ((y.fst.snd.get y.snd).pair (y.fst.fst.fst.snd.fst.snd.get y.snd)).pair fix_zero.snd

theorem pay_blank (a : ι → File F) (b : Budget T) (r : ∀ i, ((a i).width:ℝ) ≤ T i) :
    Paid F a (fun i => blank (a i)) T := by
  have t := fixed_width.payTab fix_zero fix_seed a b r
  have u := Fixed.var (F:=F) (X:=Mem (Info F))
  exact t.thenFixed (fix_zero.empty.empty.put (.num 0) u) b

theorem pay_totals (a : ι → File F) (b : Budget T) (r : ∀ i, ((a i).count:ℝ) ≤ T i) :
    Paid F a (fun i => totals (a i)) T := by
  have y := Fixed.var (F:=F) (X:=(File F × ℕ) × Totals)
  have t := y.snd.get y.fst.snd
  have g := fixed_len y.fst.fst y.fst.snd
  have z := y.snd.put (y.fst.snd.inc (.num 1)) ((t.fst.plus g).pair (t.snd.inc g.clip))
  have u := Fixed.var (F:=F) (X:=File F)
  exact u.fst.fst.snd.snd.fst.payScan ((Fixed.int 0).pair (.num 0)).empty z a b r

def visit (x : File F) := (x.width:ℝ)+1

theorem visit_pos (x : File F) : 1 ≤ visit x := le_add_of_nonneg_left (by positivity)

theorem pay_put (a : ι → Visit F) :
    Paid F a (fun i => put (a i).1.1 (a i).1.2 (a i).2)
      (fun i => visit (a i).1.1.1.1) := by
  have b : Budget (fun i => visit (a i).1.1.1.1) := fun _ => visit_pos _
  have y := Fixed.var (F:=F) (X:=Visit F × ℕ)
  have q := y.fst.fst.fst
  have k := y.fst.fst.snd
  have r := q.fst.snd
  have g := (r.fst.snd.get (k.inc (.num 1))).snd
  have c := fixed_block q.fst.fst r q.snd k y.snd g ((y.fst.snd.get k).get y.snd)
  have t := Fixed.var (F:=F) (X:=Visit F)
  have v := t.fst.fst.fst.fst.seq fixed_width
  have w := v.payTab fix_zero c a b (fun _ => le_add_of_nonneg_right zero_le_one)
  have u := Fixed.var (F:=F) (X:=Visit F × Mem (Info F))
  exact (Paid.input.pair w).thenFixed (u.fst.snd.put (u.fst.fst.snd.inc (.num 1)) u.snd) b

/-! The file scan is linear in its count plus the area of the boundary index. -/
def timing (a : Input F) : ℝ := (a.1.count:ℝ)+((a.2.1.1:ℝ)+1)*visit a.1

theorem time_room (a : Input F) :
    (a.1.count:ℝ) ≤ timing a ∧ visit a.1 ≤ timing a ∧
      (a.2.1.1:ℝ)*visit a.1 ≤ timing a := by
  have m := zero_le_one.trans (visit_pos a.1)
  refine ⟨le_add_of_nonneg_right (by positivity),?_,?_⟩
  · exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_left m (by simp))
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) m)

theorem time_pos (a : Input F) : 1 ≤ timing a := (visit_pos _).trans (time_room a).2.1

def prepare (a : Input F) : Panel F := (a,totals a.1)

theorem paid_cache (a : ι → Input F) :
    Paid F a (fun i => cache (a i).1 (a i).2) (timing ∘ a) := by
  let t := fun i => prepare (a i)
  have b : Budget (timing ∘ a) := fun i => time_pos (a i)
  have r (i) := time_room (a i)
  have u := Paid.input (F:=F) (a:=a) (T:=timing ∘ a)
  have f : Paid F a t (timing ∘ a) := u.pair
    (u.fst.seq (pay_totals _ b (fun i => (r i).1)))
  have y := Paid.input (F:=F) (a:=t) (T:=timing ∘ a)
  have v := y.fst.fst.seq (pay_blank _ b (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (r i).2.1))
  have m := Paid.loop (n:=fun i => (a i).2.1.1) (s:=fun i => walk (t i))
    (U:=fun i => visit (a i).1) b (fun _ => visit_pos _) 1
    (fun i => by rw [Nat.cast_one,one_mul];exact (r i).2.2)
    y.fst.snd.fst.fst v (pay_put _)
  exact f.pair (f.seq m)

end NR53.Branched.Refill.Fast
