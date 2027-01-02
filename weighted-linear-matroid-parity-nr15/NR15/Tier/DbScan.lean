import NR15.Tier.CoRating
import NR15.Tier.DaCost
import NR53.PopulationCost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strip
open NR53 Matrix Finset Skew Skew.Fan Rack Ordinary NR53.Force NR53.Force.Panel NR53.Force.Heavy
open scoped Classical
variable {F : Type} [Field F]
  {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ} {k i n : ℕ}
  {J : Type*} {T : J → ℝ}

variable [DecidableEq F]

theorem paid_count (x : J → Panel F) :
    Paid F (fun i => (x i,(x i).answer)) (fun i => cost (x i) (x i).answer) (fee ∘ x) := by
  let z := fun i => (x i,(x i).answer)
  have b := baseline x
  have v := Fixed.var (F:=F) (X:=Panel F × Reply)
  have w := Fixed.var (F:=F) (X:=(Panel F × Reply) × ℕ)
  have a := v.fst.fst.fst.enumerate (w.fst.snd.snd.snd.get w.snd) z b (fun i =>
    (Nat.cast_le.mpr (show (x i).a ≤ 2*(x i).loom.p by
      change _ ≤ 2*((x i).loom.b+((x i).h+((x i).a+((x i).c+2))));omega)).trans (Panel.size x i))
  have c := v.fst.fst.snd.snd.enumerate (w.fst.snd.snd.fst.get w.snd) z b (fun i =>
    (Nat.cast_le.mpr (show (x i).c ≤ 2*(x i).loom.p by
      change _ ≤ 2*((x i).loom.b+((x i).h+((x i).a+((x i).c+2))));omega)).trans (Panel.size x i))
  exact (a.fst.pair c.fst).thenFixed (Fixed.left.inc Fixed.right) b

theorem paid_evaluate (z : J → Plan F) :
    Paid F z (fun i => evaluate (z i).1 (z i).2)
      (fun i => fee ((z i).1.tiny (z i).2)) := by
  let p := fun i => (z i).1.tiny (z i).2
  have g : Paid F z (fun i => (p i).answer) (fun i => (p i).fee) :=
    (paid_panel z).seq (Panel.paid_answer F p)
  exact (((paid_panel z).pair g).seq (paid_count p)).pair
    ((Paid.input.pair g).seq (paid_output z (fun i => (p i).answer)))

theorem fixed_nil {X : Type} : Fixed F (fun _ : X => nil) :=
  (Fixed.num 0).pair (Fixed.num 0).empty

theorem paid_rows (x : J → Heavy F) (v : ∀ i, Size (x i)) (k : J → ℕ) :
    Paid F (fun i => (x i,k i)) (fun i => evaluate (x i) (rows (x i) (k i)))
      (fun i => (x i).payPart) := by
  let z := fun i => (x i,k i)
  have q : Budget (fun i => (x i).payPart) := fun _ => part_pos _
  have b := Paid.input (F:=F) (a:=z) (T:=fun i => (x i).payPart)
  have r := paid_band x k q (fun i => row_budget (x i) (k i))
  exact (b.fst.pair (r.pair (fixed_nil.paid z q))).seq
    ((paid_evaluate (fun i => (x i,rows (x i) (k i)))).mono (fun i => slab_fee (v i) _))

def charge (x : Heavy F) := ((111*total x:ℕ):ℝ)

theorem charge_pos (x : Heavy F) : 1 ≤ charge x :=
  Nat.one_le_cast.mpr (Nat.mul_pos (by decide) (total_pos x))

theorem white_le (x : Heavy F) : (x.b:ℝ) ≤ charge x := by
  apply Nat.cast_le.mpr
  have h := (Nat.le_mul_of_pos_right x.space (logFactor_pos (64*(x.spread+x.b))))
  unfold total
  unfold Heavy.space at h ⊢
  nlinarith

theorem paid_cols (x : J → Heavy F) (v : ∀ i, Size (x i)) :
    Paid F x (fun i => evaluate (x i) (cols (x i))) (fun i => charge (x i)) := by
  have q : Budget (fun i => charge (x i)) := fun _ => charge_pos _
  have b := Paid.input (F:=F) (a:=x) (T:=fun i => charge (x i))
  have r := Fixed.var (F:=F) (X:=Heavy F)
  have w := r.fst.snd.payTab (Fixed.num 0) Fixed.right x q (fun i => white_le _)
  exact (b.pair ((fixed_nil.paid x q).pair (b.fst.snd.pair w))).seq
    ((paid_evaluate (fun i => (x i,cols (x i)))).mono
      (fun i => (tongue_fee (v i)).trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (wide_le _)))))

theorem fixed_choose : Fixed F fun x : Candidate × Candidate => choose x.1 x.2 := by
  have v := Fixed.var (F:=F) (X:=Candidate × Candidate)
  exact (v.fst.snd.fst.both
    (v.snd.snd.fst.neg.either (v.fst.fst.leN v.snd.fst))).branch v.fst v.snd

theorem price (x : Heavy F) : (x.partsNo:ℝ)*x.payPart ≤ (↑(3:ℕ):ℝ)*charge x := by
  unfold payPart charge
  exact_mod_cast (show x.partsNo*(111*x.work) ≤ 3*(111*total x) by
    nlinarith [total_work x,volume_le x])

theorem paid (x : J → Heavy F) (v : ∀ i, Size (x i)) :
    Paid F x (fun i => fast (x i)) (fun i => charge (x i)) := by
  let n := fun i => (x i).partsNo
  let u := fun i => (x i).payPart
  let t := fun i => charge (x i)
  let r := fun i => best (evaluate (x i) (cols (x i))) (fun k => evaluate (x i) (rows (x i) k))
  have a : Budget t := fun _ => charge_pos _
  have b : Budget u := fun _ => part_pos _
  have l := fixed_parts.paid x a (F:=F)
  have p : Paid F x (fun i => r i 0) t := paid_cols x v
  suffices h : Paid F x (fun i => r i (n i)) t from h.snd
  refine Paid.loop (s:=r) (n:=n) a b 3 (fun i => price _) l p ?_
  let q := fun i : Tick n => ((x i.1,i.2.val),r i.1 i.2.val)
  have w := Paid.input (F:=F) (a:=q) (T:=fun i => u i.1)
  have j := w.fst.seq (paid_rows (fun i : Tick n => x i.1)
    (fun i => v i.1) (fun i => i.2.val))
  exact (j.pair w.snd).thenFixed fixed_choose (fun _ => part_pos _)

end NR15.Strip

