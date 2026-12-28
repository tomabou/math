import GMP.Time.Checked

/-!
# Charging an iteration over a read-only array

This is a derived operation, implemented by an indexed loop. Its
logical list recursion is used only in correctness and cost proofs.
-/

namespace GMP.Search.Each

open GMP.Cost

variable {Y X F : Type} [Field F] [DecidableEq F]

abbrev Frame (Y X : Type) := (ℕ × Array Y) × X

def tick (p : Y × X → Run X) (d : Y) (w : ℕ × Frame Y X) : Run (Frame Y X) :=
  Cost.bind (Cost.read w.2.1.2 w.1 d) fun y =>
    Cost.frame p (w.2.1,y,w.2.2)

def body (p : Y × X → Run X) (d : Y) (w : Frame Y X) : Run (Array Y × X) :=
  Cost.bind (Cost.loop w.1.1 (fun i z => tick p d (i,z)) w) fun z => ret (z.1.2,z.2)

def run (p : Y × X → Run X) (d : Y) (z : Array Y × X) : Run (Array Y × X) :=
  Cost.bind (Cost.size z.1) fun n => body p d ((n,z.1),z.2)

theorem tick_checked {p : Y × X → Run X} (sy : Scalar F Y) (hp : Checked F p) (d : Y) :
    Checked F (tick p d) := by
  apply Checked.bind (p := fun w : ℕ × Frame Y X => Cost.read w.2.1.2 w.1 d)
    (q := fun u : (ℕ × Frame Y X) × Y => Cost.frame p (u.1.2.1,u.2,u.1.2.2))
  · exact .read sy (.snd (.fst (.snd .arg))) (.fst .arg) (.lit sy d)
  exact .input (.comp (.split .snd .arg) (.comp .assoc (.split .arg .swap))) (.frame hp)

theorem body_checked {p : Y × X → Run X} (sy : Scalar F Y) (hp : Checked F p) (d : Y) :
    Checked F (body p d) :=
  .pipe (.loop (.fst (.fst .arg)) (tick_checked sy hp d)) (.value (.split .snd .arg))

theorem checked {p : Y × X → Run X} (sy : Scalar F Y) (hp : Checked F p) (d : Y) :
    Checked F (run p d) := by
  apply Checked.bind (p := fun z : Array Y × X => Cost.size z.1)
    (q := fun u : (Array Y × X) × ℕ => body p d ((u.2,u.1.1),u.1.2))
  · exact .size (.fst .arg)
  exact .input (.comp .swap .unassoc) (body_checked sy hp d)

def applyAll (p : Y × X → Run X) : List Y → X → Run X
  | [],s => ret s
  | y::ys,s => Cost.bind (p (y,s)) (applyAll p ys)

theorem after (p : Y × X → Run X) (d : Y) (a : Array Y) (l : List Y)
    (n i : ℕ) (s : X) (align : ∀ j < l.length, a[i+j]? = l[j]?) :
    Cost.loopFrom (fun j w => tick p d (j,w)) l.length i ((n,a),s) =
      (((n,a),(applyAll p l s).1),(applyAll p l s).2 + 1 + 3*l.length) := by
  induction l generalizing i s with
  | nil => rfl
  | cons y ys ih =>
    have hit : a[i]? = some y := align 0 (Nat.succ_pos _)
    have rest (j) (hj : j < ys.length) : a[i+1+j]? = ys[j]? := by
      rw [show i+1+j=i+(j+1) by omega,align (j+1) (Nat.succ_lt_succ hj)]
      rfl
    simp only [List.length_cons,Cost.loopFrom,tick,Cost.bind,Cost.read,hit,Option.getD_some,
      Cost.frame,applyAll]
    have tail := ih (i+1) (p (y,s)).1 rest
    simp only [tick,Cost.bind,Cost.read,Cost.frame] at tail
    rw [tail]
    simp only [Prod.mk.injEq,true_and]
    omega

theorem run_eq (p : Y × X → Run X) (d : Y) (a : Array Y) (s : X) :
    run p d (a,s) = ((a,(applyAll p a.toList s).1),
      (applyAll p a.toList s).2 + 4 + 3*a.size) := by
  have e := after p d a a.toList a.size 0 s (by simp)
  rw [Array.length_toList] at e
  simp only [run,body,Cost.size,Cost.bind,Cost.loop,e,ret,Prod.mk.injEq,true_and]
  omega

theorem apply_append (p : Y × X → Run X) (a b : List Y) (s : X) :
    applyAll p (a++b) s =
      ((applyAll p b (applyAll p a s).1).1,
        (applyAll p a s).2 + (applyAll p b (applyAll p a s).1).2) := by
  induction a generalizing s with
  | nil => simp [applyAll,ret]
  | cons y a ih =>
    simp only [List.cons_append,applyAll,Cost.bind,ih,Prod.mk.injEq,true_and]
    omega

end GMP.Search.Each
