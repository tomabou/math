import NR15.Summit.Paced

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Summit

open NR53 NR15.Digit NR15.Root NR15.Control Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F}
  {k n h j g : ℕ} {σ δ : ℝ} {u v z y : t.Snapshot}
  {c b : Counts} {l m : List ℕ} {ds : List (Selection t.pairs)}
variable {S X : Type} {I : Type} {s x s' : S} {U : I → Stage F} {J : I → S}
  {a : Machine F S X} {d : Plan}
namespace Work
variable (w : Work a d)

theorem finish_sum (p : Good a t s) (e : w.go t s = true) :
    idle t ≤ (16:ℕ) * w.due t s ∧
    w.cost t s ≤ (16:ℕ) * w.due t s ∧
    w.fee t (w.move t s).2 (w.move t s).1 ≤ (16:ℕ) * w.due t s := by
  obtain ⟨ok,f,h,_⟩ := w.advance t s p (of_decide_eq_true e)
  have y := a.covers ok f.le
  have z := positive d t 1
  rw [due,ite_eq_left e,Nat.cast_ofNat]
  unfold idle fee
  constructor
  · linarith only [y,z,h]
  constructor <;> linarith only [y,z,h,Nat.cast_nonneg (α:=ℝ) t.rows]

theorem due_test (p : Good a t s) : idle t ≤ (16:ℕ)*w.due t s := by
  by_cases e : w.go t s = true
  · exact (w.finish_sum p e).1
  rw [(w.idle_at t s e).2]
  exact le_mul_of_one_le_left (by unfold idle;positivity) (by norm_num)

variable {w}

theorem Wired.paid_open (r : Wired w) : Paced F Stage.input (fun t => w.pack t (w.first t))
    d.up (fun t => t.limit w.limit) := by
  have v := r.paid_finish (U:=id) (J:=w.fst) (G:=fun _ => 1)
    (fun t => (w.initial t).1) (fun _ => Nat.one_pos) (fun t => t.bounds.2.1)
  exact (r.enter.seq (v.grow 700000 (fun t => by rw [Nat.cast_ofNat];exact (w.begins t).2.2))).cap
    (fun t => (w.same t).le)

theorem Wired.paid_active (r : Wired w) (v : ∀ i, Good a (U i) (J i))
    (b : ∀ i, w.go (U i) (J i) = true) :
    Paced F (fun i => w.pack (U i) (J i)) (fun i => w.pack (U i) (w.next (U i) (J i)))
      (fun i => w.due (U i) (J i)) (fun i => a.limit (U i)) := by
  have f := fun i => w.advance _ _ (v i) (of_decide_eq_true (b i))
  have x := r.paid_finish (U:=U) (J:=fun i => (w.move (U i) (J i)).2)
    (G:=fun i => (w.move (U i) (J i)).1) (fun i => (f i).1) (fun i => (f i).2.1.pos)
    (fun i => (f i).2.1.le)
  have y := fun i => w.finish_sum (v i) (b i)
  exact (((r.shift U J v b).grow 16 (fun i => (y i).2.1)).seq
    (x.grow 16 (fun i => (y i).2.2))).congr (fun i => by rw [next,ite_eq_left (b i)])

end Work
end NR15.Summit
