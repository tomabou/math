import Rank2.Machine

/-! Compositional rules. Starting a subprogram from a previously computed
value, handling a branch, and unrolling a loop all preserve the joint bound. -/
set_option autoImplicit false
namespace Rank2
namespace Code
variable {A B C : Wire} {K : Type} [Field K] [DecidableEq K]
variable {h : K → ℕ} {x : A K} {y : B K} {z : C K} {w w' b b' : ℕ}
open Run

theorem seq_meets {p : Code A B} {q : Code B C}
    (hp : Meets (p.run h x) y w b) (hq : Meets (q.run h y) z w' b') :
    Meets ((p.seq q).run h x) z (w+w') (max b b') := by
  rw [run]
  exact hp.bind hq

theorem keep_meets {p : Code A B} {q : Code (Both A B) C}
    (hp : Meets (p.run h x) y w b) (hq : Meets (q.run h (x,y)) z w' b') :
    Meets ((p.keep q).run h x) z (w+w') (max b b') := by
  rw [run]
  exact hp.bind hq

theorem pair_meets {p : Code A B} {q : Code A C}
    (hp : Meets (p.run h x) y w b) (hq : Meets (q.run h x) z w' b') :
    Meets ((p.pair q).run h x) (y,z) (w+w') (max b b') := by
  rw [run]
  simp only [Meets, bind_val, bind_work, bind_peak, Run.pure, hp.1, hq.1, add_zero,
    Nat.max_zero, true_and]
  exact ⟨Nat.add_le_add hp.2.1 hq.2.1, max_le_max hp.2.2 hq.2.2⟩

theorem op_meets {p q : Code A Scalar} {u v : K} (o : Arith)
    (hp : Meets (p.run h x) u w b) (hq : Meets (q.run h x) v w' b')
    {H : ℕ} (hu : b ≤ H) (hv : b' ≤ H) (he : h (o.eval u v) ≤ H) :
    Meets ((op o p q).run h x) (o.eval u v) (w+(w'+o.cost)) H := by
  rw [run]
  simp only [Meets, bind_val, bind_work, bind_peak, step, hp.1, hq.1, true_and]
  exact ⟨Nat.add_le_add hp.2.1 (Nat.add_le_add_right hq.2.1 _),
    max_le (hp.2.2.trans hu) (max_le (hq.2.2.trans hv) he)⟩

theorem atIdx_meets {ι : Type} [Fintype ι] {p : Code A (Table ι B)} {v : ι → B K}
    (i : ι) (hp : Meets (p.run h x) v w b) :
    Meets ((p.atIdx i).run h x) (v i) (w+2) b := by
  simp only [atIdx, run, Meets, bind_val, bind_work, bind_peak, step, hp.1, true_and,
    Nat.max_zero]
  exact ⟨Nat.add_le_add_right hp.2.1 _, hp.2.2⟩


theorem cond_meets {t : Code A Flag} {p q : Code A B} {f : Bool}
    (ht : Meets (t.run h x) f w b)
    (hc : Meets ((if f then p else q).run h x) y w' b') :
    Meets ((cond t p q).run h x) y (w+(1+w')) (max b b') := by
  rw [run]
  cases f <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Meets, bind_val, bind_work, bind_peak, step, ht.1,
      Nat.zero_max] at hc ⊢ <;>
    exact ⟨hc.1, Nat.add_le_add ht.2.1 (Nat.add_le_add_left hc.2.1 _),
      max_le_max ht.2.2 hc.2.2⟩

theorem tab_meets {ι : Type} [Fintype ι] {p : ι → Code A B} {v : ι → B K}
    (hp : ∀ i, Meets ((p i).run h x) (v i) w b) :
    Meets ((tab p).run h x) v (Fintype.card ι * (w+2)) b := by
  rw [run]
  exact Run.tab_meets hp

def loop {ι : Type} (f : ι → Code A A) : List ι → Code A A
  | [] => arg
  | i :: l => (f i).seq (loop f l)

theorem loop_meets {ι : Type} {p : ι → Code A A} (ls : List ι) {x : A K}
    (P : List ι → A K → Prop)
    (step : ∀ (l : List ι) (a : A K) (i : ι), P l a →
      ∃ y : A K, Meets ((p i).run h a) y w b ∧ P (i::l) y)
    {l₀ : List ι} (hx : P l₀ x) :
    ∃ y : A K, Meets ((loop p ls).run h x) y (ls.length*w) b ∧ P (ls.reverse ++ l₀) y := by
  induction ls generalizing l₀ x with
  | nil =>
    exact ⟨x, by simp [loop, run, Meets, Run.pure], by simpa using hx⟩
  | cons i ls ih =>
    obtain ⟨a, ha, hPa⟩ := step _ _ i hx
    obtain ⟨y, hy, hPy⟩ := ih hPa
    refine ⟨y, ?_, by simpa using hPy⟩
    rw [loop, List.length_cons, Nat.succ_mul, Nat.add_comm]
    simpa only [max_self] using seq_meets ha hy

end Code
end Rank2
