import GMP.Trail.Search

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

variable {p : Bank} {d : Atlas} {z : Index}
  {q : Window} {x : Job}

theorem proceed_zero (x : Job) : proceed x 0 = ((x.1.1.1+1,x),1) := rfl

theorem proceed_step (x : Job) (n : ℕ) :
    let w := proceed x n
    proceed x (n+1) =
      ((w.1.1,w.1.2.1,advance (n,w.1.2)), w.2 + (advance_code.run (n,w.1.2)).2 + 3) := by
  unfold proceed
  rw [Cost.loop_succ]
  change (((_,(tick _).1)), _ + (tick _).2 + 2) = _
  rw [tick_eq]
  simp only [Nat.add_assoc]

theorem search_eq (x : Job) :
    let w := proceed x (x.1.1.1+1)
    search x = (w.1.2,w.2+3) := by
  simp only [search,Cost.bind,Cost.add,sweep,proceed,ret]
  exact Prod.ext rfl (by dsimp; omega)

theorem stays (x : Job) (n : ℕ) : (proceed x n).1.2.1 = x.1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [proceed_step]; exact ih

theorem search_unchanged (x : Job) : (search x).1.1 = x.1 := by
  rw [search_eq]
  exact stays _ _

theorem search_price :
    ∃ c, ∀ x, (search x).2 ≤ c*(x.1.1.1+1) := by
  obtain ⟨c,rate⟩ := advance_code.bounded
  refine ⟨c+7,fun x => ?_⟩
  have h (n) : (proceed x n).2 ≤ 1+(c+3)*n := by
    induction n with
    | zero => rw [proceed_zero]; simp
    | succ n ih =>
      rw [proceed_step,Nat.mul_succ]
      have := rate (n,(proceed x n).1.2)
      dsimp only
      omega
  rw [search_eq]
  dsimp only
  have := h (x.1.1.1+1)
  rw [Nat.add_mul] at this ⊢
  omega

def pass (z : Index) (q : Window) (k i : ℕ) :=
  let p := jumpAt z.2 k i
  if accepts z q p.2.1 then p.1 else i

theorem search_induct (P : ℕ → ℕ → Prop) (init : P (z.1+1) i)
    (step : ∀ k ≤ z.1, ∀ j, P (k+1) j → P k (pass z q k j)) :
    P 0 (search ((z,q),i)).1.2 := by
  let x : Job := ((z,q),i)
  have h (n) (hn : n ≤ z.1+1) : P (z.1+1-n) (proceed x n).1.2.2 := by
    induction n with
    | zero => exact init
    | succ n ih =>
      have prev := ih (by omega)
      rw [show z.1+1-n = z.1-n+1 by omega] at prev
      rw [proceed_step,show z.1+1-(n+1)=z.1-n by omega]
      have no : (proceed x n).1.2.1 = (z,q) := stays x n
      dsimp only [advance]
      rw [no]
      exact step _ (Nat.sub_le _ _) _ prev
  have last := h (z.1+1) le_rfl
  rw [Nat.sub_self] at last
  rw [search_eq]
  exact last

end GMP.Trail
