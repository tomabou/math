import NR15.Sponsor.Fund

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}

theorem Path.keep (D : DAG S H w e) (z : Path S w e t p j k) (y : Free w e t p i)
    (r : fund t p i m i < t*w i) : Path S w e t (fund t p i m) j k := by
  induction z with
  | refl x => exact .refl x
  | @edge u v g =>
    obtain ⟨l,b₀,d₀,_,_,_⟩ := D.blocked v g
    have ne : u ≠ i := fun x => g (x ▸ y)
    let q := fund t p i m
    have s : q u = p u := store_other _ _ ne
    have w₀ : top t q u = top t p u := by rw [top,top,s]
    have a₀ : q (wait w e t p u) < t*w (wait w e t p u) := by
      by_cases o : wait w e t p u = i
      · rw [o];exact r
      exact (store_other _ _ o).trans_lt d₀
    have z : wait w e t q u = wait w e t p u := by
      rw [l] at a₀
      exact (show wait w e t q u = e u (top t p u) by unfold wait;dsimp; rw [s,w₀,ite_eq_left ⟨b₀,a₀⟩]).trans l.symm
    rw [← z]
    exact .edge v (fun e₀ => g (z.symm.trans e₀))
  | trans _ _ a₀ b₀ => exact a₀.trans b₀

def refresh (w : Mem ℕ) (t : ℕ) (q : Mem ℕ) (i : ℕ) (b : Pin) :=
  if q i < t*w i then b else clear

theorem Cache.fund (D : SetUp S H w e n h t a) (C : Cache S H w e n h t p b)
    (y : Free w e t p i) :
    Cache S H w e n h t (fund t p i m) (refresh w t (fund t p i m) i b) := by
  unfold refresh
  split
  next r => exact ⟨C.valid,C.heavy,fun _ v => (C.path _ v).keep D.toDAG y r⟩
  exact .empty D.toDAG D.depth

def load (S : Finset ℕ) (p : Mem ℕ) := ∑ i ∈ S, p i
def due (S : Finset ℕ) (t : ℕ) (d p : Mem ℕ) :=
  ∑ i ∈ S, min (t*d i) (p i)
def fully (S : Finset ℕ) (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) :=
  S.filter fun i => t*w i ≤ p i
def paid (S H : Finset ℕ) (w : Mem ℕ) (t : ℕ) (p : Mem ℕ) :=
  load S (top t p) + H.card*(fully S w t p).card

theorem reset_le (D : SetUp S H w e n h t a) (_L : Limit S w t p) :
    paid S H w t p ≤ 2*load S (top t p) := by
  have g : H.card*(fully S w t p).card ≤ load S (top t p) := by
    rw [mul_comm,← smul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum (g:=top t p) ?_) (sum_le_sum_of_subset (filter_subset ..))
    intro j u
    obtain ⟨v,y⟩ := mem_filter.mp u
    exact (D.length j v).le.trans ((Nat.le_div_iff_mul_le D.rate).mpr (by rwa [mul_comm]))
  unfold paid;omega


end NR15.Sponsor
