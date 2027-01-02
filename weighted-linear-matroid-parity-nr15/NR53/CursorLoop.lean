import NR53.Cursor

/-! The limits may increase during a scan. We charge the visited
indices against the final lengths, and do not charge a missing suffix. -/
set_option autoImplicit false
namespace NR53.Cursor
open Finset UMP.HI
variable {F X Y S V : Type} [Field F] [DecidableEq F]
variable {D : Task S V Y} {a : X} {n i k : ℕ}
  {P : ℕ → S → Prop} {f : ℕ → S → Result S V}
  {L : S → ℕ} {w : ℕ → S → ℕ}
  {s t u : S}

structure Line (D : Task S V Y) (n : ℕ) (P : ℕ → S → Prop) (f : ℕ → S → Result S V)
    (L : S → ℕ) (w : ℕ → S → ℕ) : Prop where
  skip : ∀ i s, P i s → ∀ j, L s ≤ j → j < n → f j s = .done s
  next : ∀ i s, P i s → i < n → ∀ t, f i s = .done t → P (i+1) t
  lengths : ∀ s t, D.After s t → L s ≤ L t
  atLeast : ∀ i s, 1 ≤ w i s
  budgets : ∀ i s t, D.After s t → w i s ≤ w i t

def charge (L : S → ℕ) (w : ℕ → S → ℕ) (i : ℕ) (s : S) :=
  1 + ((∑ j ∈ range (L s), w j s) - (∑ j ∈ range i, w j s))

theorem charge_pos (L : S → ℕ) (w : ℕ → S → ℕ) (i : ℕ) (s : S) :
    1 ≤ charge L w i s := Nat.le_add_right _ _

theorem Line.consume (z : Line D n P f L w)
    (ht : D.After s t) (hu : D.After t u) (p : i < L s) :
    D.cost s t (w i t) + D.cost t u (charge L w (i+1) u) ≤
      D.cost s u (charge L w i u) := by
  apply Task.add_cost ht hu
  have sub : range (i+1) ⊆ range (L u) :=
    range_mono (p.trans_le (z.lengths _ _ (ht.trans hu)))
  have h : (∑ j ∈ range (i+1), w j u) ≤ ∑ j ∈ range (L u), w j u :=
    sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
  have := z.budgets i _ _ hu
  unfold charge
  rw [sum_range_succ] at h ⊢
  omega

theorem Line.silent (z : Line D n P f L w) (p : P i s) (m : L s ≤ i) (h : i+k ≤ n) :
    sweep (fun j => f (i+j)) k s = .done s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweep,ih (by omega)]
    exact z.skip i s p _ (by omega) (by omega)

theorem payStep {b c m t h v j : ℕ}
    (ver : t ≤ b*m) (tail : h ≤ (b+c)*v) (one : 1 ≤ m) (test : j ≤ c) :
    j+t+h ≤ (b+c)*(m+v) := by
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add (by have := Nat.mul_le_mul_left c one; rw [Nat.mul_one] at this; omega)
    tail

/-! A live row can grow while the body is running. An encounter in a
nested call stops the entire enclosing row. -/
section
variable {b : Part F (X × ℕ) Y} {g : Quick F (Point X Y) Bool}

structure Checks (D : Task S V Y) (a : X) (g : Quick F (Point X Y) Bool)
    (P : ℕ → S → Prop) (L : S → ℕ) : Prop where
  read : ∀ i s y, P i s → D.current s y → (g.val ((a,i),y) = true ↔ i < L s)
  halt : ∀ i s k u v y, D.found s k u v y → g.val ((a,i),y) = false

theorem stop_walk {y : Y} (h : g.val ((a,i),y) = false) :
    (b.walk g a i k y).1 = y ∧ (b.walk g a i k y).2 ≤ g.ceiling + 5 := by
  cases k with
  | zero => rw [Part.walk_zero]; exact ⟨rfl,by dsimp; omega⟩
  | succ k =>
    rw [Part.walk_stop _ _ _ _ _ _ h]
    exact ⟨rfl,Nat.add_le_add_right (g.time _) _⟩

theorem stop_check {y : Y} (h : D.current s y) {k : ℕ}
    (e : k = 0 ∨ g.val ((a,i),y) = false) :
    D.OK s (.done s) (b.factor+(g.ceiling+9)) (charge L w i) (b.walk g a i k y) := by
  have lo := D.positive s s (charge_pos L w i s)
  have bound := Nat.mul_le_mul_left (b.factor + (g.ceiling+9)) lo
  rw [Nat.mul_one] at bound
  rcases e with rfl|e
  · rw [Part.walk_zero]
    exact ⟨h,D.same _,Nat.le_trans (show 1 ≤ b.factor+(g.ceiling+9) by omega) bound⟩
  · obtain ⟨v,l⟩ := stop_walk (b := b) (k := k) e
    exact ⟨by rw [v]; exact h,D.same _,l.trans ((show g.ceiling+5 ≤ b.factor+(g.ceiling+9)
      by omega).trans bound)⟩

theorem after_hit {y : Y} {u v : V} {j : ℕ} (c : Checks D a g P L) (h : D.found s j u v y) :
    D.OK s (.hit s j u v) (b.factor+(g.ceiling+9)) (charge L w i)
      (b.walk g a i k y) := by
  obtain ⟨u,l⟩ := stop_walk (b := b) (k := k) (c.halt i _ _ _ _ _ h)
  have lo := D.positive s s (charge_pos L w i s)
  refine ⟨by rw [u]; exact h,D.same _,l.trans ?_⟩
  have z := Nat.mul_le_mul_left (b.factor + (g.ceiling+9)) lo
  rw [Nat.mul_one] at z
  exact (show g.ceiling+5 ≤ b.factor+(g.ceiling+9) by omega).trans z

/-! Peel a single step, collecting both the time of the guarded body
and the time of its continuation. -/
theorem Line.join (z : Line D n P f L w)
    {v e : Result S V} {B G j : ℕ} {r q : Y × ℕ} (p : i < L s)
    (h : D.OK s v B (w i) r) (t : D.OK v.state e (B+G) (charge L w (i+1)) q)
    (c : j ≤ G) :
    D.OK s e (B+G) (charge L w i) (q.1,j+r.2+q.2) := by
  obtain ⟨_,ht,ct⟩ := h
  obtain ⟨a,hu,cu⟩ := t
  exact ⟨a,ht.trans hu,(payStep ct cu (D.positive _ _ (z.atLeast i _)) c).trans
    (Nat.mul_le_mul_left _ (z.consume ht hu p))⟩

theorem Line.walk (z : Line D n P f L w) (c : Checks D a g P L)
    (use : ∀ i s, i < n → P i s → D.Runs b (a,i) s (f i s) (w i))
    (y : Y) (v : P i s) (r : D.current s y) (m : i+k ≤ n) :
    D.OK s (sweep (fun j => f (i+j)) k s) (b.factor+(g.ceiling+9)) (charge L w i)
      (b.walk g a i k y) := by
  induction k generalizing s i y with
  | zero => exact stop_check r (.inl rfl)
  | succ k ih =>
    by_cases p : i < L s
    · have e := (c.read i _ _ v r).mpr p
      have idx : i < n := by omega
      have head := use i s idx v y r
      rw [sweep_cons,Part.walk_step _ _ _ _ _ _ e]
      dsimp only [Nat.add_zero]
      simp only [← Nat.add_assoc i _ _,show ∀ j, i+j+1 = i+1+j by intro j; omega]
      apply z.join p head _ (Nat.add_le_add_right (g.time _) _)
      cases eq : f i s with
      | done t =>
        rw [eq] at head
        exact ih _ (z.next _ _ v idx _ eq) head.1 (by omega)
      | hit t j u v =>
        rw [eq] at head
        exact after_hit c head.1
    · rw [z.silent v (le_of_not_gt p) m]
      exact stop_check r (.inr (Bool.eq_false_iff.mpr ((c.read i _ _ v r).not.mpr p)))

/-! A compositional cost rule for an ascending sweep. The limit need
only be an upper bound for the nontrivial work in the current state. -/
section
variable {d : Quick F X ℕ}

theorem Line.runs (z : Line D n P f L w) (c : Checks D a g P L)
    (cap : d.val a = n)
    (step : ∀ i s, i < n → P i s → D.Runs b (a,i) s (f i s) (w i))
    (start : P 0 s) :
    D.Runs (b.loop g d) a s (sweep f n s)
      (fun t => 1 + ∑ i ∈ range (L t), w i t) := by
  intro y r
  have q := z.walk c step y start r (k := n) (by omega)
  simp only [Nat.zero_add] at q
  rw [Part.initial,cap]
  obtain ⟨a',v,h⟩ := q
  refine ⟨a',v,?_⟩
  have m := D.positive s (sweep f n s).state (charge_pos L w 0 (sweep f n s).state)
  have e := Nat.mul_le_mul_left (d.ceiling+1) m
  rw [Nat.mul_one] at e
  have u := (show 1+(d.code.run a).2 ≤ d.ceiling+1 by have := d.time a; omega).trans e
  have x := Nat.add_le_add u h
  rw [Nat.add_comm _ ((b.factor+_)*_),← Nat.add_mul] at x
  simpa only [Part.loop,charge,range_zero,sum_empty,Nat.sub_zero] using x

theorem Line.constant {v : S → ℕ} (z : Line D n P f L (fun _ => v))
    (c : Checks D a g P L) (cap : d.val a = n)
    (step : ∀ i s, i < n → P i s → D.Runs b (a,i) s (f i s) v)
    (start : P 0 s) :
    D.Runs (b.loop g d) a s (sweep f n s) (fun t => 1+L t*v t) := by
  simpa using z.runs c cap step start

end

end

end NR53.Cursor
