import GMP.Time.Search.MiniMeaning

/-!
# Selecting a pair without a primitive vector comparison
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Choice := Bool × ℕ × ℕ

def Picks (k : ℕ) (R : Rel) (o : Choice) :=
  (o.1 = true → o.2.1 < k ∧ o.2.2 < k ∧ R o.2.1 o.2.2) ∧
  (o.1 = false → ∀ i < k, ∀ j < k, ¬ R i j)

variable {k a i j : ℕ} {R S : Rel} {t : Kit} {o : Choice}

theorem Picks.congr (p : Picks k R o) (eq : ∀ i < k, ∀ j < k, R i j ↔ S i j) :
    Picks k S o := by
  constructor
  · intro h
    obtain ⟨x,y,v⟩ := p.1 h
    exact ⟨x,y,(eq _ x _ y).mp v⟩
  exact fun h i hi j hj s => p.2 h i hi j hj ((eq _ hi _ hj).mpr s)

theorem Picks.live (p : Picks k R o) (hi : i < k) (hj : j < k) (m : R i j) : o.1 = true :=
  Bool.eq_true_of_not_eq_false (fun n => p.2 n _ hi _ hj m)

theorem Kit.Valid.pick (v : Kit.Valid k t) (u : Represents k a R) :
    Picks k R (Mini.pick (t,a)).1 := by
  have e := (v.decode u.small u.small).boolean.first
  let w := (inspect (t,a,a)).1.1.1.2.2
  have eq : (Mini.pick (t,a)).1 = (decide (0 < w),(w-1)/k,(w-1)%k) := by
    simp only [Mini.pick,Cost.bind,Cost.sub,xy_eq,v.rows,Cost.lt,ret,w]
  rw [eq]
  constructor
  · intro h
    have nz : w ≠ 0 := (of_decide_eq_true h : 0 < w).ne'
    obtain ⟨bound,edge⟩ := e.chosen nz
    obtain ⟨i,j,_⟩ := coordinates bound
    exact ⟨i,j,(u.read _ i _ j).mp edge.1⟩
  intro h i hi j hj g
  have z : w = 0 := by
    have no : ¬0 < w := of_decide_eq_false h
    omega
  have edge := (u.read i hi j hj).mpr g
  apply e.empty z _ (cell_lt hi hj)
  rw [flatten,(split_cell hj).1,(split_cell hj).2]
  exact ⟨edge,edge⟩

def nonempty (z : Kit × ℕ) := Cost.bind (pick z) fun p => ret p.1
theorem nonempty_expr : Expr Bit nonempty := by certify_cost [pick_expr]
theorem nonempty_cost (z : Kit × ℕ) : (nonempty z).2 = 16 := rfl

theorem Kit.Valid.nonempty (v : Kit.Valid k t) (u : Represents k a R) :
    (Mini.nonempty (t,a)).1 = true ↔ ∃ i < k, ∃ j < k, R i j := by
  have h := v.pick u
  constructor
  · intro yes
    obtain ⟨p,q,e⟩ := h.1 yes
    exact ⟨_,p,_,q,e⟩
  rintro ⟨i,hi,j,hj,g⟩
  exact h.live hi hj g

end GMP.Search.Mini

