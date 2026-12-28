import GMP.Tour.Cycle

/-!
# Ranks in one successor order
-/

namespace GMP.Tour

def bump (n i : ℕ) := if i+1 < n then i+1 else 0

structure Ranks (n : ℕ) (next : ℕ → ℕ) (x : ℕ) (f g : ℕ → ℕ) : Prop where
  perm : Perm n f g
  origin : x < n
  order : ∀ i < n, g i = visit next x i

variable {n x y i : ℕ} {next f g : ℕ → ℕ}

theorem Cycle.ranks (h : Cycle n next) (hx : x < n) : ∃ f, Ranks n next x f (visit next x) := by
  have choose (y : ℕ) : ∃ i, y < n → i < n ∧ visit next x i = y := by
    by_cases hy : y < n
    · obtain ⟨i,hi,eq⟩ := h.onto hx hy
      exact ⟨i,fun _ => ⟨hi,eq⟩⟩
    exact ⟨0,fun lt => (hy lt).elim⟩
  choose f hf using choose
  refine ⟨f,⟨fun y hy => (hf y hy).1,fun i _ => h.inside hx i,
    fun y hy => (hf y hy).2,?_⟩,hx,fun _ _ => rfl⟩
  intro i hi
  exact h.inj hx (hf _ (h.inside hx i)).1 hi (hf _ (h.inside hx i)).2

namespace Ranks

theorem value (h : Ranks n next x f g) (hi : i < n) : f (visit next x i) = i := by
  rw [← h.order i hi,h.perm.right i hi]

theorem inverse (h : Ranks n next x f g) (hy : y < n) : visit next x (f y) = y := by
  rw [← h.order _ (h.perm.forward y hy),h.perm.left y hy]

theorem zero (h : Ranks n next x f g) : f x = 0 := by
  simpa using h.value (show 0 < n from (Nat.zero_le _).trans_lt h.origin)

theorem eq_zero (h : Ranks n next x f g) (hy : y < n) : f y = 0 ↔ y = x := by
  constructor
  · intro eq
    have same := h.inverse hy
    rwa [eq,visit_zero,eq_comm] at same
  rintro rfl
  exact h.zero

theorem follows (h : Ranks n next x f g) (c : Cycle n next) (hy : y < n) :
    f (next y) = bump n (f y) := by
  have a := h.perm.forward _ hy
  have step : next y = visit next x (f y+1) := by rw [visit_succ,h.inverse hy]
  rw [step,bump]
  split
  · next lt => exact h.value lt
  · next last =>
    rw [show f y+1 = n by omega,c.round h.origin,h.zero]

theorem advance (h : Ranks n next x f g) (c : Cycle n next) (hy : y < n)
    (ne : next y ≠ x) : f (next y) = f y + 1 := by
  have nz := mt (h.eq_zero (c.bound _ hy)).mp ne
  rw [h.follows c hy,bump] at nz ⊢
  split <;> simp_all

theorem last (h : Ranks n next x f g) (c : Cycle n next) (hy : y < n)
    (eq : next y = x) : f y+1 = n := by
  have lt := h.perm.forward _ hy
  have step := h.follows c hy
  rw [eq,h.zero,bump] at step
  split at step <;> omega

end Ranks

theorem Cycle.transfer (h : Cycle n next) (p : Perm n f g)
    {other : ℕ → ℕ} (eq : ∀ y < n, other (f y) = f (next y)) :
    Cycle n other := by
  refine ⟨h.pos,?_,?_⟩
  · intro z hz
    have step := eq _ (p.backward z hz)
    rw [p.right _ hz] at step
    exact step ▸ p.forward _ (h.bound _ (p.backward z hz))
  rintro P ⟨z,hz,yes⟩ closed y hy
  have all := h.all (fun x => P (f x))
    ⟨g z,p.backward z hz,by rw [p.right z hz]; exact yes⟩
    (fun x hx ok => by rw [← eq _ hx]; exact closed _ (p.forward _ hx) ok)
  simpa [p.right _ hy] using all _ (p.backward _ hy)

end GMP.Tour
