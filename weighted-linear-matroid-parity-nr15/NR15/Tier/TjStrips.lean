import NR53.ArchiveCost
/-! Directory of consecutive batches of saves. Only the last
batch can be shortened or removed by an ordinary pop. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Chamber.Strips
open NR53 Front.Archive
variable {X : Type} {h n i j k m : ℕ} {x y : Mem (ℕ × X)}
    {r s : ℕ → X → Prop} {a : X}

def above (x : Mem (ℕ × X)) (k i : ℕ) := decide (k < (x i).1)
def locate (n : ℕ) (x : Mem (ℕ × X)) (k : ℕ) := cut n (above x k) - 1

structure Good (n h : ℕ) (x : Mem (ℕ × X)) (r : ℕ → X → Prop) : Prop where
  live : 0 < h → 0 < n
  bounds : ∀ j, j < n → (x j).1 < h
  first : 0 < n → (x 0).1 = 0
  order : ∀ i j, i < j → j < n → (x i).1 < (x j).1
  read : ∀ i j, j < n → (x j).1 ≤ i → i < h →
    (j+1 < n → i < (x (j+1)).1) → r i (x j).2

theorem empty (x : Mem (ℕ × X)) (r : ℕ → X → Prop) : Good 0 0 x r :=
  ⟨id,fun _ a => (Nat.not_lt_zero _ a).elim,fun p => (Nat.not_lt_zero _ p).elim,
    fun _ _ _ p => (Nat.not_lt_zero _ p).elim,fun _ _ p => (Nat.not_lt_zero _ p).elim⟩

theorem Good.congr (v : Good n h x r) (p : ∀ i < n, x i = y i)
    (e : ∀ i < h, ∀ z, r i z → s i z) : Good n h y s := by
  refine ⟨v.live,fun j q => by rw [← p _ q];exact v.bounds _ q,
    fun a => by rw [← p _ a];exact v.first a,?_,?_⟩
  · intro i j a b
    rw [← p _ b,← p _ (a.trans b)]
    exact v.order _ _ a b
  intro i j a b l u
  rw [← p _ a] at b ⊢
  exact e _ l _ (v.read _ _ a b l (fun q => by rw [p _ q];exact u q))

theorem Good.top (v : Good n h x r) (a : 0 < h) : r (h-1) (x (n-1)).2 := by
  have p := v.live a
  exact v.read _ _ (by omega) (Nat.le_sub_one_of_lt (v.bounds _ (by omega))) (by omega)
    (fun q => False.elim (by omega))

theorem Good.lookup (v : Good n h x r) (a : k < h) : r k (x (locate n x k)).2 := by
  have p := v.live (Nat.zero_lt_of_lt a)
  have q : Split n (above x k) (cut n (above x k)) := by
    apply split_of_monotone
    intro i j b e u
    rcases b.eq_or_lt with rfl|b
    · exact u
    exact decide_eq_true ((of_decide_eq_true u).trans (v.order _ _ b e))
  have l := q.bound
  have y : 0 < cut n (above x k) := by
    by_contra! w
    have z := q.after _ w p
    simp [above,v.first p] at z
  unfold locate
  refine v.read _ _ (by omega) ?_ a ?_
  · have b := q.before _ (Nat.sub_lt y Nat.one_pos)
    simpa [above] using b
  intro z
  exact of_decide_eq_true (q.after _ (by omega) z)

end NR15.Chamber.Strips
