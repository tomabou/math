import NR15.Tier.TjStrips
set_option autoImplicit false
noncomputable section
namespace NR15.Chamber.Strips
open NR53 Front.Archive
variable {X : Type} {h n i j k m : ℕ} {x y : Mem (ℕ × X)}
    {r s : ℕ → X → Prop} {a : X}

theorem Good.snoc (v : Good n h x r) (e : h < m) (q : y n = (h,a))
    (old : ∀ i < n, y i = x i)
    (p : ∀ i < h, ∀ z, r i z → s i z)
    (g : ∀ i, h ≤ i → i < m → s i a) : Good (n+1) m y s := by
  have l := v.congr (fun i b => (old i b).symm) p
  have z : (y n).1 = h := congrArg Prod.fst q
  refine ⟨fun _ => Nat.succ_pos _,?_,?_,?_,?_⟩
  · intro j r
    rcases Nat.lt_succ_iff.mp r |>.eq_or_lt with rfl|r
    · exact z.trans_lt e
    exact (l.bounds _ r).trans e
  · intro _
    by_cases r : n = 0
    · subst n
      exact z.trans (Nat.eq_zero_of_not_pos (mt v.live (lt_irrefl _)))
    exact l.first (Nat.pos_of_ne_zero r)
  · intro i j p r
    rcases Nat.lt_succ_iff.mp r |>.eq_or_lt with rfl|r
    · exact (l.bounds _ p).trans_eq z.symm
    exact l.order _ _ p r
  intro i j w u b c
  rcases Nat.lt_succ_iff.mp w |>.eq_or_lt with rfl|w
  · rw [q];exact g i (z.symm.trans_le u) b
  have h₀ := c (Nat.succ_lt_succ w)
  have k : i < h := by
    rcases lt_or_eq_of_le (show j+1 ≤ n from w) with a|a
    · exact h₀.trans (l.bounds _ a)
    rwa [a,z] at h₀
  exact l.read _ _ w u k (fun _ => h₀)

theorem Good.single (e : 0 < h) (q : x 0 = (0,a))
    (g : ∀ i, i < h → r i a) : Good 1 h x r :=
  (empty x r).snoc e q (fun _ _ => rfl) (fun _ _ _ => id) (fun _ _ => g _)

def reduced (n h : ℕ) (x : Mem (ℕ × X)) :=
  if (x (n-1)).1 = h-1 then n-1 else n

theorem Good.reduced (v : Good n h x r) (e : 0 < h) :
    Good (Strips.reduced n h x) (h-1) x r := by
  have l := v.live e
  have y : Strips.reduced n h x ≤ n := by unfold Strips.reduced;split <;> omega
  have p (i) (b : i < Strips.reduced n h x) : (x i).1 < h-1 := by
    have g := v.bounds i (b.trans_le y)
    by_cases u : (x (n-1)).1 = h-1
    · rw [Strips.reduced,ite_eq_left u] at b
      exact (v.order _ _ b (by omega)).trans_eq u
    by_cases q : i = n-1
    · rw [q] at g ⊢;omega
    exact (v.order i (n-1) (by omega) (by omega)).trans_le
      (Nat.le_sub_one_of_lt (v.bounds _ (by omega)))
  refine ⟨?_,p,fun i => v.first (i.trans_le y),fun i j a b => v.order _ _ a (b.trans_le y),?_⟩
  · intro z
    unfold Strips.reduced
    have b := v.first l
    split
    next a =>
      by_contra! r
      rw [show n-1 = 0 by omega,b] at a
      omega
    exact l
  intro i j b q r u
  refine v.read i j (b.trans_le y) q (by omega) ?_
  intro k
  by_cases m : j+1 < Strips.reduced n h x
  · exact u m
  unfold Strips.reduced at b m
  split at b
  next a =>
    rw [ite_eq_left a] at m
    rwa [show j+1 = n-1 by omega,a]
  next a =>
    rw [ite_eq_right a] at m
    contradiction

end NR15.Chamber.Strips
