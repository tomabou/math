import NR15.Flag.LaxAhead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lax
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR15.Height NR15.Tier.Track Finset Classical
variable {F I : Type} [Field F] {κ : Archive F I} {k : ℕ}
  {a b d : Slip F I} {xs ys zs : List (Slip F I)} {S : Set I}
  {u v : ℕ → Option ℤ} {g : I → Option ℤ → Prop}
  {q : Option ℤ} {m l : ℤ} {i : I}

theorem count_to (p : Read κ 0 xs) (r : Counts S xs g m) (h : g = ahead κ u xs.length) :
    ∃ v : ℕ → Option ℤ, (∀ j ≥ xs.length, v j = u j) ∧
      (∀ j < xs.length, v j ≠ none → ∃ i ∈ S, κ.zone j i) ∧
        ∑ k ∈ range xs.length, Height.tally κ v k = m := by
  induction r generalizing u with
  | nil => exact ⟨u,fun _ _ => rfl,by simp,by simp⟩
  | @cons a xs q g m c r ih =>
    rw [Read,Nat.zero_add] at p
    let x : ℕ → Option ℤ := fun j => if j = xs.length then q else u j
    have hi (j) (a : xs.length+1 ≤ j) : x j = u j := ite_eq_right (by omega)
    have top : x xs.length = q := ite_eq_left rfl
    have hg : g = ahead κ x (xs.length+1) := h.trans (ahead_eq κ hi).symm
    have hj : add g q a = ahead κ x xs.length := by rw [advance p.1,top,hg]
    obtain ⟨v,w,d,e⟩ := ih p.2 hj
    have uq := (w _ le_rfl).trans top
    have hg' : ahead κ v (xs.length+1) = g :=
      (ahead_eq κ (fun j r => w j (by omega))).trans hg.symm
    rw [List.length_cons]
    refine ⟨v,fun j t => (w j (Nat.le_of_succ_le t)).trans (hi j t),?_,?_⟩
    · intro j l
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|y
      · rw [uq]
        intro l
        obtain ⟨i,s,z⟩ := c l
        exact ⟨i,s,(p.1.area _).mpr z⟩
      exact d j y
    rw [sum_range_succ,charged p.1,hg',uq,e]

def Agrees (κ : Archive F I) (S : Set I) (m : ℤ) :=
  ∀ u, Touches κ u S → ∑ k ∈ range κ.count, Height.tally κ u k ≤ m

theorem agrees_iff (p : Read κ 0 xs) (h : κ.count = xs.length) :
    Agrees κ S m ↔ ∀ v, Counts S xs (fun _ _ => False) v → v ≤ m := by
  constructor
  · intro a v c
    obtain ⟨u,_,r,t⟩ := count_to (u:=fun _ => none) p c (by rw [← h,ahead_end])
    rw [← h] at r t
    exact t ▸ a u r
  intro a u e
  have w := count_from p e
  rw [← h,ahead_end] at w
  exact a _ w

end NR15.Flag.Lax
