import NR15.Flag.LaxMerge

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

structure Consistent (κ : Archive F I) : Prop where
  inside : ∀ k a, Has κ k a → a.center ∈ a.domain
  cost : ∀ k a b, Has κ k b → Has κ (k+1) a → a.center = b.center →
    a.bottom = b.bottom + b.width

variable [DecidableEq I]

theorem head_price (c : Consistent κ) (p : Read κ 0 (a::xs)) :
    ∃ b ys, Fold.fold (a::xs) = b::ys ∧ b.center = a.center ∧ b.domain = a.domain ∧
      b.bottom + b.width = a.bottom + a.width := by
  induction xs generalizing a with
  | nil => exact ⟨a,[],rfl,rfl,rfl,rfl⟩
  | cons d xs ih =>
    rw [Read,Nat.zero_add,List.length_cons] at p
    obtain ⟨b,ys,h,x,y,t⟩ := ih p.2
    rw [Fold.fold,h,Fold.insert]
    split
    · rename_i j
      have r := p.2
      rw [Read,Nat.zero_add] at r
      have m := c.cost _ _ _ r.1 p.1 (j.1.trans x)
      exact ⟨_,_,rfl,j.1.symm,j.2.symm,by simp only [joined];omega⟩
    exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem unfold_counts (c : Consistent κ) (p : Read κ 0 xs)
    (h : Counts S (Fold.fold xs) g m) :
    ∃ l ≥ m, Counts S xs g l := by
  induction xs generalizing g m with
  | nil => exact ⟨_,le_rfl,h⟩
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at p
    have w : ∃ l ≥ m, Counts S (a::Fold.fold xs) g l := by
      cases xs with
      | nil => exact ⟨_,le_rfl,h⟩
      | cons d xs =>
        obtain ⟨b,ys,f,x,y,t⟩ := head_price c p.2
        rw [Fold.fold,f,Fold.insert] at h
        rw [f]
        split at h
        · rename_i j
          have r := p.2
          rw [Read,Nat.zero_add] at r
          have u := c.cost _ _ _ r.1 p.1 (j.1.trans x)
          exact h.split j (u.trans t.symm) (by rw [x,y];exact c.inside _ _ r.1)
        exact ⟨_,le_rfl,h⟩
    obtain ⟨l,d,e⟩ := w
    cases e with
    | cons y r =>
      obtain ⟨w,u,v⟩ := ih p.2 r
      exact ⟨_,d.trans (add_le_add_left u _),.cons y v⟩

theorem Agrees.fold (p : Agrees κ S m) (c : Consistent κ)
    (h : Read κ 0 xs) (size : κ.count = xs.length)
    {φ : Archive F I} (r : Read φ 0 (Fold.fold xs)) (s : φ.count = (Fold.fold xs).length) :
    Agrees φ S m := by
  apply (agrees_iff r s).2
  intro v w
  obtain ⟨l,b,d⟩ := unfold_counts c h w
  exact b.trans ((agrees_iff h size).1 p _ d)

end NR15.Flag.Lax
