import NR15.Flag.LaxCounts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lax.Selective
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR15.Height NR15.Tier.Track Finset Classical
variable {F I : Type} [Field F] {κ : Archive F I} {k : ℕ}
  {a b d : Slip F I} {xs ys zs : List (Slip F I)} {S : Set I → Prop}
  {u v : ℕ → Option ℤ} {g : I → Option ℤ → Prop}
  {q : Option ℤ} {m l : ℤ} {i : I}


def Takes (κ : Archive F I) (u : ℕ → Option ℤ) (S : Set I → Prop) :=
  ∀ k < κ.count, u k ≠ none → S (κ.zone k)

def chosen (S : Set I → Prop) (q : Option ℤ) (a : Slip F I) :=
  q ≠ none → S a.domain

inductive Counts (S : Set I → Prop) : List (Slip F I) → (I → Option ℤ → Prop) → ℤ → Prop
  | nil {g : I → Option ℤ → Prop} : Counts S [] g 0
  | cons {a : Slip F I} {xs : List (Slip F I)} {q : Option ℤ} {g : I → Option ℤ → Prop} {m : ℤ} (c : chosen S q a) (e : Counts S xs (add g q a) m) :
      Counts S (a::xs) g (m + charge g q a)

theorem count_from (p : Read κ 0 xs) (r : Takes κ u S) :
    Counts S xs (ahead κ u xs.length) (∑ k ∈ range xs.length, Height.tally κ u k) := by
  induction xs with
  | nil => rw [List.length_nil,range_zero,sum_empty];exact .nil
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at p
    rw [List.length_cons,sum_range_succ,charged p.1]
    have b := ih p.2
    rw [advance p.1] at b
    refine .cons ?_ b
    intro w
    rw [← show (κ.zone xs.length : Set I) = a.domain from Set.ext p.1.area]
    exact r _ p.1.valid w

theorem count_to (p : Read κ 0 xs) (r : Counts S xs g m) (h : g = ahead κ u xs.length) :
    ∃ v : ℕ → Option ℤ, (∀ j ≥ xs.length, v j = u j) ∧
      (∀ j < xs.length, v j ≠ none → S (κ.zone j)) ∧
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
        rw [show (κ.zone xs.length : Set I) = a.domain from Set.ext p.1.area]
        exact c l
      exact d j y
    rw [sum_range_succ,charged p.1,hg',uq,e]

def Agrees (κ : Archive F I) (S : Set I → Prop) (m : ℤ) :=
  ∀ u, Takes κ u S → ∑ k ∈ range κ.count, Height.tally κ u k ≤ m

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


variable [DecidableEq I]
theorem Counts.split (r : Counts S (joined a b::xs) g m)
    (h : Joins a b) (c : a.bottom = b.bottom + b.width) (w : b.center ∈ b.domain) :
    ∃ l ≥ m, Counts S (a::b::xs) g l := by
  cases r with
  | @cons _ _ q _ x y z =>
    have y₁ : chosen S q b := y
    have y₂ : chosen S (Height.lower q b.width) a := by
      intro t
      rw [h.2]
      exact y₁ (by rintro rfl; exact t rfl)
    rw [add_join h] at z
    refine ⟨_,?_,.cons y₂ (.cons y₁ z)⟩
    have p : paid (add g (Height.lower q b.width) a) q b := by
      refine Or.inr ⟨_,w,?_⟩
      simp [add,h.2,w]
    unfold charge
    rw [ite_eq_left p,if_congr (merge_paid h) rfl rfl]
    have := merge_meet (q:=q) c
    omega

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


end NR15.Flag.Lax.Selective
