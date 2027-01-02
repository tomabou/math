import NR15.Flag.LaxReads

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

variable [DecidableEq I]

theorem merge_paid (h : Joins a b) :
    paid g q (joined a b) ↔ paid g (Height.lower q b.width) a := by
  cases q with
  | none => simp [paid,Height.lower]
  | some x =>
    simp only [paid,Height.lower,Option.map_some,Option.some_ne_none,false_or,h.2,
      joined,sub_add_eq_sub_sub]

theorem merge_meet (c : a.bottom = b.bottom + b.width) :
    meet q (joined a b).bottom (joined a b).width ≤
      meet q b.bottom b.width + meet (Height.lower q b.width) a.bottom a.width := by
  cases q with
  | none => simp [Height.lower,Height.meet]
  | some x =>
    simp only [Height.meet,Height.lower,Option.map_some,joined]
    split_ifs <;> omega

theorem add_join (h : Joins a b) :
    add g q (joined a b) = add (add g (Height.lower q b.width) a) q b := by
  funext i t
  by_cases y : i ∈ b.domain <;> simp [add,joined,y,h.2]

theorem Counts.split (r : Counts S (joined a b::xs) g m)
    (h : Joins a b) (c : a.bottom = b.bottom + b.width) (w : b.center ∈ b.domain) :
    ∃ l ≥ m, Counts S (a::b::xs) g l := by
  cases r with
  | @cons _ _ q _ x y z =>
    have y₁ : chosen S q b := y
    have y₂ : chosen S (Height.lower q b.width) a := by
      intro t
      obtain ⟨i,l,p⟩ := y₁ (by rintro rfl; exact t rfl)
      exact ⟨i,l,h.2.symm ▸ p⟩
    rw [add_join h] at z
    refine ⟨_,?_,.cons y₂ (.cons y₁ z)⟩
    have p : paid (add g (Height.lower q b.width) a) q b := by
      refine Or.inr ⟨_,w,?_⟩
      simp [add,h.2,w]
    unfold charge
    rw [ite_eq_left p,if_congr (merge_paid h) rfl rfl]
    have := merge_meet (q:=q) c
    omega

end NR15.Flag.Lax
