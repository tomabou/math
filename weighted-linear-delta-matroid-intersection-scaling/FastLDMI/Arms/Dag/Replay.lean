import FastLDMI.Arms.Dag.Deck

/-! # Reading the first nonzero report by following its stack -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}
    {T : List (I × I)} {S : List (Script I K)}
    {tag : I × I} {m : List (Mark I K)} {v : Label I K}
    {l r : List (Label I K)} {t w : Finset I} {a b : ℕ}

inductive Replay (M : I → Symbol I K) :
    List (Mark I K) → Finset I → ℕ → Finset I → ℕ → Prop
  | nil {t a} : Replay M [] t a t a
  | add {m t a w b i} : Replay M m (insert i t) (a+1) w b →
      Replay M (.add i :: m) t a w b
  | climb {m t a w b s u} {x : Symbol I K} :
      Climb (view M 0) s (x.atRow 0) u → Replay M m (t ∪ u) (a+u.card) w b →
      Replay M (.climb s x :: m) t a w b

inductive Leading (ρ : I → K) (v : Label I K) : List (Label I K) → Prop
  | head {l} : v.2.f.val ρ ≠ 0 → Leading ρ v (v :: l)
  | skip {l} {u : Label I K} : u.2.f.val ρ = 0 → Leading ρ v l → Leading ρ v (u :: l)

section
omit [Fintype I] [LinearOrder I]

theorem Leading.mem (a : Leading ρ v l) : v ∈ l := by induction a <;> simp_all

theorem Leading.ne (a : Leading ρ v l) : v.2.f.val ρ ≠ 0 := by
  induction a with
  | head k => exact k
  | skip _ _ ih => exact ih

theorem Leading.append (a : Leading ρ v (l ++ r)) :
    Leading ρ v l ∨ QuietList ρ l ∧ Leading ρ v r := by
  induction l with
  | nil => exact Or.inr ⟨by simp [QuietList],a⟩
  | cons x l ih =>
    cases a with
    | head p => exact Or.inl (.head p)
    | skip h e =>
      rcases ih e with z|⟨k,n⟩
      · exact Or.inl (.skip h z)
      exact Or.inr ⟨fun v m => (List.mem_cons.mp m).elim (fun y => y.symm ▸ h)
        (k _),n⟩

theorem Leading.extend (a : Leading ρ v l) {r} :
    Leading ρ v (l ++ r) := by
  induction a with
  | head n => exact .head n
  | skip k _ ih => exact .skip k ih

theorem Leading.exists (n : ¬QuietList ρ l) : ∃ v, Leading ρ v l := by
  induction l with
  | nil => exact (n (by simp [QuietList])).elim
  | cons v l ih =>
    by_cases k : v.2.f.val ρ = 0
    · obtain ⟨u,p⟩ := ih (fun e => n (fun x m => (List.mem_cons.mp m).elim
        (fun y => y.symm ▸ k) (e _)))
      exact ⟨_,.skip k p⟩
    exact ⟨_,.head k⟩

end

omit [Fintype I] in
theorem Script.read (e : Leading ρ v (P.deck m tag))
    (r : Replay M v.2.stack ∅ 0 w b) :
    ∃ t a, Win M ρ P t a ∧ Replay M m t a w b := by
  induction P generalizing m with
  | empty => cases e
  | say =>
    have h := e.mem
    rw [deck,List.mem_singleton] at h
    have n := e.ne
    subst v
    exact ⟨_,_,.say n,r⟩
  | fork _ _ ih g =>
    rw [deck] at e
    rcases e.append with l|⟨k,y⟩
    · obtain ⟨_,_,a,d⟩ := ih l
      exact ⟨_,_,.left a,d⟩
    obtain ⟨_,_,a,d⟩ := g y
    exact ⟨_,_,.right (Script.quiet.mp k) a,d⟩
  | add i _ ih =>
    obtain ⟨_,_,a,d⟩ := ih (m := .add i :: m) e
    cases d with
    | add n => exact ⟨_,_,.add a,n⟩
  | lift s x _ ih =>
    obtain ⟨_,_,a,d⟩ := ih (m := .climb s x :: m) e
    cases d with
    | climb u n => exact ⟨_,_,.lift a u,n⟩

end FastLDMI.Arms.Dag
