import FastLDMI.Arms.Dag.Fuel

/-! # Recursive calls and their termination arguments -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R g h : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K}

def Ends (M : I → Symbol I K) (A : Finset I) (φ : I → I)
    (L s : Finset I) (i : I) (x : Symbol I K) (t : Finset I) (j : I) :=
  ∃ J w b P, Duel M A φ L s i x t j J w b P

def Calls (M : I → Symbol I K) (A : Finset I) (φ : I → I) (n : ℕ) :=
  ∀ {L s i x t j}, Matchup (view M 0) A L φ s i ((x : Symbol I K).atRow 0) t j →
    (free L s t i).card < n → Ends M A φ L s i x t j

namespace Matchup
variable (m : Matchup (view M 0) A L φ s i (x.atRow 0) t j)
    (v : Ordinary A ((x.mask t).atRow 0))
    (l : Last L ((x.mask t).atRow 0) (view M 0 j) k)
    (ih : Calls M A φ (free L s t i).card)
include m v l ih

theorem run_zero (y : (M j).r k = 0) : Ends M A φ L s i x t j := by
  by_cases n : k ∈ A
  · obtain ⟨g,a,h,b,d⟩ := arrange (color A φ (φ k)) (φ k) t j
    have f := d.matchup m.paint (m.paint.root (m.paint.fixed k n))
      m.early (m.first_away l n)
    obtain ⟨R,w,c,P,u⟩ := ih (x := M a) f (m.smaller_pair l n d)
    obtain ⟨e,r,g⟩ := (d.restore m.paint (m.paint.root (m.paint.fixed k n))
      m.early (m.first_away l n) (u.safe 0)).silence P.silent_zero
    have b₁ := (m.trim e.sub r).after_zero (l.trim e.sub (r n)) n g
    have h₁ : (free R s w i).card < (free L s t i).card :=
      m.smaller l e.sub le_rfl (.inl (g.right.trans subset_union_right))
        (.inl (mem_union_right _ (g.left (mem_color.mpr ⟨n,rfl⟩))))
    obtain ⟨_,_,_,_,q⟩ := ih b₁ h₁
    exact ⟨_,_,_,_,.pair v l y n d u q⟩
  obtain ⟨p,e⟩ := m.shrink l n
  obtain ⟨_,_,_,_,q⟩ := ih p e
  exact ⟨_,_,_,_,.omitZero v l y n q⟩

theorem run_temp (y : (M j).r k ≠ 0)
    (a : Ordinary A ((trial M x t j k).atRow 0)) :
    Ends M A φ L s i x t j := by
  by_cases n : k ∈ A
  · have f := m.first_temp l n y a
    have v₁ := m.early.low k l.1 y
    obtain ⟨R,w,c,P,u⟩ := ih (x := trial M x t j k) f
      (m.smaller l Subset.rfl (m.off l).2.2.le (.inr v₁.le) (.inr (.inl le_rfl)))
    obtain ⟨e,r,g⟩ := u.endpoints f
    have b₁ := (m.trim e.sub r).after_temp (l.trim e.sub (r n)) n y g
    have h₁ : (free R t w j).card < (free L s t i).card :=
      m.smaller l e.sub m.order (.inl subset_union_left)
        (.inl (mem_union_right _ (g.right (mem_color.mpr ⟨n,rfl⟩))))
    obtain ⟨_,_,_,_,q⟩ := ih (x := M j) b₁ h₁
    exact ⟨_,_,_,_,.temp v l y a n u q⟩
  obtain ⟨p,e⟩ := m.shrink l n
  obtain ⟨_,_,_,_,q⟩ := ih p e
  exact ⟨_,_,_,_,.omitTemp v l y a n q⟩

end Matchup

theorem duel_terminates (m : Matchup (view M 0) A L φ s i (x.atRow 0) t j) :
    Ends M A φ L s i x t j := by
  suffices ∀ n, Calls M A φ n from this _ m (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ k;omega
  | succ n ih =>
    intro L s i x t j m d
    have h : Calls M A φ (free L s t i).card :=
      fun p r => ih p (r.trans_le (Nat.le_of_lt_succ d))
    by_cases v : Ordinary A ((x.mask t).atRow 0)
    · rcases choose_last L ((x.mask t).atRow 0) (view M 0 j) with l|⟨k,l⟩
      · exact ⟨_,_,_,_,.leaf v l⟩
      by_cases y : (M j).r k = 0
      · exact m.run_zero v l h y
      by_cases a : Ordinary A ((trial M x t j k).atRow 0)
      · exact m.run_temp v l h y a
      obtain ⟨_,_,p⟩ := Thin.terminates M A (trial M x t j k) (M j) L
      exact ⟨_,_,_,_,.outside v l y a p⟩
    obtain ⟨_,_,p⟩ := Thin.terminates M A (x.mask t) (M j) L
    exact ⟨_,_,_,_,.dark v p⟩

end FastLDMI.Arms.Dag
