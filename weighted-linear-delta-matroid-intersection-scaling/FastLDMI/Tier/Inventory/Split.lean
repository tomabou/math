import FastLDMI.Tier.Inventory.Account

/-! # Splitting a reserve along a boundary disjoint from every held packet -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}


section
omit [Fintype V] [DecidableEq V]

theorem DisjointUnion.restrict (s : DisjointUnion C L R) (D : V → Prop) :
    DisjointUnion (fun i => C i ∧ D i) (fun i => L i ∧ D i) (fun i => R i ∧ D i) := by
  refine ⟨fun i => ?_,fun i p q => s.2 i p.1 q.1⟩
  simp only [s.1,or_and_right]

theorem Closed.sub (z : Closed C Y D) (u : ∀ i, L i → C i) : Closed L Y D :=
  fun i j p => z i j (u i p)

theorem Closed.pin (z : Closed C Y D) (p : Pinned Y C h) (t : D h) (i : V) (u : C i) :
    D i := (z _ _ u (p i u)).mpr t

theorem Closed.neg (z : Closed C Y D) : Closed C Y (fun i => ¬D i) :=
  fun _ _ t y => not_congr (z _ _ t y)

theorem Closed.inter_eq (z : Closed C Y D) (p : Pinned Y C h) (t : D h) :
    (fun i => C i ∧ D i) = C := by
  ext i
  exact ⟨And.left,fun u => ⟨u,z.pin p t i u⟩⟩

end

theorem Account.vacant (Y : Bin V K) (m : ℕ) (z : ∀ i, ¬C i) : Account m Y C 0 0 :=
  .free (fun i t => (z i t).elim)

theorem Account.split (u : Account m Y C a b) (z : Closed C Y D) :
    ∃ a₁ b₁ a₂ b₂,
      Account m Y (fun i => C i ∧ D i) a₁ b₁ ∧
      Account m Y (fun i => C i ∧ ¬D i) a₂ b₂ ∧ a = a₁+a₂ ∧ b = b₁+b₂ := by
  induction u with
  | free t => exact ⟨0,0,0,0,.free fun _ p => t _ p.1,.free fun _ p => t _ p.1,rfl,rfl⟩
  | @keep Y C h d a b root pin r large inside _ =>
    have w := Account.keep root pin r large inside
    by_cases e : D h
    · rw [z.inter_eq pin e]
      exact ⟨_,_,0,0,w,.vacant _ _ (fun i t => t.2 (z.pin pin e i t.1)),rfl,rfl⟩
    rw [z.neg.inter_eq pin e]
    exact ⟨0,0,_,_,.vacant _ _ (fun i t => z.neg.pin pin e i t.1 t.2),w,
      (Nat.zero_add _).symm,(Nat.zero_add _).symm⟩
  | join s _ _ l r =>
    obtain ⟨a,b,c,d,t,u,x,y⟩ := l (z.sub s.left)
    obtain ⟨p,q,v,w,g,h,i,j⟩ := r (z.sub s.right)
    exact ⟨_,_,_,_,.join (s.restrict D) t g,.join (s.restrict _) u h,by omega,by omega⟩

theorem Account.partition (u : Account m Y C a b) (s : DisjointUnion C L R)
    (v : Closed C Y L) :
    ∃ a₁ b₁ a₂ b₂, Account m Y L a₁ b₁ ∧ Account m Y R a₂ b₂ ∧
      a = a₁+a₂ ∧ b = b₁+b₂ := by
  have l : (fun i => C i ∧ L i) = L := by ext i; exact ⟨And.right,fun p => ⟨s.left i p,p⟩⟩
  have r : (fun i => C i ∧ ¬L i) = R := by
    ext i
    exact ⟨fun t => ((s.1 _).mp t.1).resolve_left t.2,
      fun t => ⟨s.right i t,fun p => s.2 _ p t⟩⟩
  have q := u.split v
  rwa [l,r] at q
end
end FastLDMI.Tier.Inventory
