import NR15.Root.Concord

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

theorem Agree.nodes (s : Agree (normal X ∪ Z) a b) : Agree (normal X) a b :=
  s.restrict subset_union_left
theorem Agree.via (s : Agree (normal X ∪ Z) a b) : Agree X a b :=
  s.nodes.restrict (subset_insert ..)

theorem Silent.cast (q : Silent X A a b t Z Z' L)
    (u : Copy X A B) (l : Agree (normal X ∪ Z) a c)
    (m : Agree (normal X ∪ Z) b d) (r : value B t = d 1) :
    Silent X B c d t Z Z' L := by
  obtain ⟨P,E,p,y,h⟩ := q.log
  exact ⟨l.nodes.present q.present,m.nodes.vanish q.zero,r,
    _,_,chain_cast p u l.via,
    y.cast (fun _ t => by rw [m _ (mem_union_right _ t)]) (fun _ _ => rfl),h⟩

theorem Loud.cast (q : Loud X A a b k Z Z' L)
    (u : Copy X A B) (l : Agree (normal X ∪ Z) a c)
    (m : Agree (normal X ∪ Z) b d) :
    Loud X B c d k Z Z' L := by
  obtain ⟨P,Q,p,y,h⟩ := q.log
  refine ⟨q.aim.move l.nodes m.nodes,m.nodes.present q.present,_,_,
    chain_cast p u m.via,chain_cast y u (u _ (q.aim.touched q.present)),h.cast ?_ ?_⟩
  · intro i t
    rw [touched,touched,l _ (mem_union_right _ t),m _ (mem_union_right _ t)]
  intro i t
  rw [alternative,alternative,m _ (mem_union_right _ t)]

namespace Sheet
variable {x : Sheet F} (v₀ : Good X x) (s₀ : Fits x B)
include v₀ s₀

theorem Fits.agree (m : i ∈ x.named) :
    Agree (normal X ∪ x.live) (x.cols i) (B i) := by
  intro k t
  refine ((s₀ _ m).2 _ ?_).symm
  rcases mem_union.mp t with z|z
  · rintro rfl
    exact (mem_insert.mp z).elim (by decide) (v₀.2.board.one)
  exact (v₀.1.separate _ z).1.ne'

theorem Fits.trim (m : i ∈ x.named) (u : ℕ → ℕ) (j : ℕ) :
    Agree (normal X ∪ x.live) (Symbol.trim X u x.cols i j) (Symbol.trim X u B i j) := by
  intro k t; simp [Symbol.trim,DP.skip,s₀.agree v₀ m _ t]

theorem Fits.copy : Copy X x.cols B :=
  fun _ m => (s₀.agree v₀ (v₀.1.via m)).via

theorem Fits.replay (m : i ∈ x.named)
    (p : Replay X x.cols j i P) : Replay X B j i P :=
  p.cast (s₀.copy v₀) (s₀.agree v₀ m).via

end Sheet

end Symbol
end NR15.Root.Flag
