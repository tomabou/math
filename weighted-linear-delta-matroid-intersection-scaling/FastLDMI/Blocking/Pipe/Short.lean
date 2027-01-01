import FastLDMI.Blocking.Pipe.Open

/-! Both descendants see a strictly smaller last contacting index.
The prefix entries of all columns remain unexamined. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}


def Short (H : Finset I) (x : I → K) (k : I) := ∀ j ∈ H, x j ≠ 0 → j < k

omit [Fintype I]

theorem Short.erase (h : Short H x k) : Short H (Pipe.erase T x) k := by
  intro j u n
  have q : j ∉ T := fun m => n (if_pos m)
  exact h _ u (fun e => n ((if_neg q).trans e))

theorem tri_short (h : Tri B) (a : j ≤ k) : Short H (B j) k :=
  fun _ _ v => lt_of_not_ge fun b => v (h _ _ (a.trans b))

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}

def Shorter (H : Finset I) (B : I → I → K) (b : Lane I K) (k : I) :=
  Short H b.screen k ∧ Short H (B b.j) k

theorem Shorter.lt (a : Shorter H B b₀ k) (s : Splice b₀ B H i) :
    i < k := s.last.2.1.elim (a.1 _ s.last.1) (a.2 _ s.last.1)

theorem short_pair (a : Short H (B i) k) (b : Short H (B j) k) :
    Shorter H B (pair B U i V j) k := by
  unfold pair
  split
  · exact ⟨a.erase,b⟩
  exact ⟨b.erase,a⟩

variable [DecidableEq K]

theorem Valid.open_short (g : Scheme T H φ B) (_a : Valid T H φ b₀)
    (s : Splice b₀ B H k) :
    Shorter H B (first T φ B b₀ k) k := by
  have u : Short H (B (φ k)) k := tri_short g.upper (g.roots _ (g.later s.last.1)).2.2
  unfold first
  split
  · next e =>
    apply short_pair u
    intro j v n
    exact lt_of_le_of_ne (s.last.2.2 _ v (.inr n)) (fun z => n (z.symm ▸ e))
  next e =>
    have v : Spike H (B b₀.j) b₀.screen k := s.resolve_left (fun q => e q.1)
    have f : Short H (later (B b₀.j) b₀.screen k) k := fun _ => v.under
    exact ⟨f.erase,u⟩

theorem Valid.close_short (g : Scheme T H φ B) (_a : Valid T H φ b₀)
    (s : Splice b₀ B H k) (t : (first T φ B b₀ k).Seats ⊆ U) :
    Shorter H B (second B b₀ k U) k := by
  have v := t (first_lower (self_fiber (g.later s.last.1)))
  have p : Short H (B (pin U k)) k := tri_short g.upper (pin_le v)
  unfold second
  split
  · next e =>
    refine ⟨?_,p⟩
    intro j y n
    change erase U b₀.x j ≠ 0 at n
    have h : j ∉ U := fun m => n (if_pos m)
    have f : j ∉ b₀.r := fun r => h (t (by rw [first_seats,if_pos e];exact mem_union_right _ r))
    have q : b₀.screen j ≠ 0 := by simpa [screen,erase,h,f] using n
    exact lt_of_le_of_ne (s.last.2.2 _ y (.inl q)) (fun z => h (z.symm ▸ v))
  refine ⟨?_,p⟩
  intro j y n
  change erase U (B b₀.j) j ≠ 0 at n
  have h : j ∉ U := fun m => n (if_pos m)
  have q : B b₀.j j ≠ 0 := by simpa [erase,h] using n
  exact lt_of_le_of_ne (s.last.2.2 _ y (.inr q)) (fun z => h (z.symm ▸ v))

end Lane
end
end FastLDMI.Blocking.Route.Pipe
