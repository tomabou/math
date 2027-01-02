import NR15.Root.ArmSignal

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


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

variable {J₁ J₂ J₃ : Net.Plan}

variable {w : Sheet F} {k₀ : I}

def profile (v : ℕ → I → F) (i : I) := fun l => v l i

theorem coordinate (x y : Sheet F) (v : ℕ → I → F) (k : I) (i : ℕ) :
    compute x y (profile v k) i = compute x y v i k := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    conv_lhs => rw [compute]
    conv_rhs => rw [compute]
    split
    next q =>
      simp [ih _ q.2.2.1,ih _ q.2.2.2]
    rfl

theorem pointwise (x y : Sheet F) (v : ℕ → I → F) (k : I) (t : Tag F) :
    route (compute x y (profile v k)) t = route (compute x y v) t k := by
  simp [route,coordinate]

theorem paused (p : Stops (compute x y (profile v₀ k₀)) L) :
    Lost (axis F k₀) (sequence x y v₀ η L) := by
  intro b m
  obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
  change axis F k₀ ⬝ᵥ route (compute x y v₀) e.1 = 0
  rw [dotProduct_comm,dot_axis,← pointwise]
  exact p _ t

structure Key (v : ℕ → I → F) (j : ℕ) (k : I) : Prop where
  root : v j = axis F k
  other : ∀ i, i ≠ j → v i k = 0

theorem Issued.signal (a : Issued X D x) (m : Grows X x y)
    (p : Key v₀ j k₀) : Signal x D j (compute x y (profile v₀ k₀)) := by
  constructor
  · intro l e h
    rw [a.start e]
    exact p.other _ h
  intro q
  exact m.compute_mute a.good (a.away q m) p.other

variable (p₀ : Event X D x J y L i j z M)
include p₀

theorem Event.candidate : j ∈ x.named ∪ D :=
  p₀.arm.arm.elim (fun m => mem_union_left _ (p₀.issued.good.2.leaders_iff.mp m).1)
    (fun d => mem_union_right _ (p₀.issued.live ▸ d.2))
theorem Event.receiver : y.link i ∈ x.named :=
  (p₀.issued.good.2.leaders_iff.mp (p₀.prior.sub (p₀.prior.done.2.self_mem p₀.hub))).1
theorem Event.finish : Course X D x (J ++ [(i,j)]) z (L ++ raises {i} M) := by
  have q := p₀.prior.ext.live.trans p₀.prior.start.2
  have t := Course.step p₀.prior.done q p₀.advance (.endAt p₀.after (p₀.ext.live.trans q))
  rw [List.append_nil] at t
  exact p₀.prior.append t

theorem Event.correction {Q' : Log F} (a : Course X D z J₂ w H₀) (d : Key v₀ j k₀)
    (c : Correction y z j (y.link i) t Q') :
    ∃ r : F, route (compute x w v₀) t = axis F k₀ - r • v₀ (y.link i) ∧
      (r ≠ 0 → y.ink (y.link i) = y.ink j ∧ y.link i ∈ z.lead ∧ Q' = []) := by
  obtain ⟨r,h,u⟩ := c
  have m := (p₀.finish.append a).script.grow
  refine ⟨r,?_,u⟩
  ext k
  have l := ((m.listens (profile v₀ k)).prefix a.ext).suffix p₀.prior.ext
  have b := h _ l
  rw [pointwise,p₀.issued.start p₀.candidate,
    p₀.issued.start (mem_union_left D p₀.receiver)] at b
  simpa [profile,d.root] using b

end Sheet
end Symbol
end NR15.Root.Flag
