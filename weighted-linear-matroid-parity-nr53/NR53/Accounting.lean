import NR53.Layers

/-! An amortization lemma for W.4. For a witness (J,T) at a state,
T is a subset of the current residual singletons in the same size layer.
The witness is used in the proof only. It need not have been chosen at an
earlier time by a procedure implementing a deferred exchange. -/
set_option autoImplicit false

namespace NR53

open Finset
variable {F : Type} [Field F] {r p e : ℕ}

structure Snapshot (r p e : ℕ) where
  chosen : Selection p
  live : Selection r
  marks : Selection p
  dual : Prices r e
  vertices : ℕ

namespace Snapshot

variable {A : Mat F r p} {c : Fin p → ℤ} {X Y : Snapshot r p e}
  {J : Selection p} {T : Selection r}

def valid (X : Snapshot r p e) (A : Mat F r p) (c : Fin p → ℤ) :=
  Feasible A (markedCost c X.marks) X.dual X.chosen X.live

def amount (X : Snapshot r p e) (c : Fin p → ℤ) :=
  potential (markedCost c X.marks) X.dual X.chosen X.live

def witness (X : Snapshot r p e) (A : Mat F r p) (J : Selection p) (T : Selection r) :=
  Completed A J T ∧ T ⊆ X.live ∧ layer X.live.card = layer T.card

def score (X : Snapshot r p e) (c : Fin p → ℤ) (J : Selection p) (T : Selection r) : ℤ :=
  4*cost c J + cost X.dual.price T + X.dual.total

def level (X : Snapshot r p e) := layer X.live.card + layer X.vertices
def reserve (X : Snapshot r p e) : ℤ := 4*(r:ℤ)*X.level

theorem valid.self_witness (x : X.valid A c) : X.witness A X.chosen X.live :=
  ⟨x.basis,Subset.refl _,rfl⟩

theorem valid.lower_score (x : X.valid A c) (u : X.witness A J T) :
    X.amount c ≤ X.score c J T := by
  have := x.lower _ _ u.2.1 u.1
  have := X.dual.nonneg X.live T
  have := mark_ceiling c X.marks J
  unfold slack amount score potential at *
  omega

theorem valid.upper_score (x : X.valid A c) :
    X.score c X.chosen X.live ≤ X.amount c + 2*r := by
  have := x.basis.2
  have := card_le_card (show X.chosen ∩ X.marks ⊆ X.chosen from inter_subset_left)
  unfold amount score potential
  rw [marked_formula]
  omega

theorem level_bound (X : Snapshot r p e) (h : X.vertices ≤ 2*r) :
    X.level ≤ 192 * logFactor r := by
  have hc : X.live.card ≤ r := by simpa using card_le_univ X.live
  have hs := layer_bound (r := r) (x := X.live.card) (by omega)
  have := layer_bound h
  unfold level
  omega

theorem reserve_le (h : Y.level ≤ X.level) : Y.reserve ≤ X.reserve :=
  Int.mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by omega : 0 ≤ 4*(r:ℤ))

theorem reserve_drop (h : Y.level < X.level) : Y.reserve + 4*r ≤ X.reserve := by
  have d := Int.mul_le_mul_of_nonneg_left
    (show (Y.level:ℤ)+1 ≤ X.level by omega) (by omega : 0 ≤ 4*(r:ℤ))
  rw [mul_add,mul_one] at d
  exact d

/-- Backwards comparison for one step. A later witness can be replaced by
an earlier one, paying a layer only when necessary. -/
def Covers (A : Mat F r p) (c : Fin p → ℤ) (X Y : Snapshot r p e) (g : ℕ) : Prop :=
  ∀ J T, Y.witness A J T → ∃ K U, X.witness A K U ∧
    (g:ℤ) + 2*X.score c K U + Y.reserve ≤ 2*Y.score c J T + X.reserve

theorem reset (x : X.valid A c) (y : Y.valid A c) (h : X.amount c = Y.amount c)
    (drop : Y.level < X.level) : Covers A c X Y 0 := by
  intro J T u
  refine ⟨_,_,x.self_witness,?_⟩
  have := y.lower_score u
  have := x.upper_score
  have := reserve_drop drop
  omega

theorem common (c : Fin p → ℤ) {δ g : ℕ} (keep : Y.live = X.live)
    (small : Y.vertices ≤ X.vertices)
    (inc : ∀ i ∈ X.live, Y.dual.price i - X.dual.price i ≤ δ)
    (exact_gain : cost Y.dual.price X.live - cost X.dual.price X.live +
      Y.dual.total - X.dual.total = g)
    (gain : X.live.card*δ ≤ 16*g) :
    Covers A c X Y g := by
  intro J T u
  have v : X.witness A J T := ⟨u.1,keep ▸ u.2.1,keep ▸ u.2.2⟩
  refine ⟨_,_,v,?_⟩
  have layerCost := layer_payment v.2.2 gain
  have counts := card_sdiff_add_card_eq_card v.2.1
  have bound := sum_le_card_nsmul (X.live \ T)
    (fun i => Y.dual.price i - X.dual.price i) (δ:ℤ)
    (fun i hi => inc i (mem_sdiff.mp hi).1)
  rw [sum_sub_distrib,nsmul_eq_mul] at bound
  have e₁ := sum_sdiff (f := Y.dual.price) v.2.1
  have e₂ := sum_sdiff (f := X.dual.price) v.2.1
  have he : (X.live \ T).card = X.live.card - T.card := by omega
  rw [he,← Nat.cast_mul] at bound
  have re : Y.reserve ≤ X.reserve := reserve_le (by
    unfold level
    rw [keep]
    exact Nat.add_le_add_left (layer_mono small) _)
  unfold score cost at *
  omega

theorem unchanged (c : Fin p → ℤ) (same : X.live = Y.live) (dual : X.dual = Y.dual)
    (small : Y.vertices ≤ X.vertices) : Covers A c X Y 0 := by
  intro J T u
  have re := reserve_le (X := X) (Y := Y) (by
    unfold level
    rw [same]
    exact Nat.add_le_add_left (layer_mono small) _)
  refine ⟨J,T,⟨u.1,by rw [same]; exact u.2⟩,?_⟩
  unfold score
  rw [dual]
  omega

theorem eliminate (x : X.valid A c) (y : Y.valid A c)
    (same : X.dual = Y.dual) (sub : Y.live ⊆ X.live)
    (small : Y.vertices ≤ X.vertices) (eq : X.amount c = Y.amount c) :
    Covers A c X Y 0 := by
  have hv := layer_mono small
  have ht := layer_mono (card_le_card sub)
  by_cases h : layer X.live.card = layer Y.live.card
  · intro J T u
    have re : Y.reserve ≤ X.reserve := reserve_le (by unfold level; omega)
    refine ⟨J,T,⟨u.1,Subset.trans u.2.1 sub,h.trans u.2.2⟩,?_⟩
    unfold score
    rw [same]
    omega
  · exact reset x y eq (by unfold level; omega)

end Snapshot
end NR53
