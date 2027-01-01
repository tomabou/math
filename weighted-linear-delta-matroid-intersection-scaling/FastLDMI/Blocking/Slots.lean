import FastLDMI.Blocking.Touches

/-! The exact scalar expression used for each probed entry. Each
nonzero entry occurs in the list, including both directions of a
forced edge. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}


def scalar {X U K : Type} [Field K] [DecidableEq U] [DecidableEq X]
    (A : Mat X K) (D : ℤ) (out : U → Option U) (g : U → ℤ)
    (label : U → X) (v : U → Word X K) : Mat U K :=
  fun i j =>
    ((if out i = some j then 1 else 0) - (if out j = some i then 1 else 0)) +
    if label i = label j then 0 else
    if g i + g j = D then Word.kernel A (v i) (v j) else 0

abbrev outlet (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (q : Layout T I R K U) :=
  q.outlet (blocks F P H) (width d B)

abbrev matrix (F : Frozen T I R K) (d : ℕ) (P : Finset (Finset (V T I R)))
    (H : Finset (V T I R)) (B : Stock T I R K) (q : Layout T I R K U)
    (h : ℤ) (x : V T I R) :=
  scalar F.A (2*F.atCut d H) (outlet F d P H B q) (prices q F d H h)
    (Layout.key q x) (Layout.copy q)

theorem Indexed.expression (r : Indexed F d P H B q)
    (f : Focus M F d P H) (t : Truth M F d P u) (a : Ready F d P u B)
    (p : Bottom F d H h) (x : V T I R) :
    (r.blueprint f t a p x).recordsOf.A = matrix F d P H B q h x := by
  funext i j
  change (rungs F d P H B q).connect q.mate (Layout.copy q) (table F d P H) i j = _
  rw [Ladder.connect,(r.blueprint f t a p x).product,matrix,scalar]
  simp only [rungs,r.arrow_iff,outlet,Word.kernel_correct,values]

omit [Fintype T] [Fintype I] [Fintype R] [Fintype U] [DecidableEq T] [DecidableEq I]
    [DecidableEq R] [DecidableEq U] in
theorem layout_front (m : Layout.copy q i' ≠ none) :
    ∃ c w, q.defined c w i' := by
  unfold Layout.copy at m
  split at m
  · exact ⟨_,_,by assumption⟩
  · exact ⟨_,_,by assumption⟩
  · exact ⟨_,_,by assumption⟩
  contradiction

omit [Fintype T] [Fintype I] [Fintype R] [Fintype U] [DecidableEq T] [DecidableEq I]
    [DecidableEq R] [DecidableEq U] in
theorem group_form {w : Role (Body T I R K)}
    (D h : ℤ) (f : V T I R → ℤ) (x : V T I R)
    (a : q.defined c w i') (b : w ≠ .source) (y : Layout.copy q i' ≠ none) :
    (Layout.key q x i' = leftOf c ∧ Layout.grade q D h f i' = D - f c) ∨
    (Layout.key q x i' = c ∧ f c < Layout.grade q D h f i') := by
  unfold Deck.defined at a
  cases w with
  | source => contradiction
  | step k =>
    have e : k = 0 := by
      by_contra n
      simp [Layout.copy,a,n] at y
    subst k
    exact .inl (by simp [Layout.key,Layout.grade,a,Layout.value])
  | out k e =>
    right
    simp [Layout.key,Layout.grade,a,Layout.value]

omit [Fintype R] [DecidableEq U] [Fintype U] in
theorem Indexed.group (r : Indexed F d P H B q) {w : Role (Body T I R K)}
    (a : q.defined c w i') (b : w ≠ .source) : c ∈ blocks F P H := by
  cases w with
  | source => contradiction
  | step k => exact (r.entrance.mp a).1
  | out k e => exact (r.exit a).1

omit [Fintype R] in
theorem hit_pair {Z : List (Card T I R K)} {bb : List (V T I R)}
    (r : Indexed F d P H B (Deck.supply Z))
    (part : ∀ c ∈ blocks F P H, c ∈ bb)
    (h : ℤ) (x : V T I R) (i j : Deck.Addr Z.length)
    (edge : matrix F d P H B (Deck.supply Z) h x i j ≠ 0) :
    (i,j) ∈ Deck.touches Z bb (outlet F d P H B (Deck.supply Z)) := by
  let q := Deck.supply Z
  let out := outlet F d P H B q
  let D := 2*F.atCut d H
  by_cases a : out i = some j
  · exact Deck.by_force (.inl a)
  by_cases b : out j = some i
  · exact Deck.by_force (.inr b)
  change scalar F.A D out (Layout.grade q D h (base F d)) (Layout.key q x) (Layout.copy q) i j ≠ 0 at edge
  rw [scalar,if_neg a,if_neg b,sub_zero,zero_add] at edge
  split at edge
  · contradiction
  rename_i ne
  split at edge
  · rename_i g
    have mi : Layout.copy q i ≠ none := by
      intro z; simp [z,Word.kernel] at edge
    have mj : Layout.copy q j ≠ none := by
      intro z; cases u : Layout.copy q i <;> simp [z,u,Word.kernel] at edge
    obtain ⟨c,v,hv⟩ := layout_front mi
    obtain ⟨e,w,hw⟩ := layout_front mj
    by_cases t : v = .source
    · subst v
      exact (Deck.by_source (j:=j) (f:=out) (b₀:=bb) (Z:=Z) hv).1
    by_cases u : w = .source
    · subst w
      exact (Deck.by_source (j:=i) (f:=out) (b₀:=bb) (Z:=Z) hw).2
    refine Deck.by_block hv hw t u ?_ (part _ (r.group hv t))
    intro z
    subst e
    rcases group_form D h (base F d) x hv t mi with ⟨v,y⟩|⟨v,y⟩ <;>
      rcases group_form D h (base F d) x hw u mj with ⟨w,z⟩|⟨w,z⟩
    · exact ne (v.trans w.symm)
    · omega
    · omega
    exact ne (v.trans w.symm)
  contradiction
end
end FastLDMI.Blocking.Regions
