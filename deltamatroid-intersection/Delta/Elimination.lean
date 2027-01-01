module

public import Delta.Search

/-! Construction and cost of a shift-ordered elimination. Each recursion
level costs at most 20 M m b on b columns and at most m rows. -/
@[expose] public section

namespace Delta
open Matrix View Sum
noncomputable section

variable {F X I J K : Type*} [Field F] {Γ : View X F} {r : Rate}
  [Fintype I] [Fintype J] [Fintype K] {b m : ℕ}

theorem subMat {A B : X → Matrix I J F} (ha : Γ.Mat A) (hb : Γ.Mat B) :
    BuildMat r Γ (Fintype.card I * Fintype.card J * 1) fun w => A w - B w :=
  matrix fun i j => (ha i j).minus (hb i j)

theorem residual {A : X → Matrix I J F} {B : X → Matrix I K F}
    {L : X → Matrix J I F} (ha : Γ.Mat A) (hb : Γ.Mat B) (hl : Γ.Mat L)
    (pos : 0 < b) (lim : b ≤ r.limit) (hbm : b ≤ m)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b) :
    Plan r Γ (7*r.price*m*b) fun Δ =>
      Δ.Mat (fun w => L w * B w) ∧ Δ.Mat (fun w => B w - A w * (L w * B w)) := by
  have hcost : 4*r.price*m*b + (2*r.price*m*b + Fintype.card I * Fintype.card K * 1) ≤
      7*r.price*m*b := by
    have hx := Nat.mul_le_mul (hi.trans (Nat.le_mul_of_pos_left m r.pos)) hk
    rw [Nat.mul_one]
    linarith
  refine Plan.weaken ((longMul hl hb pos lim hbm hj hi hk).bind ?_) hcost
  intro Δ e hu
  refine (tallMul (ha.mono e) hu pos lim hbm hi hj hk).bind ?_
  intro Λ d hv
  exact (subMat (hb.mono (e.trans d)) hv).post fun _ t hz => ⟨hu.mono (d.trans t),hz⟩

theorem buildBelow {A : X → Matrix I J F} {L : X → Matrix J I F} {M : X → Matrix K I F}
    (ha : Γ.Mat A) (hl : Γ.Mat L) (hm : Γ.Mat M) (pos : 0 < b) (lim : b ≤ r.limit) (hbm : b ≤ m)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b) :
    BuildMat r Γ (7*r.price*m*b) (fun w => Profile.below (A w) (L w) (M w)) := by
  have hcost : 4*r.price*m*b + (2*r.price*m*b + Fintype.card K * Fintype.card I * 1) ≤
      7*r.price*m*b := by
    have hx := Nat.mul_le_mul (hi.trans (Nat.le_mul_of_pos_left m r.pos)) hk
    rw [Nat.mul_one]; linarith
  refine Plan.weaken ((longMul hm ha pos lim hbm hk hi hj).bind ?_) hcost
  intro Δ e hu
  refine (wideMul hu (hl.mono e) pos lim hbm hk hj hi).bind ?_
  intro Λ d hv
  exact subMat (hm.mono (e.trans d)) hv

theorem buildStitch {A : X → Matrix I J F} {B : X → Matrix I K F}
    {L : X → Matrix J I F} {M : X → Matrix K I F} (ha : Γ.Mat A)
    (hl : Γ.Mat L) (hm : Γ.Mat M) (hu : Γ.Mat fun w => L w * B w)
    (pos : 0 < b) (lim : b ≤ r.limit) (hbm : b ≤ m)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b) :
    BuildMat r Γ (10*r.price*m*b) (fun w => Profile.stitch (A w) (B w) (L w) (M w)) := by
  have hcost : 7*r.price*m*b + (2*r.price*m*b + Fintype.card J * Fintype.card I * 1) ≤
      10*r.price*m*b := by
    have hx := Nat.mul_le_mul (hi.trans (Nat.le_mul_of_pos_left m r.pos)) hj
    rw [Nat.mul_one]; linarith
  refine Plan.weaken ((buildBelow ha hl hm pos lim hbm hi hj hk).bind ?_) hcost
  intro Δ e hv
  refine (wideMul (hu.mono e) hv pos lim hbm hj hk hi).bind ?_
  intro Λ d ha'
  refine (subMat (hl.mono (e.trans d)) ha').post ?_
  intro Θ h ht
  rintro (i|i) j
  · exact ht i j
  · exact hv.mono (d.trans h) i j

def profCost (r : Rate) (m b : ℕ) := 20*r.price*m*b*(Nat.clog 2 b+1)

variable [DecidableEq J] [DecidableEq K]

theorem profile_step {A : X → Matrix I J F} {B : X → Matrix I K F}
    {s : J → ℕ} {t : K → ℕ} (ha : Γ.Mat A) (hb : Γ.Mat B)
    (hs : ∀ i j, s i ≤ t j) (sp : Split (Fintype.card J) (Fintype.card K) b)
    (lim : b ≤ r.limit) (hbm : b ≤ m) (hi : Fintype.card I ≤ m)
    (left : Plan r Γ (profCost r m (Fintype.card J)) (Found A s))
    (right : ∀ Δ : View X F, ∀ C : X → Matrix I K F,
      Δ.Mat C → Plan r Δ (profCost r m (Fintype.card K)) (Found C t)) :
    Plan r Γ (profCost r m b) (Found (fun w => fromCols (A w) (B w)) (Sum.elim s t)) := by
  have hp : 0 < b := Nat.zero_lt_of_lt sp.big
  have hcost : profCost r m (Fintype.card J) +
      (7*r.price*m*b + (profCost r m (Fintype.card K) + 10*r.price*m*b)) ≤ profCost r m b := by
    unfold profCost
    exact le_trans (by linarith only [Nat.zero_le (r.price*m*b)]) (sp.cost (20*r.price*m))
  refine Plan.weaken (left.bind ?_) hcost
  rintro Δ e ⟨P,L,hL,ph⟩
  refine (residual (ha.mono e) (hb.mono e) hL hp lim hbm hi sp.lt.1.le sp.lt.2.le).bind ?_
  rintro Λ d ⟨hu, hc⟩
  refine (right Λ _ hc).bind ?_
  rintro Θ a ⟨Q,M,hM,pg⟩
  refine (buildStitch (ha.mono ((e.trans d).trans a)) (hL.mono (d.trans a)) hM
    (hu.mono a) hp lim hbm hi sp.lt.1.le sp.lt.2.le).post ?_
  intro Ξ z hw
  exact ⟨P.disjSum Q, _, hw, fun w h =>
    (ph w ((d.trans (a.trans z)).1 w h)).merge (pg w (z.1 w h)) hs⟩

theorem profile (A : X → Matrix I J F) (s : J → ℕ) (ha : Γ.Mat A)
    (lim : Fintype.card J ≤ r.limit) (hj : Fintype.card J ≤ m) (hi : Fintype.card I ≤ m) :
    Plan r Γ (profCost r m (Fintype.card J)) (Found A s) := by
  generalize hn : Fintype.card J = n at *
  induction n using Nat.strong_induction_on generalizing J Γ with
  | ind n ih =>
    by_cases hz : n = 0
    · have : IsEmpty J := Fintype.card_eq_zero_iff.mp (hn.trans hz)
      exact Plan.pure (Found.zero _ fun _ _ => by ext i j; exact isEmptyElim j)
    by_cases he : n = 1
    · subst n
      refine (profile_single ha s he).weaken ?_
      unfold profCost
      have hp := Nat.le_mul_of_pos_left m r.pos
      have hj' : 1 ≤ m := he ▸ hj
      rw [he, Nat.clog_one_right]
      linarith
    have hgt : 1 < Fintype.card J := by omega
    obtain ⟨S,sp,ho⟩ := split_columns s hgt
    rw [hn] at sp
    let e := Equiv.sumCompl fun i => i ∈ S
    let i := fun x : S => x.val
    let j := fun x : {x // x ∉ S} => x.val
    have la := ih _ sp.lt.1 (Γ := Γ) (J := ↥S) (fun w => (A w).submatrix id i) (s ∘ i)
      (ha.sub id i) rfl (sp.lt.1.le.trans lim) (sp.lt.1.le.trans hj)
    have rb (Δ : View X F) (C : X → Matrix I {x // x ∉ S} F) (hc : Δ.Mat C) :=
      ih _ sp.lt.2 (Γ := Δ) (J := {x // x ∉ S}) C (s ∘ j)
        hc rfl (sp.lt.2.le.trans lim) (sp.lt.2.le.trans hj)
    refine (profile_step (ha.sub id i) (ha.sub id j) ho sp lim hj hi la rb).post ?_
    rintro Δ _ ⟨P,L,hL,hh⟩
    refine ⟨P.map e.toEmbedding, _, hL.sub e.symm id, ?_⟩
    intro w hw
    apply Profile.reindex e
    have eq : (A w).submatrix id e = fromCols ((A w).submatrix id i) ((A w).submatrix id j) := by
      ext a (b|b) <;> rfl
    have es : s ∘ e = Sum.elim (s ∘ i) (s ∘ j) := by funext z; cases z <;> rfl
    rw [eq,es]
    exact hh w hw

end
end Delta
