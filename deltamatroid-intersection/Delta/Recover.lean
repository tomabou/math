module

public import Delta.Leaf

/-! Divide-and-conquer recovery. The right child uses the original parent
coordinates and the left child's decisions, never the left child's matrix. -/
@[expose] public section

namespace Delta
open Matrix Polynomial View Mode Sum
noncomputable section

structure Room (r : Rate) (D n S : ℕ) : Prop where
  pos : 0 < n
  limit : 40*n ≤ r.limit
  size : 20*n ≤ D
  shifts : 3*S + 4*n ≤ D

def rcost (p D n : ℕ) := 2200*layer p D*n*(Nat.clog 2 n+1)

def RecoverClaim (W F : Type*) [Field F] (r : Rate) (D p n : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {Γ : View W F}
    {A B : W → Matrix (Pair E) (Pair E) F[X]} {s : Pair E → ℕ},
    Fintype.card E = n → Room r D n (mass s) → Γ.HasP A → Γ.HasP B →
    (∀ w, Γ.live w → Bound (A w) 0 s) → (∀ w, Γ.live w → Bound (B w) 0 s) →
    (∀ w, Γ.live w → Ready (A w) (B w)) → Plan r Γ (rcost p D n) (Solved A B)

variable {W F : Type*} [Field F] {r : Rate} {D n p : ℕ} {Γ : View W F}
    {E I J : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {A B : W → Matrix (Pair E) (Pair E) F[X]} {s : Pair E → ℕ}

theorem cardPair (E : Type*) [Fintype E] : Fintype.card (Pair E) = 2 * Fintype.card E := by
  unfold Pair
  rw [Fintype.card_sum,two_mul]

theorem Room.reduce {S T k : ℕ} (h : Room r D n S) (hk : 0 < k) (he : k ≤ n) (ht : T ≤ S) :
    Room r D k T := by
  obtain ⟨_,_,_,_⟩ := h
  constructor <;> omega

theorem solve_half (f : Fast W F r D p) (ih : ∀ a < n, RecoverClaim W F r D p a)
    (hn : Fintype.card E = n) (h : Room r D n (mass s)) (ha : Γ.HasP A) (hb : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) 0 s)
    (hr : ∀ w, Γ.live w → Ready (A w) (B w))
    (e : I ⊕ J ≃ E) (hi : n ≤ 3 * Fintype.card I) (hj : 0 < Fintype.card J)
    (σ : I → Mode) (hz : ∀ w, Γ.live w →
      orderOf (A w) (B w) (glue e σ star) ≤ orderOf (A w) (B w) star) :
    Plan r Γ (1100*layer p D*n + rcost p D (Fintype.card J)) fun Δ =>
      ∃ U : Finset J, ∀ w, Δ.live w →
        orderOf (A w) (B w) (glue e σ (done U)) ≤ orderOf (A w) (B w) (glue e σ star) := by
  let G := fun w => fixed e (A w) (B w) σ
  let U := fun w => lower e (A w)
  let V := fun w => lower e (B w)
  let t := s ∘ interleave e
  have mt : mass t = mass s := mass_equiv s _
  have he := Fintype.card_congr e
  rw [Fintype.card_sum,hn] at he
  have he' : Fintype.card (Pair I ⊕ Pair J) = 2*n := by
    rw [Fintype.card_sum, cardPair, cardPair, ← Nat.mul_add, he]
  have h₀ := h.pos
  have h₁ := h.size
  have h₂ := h.limit
  have h₃ := h.shifts
  have lim : Limits r D (Fintype.card (Pair I)) (Fintype.card (Pair I ⊕ Pair J)) (mass t) := by
    rw [he',cardPair,mt]
    constructor <;> omega
  have bt (w) (hw : Γ.live w) : Bound (upper e (A w)) 0 t :=
    (ba w hw).sub _ _
  have bv (w) (hw : Γ.live w) : Bound (upper e (B w)) 0 t :=
    (bb w hw).sub _ _
  have bg (w) (hw : Γ.live w) : Bound (G w) 0 t := (bt w hw).pick (bv w hw) σ
  have bu (w) (hw : Γ.live w) : Bound (U w) 0 t := (ba w hw).sub _ _
  have bw (w) (hw : Γ.live w) : Bound (V w) 0 t := (bb w hw).sub _ _
  have cost : Fintype.card (Pair I) * (mass t + Fintype.card (Pair I ⊕ Pair J)) * 1 +
      500*layer p D*Fintype.card (Pair I ⊕ Pair J) ≤ 1100*layer p D*n := by
    rw [cardPair, he', mt]
    have hd := size_le_layer f.pos D
    have mm := Nat.mul_le_mul (by omega : 2*Fintype.card I ≤ 2*n)
      (by omega : mass s + 2*n ≤ 2*layer p D)
    linarith only [mm,Nat.zero_le (layer p D*n)]
  have hg := chooseP (Γ := Γ) (r := r) σ (ha.sub _ _) (hb.sub _ _) bt bv
  have z : Plan r Γ (1100*layer p D*n) (Projected G U V t) := by
    refine Plan.weaken (hg.bind ?_) cost
    intro Λ u hG
    exact project f lim hG ((ha.sub _ _).mono u) ((hb.sub _ _).mono u)
      (fun w hw => bg w (u.1 w hw)) (fun w hw => bu w (u.1 w hw)) (fun w hw => bw w (u.1 w hw))
  have init (w) (hw : Γ.live w) : (stacked (G w) (U w) (V w) star).det ≠ 0 :=
    linked_nonzero e (hr w hw) σ (hz w hw)
  refine z.bind ?_
  rintro Δ d (fail|⟨T,a,ut,vt,ma,x⟩)
  · exact Plan.pure ⟨∅, fun w hw =>
      (fail w hw ((onto_square _).mpr (init w (d.1 w hw))).top).elim⟩
  have small : Fintype.card J < n := by omega
  have room := h.reduce hj small.le (ma.trans mt.le)
  have child (w) (hw : Δ.live w) : Ready (U w * T w) (V w * T w) :=
    (x w hw).1.child (init w (d.1 _ hw)) (linked_step e (hr w (d.1 w hw)).2 σ)
  refine (ih _ small rfl room ut vt (fun w hw => (x w hw).2.1)
    (fun w hw => (x w hw).2.2) child).post ?_
  rintro Λ l ⟨Z,hZ⟩
  refine ⟨Z,fun w hw => ?_⟩
  have hlink := ((x w (l.1 w hw)).1.link (init w ((d.trans l).1 w hw)) _ _).mpr (hZ w hw)
  exact (linked_eq e (A w) (B w) σ (done Z)).symm.le.trans
    (hlink.trans (linked_eq e (A w) (B w) σ star).le)

theorem recover_claim (f : Fast W F r D p) (n : ℕ) : RecoverClaim W F r D p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ Γ A B s hn h ha hb ba bb hr
    have hp := h.pos
    have hl := h.limit
    have hd := h.size
    have hs := h.shifts
    by_cases hx : n = 1
    · refine (leaf f (by omega) (by omega) (hn.trans hx) ha hb
        (by omega : mass s ≤ D) ba bb hr).weaken ?_
      rw [hx]
      unfold rcost
      rw [Nat.clog_one_right]
      linarith
    obtain ⟨S,sp,_⟩ := split_columns (fun _ : E => 0) (by omega)
    rw [hn] at sp
    let e := Equiv.sumCompl fun i => i ∈ S
    have cost : (1100*layer p D*n + rcost p D (Fintype.card S)) +
        (1100*layer p D*n + rcost p D (Fintype.card {i // i ∉ S})) ≤ rcost p D n := by
      unfold rcost
      exact le_trans (le_of_eq (by ring)) (sp.cost (2200*layer p D))
    have left := solve_half f ih hn h ha hb ba bb hr (rev e) sp.balance.2 sp.pos.1 star
      (fun w _ => by rw [glue_star])
    refine Plan.weaken (left.bind ?_) cost
    rintro Δ d ⟨Z,hZ⟩
    have hl (w) (hw : Δ.live w) :
        orderOf (A w) (B w) (glue e (done Z) star) ≤ orderOf (A w) (B w) star := by
      simpa only [glue_star,glue_rev] using hZ w hw
    refine (solve_half f ih hn h (ha.mono d) (hb.mono d)
      (fun w hw => ba _ (d.1 w hw)) (fun w hw => bb _ (d.1 w hw))
      (fun w hw => hr _ (d.1 w hw)) e sp.balance.1 sp.pos.2 (done Z) hl).post ?_
    rintro Λ a ⟨Y,hY⟩
    refine ⟨(Z.disjSum Y).map e.toEmbedding, fun w hw => ?_⟩
    rw [← glue_done]
    exact (hY w hw).trans (hl w (a.1 w hw))

theorem recover (f : Fast W F r D p) (h : Room r D (Fintype.card E) (mass s))
    (ha : Γ.HasP A) (hb : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) 0 s)
    (hr : ∀ w, Γ.live w → Ready (A w) (B w)) :
    Plan r Γ (rcost p D (Fintype.card E)) (Solved A B) :=
  recover_claim f _ rfl h ha hb ba bb hr

end
end Delta
