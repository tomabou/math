module

public import Delta.Stage

/-! Order-doubling with a middle coefficient window. No computation ever
requests the coefficients of the input above the current precision. -/
@[expose] public section

namespace Delta
open Matrix View Polynomial
noncomputable section

variable {W F : Type*} [Field F] {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {s t u : J → ℕ} {G : Matrix I J F[X]} {U V : Matrix J J F[X]} {a b h p D : ℕ}
    {r : Rate} {Γ : View W F}

theorem Approx.join (x : Approx G s a U t)
    (y : Approx ((G*U).map (skip a)) t b V u) : Approx G s (a+b) (U*V) u := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero x.reg y.reg,
    ?_, x.small.mul y.small, x.bound.mul y.bound, ?_⟩
  · rw [← Matrix.mul_assoc]; exact x.low.concat y.low
  · rw [Nat.mul_add]
    have := x.budget
    have := y.budget
    omega

def approxCost (p m h : ℕ) := 4*p*m*m*h*(Nat.clog 2 h+1)

theorem Fast.prof {m : ℕ} (f : Fast W F r D p) (hm : m ≤ D) :
    profCost r m m + (r.price*m*m + m*m*(1+1)*1) ≤ approxCost p m 1 := by
  have h₁ : profCost r m m ≤ p*m*m := by
    unfold profCost
    have hc := (Nat.mul_le_mul_left (20*r.price)
      (Nat.add_le_add_right (Nat.clog_mono_right 2 hm) 1)).trans f.price
    calc
      _ = (20*r.price*(Nat.clog 2 m+1))*m*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  have h₂ : r.price*m*m ≤ p*m*m := by
    have le := (Nat.le_mul_of_pos_right (20*r.price) (Nat.succ_pos (Nat.clog 2 D))).trans f.price
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h₃ := Nat.mul_le_mul_right m (Nat.le_mul_of_pos_left m f.pos)
  unfold approxCost
  rw [Nat.clog_one_right]
  linarith

omit [Fintype I] [DecidableEq J] in
theorem middle {A : W → Matrix I J F[X]} {P : W → Matrix J J F[X]}
    (c : Γ.HasP fun w => (A w).map (take h) * P w) (he : a+b = h) :
    Γ.First (fun w => (A w * P w).map (skip a)) b := by
  intro i j k hk
  refine (c i j (k+a)).congr fun w _ => ?_
  simp only [Matrix.map_apply, skip_coeff]
  exact window _ _ _ _ (by omega)

theorem approximation {A : W → Matrix I J F[X]} (f : Fast W F r D p)
    (hj : 0 < Fintype.card J) (hi : Fintype.card I ≤ Fintype.card J)
    (hl : Fintype.card J ≤ r.limit) (hd : Fintype.card J ≤ D)
    (hpos : 0 < h) (hd' : h ≤ D) (ha : Γ.First A h) (s : J → ℕ) :
    Plan r Γ (approxCost p (Fintype.card J) h) (Made A s h) := by
  induction h using Nat.strong_induction_on generalizing A Γ s with
  | ind h ih =>
    by_cases he : h = 1
    · subst h
      exact (order_one ha s hj hi hl).weaken (f.prof hd)
    let a := h / 2
    let b := h - a
    have sp : Split a b h := ⟨by omega, rfl, rfl⟩
    let m := Fintype.card J
    have hc : approxCost p m a + (p*m*m*h + (approxCost p m b + p*m*m*h))
        ≤ approxCost p m h := by
      unfold approxCost
      exact le_trans (by linarith only [Nat.zero_le (p*m*m*h)]) (sp.cost (4*p*m*m))
    refine Plan.weaken ((ih a sp.lt.1 sp.pos.1 (sp.lt.1.le.trans hd')
      (ha.shorter sp.lt.1.le) s).bind ?_) hc
    rintro Δ e ⟨P,t,hp,hx⟩
    refine (f.product hj hl hi le_rfl le_rfl hpos hd' (ha.take.mono e) hp
      (fun _ _ _ _ => take_degree _ _) (fun w hw => (hx w hw).small.up sp.lt.1.le)).bind ?_
    intro Λ g hc
    refine (ih b sp.lt.2 sp.pos.2 (sp.lt.2.le.trans hd') (middle hc sp.sum) t).bind ?_
    rintro Θ v ⟨Q,u,hq,hy⟩
    refine (f.product hj hl le_rfl le_rfl le_rfl hpos hd' (hp.mono (g.trans v)) hq
      (fun w hw => (hx w ((g.trans v).1 w hw)).small.up sp.lt.1.le)
      (fun w hw => (hy w hw).small.up sp.lt.2.le)).post ?_
    intro Ξ z hh
    refine ⟨_,u,hh,fun w hw => ?_⟩
    exact sp.sum ▸ (hx w ((g.trans (v.trans z)).1 w hw)).join (hy w (z.1 w hw))

end
end Delta
