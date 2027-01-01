module

public import Delta.Project

/-! The last pair. Compute two products per determinant, subtract and
test each coefficient, including the all-zero case. -/
@[expose] public section

namespace Delta
open Matrix Polynomial Finset View Mode
noncomputable section

variable {W F : Type*} [Field F] {r : Rate} {D p : ℕ} {Γ : View W F}

/-- Constant on a leaf of the decision tree, in the order type with infinity. -/
def OrderKnown (A : W → F[X]) (Γ : View W F) := ∃ z, ∀ w, Γ.live w → ord (A w) = z

theorem OrderKnown.mono {A : W → F[X]} {Δ : View W F} (h : OrderKnown A Γ) (e : Γ ≤ Δ) :
    OrderKnown A Δ := h.imp fun _ ht w hw => ht w (e.1 w hw)

theorem scan_order (A : W → F[X]) (d : ℕ) (ha : ∀ k, Γ.Has fun w => (A w).coeff k)
    (hd : ∀ w, Γ.live w → (A w).natDegree ≤ d) :
    Plan r Γ (d+1) (OrderKnown A) := by
  let f := fun i : Fin (d+1) => fun w => (A w).coeff i.val
  have t := Plan.inspect (r := r) (f := f) (Γ := Γ) (fun i => ha i.val)
  rw [Fintype.card_fin] at t
  refine t.post ?_
  intro Δ e hz
  have le (w v : W) (hw : Δ.live w) (hv : Δ.live v) : ord (A w) ≤ ord (A v) := by
    by_cases h0 : A v = 0
    · simp [h0,ord]
    let j : Fin (d+1) := ⟨(A v).natTrailingDegree, Nat.lt_succ_of_le
      ((natTrailingDegree_le_natDegree _).trans (hd v (e.1 v hv)))⟩
    have hh : f j v ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr h0
    have ht := (hz j).resolve_left (fun h => hh (h v hv))
    rw [ord,ord,trailingDegree_eq_natTrailingDegree h0]
    exact trailingDegree_le_of_ne_zero (ht w hw)
  by_cases hx : ∃ w, Δ.live w
  · obtain ⟨x,hx⟩ := hx
    exact ⟨ord (A x),fun w hw => le_antisymm (le w x hw hx) (le x w hx hw)⟩
  · exact ⟨⊤,fun w hw => (hx ⟨w,hw⟩).elim⟩

theorem polyMul (f : Fast W F r D p) (hl : 1 ≤ r.limit) (hd : 0 < D)
    {A B : W → F[X]} (ha : ∀ k, Γ.Has fun w => (A w).coeff k)
    (hb : ∀ k, Γ.Has fun w => (B w).coeff k) (ba : ∀ w, Γ.live w → (A w).natDegree ≤ D)
    (bb : ∀ w, Γ.live w → (B w).natDegree ≤ D) :
    Plan r Γ (p*D) fun Δ => ∀ k, Δ.Has fun w => (A w * B w).coeff k := by
  let M := fun (a : W → F[X]) w => of fun (_ _ : Unit) => a w
  have h := f.product (Γ := Γ) (A := M A) (B := M B) (by decide) hl
    (by simp) (by simp) (by simp) hd le_rfl (fun _ _ => ha) (fun _ _ => hb)
    (fun w hw _ _ => ba w hw) (fun w hw _ _ => bb w hw)
  rw [Nat.mul_one, Nat.mul_one] at h
  exact h.post fun _ _ hz k => (hz () () k).congr fun _ _ => by simp [Matrix.mul_apply,M]

variable {E : Type} [Fintype E] [DecidableEq E] {A B : W → Matrix (Pair E) (Pair E) F[X]}
    {s : Pair E → ℕ}

theorem det_order (f : Fast W F r D p) (hl : 1 ≤ r.limit) (hd : 0 < D)
    (he : Fintype.card E = 1) (ha : Γ.HasP A) (hs : mass s ≤ D)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) :
    Plan r Γ (8*layer p D) (OrderKnown fun w => (A w).det) := by
  let e : Fin 2 ≃ Pair E := Fintype.equivOfCardEq (by simp [Pair,he])
  let a := fun (i j : Fin 2) w => A w (e i) (e j)
  have hn (i j w) (hw : Γ.live w) : (a i j w).natDegree ≤ D :=
    ((ba w hw _ _).erase.trans (mass_le s (e j))).trans hs
  have hm (i j u v : Fin 2) : Plan r Γ (p*D)
      fun Δ => ∀ k, Δ.Has fun w => (a i j w * a u v w).coeff k :=
    polyMul f hl hd (ha _ _) (ha _ _) (hn i j) (hn u v)
  let c := fun w => a 0 0 w * a 1 1 w - a 0 1 w * a 1 0 w
  have eq (w) : (A w).det = c w := by rw [← det_submatrix_equiv_self e,det_fin_two]; rfl
  have hdeg (w) (hw : Γ.live w) : (c w).natDegree ≤ D+D :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (hn 0 0 w hw) (hn 1 1 w hw)))
      (natDegree_mul_le.trans (Nat.add_le_add (hn 0 1 w hw) (hn 1 0 w hw))))
  have cost : (p*D+p*D) + (Fintype.card (Fin (D+D+1))*1 + (D+D+1)) ≤ 8*layer p D := by
    have := area_le_layer p D
    have := size_le_layer f.pos D
    rw [Fintype.card_fin,Nat.mul_one]; omega
  refine Plan.weaken (((hm 0 0 1 1).both (hm 0 1 1 0) (fun _ _ h v k => (v k).mono h)
    (fun _ _ h v k => (v k).mono h)).bind ?_) cost
  rintro Δ g ⟨h₁,h₂⟩
  have hv (k : Fin (D+D+1)) : Build r Δ 1 fun w => (c w).coeff k := by
    simp only [c, coeff_sub]
    exact (h₁ _).minus (h₂ _)
  refine (Plan.uniform (P := fun k : Fin (D+D+1) => fun Λ => Λ.Has fun w => (c w).coeff k)
    (fun _ _ _ h v => v.mono h) hv).bind ?_
  intro Λ z hh
  apply scan_order
  · intro k
    simp only [eq]
    by_cases hk : k ≤ D+D
    · exact hh ⟨k,Nat.lt_succ_of_le hk⟩
    · exact Λ.zero.congr fun w hw => (coeff_eq_zero_of_natDegree_lt
        ((hdeg w ((g.trans z).1 w hw)).trans_lt (lt_of_not_ge hk))).symm
  · intro w hw
    rw [eq]; exact hdeg _ ((g.trans z).1 _ hw)

def Solved (A B : W → Matrix (Pair E) (Pair E) F[X]) (Γ : View W F) :=
  ∃ U : Finset E, ∀ w, Γ.live w → orderOf (A w) (B w) (done U) ≤ orderOf (A w) (B w) star

theorem leaf (f : Fast W F r D p) (hl : 1 ≤ r.limit) (hd : 0 < D)
    (he : Fintype.card E = 1) (ha : Γ.HasP A) (hb : Γ.HasP B) (hs : mass s ≤ D)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) 0 s)
    (hr : ∀ w, Γ.live w → Ready (A w) (B w)) :
    Plan r Γ (8*layer p D + 8*layer p D) (Solved A B) := by
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp he
  refine ((det_order f hl hd he ha hs ba).both (det_order f hl hd he hb hs bb)
    (fun _ _ g x => x.mono g) (fun _ _ g x => x.mono g)).post ?_
  rintro Δ e ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have step (w) (hw : Δ.live w) : min u v ≤ orderOf (A w) (B w) star := by
    have h := (hr w (e.1 _ hw)).2 star j rfl
    have eq (m) : Function.update star j m = fun _ => m := by funext i; rw [hj i]; simp
    rw [eq,eq] at h
    rw [← hu w hw, ← hv w hw]
    exact h
  rcases le_total u v with le | le
  · refine ⟨univ, fun w hw => ?_⟩
    have eq : done (univ : Finset E) = fun _ => keep := by funext; simp [done]
    rw [eq]
    change ord (A w).det ≤ _
    rw [hu w hw]
    exact (min_eq_left le).ge.trans (step w hw)
  · refine ⟨∅, fun w hw => ?_⟩
    have eq : done (∅ : Finset E) = fun _ => drop := by funext; simp [done]
    rw [eq]
    change ord (B w).det ≤ _
    rw [hv w hw]
    exact (min_eq_right le).ge.trans (step w hw)

end
end Delta
