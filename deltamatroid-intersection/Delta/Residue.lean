module

public import Delta.Cyclo

/-! Scalar code in the transform ring. A cyclic shift reads each of two
possible coefficient locations, and folds by one scalar addition. -/
@[expose] public section

namespace Delta
namespace Fourier
open Polynomial Finset View
noncomputable section

variable {F W : Type*} [Field F] {ρ m n c : ℕ} {r : Rate}
    {Γ Δ : View W F}

theorem take_short (hn : 0 < n) (p : F[X]) : (take n p).natDegree < n := by
  suffices (take n p).natDegree ≤ n-1 by omega
  exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => take_high _ (by omega)

theorem sum_short {J : Type*} [Fintype J] {f : J → F[X]} (hn : 0 < n)
    (h : ∀ j, (f j).natDegree < n) : (∑ j, f j).natDegree < n := by
  have hm := natDegree_sum_le_of_forall_le univ f
    (fun j _ => show (f j).natDegree ≤ n-1 by have := h j; omega)
  omega

def foldAt (n : ℕ) (p : F[X]) := take n p + skip n p

theorem fold_short (hn : 0 < n) {p : F[X]} (hp : p.natDegree < n+n) :
    (foldAt n p).natDegree < n := by
  apply (natDegree_add_le _ _).trans_lt
  rw [skip_degree]
  have := take_short hn p
  omega

theorem fold_eq (h : Radix ρ) (m : ℕ) (p : F[X]) :
    project F ρ m (foldAt (m*ρ) p) = project F ρ m p := by
  have he := congrArg (project F ρ m) (splice (m*ρ) p)
  rw [map_add,map_mul,map_pow,show project F ρ m X ^ (m*ρ) = 1 from root_power F h _,one_mul] at he
  rw [foldAt,map_add,he]

def Rep (Γ : View W F) (x : W → RingAt F ρ m) :=
  ∃ p : W → F[X], (∀ k, Γ.Has fun w => (p w).coeff k) ∧
    ∀ w, Γ.live w → (p w).natDegree < m*ρ ∧ project F ρ m (p w) = x w

variable {x x' : W → RingAt F ρ m}

theorem Rep.mono (h : Rep Γ x) (d : Γ ≤ Δ) : Rep Δ x := by
  obtain ⟨p,hp,b⟩ := h
  exact ⟨p,fun k => (hp k).mono d, fun w hw => b _ (d.1 w hw)⟩

theorem Rep.congr (h : Rep Γ x) (e : ∀ w, Γ.live w → x w = x' w) : Rep Γ x' := by
  obtain ⟨p,hp,b⟩ := h
  exact ⟨p,hp, fun w hw => ⟨(b w hw).1,(b w hw).2.trans (e w hw)⟩⟩

theorem build_rep (p : W → F[X])
    (bound : ∀ w, Γ.live w → (p w).natDegree < m*ρ ∧ project F ρ m (p w) = x w)
    (get : ∀ k, Build r Γ c fun w => (p w).coeff k) :
    Plan r Γ (m*ρ*c) fun Δ => Rep Δ x := by
  have hz := Plan.uniform (P := fun k : Fin (m*ρ) => fun Δ => Δ.Has fun w => (p w).coeff k.val)
    (fun _ _ _ d hh => hh.mono d) (fun k => get k.val)
  rw [Fintype.card_fin] at hz
  refine hz.post fun Δ d h => ⟨p,?_,fun w hw => bound w (d.1 w hw)⟩
  intro k
  by_cases hk : k < m*ρ
  · exact h ⟨k,hk⟩
  · exact Δ.zero.congr fun w hw =>
      (coeff_eq_zero_of_natDegree_lt ((bound w (d.1 w hw)).1.trans_le (le_of_not_gt hk))).symm

theorem fold_build {p : W → F[X]} (hr : Radix ρ) (hm : 0 < m)
    (ha : ∀ k, Γ.Has fun w => (p w).coeff k)
    (hb : ∀ w, Γ.live w → (p w).natDegree < m*ρ + m*ρ) :
    Plan r Γ (m*ρ*1) fun Δ => Rep Δ (fun w => project F ρ m (p w)) := by
  refine build_rep (fun w => foldAt (m*ρ) (p w))
    (fun w hw => ⟨fold_short (Nat.mul_pos hm hr.pos) (hb w hw),fold_eq hr m _⟩) ?_
  intro k
  have ht : Γ.Has fun w => (take (m*ρ) (p w)).coeff k := by
    by_cases hk : k < m*ρ
    · exact (ha k).congr fun w _ => (take_low _ hk).symm
    · exact Γ.zero.congr fun w _ => (take_high _ (le_of_not_gt hk)).symm
  simp only [foldAt,coeff_add,skip_coeff]
  exact ht.plus (ha _)

theorem Rep.shift (h : Rep Γ x) (hr : Radix ρ) (hm : 0 < m) (k : ℕ) :
    Plan r Γ (m*ρ*1) fun Δ => Rep Δ (fun w => y F ρ m ^ k * x w) := by
  obtain ⟨p,hp,b⟩ := h
  let l := k % (m*ρ)
  have hl : l < m*ρ := Nat.mod_lt _ (Nat.mul_pos hm hr.pos)
  let u := fun w => X^l * p w
  have read (i) : Γ.Has fun w => (u w).coeff i := by
    simp only [u,coeff_X_pow_mul']
    by_cases hi : l ≤ i
    · simp only [hi,↓reduceIte]; exact hp _
    · simp only [hi,↓reduceIte]; exact Γ.zero
  have hb (w) (hw : Γ.live w) : (u w).natDegree < m*ρ + m*ρ :=
    natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; exact Nat.add_lt_add hl (b w hw).1)
  refine (fold_build hr hm read hb).post fun _ d hh => hh.congr ?_
  intro w hw
  rw [show u w = X^l * p w by rfl,map_mul,map_pow,(b w (d.1 w hw)).2]
  exact congrArg (· * x w) (period (root_power F hr m) k)

theorem rep_sum {J : Type*} [Fintype J] {a : J → W → RingAt F ρ m}
    (hr : Radix ρ) (hm : 0 < m) (ha : ∀ j, Rep Γ (a j)) :
    Plan r Γ (m*ρ*Fintype.card J) fun Δ => Rep Δ (fun w => ∑ j, a j w) := by
  choose p hp bp using ha
  refine build_rep (fun w => ∑ j, p j w) (fun w hw => ⟨sum_short (Nat.mul_pos hm hr.pos)
    (fun j => (bp j w hw).1), ?_⟩) ?_
  · rw [map_sum]
    exact sum_congr rfl fun j _ => (bp j w hw).2
  · intro k
    simp only [finsetSum_coeff]
    simpa only [Nat.zero_add,Nat.mul_one] using Build.total (r := r) (n := 0)
      (f := fun j w => (p j w).coeff k) (fun j => (hp j k).build)

theorem butterfly {a : Fin ρ → W → RingAt F ρ m} (hr : Radix ρ) (hm : 0 < m)
    (ha : ∀ i, Rep Γ (a i)) (b : Fin ρ → ℕ) :
    Plan r Γ (6*(m*ρ)) fun Δ => Rep Δ (fun w => ∑ i, y F ρ m ^ b i * a i w) := by
  let A := fun i w => y F ρ m ^ b i * a i w
  have u := Plan.uniform (P := fun i Δ => Rep Δ (A i))
    (fun _ _ _ d h => h.mono d) fun i => (ha i).shift (r := r) hr hm (b i)
  have cost : Fintype.card (Fin ρ)*(m*ρ*1) + m*ρ*Fintype.card (Fin ρ) ≤ 6*(m*ρ) := by
    rw [Fintype.card_fin]
    linarith only [Nat.mul_le_mul_right (m*ρ) hr.bounds.2]
  exact Plan.weaken (u.bind fun _ _ h => rep_sum hr hm h) cost

end
end Fourier
end Delta
