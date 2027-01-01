module

public import Delta.Residue

/-! A costed radix transform. The evaluation index can be any natural
number because the table is reused periodically. -/
@[expose] public section

namespace Delta
namespace Fourier
open Polynomial Finset View Matrix
noncomputable section

variable {F W : Type*} [Field F] {ρ m n t c l : ℕ} {r : Rate}
    {Γ Δ : View W F}

def Values (Γ : View W F) (z : RingAt F ρ m) (a : W → Fin n → RingAt F ρ m) :=
  ∀ k, Rep Γ (fun w => tr z (a w) k)

theorem Values.mono {z : RingAt F ρ m} {a : W → Fin n → RingAt F ρ m}
    (h : Values Γ z a) (d : Γ ≤ Δ) : Values Δ z a := fun k => (h k).mono d

theorem periodic_table {a : W → Fin n → RingAt F ρ m}
    (hr : Radix ρ) (hm : 0 < m) (hp : (y F ρ m ^ l)^n = 1)
    (f : ∀ k : Fin n, Plan r Γ c fun Δ => Rep Δ (fun w => tr (y F ρ m ^ l) (a w) k.val)) :
    Plan r Γ (n*c) fun Δ => Values Δ (y F ρ m ^ l) a := by
  have h := Plan.uniform (P := fun k : Fin n => fun Δ =>
    Rep Δ (fun w => tr (y F ρ m ^ l) (a w) k.val)) (fun _ _ _ d hh => hh.mono d) f
  rw [Fintype.card_fin] at h
  by_cases hn : 0 < n
  · exact h.post fun _ _ h' k => (h' ⟨k%n,Nat.mod_lt _ hn⟩).congr fun w _ => tr_period hp _ _
  · have hz : n = 0 := by omega
    subst n
    refine Plan.pure fun _ => ⟨0,fun k => Γ.zero.congr (by simp),fun w _ => ?_⟩
    simp [tr,hm,hr.pos]

def fftCost (ρ m t : ℕ) := 6*(m*ρ)*(ρ^t)*t

theorem fft (hr : Radix ρ) (hm : 0 < m) (t l : ℕ) (hp : (y F ρ m ^ l)^(ρ^t) = 1)
    (a : W → Fin (ρ^t) → RingAt F ρ m)
    (ha : ∀ i, Rep Γ (fun w => a w i)) :
    Plan r Γ (fftCost ρ m t) fun Δ => Values Δ (y F ρ m ^ l) a := by
  induction t generalizing l with
  | zero =>
    revert a
    rw [pow_zero]
    intro a ha
    exact Plan.pure fun k => (ha 0).congr (fun w _ => by simp [tr])
  | succ t ih =>
    have he : fftCost ρ m (t+1) = ρ*fftCost ρ m t + (ρ^t*ρ)*(6*(m*ρ)) := by
      unfold fftCost; rw [pow_succ]; ring
    rw [he]
    revert a
    rw [pow_succ] at hp ⊢
    intro a ha
    let v := fun (i : Fin ρ) (w : W) => sectionAt (a w) i
    have hp' : (y F ρ m ^ (l*ρ)) ^ (ρ^t) = 1 := by
      rw [pow_mul,← pow_mul,mul_comm ρ,hp]
    have hx := Plan.uniform (P := fun i Δ => Values Δ (y F ρ m ^ (l*ρ)) (v i))
      (fun _ _ _ d h => h.mono d) fun i =>
        ih (l*ρ) hp' (v i) (fun j => ha (finProdFinEquiv (j,i)))
    rw [Fintype.card_fin] at hx
    refine hx.bind ?_
    intro Δ _ vals
    refine periodic_table hr hm hp ?_
    intro k
    let u := fun i w => tr (y F ρ m ^ (l*ρ)) (v i w) k.val
    refine (butterfly (a := u) hr hm (fun i => vals i _) (fun i => l*(k.val*i.val))).post ?_
    intro Λ _ hv
    refine hv.congr fun w _ => ?_
    rw [tr_split]
    exact sum_congr rfl fun i _ => by simp only [u,v,pow_mul]

variable {I J : Type*}

def Table (Γ : View W F) (M : W → Matrix I J (RingAt F ρ m)) :=
  ∀ i j, Rep Γ (fun w => M w i j)

theorem Table.mono {M : W → Matrix I J (RingAt F ρ m)} (h : Table Γ M) (d : Γ ≤ Δ) :
    Table Δ M := fun i j => (h i j).mono d

def transform {R : Type*} [CommRing R] (z : R) (A : Fin n → Matrix I J R) (k : ℕ) :=
  Matrix.of fun i j => tr z (fun l => A l i j) k

theorem fft_matrix [Fintype I] [Fintype J] (hr : Radix ρ) (hm : 0 < m) (ht : ρ^t = m*ρ)
    (A : W → Fin (ρ^t) → Matrix I J (RingAt F ρ m))
    (ha : ∀ k, Table Γ (fun w => A w k)) :
    Plan r Γ (Fintype.card I * Fintype.card J * fftCost ρ m t)
      fun Δ => ∀ k, Table Δ (fun w => transform (y F ρ m) (A w) k) := by
  have hp : (y F ρ m ^ 1) ^ (ρ^t) = 1 := by rw [pow_one,ht,root_power F hr]
  let a := fun (ij : I × J) (w : W) (l : Fin (ρ^t)) => A w l ij.1 ij.2
  have h := Plan.uniform (P := fun ij Δ => Values Δ (y F ρ m ^ 1) (a ij))
    (fun _ _ _ d v => v.mono d) (fun ij => fft (r := r) hr hm t 1 hp (a ij)
      (fun l => ha l _ _))
  rw [Fintype.card_prod,pow_one] at h
  exact h.post fun _ _ v k i j => v (i,j) k

end
end Fourier
end Delta
