import Rank2.Forest.StandResult

/-! Work for all complementary panels in a single renewal. The total
row count, not the number of components, multiplies the update cost. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Renovate
open Matrix Code Run Internal Charge Polynomial
open Rank2.Forest.Frame
open scoped Classical

variable {m p h : ℕ} {I T K : Type} {Y Z : Memory m p} [Field K] [DecidableEq K]
    [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    {e : I → Line m} {q : T → Line m} {r : Renovate Y Z e q}
    {U : Matrix I (Line m) K} {V : Matrix (I ⊕ T) (Line m) K}
    {A : Wire} {l : Stands A Y e} {g : Gauge K} {x : A K}
    {y : Bank A I (Line m)} {z : Bank A (I ⊕ T) (Line m)}
    {P : ℕ[X]}

def tariff (Z : Memory m p) (e : I → Line m) (t : ℕ) (j : Z.nodes) :=
  100000*Fintype.card (Slots (Z.forest.set j) e)*(4*m+2)*(t+1)

def fee (m n t : ℕ) := 100000*n*(4*m+2)*(t+1)

omit [DecidableEq I] in
theorem total (Z : Memory m p) (e : I → Line m) (t : ℕ) :
    (∑ j, tariff Z e t j) ≤ fee m (Fintype.card I) t := by
  unfold tariff fee
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (total_bound _ _ Z.cover.apart)))

def Peak (P : ℕ[X]) :=
  ∀ n j t h, Turn.high n j t h ≤ P.eval (n+j+t+h)

def ceiling (P : ℕ[X]) (m t h : ℕ) := P.eval (4*m+t+h)

omit [DecidableEq K] in
theorem increase {I N J : Type} [Fintype I] [Fintype N] [DecidableEq N] [DecidableEq J]
    {L : Frame.Labels I J} {M : Matrix N J K}
    {n t : ℕ} {a : Frame.Labels N J} {u : Program.Live N J K}
    (h : Padding.Achieved L M n a u) (ht : n ≤ t) :
    Padding.Achieved L M t a u := by
  obtain ⟨H,hH,hF,hC,rfl,rfl⟩ := h
  exact ⟨H,hH,hF,hC.trans (Nat.mul_le_mul_left _ ht),rfl,rfl⟩

private theorem card_compat {α : Type} {i : Fintype α} {n : ℕ}
    (h : @Fintype.card α i ≤ n) (j : Fintype α) : @Fintype.card α j ≤ n := by
  rw [Subsingleton.elim j i]
  exact h

variable [Online.Address I] [Online.Address T]

theorem one (hp : Peak P) (r : Renovate Y Z e q)
    (he : Function.Injective e)
    (hh : 2 ≤ h) (hi : Fintype.card (I ⊕ T) ≤ 2*m)
    (hl : Staged g l x U h)
    (hy : Delivers g y x U 4 h) (hz : Delivers g z x V 4 h)
    (hm : V.submatrix Sum.inl id = U - U.submatrix id q * V.submatrix Sum.inr id)
    (j : Z.nodes) :
    Arrives g ((r.atNode j).update (Stands.readAt l (r.source j)).labels
      (Stands.readAt l (r.source j)).view y z) x (Outcome r l V j)
      (tariff Z (Sum.elim e q) (steps T Y Z) j) (ceiling P m (steps T Y Z) h) := by
  obtain ⟨G,hL,hv,hf,hr⟩ := hl.readyAt (r.source j)
  have hh' : G.labels = (Stands.readAt l (r.source j)).labels := hL
  have hn : Fintype.card (r.atNode j).Next ≤ 2*m := (inside_bound _ _).trans hi
  have hm' : Fintype.card (Line m) = 2*m := by simp [Line,mul_comm]
  have hs := card_compat (r.quota he j) (inferInstanceAs (Fintype (r.atNode j).Steps))
  have hl' := (r.atNode j).updated hv hf hr hy hz hh hm
  rw [hh'] at hl'
  have hw : Turn.cost (Fintype.card (r.atNode j).Next) (Fintype.card (Line m))
      (Fintype.card (r.atNode j).Steps) ≤
      100000*Fintype.card (r.atNode j).Next*(4*m+2)*(steps T Y Z+1) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.add_le_add_right hs _)
  have hu := (hp (Fintype.card (r.atNode j).Next) (Fintype.card (Line m))
    (Fintype.card (r.atNode j).Steps) h).trans
      (eval_mono P (show Fintype.card (r.atNode j).Next + Fintype.card (Line m) +
          Fintype.card (r.atNode j).Steps + h ≤ 4*m+steps T Y Z+h by omega))
  exact (hl'.weaken hw hu).change (fun _ _ hb => increase hb hs)

theorem all (hp : Peak P) (r : Renovate Y Z e q)
    (he : Function.Injective e)
    (hh : 2 ≤ h) (hi : Fintype.card (I ⊕ T) ≤ 2*m)
    (hl : Staged g l x U h)
    (hy : Delivers g y x U 4 h) (hz : Delivers g z x V 4 h)
    (hm : V.submatrix Sum.inl id = U - U.submatrix id q * V.submatrix Sum.inr id) :
    Arrives g (r.applyAll l y z) x (Stored g (Outcome r l V))
      (fee m (Fintype.card (I ⊕ T)) (steps T Y Z)) (ceiling P m (steps T Y Z) h) := by
  have ha := Arrives.balanced (L := Names Z (Sum.elim e q)) (V := Bundle Z (Sum.elim e q))
    (P := Outcome r l V) (bill := tariff Z (Sum.elim e q) (steps T Y Z))
    (f := fun j => (r.atNode j).update (Stands.readAt l (r.source j)).labels
      (Stands.readAt l (r.source j)).view y z) (one hp r he hh hi hl hy hz hm)
    (order Z)
  rw [((perm_order Z).map _).sum_eq,Finset.sum_map_toList] at ha
  exact ha.weaken (total ..) le_rfl

end Rank2.Forest.Space.Renovate
