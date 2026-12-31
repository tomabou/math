import Rank2.Meso.Move

/-! Supply programs for every statically requested column and panel map. The out-of-range cases are never used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {Z : ℕ[X]} {E : ℝ}
variable {I J T U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

theorem all_columns (hr : Room m n p b d w H) (ha : a ≤ b)
    (hi : Fintype.card I ≤ reach m) (o : View (Held m n p a) I J (Line a))
    (V : Type) [Fintype V] (l : V → J) :
    ∃ q, Fintype.card V ≤ reach m →
      Panel o id l q (getW 129 d w (Fintype.card V)) (striped m H) := by
  by_cases hv : Fintype.card V ≤ reach m
  · obtain ⟨q,hq⟩ := hr.columns ha hv hi hv (by omega) o l
    exact ⟨q,fun _ => hq⟩
  · exact ⟨matrix fun _ _ => .lit false,fun h => False.elim (hv h)⟩

theorem all_parts (hr : Room m n p b d w H) (ha : a ≤ b) (hp : Parts c E ε) (he : E ≤ D)
    (s : ℕ) (I J : Type) [Fintype I] [Fintype J] (r : I → Line m) (l : J → Line m) :
    ∃ q, s ≤ reach m → Fintype.card I ≤ s → Fintype.card J ≤ s →
      Panel (View.core m n p a) r l q (partW D ε b s) (partH m c) := by
  by_cases hu : s ≤ reach m ∧ Fintype.card I ≤ s ∧ Fintype.card J ≤ s
  · obtain ⟨q,hq⟩ := hp m n p b a s I J r l hr.narrow ha hu.1 hu.2.1 hu.2.2
    exact ⟨q,fun _ _ _ => hq.weaken (by unfold partW;gcongr) (fun _ => le_rfl)⟩
  · exact ⟨matrix fun _ _ => .lit false,fun hs hi hj => False.elim (hu ⟨hs,hi,hj⟩)⟩

theorem column_read {o : View (Held m n p a) I J (Line a)} {l : V → J}
    {q : Code (Held m n p a) (Mat I V)} {Y : Matrix I J K}
    (hz : Space c Z P) (hq : Panel o id l q (getW 129 d w s) (striped m H))
    (ho : o.States g A h Y) :
    Meets (q.run (height g) A) (Y.submatrix id l) (getW cost d w s) (P.eval (h+H+m)) :=
  (hq.read K g A h Y ho).weaken (get_bound (by decide : 129 ≤ cost))
    ((Nat.le_add_right ..).trans (hz.total m H h))

end Delay
end Rank2.Meso
