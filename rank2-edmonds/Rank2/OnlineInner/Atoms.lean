import Rank2.OnlineInner.Lift
import Rank2.Internal.AtomicReduction

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Polynomial
variable {m d k L c a b : ℕ} {A B : Wire}


abbrev Family := ∀ d m, Atom d m
abbrev Runs (f : Family) (c a : ℕ) := ∀ d m, EC (f d m) c a

def Rates (f : Family) (need : Bool) (s : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ, c * width m ^ 2 ≤ d →
    ∃ w, AtomCorrect need (f d m) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

def Joined (f : WitnessPlan) (need : Bool) (s : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ, c * width m ^ 2 ≤ d →
    ∃ w, Uniform need (f d m) w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^s

noncomputable def join (f : Family) : WitnessPlan :=
  fun d m => if hm : 0 < m then
    if hd : 6 ≤ d then fromAtoms (fun k _ => f d k) ⟨0,hm⟩ hd
    else noWitness m
  else noWitness m

theorem joined {f : Family} {need : Bool} {s : ℝ} (ha : Rates f need s) (hs : 2 ≤ s) :
    Joined (join f) need s := by
  obtain ⟨c,D,P,hD,hat⟩ := ha
  obtain ⟨Q,hQ⟩ := from_bits P
  obtain ⟨E,hE,he⟩ := from_growth hD hs
  refine ⟨c+6,E,Q,hE,?_⟩
  intro d m hd
  refine ⟨_,?_,he m⟩
  by_cases hm : 0 < m
  · have hd' : 6 ≤ d := by
      rw [Nat.add_mul] at hd
      have := pow_pos (by unfold width; omega : 0 < width m) 2
      omega
    rw [join,dite_eq_left hm,dite_eq_left hd']
    have hall (k) : ∃ w, k ≤ m →
        AtomCorrect need (f d k) w P ∧ (w:ℝ) ≤ D*(width k:ℝ)^s := by
      by_cases hk : k ≤ m
      · have hc : c * width k ^ 2 ≤ d := by
          refine le_trans (Nat.mul_le_mul (Nat.le_add_right c 6)
            (Nat.pow_le_pow_left ?_ 2)) hd
          exact Nat.add_le_add_left hk 1
        obtain ⟨w,hq,hw⟩ := hat d k hc
        exact ⟨w,fun _ => ⟨hq,hw⟩⟩
      · exact ⟨0,fun h => False.elim (hk h)⟩
    choose w hw using hall
    exact fromAtoms_ok (q := fun k _ => f d k) (ws:=w) (fun k hk => (hw k hk).1) hd'
      (zero := ⟨0,hm⟩) rfl (fun k hk => tariff_ok hD hs hk (hw k hk).2) (hQ m d)
  · intro K _ _ g c' h z T
    exact False.elim (hm (Nat.zero_lt_of_lt T.root.isLt))

theorem gives {ε : ℝ} (he : 0 < ε) {f : Family}
    (ha : Rates f true (5/2+ε)) : Gives (join f) ε := by
  obtain ⟨c,D,P,hD,h⟩ := joined ha (by linarith)
  refine ⟨c,D,P,hD,?_⟩
  intro d m hd
  obtain ⟨w,hq,hw⟩ := h d m hd
  exact ⟨w,hq.witness,hw⟩

end Rank2.OnlineInner
