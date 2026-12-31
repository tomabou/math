import Rank2.Large.Order
import Rank2.Large.Cycle

/-! The total number of pivots is bounded by using the cut
certificate at the transition from early to late phases. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Cache
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {n a s N c d t H : ℕ}
  {A : Matrix I E K} {S : Finset E} {l : E → ℕ}
  {g : Gauge K} {m : Engine n I E s} {T : Buffer n I E K s} {o : Owner n I E}

def phases (m : Engine n I E s) (S : Finset E) :
    ℕ → ℕ → (E → ℕ) → Owner n I E → ℕ → Process n I E s
  | 0,_,l,o,c => ret (l,o,c)
  | u+1,d,l,o,c => (cycle m S d l o c).bind fun (l',o',c') =>
      phases m S u (d+1) l' o' c'

theorem phases_spec (hb : Bounds m g A N a t H)
    (h : Current m g A S N a d c T o l) (u : ℕ) :
    ∃ T' o' l' c', Current m g A S N a (d+u) c' T' o' l' ∧
      size o ≤ size o' ∧ c ≤ c' ∧ c' ≤ c + (d+u)*(size o'-size o) ∧
      Holds (phases m S u d l o c) (height g) T.tape T'.tape (l',o',c')
        (u*cycleCost s N (d+u) + bill s N t c c') (turnH N H (storeH N a)) := by
  induction u generalizing d c T o l with
  | zero =>
    exact ⟨T,o,l,c,h,le_rfl,le_rfl,Nat.le_add_right ..,Holds.weaken (ret_spec _ _ _)
      (Nat.zero_le _) (Nat.zero_le _)⟩
  | succ u ih =>
    obtain ⟨T₁,o₁,l₁,c₁,h₁,hs₁,hc₁,ha₁,hw₁⟩ := cycle_spec hb h
    obtain ⟨T₂,o₂,l₂,c₂,h₂,hs₂,hc₂,ha₂,hw₂⟩ := ih h₁
    have he : d+u.succ = d+1+u := by omega
    rw [he,phases]
    refine ⟨T₂,o₂,l₂,c₂,h₂,hs₁.trans hs₂,hc₁.trans hc₂,?_,?_⟩
    · have hsum : size o₂ - size o = size o₁-size o+(size o₂-size o₁) := by omega
      have hbound := Nat.mul_le_mul_right (size o₁ - size o)
        (show d ≤ d+1+u by omega)
      have hfirst : c₁ = c + d*(size o₁-size o) := by
        rw [Nat.mul_sub]; omega
      rw [hsum,Nat.mul_add]
      omega
    · refine Holds.weaken (Holds.bind hw₁ hw₂) ?_ (by omega)
      have := bill_join hc₁ hc₂ s N t
      rw [Nat.succ_mul]
      have := cycleCost_mono (show d ≤ d+1+u by omega) s N
      omega

def paint (m : Engine n I E s) (S : Finset E) (u v : ℕ) : Process n I E s :=
  (phases m S u 1 (fun _ => 0) (fun _ => none) 0).bind fun (l,o,c) =>
    phases m S v (1+u) l o c

def pivotBound (e u v : ℕ) := (1+u)*e + (1+u+v)*(e/u)

def paintCost (s N t e u v : ℕ) :=
  (u+v)*cycleCost s N (1+u+v) + pivotBound e u v / s * flushCost N t

theorem paint_spec (hb : Bounds m g A N a t H)
    (h : Current m g A S N a 1 0 T (fun _ => none) (fun _ => 0))
    {e u : ℕ} (he : S.card ≤ e) (hu : 0 < u) (v : ℕ) :
    ∃ T' o' l' c', Current m g A S N a (1+u+v) c' T' o' l' ∧
      Holds (paint m S u v) (height g) T.tape T'.tape (l',o',c')
        (paintCost s N t e u v) (turnH N H (storeH N a)) := by
  obtain ⟨T₁,o₁,l₁,c₁,h₁,_,hc₁,ha₁,hw₁⟩ := phases_spec hb h u
  obtain ⟨T₂,o₂,l₂,c₂,h₂,_,hc₂,ha₂,hw₂⟩ := phases_spec hb h₁ v
  have hs : size o₁ ≤ e := (h₁.roots.coords.pack h₁.roots.valid).size.trans he
  have hh := h₁.roots.remaining hu (by omega)
  have hg : size o₂ - size o₁ ≤ e/u := by
    apply (Nat.le_div_iff_mul_le hu).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have hi : size o₂ ≤ cap (cols A) S n :=
      (h₂.roots.coords.pack h₂.roots.valid).le_cap
    have := Nat.mul_le_mul_left u hi
    unfold size at *
    omega
  have hq : c₂ ≤ pivotBound e u v := by
    refine ha₂.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hg))
    rw [Nat.zero_add] at ha₁
    exact ha₁.trans (Nat.mul_le_mul_left _ ((Nat.sub_le ..).trans hs))
  refine ⟨T₂,o₂,l₂,c₂,h₂,Holds.weaken (Holds.bind hw₁ hw₂) ?_ (by omega)⟩
  have := bill_join hc₁ hc₂ s N t
  have := bill_top hq s N t
  rw [paintCost,Nat.add_mul]
  have := Nat.mul_le_mul_left u (cycleCost_mono (Nat.le_add_right (1+u) v) s N)
  omega

end Rank2.Large.Paint
