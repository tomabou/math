import Rank2.Internal.Tint

/-! Bind a complete ordered pass to a failed rectangle probe. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D E : Wire} {x : D K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {i z u : Fin m} {P : Set (Fin m)}
    {σ : Fin m → Fin m} {q : Query D m}

def shade (q : Query D m) : (k : ℕ) → k ≤ m → Code (Paint D m) (Mask m)
  | 0,_ => emptyMask m
  | k+1,h => .keep (shade q k (by omega)) (color q ⟨k,h⟩)

theorem Valid.shade (hq : Valid g q x G w h) (ho : Ordered p σ)
    (hp : p.root ∉ P) (i z u : Fin m) (k : ℕ) (hk : k ≤ m) :
    ∃ S, Fresh p i z u P S k ∧
      Cost g (shade q k hk) (paint x p σ i z u P) (included S) (m*3+k*(w+50)) h := by
  induction k with
  | zero =>
    rw [Cut.shade,zero_mul,Nat.add_zero]
    exact ⟨∅,Fresh.empty ..,(empty_ok g (D := Paint D m) (paint x p σ i z u P) m).weaken
      le_rfl (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨S,hs,hc⟩ := ih (by omega)
    rw [Cut.shade,Nat.succ_mul k]
    exact ⟨_,hs.add hp (ho ⟨k,hk⟩),(hc.keep (hq.color p σ i z u P S ⟨k,hk⟩)).weaken
      (by omega) (by omega)⟩

theorem Valid.separate (hq : Valid g q x G w h) (ho : Ordered p σ)
    (hp : p.Base i z P) (hu : u ∉ P) (he : ¬AllFit G i z P u) :
    ∃ S, Separates G P S ∧
      Cost g (Cut.shade q m le_rfl) (paint x p σ i z u P) (included S) (m*(w+53)) h := by
  unfold AllFit at he
  push Not at he
  obtain ⟨S,hs,hc⟩ := hq.shade ho hp.avoids i z u m le_rfl
  exact ⟨S,(hs.done ho).divides hp hu he,hc.weaken (by rw [Nat.mul_add,Nat.mul_add]; omega) le_rfl⟩

end Rank2.Internal.Cut

