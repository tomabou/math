import Rank2.Eliminate.Pair

/-! Eliminate inverse operations in the distinguished variable without
any assumptions on the inputs to those operations. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate

def read : Tm → System → (System → Ratio → Fml) → Fml
  | .zero, s, k => k s (.of (.const .zero))
  | .one, s, k => k s (.of (.const .one))
  | .var 0, s, k => k s (.of .var)
  | .var (i+1), s, k => k s (.of (.const (.var i)))
  | .neg t, s, k => read t s fun u p => k u p.neg
  | .mul t r, s, k => read t s fun u p => read r u fun v q => k v (p.mul q)
  | .add t r, s, k => read t s fun u p => read r u fun v q => k v (p.add q)
  | .inv t, s, k => read t s fun u p =>
      .or (k (u.require true p.num) (.of (.const .zero)))
        (k (u.require false p.num) p.flip)

variable {K : Type} [Field K] [DecidableEq K] {x : ℕ → K} {Q : K → Prop}

theorem split_iff (u : System) (p : U) (x : ℕ → K) (Q : K → Prop) :
    ((∃ z, (u.require true p).Sat x z ∧ Q z) ∨
      ∃ z, (u.require false p).Sat x z ∧ Q z) ↔ ∃ z, u.Sat x z ∧ Q z := by
  simp only [System.yes,System.no]
  constructor
  · rintro (⟨z,⟨hz,_⟩,hq⟩|⟨z,⟨hz,_⟩,hq⟩) <;> exact ⟨z,hz,hq⟩
  rintro ⟨z,hz,hq⟩
  by_cases he : (p.poly x).eval z = 0
  · exact .inl ⟨z,⟨hz,he⟩,hq⟩
  · exact .inr ⟨z,⟨hz,he⟩,hq⟩

theorem read_iff (t : Tm) (s : System) (k : System → Ratio → Fml)
    (hk : ∀ u p, Records x t s u p →
      ((k u p).holds x ↔ ∃ z, u.Sat x z ∧ Q z)) :
    (read t s k).holds x ↔ ∃ z, s.Sat x z ∧ Q z := by
  induction t generalizing s k with
  | zero => exact hk _ _ (Records.basic (fun z => by simp [Tm.eval]))
  | one => exact hk _ _ (Records.basic (fun z => by simp [Tm.eval]))
  | var i =>
    cases i <;> rw [read] <;> apply hk <;>
      exact Records.basic (fun z => by simp [Tm.eval,prepend])
  | neg t ih =>
    rw [read]
    exact ih _ _ (fun u p hp => hk _ _ hp.neg)
  | mul t r ih jh =>
    rw [read]
    exact ih _ _ (fun u p hp => jh _ _ fun v q hq => hk _ _ (hp.mul hq))
  | add t r ih jh =>
    rw [read]
    exact ih _ _ (fun u p hp => jh _ _ fun v q hq => hk _ _ (hp.add hq))
  | inv t ih =>
    rw [read]
    apply ih
    intro u p hp
    rw [Fml.holds_or,hk _ _ hp.zero_inv,hk _ _ hp.nonzero_inv]
    exact split_iff _ _ _ _

end Rank2.Synth.Eliminate
