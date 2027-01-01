import FastLDMI.Window.Relay.Bank

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} {a b : Option (H V)}
variable [DecidableEq K] {κ : ℕ} {C : Clerk (H V) K}
  {X : Sheet (H V) K} {p : Keys (H V)} {W U₁ : H V → Record (H V)}

namespace Departure
variable (w : Departure x t s P Y L d u c θ)
include w

theorem pinArm {h : H V} (p : Relay.Pin (display x t) s h)
    (i : V) (m : inl i ∈ (family (display x t).hub h).erase h) :
    d.step x.m i = 1 ∧ d.mode i ≠ .full := by
  have j := (p.tag_iff w.scan _).mpr (family_mem.mp (mem_erase.mp m).2)
  have k : s.mode (inl i) = .pin := (State.has_tag j).1.trans p.pin
  have a : d.mode i = .pin := by rw [w.reads]; simp [plan,Motion.lower,k]
  have b : ¬ 0 < s.stamp (inl i) := p.dormant w.scan _ m
  have n : x.m i ≠ i := fun v => b ((w.active i).mpr (Or.inl ⟨a,v⟩))
  simp [Decision.step,a,n]

theorem handover (l : ∀ i, r i < m) (b : Function.Injective r)
    (a : C.Accurate (stage P.mate x d u) t κ)
    (k : Relay.Results (display x t) (display (stage P.mate x d u) t) s r m W z U₁)
    (p : Pinned (display x t) s r W) :
    let y := stage P.mate x d u
    Booked C z (display y t) (display (release y) t) κ ∧
      Archive (display y t) (display (release y) t) (C.plan z (display y t)) r U₁ := by
  obtain ⟨q,i,f⟩ := k.named
  refine ⟨?_,k.account w.scan b l p rfl rfl _ _ w.group_all ?_⟩
  · rw [f]
    exact a.booked (w.frontier l b i)
  exact fun h h₀ => w.short l (w.pinArm h₀)

end Departure

end
end FastLDMI.Gliding
