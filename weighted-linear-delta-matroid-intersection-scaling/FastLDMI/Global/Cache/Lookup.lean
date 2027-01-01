import FastLDMI.Global.Cache.Report

/-! # Calling the compressed search from the stored state -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}


namespace Rig
variable {r : Rig T I K n} {x : Dock T I K n}


open Finder Numeric.Dispatch
variable {p : Plate.Process T I K} {j₀ : Request T I K} {arg : Exposed T I K}
    {o : Marked.Answer T I} {fee : ℕ}

def locate (r : Rig T I K n) (p : Plate.Process T I K) : Marked.Ask T I K :=
  fun z => Action.chain (Action.calcOn (r.prepare z)) fun y =>
    Action.decode y fun w => Action.invoke p (Pulse.ref w)

theorem deterministic (r : Rig T I K n) (d : p.Deterministic) :
    (r.locate p).Deterministic := by
  intro z
  apply Action.Unique.chain (Action.unique_calc _)
  intro y
  apply Action.unique_decode
  intro w
  exact Action.unique_invoke d _

theorem invoke (e : (r.prepare j₀).val = some arg) (b : (r.prepare j₀).time+8 ≤ r.readCost)
    (a : Task.Under p arg o j) : Task.Under (r.locate p) j₀ o (r.readCost+j) := by
  obtain ⟨k,u,t⟩ := a
  have h : Action.invoke p (Pulse.ref arg) o (1+1+k+1) := Action.run _ u
  refine ⟨_,Action.chain_of (Action.eval _) (Action.decode_some e h),?_⟩
  omega

theorem one (w : Plate.Verified p data r.N r.γ k)
    (i : r.M = data.M)
    (r₀ : r.readCost ≤ j*data.M) (u₀ : j+k ≤ fee)
    (v : Marked.Prepared data.M (largeLimit r.N) F X L)
    (u : r.resident F X G) (strict : ∀ e, F.tight ∅ e → e = ∅)
    (q : Cap) (size : q.goal ≤ data.M^2) :
    let input := (X,G,F.live,q.goal,Chart.capBound data q)
    (Task.Under (r.locate p) input none (fee*(data.M*q.root)) ∧ F.stopped) ∨
      ∃ t d g, Task.Under (r.locate p) input (some (t,d,g)) (fee*(data.M*q.root+t.card+d.card)) ∧
        F.tight t d ∧ F.saturated t d ∧ t.card = 2*g ∧ 0 < g ∧ g ≤ q.goal ∧
        (g < q.goal → F.exhaustedAt t d (Chart.capBound data q)) := by
  obtain ⟨Y,z,t,a,e,b⟩ := r.exposed (i.symm ▸ v) u strict (F.live,q.goal,Chart.capBound data q)
  rw [i] at a
  have cost (h : ℕ) (b : data.M ≤ h) : r.readCost + k*h ≤ fee*h := by
    apply le_trans _ (Nat.mul_le_mul_right h u₀)
    rw [add_mul]
    exact Nat.add_le_add_right (r₀.trans (Nat.mul_le_mul_left _ b)) _
  have g := Nat.le_mul_of_pos_right data.M q.pos
  rcases w.one v strict t a q size with ⟨o,p⟩ | ⟨t,d,l,o,p⟩
  · exact .inl ⟨(invoke e b o).mono (cost _ g),p⟩
  exact .inr ⟨t,d,l,(invoke e b o).mono (cost _ (by omega)),p⟩

end Rig

end
end FastLDMI.Global.Cache
