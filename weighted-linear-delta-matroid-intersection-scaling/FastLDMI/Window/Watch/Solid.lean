import FastLDMI.Window.Watch.Audit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Watch
open Patch Foil DTree Total
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
variable {o : Setup P Y x L t c θ} {w : ℕ} {h₀ : Index (H V)}
  {j₀ : Result (ResultOf V K)}

def Marked (E : Data (H V) K) (t : Finset V) (z₁ : Trace (H V)) (F : Finset V) :=
  ∀ i ∈ F, i ∉ t ∧ inl i ∈ Bound.solid E z₁

theorem keep_marks (o : Setup P Y x L t c θ)
    (a₀ : Forecast o E a r κ s₀ s g p D U w) (y : Marked E t a.trace F)
    (w₀ : Departure x t s P Y L D u c θ) :
    F ⊆ Gain.full D := by
  intro i v
  obtain ⟨n,m⟩ := y i v
  have h := Bound.durable a₀.prepared.before a₀.result m
  obtain ⟨_,_,_,e⟩ := a₀.result.prior
  have q := a₀.result.final.full e.clean.valid h
  exact Gain.mem_full.mpr ((Total.real_mode w₀ _ n).trans q)

theorem retain (w : Departure x t s P Y L D u c θ) (v : ProperMotion P x t D)
    (l : ∀ i, r i < n) (q : H V → Option (H V)) :
    Marked (display (stage P.mate x D u) t) t (tie s r n q) (Gain.full D) := by
  intro i v₀
  have h := Gain.mem_full.mp v₀
  have y : i ∉ t := by
    intro b;rw [(w.valid.shape.special b).1] at h;contradiction
  have k := (Total.real_mode w i y).symm.trans h
  refine ⟨y,Bound.mem_solid.mpr ?_⟩
  obtain ⟨j,g,e⟩ := Total.partner w v _ k rfl
  by_cases b : s.tag (inl i) = inl i
  · have l' := (State.has_tag g).1.trans k
    have z : s.tag j ≠ j := by rw [g,b];exact Ne.symm e
    exact ⟨j,(w.group_all _ _).mpr g,(w.keys l q _).mpr (w.scan.ready (.inr ⟨l',z⟩)),
      by rw [Total.stationary w _ l'];exact z⟩
  exact ⟨inl i,rfl,(w.keys l q _).mpr (w.scan.ready (.inr ⟨k,b⟩)),
    by rw [Total.stationary w _ k];exact b⟩

end Watch

end
end FastLDMI.Gliding
