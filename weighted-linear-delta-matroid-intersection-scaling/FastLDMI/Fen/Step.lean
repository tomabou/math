import FastLDMI.Fen.Rows

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}

open TJ
variable {d : Frame δ ι π} {q₀ : ∀ i, Q (ι i) = q i}
    {t : Finset X} {f : Fin m → X → K} {c : ℕ → ℤ}

open Wave Reef
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}

open Dag
variable [DecidableEq K] {C : Board (Fin m) K} {J U : Finset (Fin m)}
    {α : Fin m} {σ τ ω : Wave.State (Fin m)} {b : Stop X n → Bool}
    {A : Stop X n → Wave.Column (Fin m) K} {ρ : Fin m → K} {ξ : Stop X n → K}
    {v₀ : Stamp C J α β σ (A e) (b e) r τ a}


include v₀

theorem root : r.root = σ.rep α := by cases v₀;rfl

theorem advance (m : Printed C J β σ ρ) (u : Wave.Good (b e) (ξ e))
    (h : Hush (score β ρ ξ) (record true (e,r))) :
    Printed C J β τ ρ ∧ ρ (σ.rep α) = r.jump * ρ (τ.rep α) := by
  rw [hush_record] at h
  cases v₀ with
  | made v => exact ⟨v.forward m u h,v.ratio m.2 u h v.dock.hub⟩

theorem open_source (j : r.coeff ≠ 0) :
    σ.rep α ∈ σ.free ∧ σ.rep α ∈ cells J σ := by
  cases v₀ with
  | made v =>
    exact ⟨by_contra fun q => j (if_neg q),v.start.root v.dock.hub⟩

theorem single (t : b e) (v : r.regular) : ∃ u, record true (e,r) = [u] := by
  have d := v₀.budget.2.2.2.2.1.mp v
  cases v₀ with
  | made w =>
    obtain ⟨u,h⟩ := w.one d t
    simp only [record,face,if_true,tag,h,List.map_cons,List.map_nil]
    exact ⟨_,rfl⟩

theorem regular (t : b e) (v : r.regular) (m : Printed C J β σ ρ) :
    Hush (score β ρ ξ) (record true (e,r)) ↔ ξ e = r.coeff * ρ (σ.rep α) := by
  have d := v₀.budget.2.2.2.2.1.mp v
  rw [hush_record]
  cases v₀ with
  | made w =>
    convert w.regular t d m.2 (c:=ξ e) using 1
    simp only [tag,co]
    split
    · rfl
    · next p => rw [m.2 _ (w.start.root w.dock.hub) p,mul_zero,mul_zero]


end
end FastLDMI.Fen
