import FastLDMI.TS2.Sparse.Entry

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Sparse

open Compress Projection Refill
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)} {d : Axis V}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}

variable {mix : Fin n → Fin l → K} {Z : Patch V K m}
    {W : Matrix V (Fin m) K}

open Recursive
variable {P : Strip.Rig (Fin m) (Labels m)}

def complete (d : Axis V) (P : Strip.Rig (Fin m) (Labels m)) (δ : MM.Bank)
    (α : V ≃ Fin n) (s : Slots V) (x : V) (e : Fin m → V)
    (ρ : Fin l → V) (π : V → Fin m) (mix : Fin n → Fin l → K)
    (k : Fin m) (Y : Record (Fin m) K) (p : Panel (Fin m) K) := do
  let g ← Pulse.fst p
  let f ← Pulse.snd p
  let A ← Pulse.fst f
  let u ← Pulse.snd f
  let t ← Pulse.fst u
  let w ← Pulse.snd u
  let z ← answer P ρ π k Y g A t w
  let D ← Pulse.fst z
  let X ← Pulse.snd z
  let W ← blend d δ α ρ π mix X
  enter d P.d s x e π Y D W

def fee (P : Strip.Rig (Fin m) (Labels m)) (δ : MM.Bank) (K : Type)
    [Field K] (C N n l : ℕ) :=
  (Strip.rate C P.l+530)*N^2*P.T + TimeSplit.time δ K n l m + 139 + 22*l + n*(223+m*23)

theorem complete_ok (d : Axis V) (v : δ.Good) (u : Strip.Limit P K N C)
    (r : Reduced s h R w B f β e π t k Y)
    (q : t.Total (B.submatrix e e) (f ∘ e)) (b : Map R β α ρ mix) (o : e k = x) :
    let z := complete d P δ α s x e ρ π mix k Y
      (t.hub,B.submatrix e e,f ∘ e,w ∘ e)
    Patch.Ready s h x w B f e z.val ∧ z.time ≤ fee P δ K C N n l := by
  subst x
  obtain ⟨j,c⟩ := answer_ok u r q b.image
  obtain ⟨a,c₂⟩ := blend_ok v d α ρ π mix
    (answer P ρ π k Y t.hub (B.submatrix e e) (f ∘ e) (w ∘ e)).val.2
  obtain ⟨j₁,c₁⟩ := enter_ok d P.d r.toTotal r.inv (correct r j b 0)
  simp only [complete,bind_val,bind_time,Pulse.fst,Pulse.snd,a]
  refine ⟨j₁,?_⟩
  have n₁ : d.len = n := (Axis.length_eq d).trans (Strip.dimension α)
  rw [n₁] at c₁ c₂
  unfold fee
  linarith

end Sparse

end
end FastLDMI.TS2
