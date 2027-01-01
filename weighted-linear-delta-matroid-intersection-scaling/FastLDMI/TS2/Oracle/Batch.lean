import FastLDMI.TS2.Oracle.Scatter

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Oracle

open Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] {m n k c l N C : ℕ} {A : PairTable m K}
    {α g : Labels m → K} {d : Finset (Fin m)} {w : Fin m → ℕ}
    {D : Finset (Labels m)} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f : Fin m → K}

variable {h : Fin m → Fin m} {a : Axis (Fin m)} {i : Fin m} {y : Fin m → K}

variable {ω : Axis (Fin n)} {Z : Fin n → Labels m → K}
    {p : Strip.Rig (Fin n) (Labels m)}
    {X : Matrix (Fin n) (Fin m) K}

structure Batch (s : Slots (Fin m)) (B : Matrix (Fin m) (Fin m) K)
    (f : Fin m → K) (w : Fin m → ℕ) (Q : Fin n → Finset (Labels m))
    (X : Matrix (Fin n) (Fin m) K) : Prop where
  whole : ∀ i, Whole (home m) (Q i)
  signal : ∀ i y, s.Success B f (extract (Q i)) y ↔ y ⬝ᵥ X i ≠ 0
  best : ∀ d y, s.Success B f d y →
    ∃ i, y ⬝ᵥ X i ≠ 0 ∧ Compress.score w d ≤ Compress.score w (extract (Q i))

def pushAll (ω : Axis (Fin n)) (a : Axis (Fin m)) (h : Fin m → Fin m) (Z : Fin n → Labels m → K) :=
  tab ω fun i => do
    let z ← read Z i
    scatter a h z

theorem pushAll_time (ω : Axis (Fin n)) (a : Axis (Fin m)) (h : Fin m → Fin m)
    (Z : Fin n → Labels m → K) :
    (pushAll ω a h Z).time ≤ 4+ω.len*(16+a.len*34) := by
  refine (tab_le ω (n:=12+a.len*34) ?_).trans ?_
  · intro i
    rw [bind_time]
    have t := scatter_time a h (Z i)
    simp only [Pulse.read]
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem batch (q : Offers (s.pair B) (f ∘ Star.pointer s.hub) w Q)
    (z : ∀ i, Signal (s.pair B) (Q i) (f ∘ Star.pointer s.hub) (Z i))
    (ω : Axis (Fin n)) (a : Axis (Fin m)) :
    Batch s B f w Q (Matrix.of (pushAll ω a s.hub Z).val) := by
  have r (i) (y : Fin m → K) :
      KernelTest (s.pair B) (Q i) (f ∘ Star.pointer s.hub) (y ∘ Star.pointer s.hub) ↔
        y ⬝ᵥ Matrix.of (pushAll ω a s.hub Z).val i ≠ 0 := by
    rw [z i]
    exact iff_of_eq (congrArg (· ≠ 0) (scatter_dot a s.hub (Z i) y).symm)
  refine ⟨q.valid,?_,?_⟩
  · intro i y
    rw [Slots.Success,joins (q.valid i)]
    exact r i y
  intro d y t
  obtain ⟨i,m,e⟩ := q.covers d _ t
  exact ⟨i,(r i y).mp m,e⟩

def gather [DecidableEq K] (p : Strip.Rig (Fin n) (Labels m)) (a : Axis (Fin m))
    (h : Fin m → Fin m) (A : PairTable m K) (α : Labels m → K)
    (Q : Fin n → Finset (Labels m)) := do
  let u ← plain p.u
  let Z ← Strip.sweep p u A Q α
  pushAll p.d a h Z

theorem gather_ok [DecidableEq K] (c : Strip.Limit p K N C)
    (u : s.Total B f) (q : Offers (s.pair B) (f ∘ Star.pointer s.hub) w Q)
    (a : Axis (Fin m)) :
    let Y := gather p a s.hub (s.pair B) (f ∘ Star.pointer s.hub) Q
    Batch s B f w Q (Matrix.of Y.val) ∧
      Y.time ≤ Strip.rate C p.l*N^2*p.T+10+p.u.len*8+n*(16+m*34) := by
  obtain ⟨z,b⟩ := Strip.bounded c q.valid (clean (Projection.legal u)) (f ∘ Star.pointer s.hub)
  simp only [gather,bind_val,bind_time,plain_val]
  refine ⟨batch q (fun i => (z i).1) p.d a,?_⟩
  refine (Nat.add_le_add (Nat.add_le_add_right (plain_time p.u) _)
    (Nat.add_le_add (Nat.add_le_add_right b _) (pushAll_time ..))).trans ?_
  rw [Axis.length_eq p.d,Axis.length_eq a,Fintype.card_fin,Fintype.card_fin]
  omega

end Oracle

end
end FastLDMI.TS2
