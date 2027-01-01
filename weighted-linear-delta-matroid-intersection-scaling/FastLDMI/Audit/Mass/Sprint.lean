import FastLDMI.Audit.Mass.Drift
import FastLDMI.Global.Sprint.Service

/-! # The two paid upper ticks and the subsequent reorientation -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Audit.Mass
open Polar Arbor Gliding Distance Numeric Numeric.Dispatch
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Numeric.Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {β : MM.Bank} {ε γ : ℝ}
  {α : I → ℤ} {y₀ : Numeric.Face T I K} {order : List W}
  {v : Axis (Axes T I)} {t₀ : Axis T} {w₀ : Axis W}
  {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

open Global Numeric.Dynamic

theorem ticks {V : Type} [Fintype V] [DecidableEq V] [DecidableEq K]
    (v : Axis V) (t : Finset V) (m : V → V) (z : Sprint.Pair V K) (k : ℕ) :
    mass (Sprint.iterate v t m z k).1.q ≤ mass z.1.q + Fintype.card V * (k:ℤ) := by
  induction k with
  | zero => simp [Sprint.iterate]
  | succ k h =>
    let r := Sprint.iterate v t m z k
    have one (i : V) : |(Sprint.tick v (m,r,t)).1.q i - r.1.q i| ≤ 1 := by
      have c := Signed.advance (Arbor.Code.chosen v r.1 t) r.1.m r.1.q 1 i
      rw [abs_one] at c
      exact c
    have b := close (q:=r.1.q) (r:=(Sprint.tick v (m,r,t)).1.q) (Equiv.refl _) 1 one
    rw [Nat.cast_succ,mul_add,←add_assoc]
    exact b.trans (add_le_add_left h _)

variable [DecidableEq K] {G H : Square T I K}

theorem sprint (f : Flight.Fleet β ε γ) (seed : T)
    (u : 0 < v.len) (r : v.len ≤ N) (o : ∀ i, i ∈ order)
    (h : Numeric.Valid A α B y₀) (z : Base B D y₀ x) (table : FullTable y₀ x G)
    (query : Numeric.Query data B y₀ F false (some 1))
    (width : B.Width y₀.chart F false (B.limit (some 1) order) σ)
    (run : (Sprint.hardware t₀ w₀ v seed β).task
      (Sprint.request B D x G y₀ α F σ) ((y,E),H) d) :
    mass y.q ≤ mass x.q + Fintype.card (Axes T I) * (2:ℤ) := by
  obtain ⟨_,_,_,j,_⟩ := query.chosen
  obtain ⟨e,s⟩ := Sprint.unit width
  have a := Sprint.setup h z
  obtain ⟨_,b⟩ := Sprint.phase v a table z.clipped e (width.legal o j.independent) s
  obtain ⟨_,p⟩ := a.ready
  obtain ⟨g,_⟩ := Sprint.run_ok f u r t₀ w₀ _ b p.alt
  obtain ⟨_,b',_⟩ := g.shaped
  obtain ⟨ρ,c⟩ := Signed.relabel b'.mirror.compatible
  have q := run.1.trans (Sprint.execute_val t₀ w₀ v seed β)
  have eq := congrArg (fun z : Sprint.Output T I K W => z.1.1) q
  dsimp only at eq
  rw [eq]
  rw [mass,← Equiv.sum_comp ρ]
  simp only [c]
  exact ticks v (movers B y₀.chart F) mate (x,G) 2


end
end FastLDMI.Audit.Mass
