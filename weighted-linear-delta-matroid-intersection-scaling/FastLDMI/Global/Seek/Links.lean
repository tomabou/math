import FastLDMI.Global.Seek.Fields

/-! # Equality of leading contacts by comparing only the side rectangles -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}


def Agree (C : Finset V) (x y : Bed V K) :=
  ∀ i j, inside C i → inside C j → tight y.q y.B i j = tight x.q x.B i j

def links (p : Slate.Plan V W K) (x : Bed V K) := do
  let n ← ref p.n
  let t ← ref p.sheet
  let e ← ref t.e
  let y ← ref t.x
  let side ← ref t.side
  every side fun i => every (Slate.fin p.n).indices (corner e x y i)

theorem links_time (p : Slate.Plan V W K) (x : Bed V K) :
    (links p x).time ≤ 13+p.sheet.side.length*(12+p.n*154) := by
  simp only [links,bind_time,ref_time,ref_val]
  have y : (Slate.fin p.n).indices.length = p.n := by
    simp [Slate.fin,Axis.indices]
  have b := every_time p.sheet.side (fun i =>
    every_time (Slate.fin p.n).indices (corner_time p.sheet.e x p.sheet.x i))
  rw [y] at b
  ring_nf at b ⊢;omega

theorem same_part (z : Surface P (inside C) x L) (sc : Span (inside C) e)
    {i j : U} (w : x.m (e i) = x.m (e j)) : tight x.q x.B (e i) (e j) = 0 := by
  have a : x.B (e i) (e j) = 0 := by
    change (x.B.submatrix e e) i j = _
    rw [z.contact sc];exact if_pos w
  simp [tight_apply,a]

theorem links_val (a : Slate.Prepared v γ d C h y φ l p)
    (old : Surface P (inside C) x L) (new : Surface Q (inside C) y M)
    (r : ∀ i, inside C i → y.m i = x.m i) :
    (links p x).val ↔ Agree C x y := by
  let e := p.sheet.e
  have t : Span (inside C) e := a.data.span
  have y' : Rim p.sheet.side e y.m p.child := by
    have z := a.data.rim
    rw [a.data.scope,a.data.top] at z
    exact z
  simp only [links,bind_val,ref_val,every_val,Axis.contains,forall_const,corner,
    a.data.scope,Pulse.both_val,compare_val,Pulse.read]
  constructor
  · intro z i j g h
    obtain ⟨i,rfl⟩ := t.fill _ g
    obtain ⟨j,rfl⟩ := t.fill _ h
    by_cases u : i ∈ p.sheet.side
    · exact (z i u j).1
    by_cases w : j ∈ p.sheet.side
    · exact (z j w i).2
    have b := (not_ne_iff.mp (mt (y'.2 _).mpr u)).trans
      (not_ne_iff.mp (mt (y'.2 _).mpr w)).symm
    rw [same_part new t b,same_part old t]
    rw [← r _ (t.mem i),← r _ (t.mem j)];exact b
  exact fun z i _ j => ⟨z _ _ (t.mem i) (t.mem j),z _ _ (t.mem j) (t.mem i)⟩

end
end FastLDMI.Global.Seek
