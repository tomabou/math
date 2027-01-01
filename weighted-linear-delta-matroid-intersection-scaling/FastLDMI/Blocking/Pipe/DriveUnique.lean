import FastLDMI.Blocking.Pipe.Tower

/-! Every dispatch and checkpoint count is forced, including checkpoints containing a speculative suffix. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

variable {root : Tower I A S} {child : Tower I O Y}
    {u v : Y} {w : Bool} {kind : Bill I}

def Lone (d : Engine I A S) :=
  ∀ ⦃s xs C t win a n r w b m⦄, d s xs C t win a n → d s xs C r w b m →
    t = r ∧ win = w ∧ a = b ∧ n = m

theorem Lone.push {d : Engine I O Y} (lower : Lone d)
    (p : Driver I A O S) (L cap : ℕ) : Lone (Push L cap p d) := by
  intro s xs C t win a n r w b m h g
  induction h generalizing r w b m with
  | win a0 a1 =>
    cases g with
    | win d e =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := a0.unique d
      obtain ⟨rfl,_,rfl,rfl⟩ := lower a1 e
      exact ⟨rfl,rfl,rfl,rfl⟩
    | idle d e | again d e =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := a0.unique d
      have h := (lower a1 e).2.1
      contradiction
  | idle a0 a1 =>
    cases g with
    | idle d e =>
      obtain ⟨rfl,rfl,rfl,_,rfl⟩ := a0.unique d
      obtain ⟨rfl,_,rfl,rfl⟩ := lower a1 e
      exact ⟨rfl,rfl,rfl,rfl⟩
    | win d e =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := a0.unique d
      have h := (lower a1 e).2.1
      contradiction
    | again d => have z := (a0.unique d).2.2.2.1;contradiction
  | again a0 a1 a2 jh =>
    cases g with
    | again d e f =>
      obtain ⟨rfl,rfl,rfl,_,rfl⟩ := a0.unique d
      obtain ⟨rfl,_,rfl,rfl⟩ := lower a1 e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := jh f
      exact ⟨rfl,rfl,rfl,rfl⟩
    | win d e =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := a0.unique d
      have h := (lower a1 e).2.1
      contradiction
    | idle d => have z := (a0.unique d).2.2.2.1;contradiction

theorem Drive.lone (root : Tower I A S) (L cap : ℕ) : Lone (Drive L cap root) := by
  induction root with
  | endpt =>
    intro s xs C t win a n r w b m h g
    change EndDrive _ _ _ _ _ _ _ at h g
    cases h <;> cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | layer p _ ih => exact ih.push p L cap

end FastLDMI.Blocking.Route.Pipe.Spool
