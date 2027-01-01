import FastLDMI.TS2.Strip.Batch
import FastLDMI.Pulse.Matrix

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Pulse (fill fill_time fill_val cell cell_val cell_time invoke invoke_val invoke_time)
variable {π : K × K → Pulse K} {u : Axis V}
    {α : V ≃ Fin n} {δ : I ≃ Fin k}

def bump (π : K × K → Pulse K) (r : Cell V K) (u : V → K) := do
  let i ← Pulse.fst r
  let a ← Pulse.snd r
  let z ← π a
  let t ← read u i
  let y ← fadd z t
  put u i y

theorem bump_val (π : K × K → Pulse K) (r : Cell V K) (u : V → K) :
    (bump π r u).val = (π r.2).val • unitVec K r.1 + u := by
  change Function.update u r.1 ((π r.2).val+u r.1) = _
  ext j
  by_cases e : j = r.1
  · subst j; simp [unitVec]
  simp [unitVec,e]

def row (u : Axis V) (π : K × K → Pulse K) (x : Rope V K) := do
  let t ← tab u fun _ => ref (0:K)
  roll x ref t (bump π)

theorem row_nil (u : Axis V) (π : K × K → Pulse K) :
    (row u π []).val = 0 := rfl

theorem row_cons (u : Axis V) (π : K × K → Pulse K) (r : Cell V K) (x : Rope V K) :
    (row u π (r::x)).val = (π r.2).val • unitVec K r.1 + (row u π x).val :=
  bump_val π r _

theorem left_row (u : Axis V) (x : Rope V K) :
    (row u Pulse.fst x).val = one x := by
  induction x with
  | nil => rfl
  | cons r x ih => rw [row_cons,ih,one]; rfl

theorem right_row (u : Axis V) (x : Rope V K) :
    (row u Pulse.snd x).val = two x := by
  induction x with
  | nil => rfl
  | cons r x ih => rw [row_cons,ih,two]; rfl

theorem row_time (u : Axis V) (e : ∀ r, (π r).time ≤ 3) (x : Rope V K) :
    (row u π x).time ≤ 8 + u.len*5 + x.length * 36 := by
  have c : ∀ (r : Cell V K) (u : V → K), (bump π r u).time ≤ 29 := by
    intro r u
    have := e r.2
    simp only [bump,bind_time,Pulse.fst,Pulse.snd,Pulse.read,fadd,Pulse.put];omega
  unfold row
  rw [bind_time]
  have z := tab_le u (p:=fun _ => ref (0:K)) (n:=1) (fun _ => le_rfl)
  have t := roll_le x (tab u fun _ => ref (0:K)).val (bump π)
    (p:=ref) (n:=1) (fun _ => le_rfl) c
  omega

end Strip

end
end FastLDMI.TS2
