import NR15.Root.HighPrice
import NR15.Root.HighRequest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
   (T : I → Digit.Stage F) (X : I → Digit.Frame F) (V : I → RankedGrid F)
   (P : I → Mouth.Scale) (L : I → Search.Labels)
local notation "U" => fun i => fee δ (T i) (X i)
local notation "n₀" => fun i => spanTree (Prod.fst (Consent.job (T i) (X i)))
local notation "d₀" => fun i => Digit.Stage.record (T i) (X i)

def rate (δ : ℝ) (t : Stage F) (b : ℕ) := Station.rate δ (h₀ t) (Study.span t) b
def span (t : Stage F) := logFactor (200*Study.span t)

def attained (t : Stage F) (x : Digit.Frame F) (s : Search.Labels) (p : Mouth.Scale) (v : Grid F) :=
  (Digit.bare (result t x s p),v)

structure Final (t : Stage F) (x : Digit.Frame F) (s : Search.Labels) (p : Mouth.Scale)
    (K : Grid F) (v : Grid F) : Prop where
  path : Search.Optimal (Lines.graph F) (Lines.prepare (core t x K)) s
  grid : Window.Stored (warehouse (result t x s p)) v

local notation "R" => fun i => rate δ (T i) 1
local notation "a₀" => fun i => (Consent.source (T i) (X i) (V i),P i)
variable (d : 0 < δ)
    (a : ∀ i, Consent.Board (T i) (X i) (window (T i) (X i)) (duration (T i) (X i)) (V i))
    (e : ∀ i, quick (T i) (X i) = true)
include d a e

theorem brief :
    ∃ S : I → Search.Labels, ∃ W : I → Grid F,
      (∀ i, Final (T i) (X i) (S i) (P i) (V i).1 (W i)) ∧
      Paid F a₀ (fun i => attained (T i) (X i) (S i) (P i) (W i)) R := by
  obtain ⟨s,b,m⟩ := paid_motion (δ:=δ) T X V P (fun i => (a i).toActive) (fun i => (a i).grid)
  let y (i) := task (T i) (X i) (s i) (P i)
  obtain ⟨W,g,r⟩ := Motion.paid_result (X:=y) d (fun i => launch (a i) (slots (T i) (X i)).1)
  refine ⟨s,W,fun i => ⟨b i,g i⟩,?_⟩
  have q := Paid.input (F:=F) (a:=a₀) (T:=U)
  have z := q.fst.seq (paid_answers T X V d a e)
  have p := (((q.fst.fst.pair z).pair q.fst.snd).pair q.snd).seq m
  have f := (p.pair ((q.fst.fst.seq (paid_window T X)).pair q.fst.snd)).seq
    (r.mono (fun i => bill (e i)))
  apply (f.fst.pair f.snd.snd).mono
  intro i
  have h := fee_le (a i) d
  rwa [window,ite_eq_left (e i)] at h

end Glide
end NR15.Root.High
