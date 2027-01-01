import FastLDMI.Brook.Entrance

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Brook
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise Current
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


def level (v : Axis V) (C J : Finset V) (x : Store V K) (F : V → Store V K)
    (A : Matrix V V K) (h : V) (μ : V → V) (l : ℤ) (f : V → K) := do
  let X ← enter v C J x F A h
  let t ← Thaw.someCells v C (Pulse.read f)
  let p ← read x.q h
  run v C h μ l X p t

open Hunt.Code in
theorem first_cost (r : Meter.Shift C x y l) (g : 0 < l) (M R : ℕ) :
    ((M^2:ℕ):ℤ)+1 + pairs x.m C + pairs y.m C ≤ Meter.cost M (M^2) R C x y l := by
  have d := Meter.credit_pairs (M^2) R g (r.top M g.le)
  have q := le_mul_of_one_le_right (show (0:ℤ) ≤ ((M^2:ℕ):ℤ)+1 by positivity)
    (show 1 ≤ l by omega)
  unfold Meter.cost Meter.work
  change ((M^2:ℕ):ℤ) + 1 + ↑(pairs (Meter.top M C x).m C) + ↑(pairs (Meter.top M C y).m C) ≤ _
  omega

def Tested (C : Finset V) (x : Store V K) (S : V → Answer V K) (f g : V → K) :=
  ∀ i ∈ C, g i = trial C x.m S f i

theorem beam_eq (t : Tested C x S f g₀) (v : Axis V) :
    (Thaw.someCells v C (Pulse.read g₀)).val = trial C x.m S f := by
  funext i
  rw [Thaw.someCells_val]
  split
  · exact t _ (by assumption)
  exact (trial_zero C x.m S f i (by assumption)).symm

theorem level_ok (w₀ : Children (Fintype.card V + 1) P Q C x B S Y₂)
    (b₀ : Branch P (inside C) h q L l f x.toBed B)
    (o : Ready M R a D E C j) (s₀ : v.len ≤ M^2)
    (a₀ : Inlet C J x S A) (p : Outputs S F) (t : Tested C x S f g₀) :
    let z := level v C J x F A h Q.mate l g₀
    (∃ N g, Segment M R a D E C Q j (Small.start C x S) (diagonal C (blockMap x.m Y₂))
      (x.q h) (trial C x.m S f) l z.val.1 N g z.val.2) ∧
      (z.time:ℤ) ≤ 85000*Meter.cost M (M^2) R C (Small.start C x S) z.val.1 l := by
  obtain ⟨e,w⟩ := enter_ok w₀ a₀ p v h b₀.ordinary
  obtain ⟨⟨N,g,r⟩,d⟩ := on_entry w₀ b₀ o s₀
  simp only [level,bind_time,bind_val,e,beam_eq t v,Pulse.read]
  refine ⟨⟨N,g,r⟩,?_⟩
  have := first_cost r.shift b₀.positive M R
  have := Thaw.someCells_le v C (f:=Pulse.read g₀) (n:=3) fun _ => le_rfl
  have c := card_le_univ C
  rw [← v.length_eq] at c
  omega


end
end FastLDMI.Brook
