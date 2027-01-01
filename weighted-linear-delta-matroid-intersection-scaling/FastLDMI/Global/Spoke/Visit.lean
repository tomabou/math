import FastLDMI.Global.Spoke.Paint

/-! # Applying cached child operators in one pass -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}

def visit (l : List V) (o : V → Engine V K) (y : V → K) :=
  roll l (Pulse.read o) y fun u z => u z

def restrict (C : V → Prop) (m : V → V) (l : List V) :=
  fun i => C i ∧ m i ∈ l

theorem visit_ok (t : l.Nodup) (w : ∀ i ∈ l, Writes (region C m i) A (f i) (o i))
    (d : ∀ i ∈ l, InZone (region C m i) A) :
    (visit l o y).Ensures (Paint (restrict C m l) A y)
      (3+∑ i ∈ l.toFinset, (9+f i)) := by
  induction l with
  | nil => exact ⟨by simp [Paint,restrict,visit,roll],le_rfl⟩
  | cons i l ih =>
    obtain ⟨h,r⟩ := List.nodup_cons.mp t
    have q := ih r (fun j z => w j (List.mem_cons_of_mem _ z))
      (fun j z => d j (List.mem_cons_of_mem _ z))
    have b := w i List.mem_cons_self (visit l o y).val
    constructor
    · rw [show restrict C m (i::l) = (fun j => restrict C m l j ∨ region C m i j) by
        ext; simp [restrict,region];tauto]
      exact q.1.add b.1 (d _ List.mem_cons_self) (fun j p e => h (p.2 ▸ e.2))
    rw [List.toFinset_cons,sum_insert (by simpa)]
    change 4+3+1+(visit l o y).time+1+(o i (visit l o y).val).time ≤ _
    have := q.2; have := b.2; omega

theorem joint (t : l.Nodup) (r : ∀ i, C i → m i ∈ l)
    (w : ∀ i ∈ l, Writes (region C m i) A (f i) (o i))
    (d : ∀ i ∈ l, InZone (region C m i) A) :
    Writes C A (3+∑ i ∈ l.toFinset, (9+f i)) (visit l o) := by
  intro y
  have v := visit_ok (y:=y) t w d
  rwa [show restrict C m l = C from funext fun i => propext (and_iff_left_of_imp (r i))] at v

end
end FastLDMI.Global.Spoke
