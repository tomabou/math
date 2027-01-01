import FastLDMI.Global.Badge.Duo

/-! # Paid gather and writeback along an arbitrary injection -/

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

variable {A : Type}

def gather (a : Axis U) (e : U → V) (x : V → A) :=
  tab a fun i => do
    let u ← Pulse.read e i
    Pulse.read x u

theorem gather_ok (a : Axis U) (e : U → V) (x : V → A) :
    (gather a e x).Ensures (· = x ∘ e) (4+a.len*11) :=
  ⟨rfl,tab_le a (n:=7) fun _ => le_rfl⟩

def scatter (a : Axis U) (e : U → V) (x : V → A) (z : U → A) :=
  roll a.indices (fun i => do
    let u ← Pulse.read e i
    let b ← Pulse.read z i
    Pulse.join u b) x (fun v f => put f v.1 v.2)

theorem scatter_le (a : Axis U) (e : U → V) (x : V → A) (z : U → A) :
    (scatter a e x z).time ≤ 3+a.len*22 :=
  roll_le _ _ _ (n:=12) (m:=4) (fun _ => le_rfl) (fun _ _ => le_rfl)

def Patch (e : U → V) (x y : V → A) (z : U → A) : Prop :=
  (∀ i, y (e i) = z i) ∧ ∀ j, (∀ i, e i ≠ j) → y j = x j

theorem scatter_ok (a : Axis U) (t : Function.Injective e) (x : V → A) (z : U → A) :
    (scatter a e x z).Ensures (fun y => Patch e x y z) (3+a.len*22) := by
  refine ⟨?_,scatter_le ..⟩
  have w (l : List U) :
      let y := l.foldr (fun i f => Function.update f (e i) (z i)) x
      (∀ i ∈ l, y (e i) = z i) ∧ ∀ j, (∀ i ∈ l, e i ≠ j) → y j = x j := by
    induction l with
    | nil => simp
    | cons i l ih =>
      constructor
      · intro j g
        by_cases p : j = i
        · simp [p]
        simp only [List.foldr_cons,Function.update_of_ne (t.ne p)]
        exact ih.1 _ ((List.mem_cons.mp g).resolve_left p)
      intro j g
      simp only [List.foldr_cons,Function.update_of_ne (Ne.symm (g i List.mem_cons_self))]
      exact ih.2 j fun b n => g b (List.mem_cons_of_mem _ n)
  rw [scatter,roll_val]
  exact ⟨fun i => (w _).1 i (a.contains i),fun j h => (w _).2 j fun i _ => h i⟩

end
end FastLDMI.Global.Spoke
