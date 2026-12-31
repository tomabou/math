import Rank2.Contact.Join

/-! A zero-cost projection to a subroutine input and two successive
queries until the first failure on the pair of axes. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable [DecidableEq K] {t t' : Trail m} {c₁ c₂ : Cause m}

open Forest
variable {W W' : Wire} {x₀ : W K} {y₀ : W' K} {L : Type} {a₁ b₁ : ℝ}


abbrev Watch (W : Wire) (L : Type) := Flow W (fun _ : L => W)

def focus (r : Code W W') (f : Watch W' L) : Watch W L :=
  ((Flow.after r f).retain).bind fun i => Flow.send i .fst

theorem focus_ok {f : Watch W' L} {r : Code W W'} {Q : L → Prop}
    (hr : Meets (r.run (height g) x₀) y₀ 0 0)
    (hf : Pays g f y₀ (Lens.tells (W:=W') Q y₀ a₁) h) :
    Pays g (focus r f) x₀ (Lens.tells (W:=W) Q x₀ a₁) h := by
  unfold focus
  apply (hf.pre hr).retain.bind_same
  rintro i ⟨x,y⟩ c ⟨hx,hy,hi,hc⟩
  dsimp only at hx hy
  subst x y
  have he : Meets ((.fst : Code (Both W W') W).run (height g) (x₀,y₀)) x₀ 0 h :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  exact Pays.send (V:=fun _ : L => W) (i:=i) he ⟨rfl,hi,by simpa using hc⟩

def both (q : Fin 2 → Watch W (Option L)) : Watch W (Option (Fin 2 × L)) :=
  (q 0).bind fun o =>
    match o with
    | some e => Flow.label (some (0,e))
    | none => (q 1).bind fun p => Flow.label (p.map (Prod.mk 1))

def Any (Q : Fin 2 → Option L → Prop) : Option (Fin 2 × L) → Prop
  | some e => Q e.1 (some e.2)
  | none => ∀ α, Q α none

theorem both_ok {q : Fin 2 → Watch W (Option L)} {Q : Fin 2 → Option L → Prop}
    (hq : ∀ α, Pays g (q α) x₀ (Lens.tells (W:=W) (Q α) x₀ a₁) h) (hw : 0 ≤ a₁) :
    Pays g (both q) x₀ (Lens.tells (W:=W) (Any Q) x₀ (2*a₁)) h := by
  unfold both
  apply (hq 0).bind_same
  rintro (_|e) y c ⟨rfl,he,hc⟩
  · apply (hq 1).bind_same
    rintro (_|f) y' c' ⟨rfl,hf,hc'⟩
    · apply Pays.label
      exact ⟨rfl,fun i => by fin_cases i <;> assumption,by linarith⟩
    apply Pays.label
    exact ⟨rfl,hf,by linarith⟩
  apply Pays.label
  exact ⟨rfl,he,by linarith⟩

theorem adjust {f : Watch W L} {Q Q' : L → Prop}
    (hf : Pays g f x₀ (Lens.tells (W:=W) Q x₀ a₁) h)
    (hq : ∀ i, Q i → Q' i) (hw : a₁ ≤ b₁) (hh : h ≤ h') :
    Pays g f x₀ (Lens.tells (W:=W) Q' x₀ b₁) h' :=
  (hf.weaken hh).change fun i _ _ hi => ⟨hi.1,hq i hi.2.1,hi.2.2.trans hw⟩

end Round
end Rank2.Local

