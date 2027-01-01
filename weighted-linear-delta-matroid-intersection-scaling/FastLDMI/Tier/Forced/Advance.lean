import FastLDMI.Tier.Forced.Pick

/-! # Appending a verified stage to the partial plan -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


variable {q₁ : Fin m → ℤ} {v₀ : Adapt.Stage K m × (Fin m → ℤ)}

theorem History.advance (h : History z e D W o α.val)
    (a : Trial.Answers e F X D W) (d : Regular t F) (w : Thin z)
    (q : Route.Candidate z r e R X D) (p : appropriate e F α W o s₀)
    (l : q₁ = s₀.pay o.final)
    (u : idle t e D F α → s₀.hub = e (F α).origin) :
    History z e D W (Adapt.advance o α s₀ q₁) (α.val+1) := by
  refine ⟨h.done.advance p l,?_,?_⟩
  · intro i v g
    by_cases t₁ : i = α
    · subst i
      simp [Adapt.advance,u g]
    simp only [Adapt.advance,Function.update_of_ne t₁]
    exact h.hub _ (by omega) g
  intro i v g
  by_cases t₁ : i = α
  · subst i
    simp only [Adapt.advance,Function.update_self]
    exact h.same a d w g q p (u g)
  simp only [Adapt.advance,Function.update_of_ne t₁]
  exact h.row _ (by omega) g

def advance (o : Adapt.Output K k m) (α : Fin k)
    (v : Adapt.Stage K m × (Fin m → ℤ)) := do
  let y ← Pulse.fst v
  let q ← Pulse.snd v
  let s ← ref o.step
  let z ← Pulse.put s α y
  ref (Adapt.Output.mk z q)

omit [Field K] in
theorem advance_val (o : Adapt.Output K k m) (α : Fin k)
    (v : Adapt.Stage K m × (Fin m → ℤ)) :
    (advance o α v).val = Adapt.advance o α v.1 v.2 := rfl

omit [Field K] in
theorem advance_time (o : Adapt.Output K k m) (α : Fin k)
    (v : Adapt.Stage K m × (Fin m → ℤ)) : (advance o α v).time = 14 := rfl

variable [DecidableEq K]

def compose (o : Adapt.Output K k m) (α : Fin k) (x : Fin m → K)
    (q : Fin m → ℤ) (h : Fin m) (z : Flags m) (l : ℤ) := do
  let a ← normalizeAt x q h z l
  advance o α a

theorem compose_time (o : Adapt.Output K k m) (α : Fin k) (x : Fin m → K)
    (q : Fin m → ℤ) (h : Fin m) (z : Flags m) (l : ℤ) :
    (compose o α x q h z l).time ≤ 79+m*108 := by
  rw [compose,bind_time,advance_time]
  have y := normalizeAt_time x q h z l
  omega

theorem History.compose (h : History z e D W o α.val)
    (a : Trial.Answers e F X D W) (d : Regular t F) (w : Thin z)
    (q : Route.Candidate z r e R X D) (pos : 0 < m) :
    let x := Adapt.travel o.step (W α) α.val
    let i := (choose pos t r e D F α o.final x).val
    let v := Forced.compose o α x o.final i (Reform.zones e F α) (Reform.lengths F α)
    History z e D W v.val (α.val+1) := by
  obtain ⟨p,b⟩ := h.pick d a q pos
  obtain ⟨u,y,g⟩ := normalizeAt_val p (Reform.zones e F α) (Reform.lengths F α)
  simp only [Forced.compose,bind_val,advance_val]
  exact h.advance a d w q u y (fun v => g.trans (b v))

end
end FastLDMI.Tier.Forced
