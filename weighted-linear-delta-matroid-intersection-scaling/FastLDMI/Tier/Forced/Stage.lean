import FastLDMI.Tier.Forced.Advance

/-! # Rewind only the active probe, then choose and append its fan -/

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


variable [DecidableEq K]

def recover (W : Rect K k m) (α : Fin k) (o : Adapt.Output K k m) := do
  let b ← tab (ordinal m) (Pulse.cell W α)
  let s ← ref o.step
  let i ← ref α.val
  invoke (Adapt.rewind s b i)

theorem recover_spec (h : History z e D W o α.val)
    (p : Trial.Answers e F X D W) :
    (recover W α o).val = Adapt.travel o.step (W α) α.val ∧
    (recover W α o).time ≤
      12 + m*11 + 24*k + 12*Adapt.costUntil o.step (Reform.zones e F) α α.val := by
  have a := Adapt.rewind_spec (t:=α) h.done (Reform.nested z.ordered e)
    (Reform.support p) le_rfl le_rfl
  have b := tab_le (ordinal m) (p:=Pulse.cell W α) (n:=7) (fun _ => le_rfl)
  rw [ordinal_len] at b
  have y : (tab (ordinal m) (Pulse.cell W α)).val = W α := rfl
  simp only [recover,bind_val,ref_val,invoke_val,y,bind_time,ref_time,invoke_time]
  refine ⟨a.1,?_⟩
  have t₁ := a.2
  omega

def stage (pos : 0 < m) (t : Policy) (r : Axis V) (e : V ≃ Fin m) (D : Finset (Fin m))
    (F : Jobs V K k) (W : Rect K k m) (Z : TimeSplit.Zones k m) (l : Fin k → ℤ)
    (α : Fin k) (o : Adapt.Output K k m) := do
  let x ← recover W α o
  let q ← ref o.final
  let i ← choose pos t r e D F α q x
  let z ← Pulse.read Z α
  let j ← Pulse.read l α
  Forced.compose o α x q i z j

theorem stage_spec (h : History z e D W o α.val)
    (a : Trial.Answers e F X D W) (d : Regular t F) (w : Thin z)
    (q : Route.Candidate z r e R X D) (pos : 0 < m) :
    let p := stage pos t r e D F W (Reform.zones e F) (Reform.lengths F) α o
    History z e D W p.val (α.val+1) ∧
    Adapt.spent p.val.step (Reform.zones e F) (α.val+1) =
      Adapt.spent o.step (Reform.zones e F) α.val +
      Adapt.costUntil o.step (Reform.zones e F) α α.val ∧
    p.time ≤ 184 + m*182 + 24*k + 12*Adapt.costUntil o.step (Reform.zones e F) α α.val := by
  obtain ⟨u,b⟩ := recover_spec h a
  simp only [stage,bind_val,ref_val,Pulse.read,u,bind_time,ref_time]
  refine ⟨h.compose a d w q pos,?_,?_⟩
  · rw [Forced.compose,bind_val,advance_val]
    exact Adapt.spent_step ..
  let x := Adapt.travel o.step (W α) α.val
  have p := choose_time pos t r e D F α o.final x
  have y := compose_time o α x o.final (choose pos t r e D F α o.final x).val
    (Reform.zones e F α) (Reform.lengths F α)
  unfold x at *
  omega

end
end FastLDMI.Tier.Forced
