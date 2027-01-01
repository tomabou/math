import FastLDMI.Prefer.History

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Polar.Frontier MM MM.Schur TimeSplit Sweep Pulse Tier.Forced
open Tier.Emit (ordinal ordinal_len)
noncomputable section
variable {K : Type} [Field K] {n k t p H : ℕ} {a i : Fin k} {j h : Fin n}
  {Z : Zones k n} {R : Rect K k n} {u : Fin k → Fin n} {ℓ : Fin k → ℤ}
  {q : Fin n → ℤ} {x : Fin n → K} {w : Adapt.Output K k n} {b : Adapt.Stage K n}
variable [DecidableEq K]

variable (r : History u R Z ℓ q w a.val) (v : Adapt.Ordered Z) (y : Z.Support R)
  (g : Adapt.Nonzero R)

include r v y in
theorem rewind :
    (recover R a w).val = Adapt.travel w.step (R a) a.val ∧
    (recover R a w).time ≤ 12 + n*11 + 24*k + 12*Adapt.costUntil w.step Z a a.val := by
  have z := Adapt.rewind_spec (t:=a) r.done v y le_rfl le_rfl
  have c := tab_le (ordinal n) (p:=Pulse.cell R a) (n:=7) (fun _ => le_rfl)
  rw [ordinal_len] at c
  have d : (tab (ordinal n) (Pulse.cell R a)).val = R a := rfl
  simp only [recover,bind_val,ref_val,invoke_val,d,bind_time,ref_time,invoke_time]
  refine ⟨z.1,?_⟩
  have p := z.2
  omega

def stage (pos : 0 < n) (u : Fin k → Fin n) (R : Rect K k n)
    (Z : Zones k n) (ℓ : Fin k → ℤ) (a : Fin k) (w : Adapt.Output K k n) := do
  let x ← recover R a w
  let q ← ref w.final
  let i ← choose pos u a q x
  let z ← Pulse.read Z a
  let j ← Pulse.read ℓ a
  Tier.Forced.compose w a x q i z j

include r v y g in
theorem stage_spec (pos : 0 < n) :
    let p := stage pos u R Z ℓ a w
    History u R Z ℓ q p.val (a.val+1) ∧
    Adapt.spent p.val.step Z (a.val+1) = Adapt.spent w.step Z a.val + Adapt.costUntil w.step Z a a.val ∧
    p.time ≤ 184 + n*182 + 24*k + 12*Adapt.costUntil w.step Z a a.val := by
  obtain ⟨e,b⟩ := rewind r v y
  simp only [stage,bind_val,ref_val,Pulse.read,e,bind_time,ref_time]
  obtain ⟨c,h,z⟩ := choose_spec pos u a w.final (r.done.input_ne g a)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,d,f⟩ := normalizeAt_val c (Z a) (ℓ a)
    rw [Tier.Forced.compose,bind_val,advance_val]
    exact r.advance x d (fun p => f.trans (h p))
  · rw [Tier.Forced.compose,bind_val,advance_val]
    exact Adapt.spent_step ..
  have f := compose_time w a (Adapt.travel w.step (R a) a.val) w.final (choose pos u a w.final
    (Adapt.travel w.step (R a) a.val)).val (Z a) (ℓ a)
  omega

end
end FastLDMI.Prefer
