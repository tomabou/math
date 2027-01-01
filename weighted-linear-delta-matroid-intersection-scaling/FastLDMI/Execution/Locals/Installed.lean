import FastLDMI.Execution.Locals.Expand

/-! # Every expansion is implemented by a local program in the table -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

variable [Field K] [DecidableEq K] {q : Pulse A} {x : Γ} {f : Plan m i K Γ A}

theorem installed {s : Script p A} (h : Expand p q s) :
    ∃ (Γ : Type) (x : Γ) (f : Plan m i K Γ A), Stored p q x f ∧ f.eval p x = s := by
  cases h with
  | boot h z =>
      refine ⟨_,_,_,Stored.boot h z,?_⟩
      simp only [Locals.boot_eq,Source.val]
  | forest x =>
      refine ⟨_,_,_,Stored.forest x,?_⟩
      simp only [Locals.forest_eq,Source.val]
  | answer x =>
      refine ⟨_,_,_,Stored.answer x,?_⟩
      simp only [Locals.bits_eq,Source.val]
  | register x =>
      refine ⟨_,_,_,Stored.register x,?_⟩
      simp only [Locals.commit_eq,Source.val]
  | align x =>
      refine ⟨_,_,_,Stored.align x,?_⟩
      rfl
  | count s =>
      refine ⟨_,_,_,Stored.count s,?_⟩
      rfl
  | zone j =>
      refine ⟨_,_,_,Stored.zone j,?_⟩
      simp only [Locals.arguments_eq,Source.val]
  | reset x =>
      refine ⟨_,_,_,Stored.reset x,?_⟩
      simp only [Locals.reset_eq,Source.val]
  | blank x =>
      refine ⟨_,_,_,Stored.blank x,?_⟩
      simp only [Locals.blank_eq,Source.val]
  | restore x Z =>
      refine ⟨_,_,_,Stored.restore x Z,?_⟩
      simp only [Locals.restore_eq,Source.val]
  | build x Z =>
      refine ⟨_,_,_,Stored.build x Z,?_⟩
      simp only [Locals.prepareBuild_eq,Source.val]
  | start r z x =>
      refine ⟨_,_,_,Stored.start r z x,?_⟩
      simp only [Locals.start_eq,Source.val]
  | upper r z x Z G =>
      refine ⟨_,_,_,Stored.upper r z x Z G,?_⟩
      simp only [Locals.upper_eq,Source.val]
  | band x e =>
      refine ⟨_,_,_,Stored.band x e,?_⟩
      rfl
  | report r g =>
      refine ⟨_,_,_,Stored.report r g,?_⟩
      simp only [Locals.report_eq,Source.val]
  | maximum x w =>
      refine ⟨_,_,_,Stored.maximum x w,?_⟩
      simp only [Locals.panel_eq,Source.val]
  | consume x w b =>
      refine ⟨_,_,_,Stored.consume x w b,?_⟩
      simp only [Locals.consume_eq,Source.val]
  | prepare x l =>
      refine ⟨_,_,_,Stored.prepare x l,?_⟩
      rfl
  | release x w =>
      refine ⟨_,_,_,Stored.release x w,?_⟩
      simp only [Locals.panel_eq,Source.val]
  | size r b =>
      refine ⟨_,_,_,Stored.size r b,?_⟩
      simp only [Locals.size_eq,Source.val]
  | query r b s h =>
      refine ⟨_,_,_,Stored.query r b s h,?_⟩
      simp only [Locals.ask_eq,Source.val]
  | move r b s g =>
      refine ⟨_,_,_,Stored.move r b s g,?_⟩
      simp only [Locals.ask_eq,Source.val]
  | high r b s e g =>
      refine ⟨_,_,_,Stored.high r b s e g,?_⟩
      simp only [Locals.high_eq,Source.val]
  | write r w =>
      refine ⟨_,_,_,Stored.write r w,?_⟩
      simp only [Locals.answer_eq,Source.val]
  | writeMove r δ k j =>
      refine ⟨_,_,_,Stored.writeMove r δ k j,?_⟩
      simp only [Locals.move_eq,Source.val]
  | writeLift r δ e j =>
      refine ⟨_,_,_,Stored.writeLift r δ e j,?_⟩
      simp only [Locals.lift_eq,Source.val]

end
end FastLDMI.Locals
