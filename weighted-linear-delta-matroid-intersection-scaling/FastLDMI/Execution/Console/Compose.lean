import FastLDMI.Execution.Console.Leaves

/-! # Sequencing and selecting routines in an extended context -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {Γ Δ Θ A B C K : Type} {m i n x y : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}

variable {act : Action A} {r : Plan act} {x : Γ} {c : Routine m i K Γ A}

theorem thenRun {f : A → Action B} {t : ∀ y, Plan (f y)} {d : Routine m i K (Γ × A) B}
    (h : Represents b r c x) (g : ∀ y, Represents b (t y) d (x,y)) :
    Represents b (.chain r t) (.bind c d) x := by
  constructor
  · intro y w e
    obtain ⟨v,i,j,u,a,rfl⟩ := e
    obtain ⟨l,p,k⟩ := h.forward u
    obtain ⟨s,q,f⟩ := (g v).forward a
    exact ⟨_,⟨v,l,s,p,q,rfl⟩,cat (cat k (mark b _)) f⟩
  · intro y w e
    obtain ⟨v,i,j,u,a,rfl⟩ := e
    obtain ⟨l,p,k⟩ := h.backward u
    obtain ⟨s,q,f⟩ := (g v).backward a
    exact ⟨_,⟨v,l,s,p,q,rfl⟩,cat (cat k (mark b _)) f⟩

theorem select {other : Action A} {t : Plan other} {d : Routine m i K Γ A}
    {v : Arg m i K Γ Bool} (h : Represents b r c x) (g : Represents b t d x) :
    Represents b (.branch (v.val x) r t) (.choose v c d) x := by
  have step := cat (mark b .load) (mark b .branch)
  constructor
  · intro y w e
    obtain ⟨s,u,rfl⟩ := e
    split at u <;> rename_i he
    · obtain ⟨l,i,a⟩ := h.forward u
      exact ⟨_,⟨l,by rw [if_pos he]; exact i,rfl⟩,cat step a⟩
    · obtain ⟨l,i,a⟩ := g.forward u
      exact ⟨_,⟨l,by rw [if_neg he]; exact i,rfl⟩,cat step a⟩
  · intro y q e
    obtain ⟨s,u,rfl⟩ := e
    split at u <;> rename_i he
    · obtain ⟨l,i,a⟩ := h.backward u
      exact ⟨_,⟨l,by rw [if_pos he]; exact i,rfl⟩,cat step a⟩
    · obtain ⟨l,i,a⟩ := g.backward u
      exact ⟨_,⟨l,by rw [if_neg he]; exact i,rfl⟩,cat step a⟩

theorem openSome {f : A → Action B} {t : ∀ y, Plan (f y)} {d : Routine m i K (Γ × A) B}
    {v : Arg m i K Γ (Option A)} (g : ∀ y, Represents b (t y) d (x,y)) :
    Represents b (.decode (v.val x) t) (.decode v d) x := by
  have step := cat (mark b .tag) (cat (mark b .branch) (mark b .load))
  constructor
  · intro y w e
    obtain ⟨z,i,h,a,rfl⟩ := e
    obtain ⟨l,p,k⟩ := (g z).forward a
    exact ⟨_,⟨z,l,h,p,rfl⟩,cat step k⟩
  · intro y q e
    obtain ⟨z,i,h,a,rfl⟩ := e
    obtain ⟨l,p,k⟩ := (g z).backward a
    exact ⟨_,⟨z,l,h,p,rfl⟩,cat step k⟩

end
end FastLDMI.Console
