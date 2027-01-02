import NR15.Root.TFHigh
import NR15.Root.TFDistinct

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable (val : Valid K h f ρ G e χ p x)
    (h₀ : inked K h ρ e χ p x.2.1 L u)

variable {l : Section I F} {B : Batch F}
def Advance (x : Request F) (A : Inventory F) (m : ℕ) (u : Kit F)
    (B : Batch F) (q : ℕ) :=
  ∀ y r, Nest.Work (machine F) (set x A (m+1) (accept u B)) y r →
    Nest.Work (machine F) (set x A m u) y (q+r)

include val h₀

theorem direct_advance (v : Section.Cert K h (.second S i : Section I F))
    (b : Spells e (.second S i : Section I F) (A.2 m)) (z : m < A.1)
    (s : d ≤ n+2) (c : logFactor sz ≤ n) :
    ∃ B : Batch F, inked K h ρ e χ p x.2.1 (L++[.second S i]) (accept u B) ∧
      permitted G χ d S B ∧ Advance x A m u B (allowance χ G d n S) := by
  let B := Seat.prepare F (directArg x (A.2 m) u.2.1)
  obtain ⟨Y,a⟩ := direct_ready val h₀ v b
  have v₁ : permitted G χ d S B := ⟨Nat.zero_le _,Nat.zero_le _⟩
  have y := allowed (u:=u) a v₁ s
  have m₀ := b.1.2.trans (card_image_of_injective _ val.stored.inj)
  have z' := price_direct (x:=x) (u:=u) (w:=A.2 m)
    (card_pos.mpr (show S.Nonempty from ⟨_,v.atPin⟩))
    (le_trans (Nat.log_mono_right (Nat.add_le_add_right (card_le_univ _) _)) c) m₀
  have j := direct_job (B:=B) (x:=x) (A:=A) (m:=m) (u:=u) rfl z' y
  refine ⟨B,h₀.step a,v₁,?_⟩
  intro y k w
  have t : (machine F).done (set x A m u) = false := decide_eq_false (not_le.mpr z)
  exact (Nest.Work.next t b.2.1 j w).inc (by unfold allowance; omega)

include val h₀
theorem first_ready
    (v : Section.Cert K h (.first T i g))
    (b : Spells e (.first T i g) w)
    (r : Issued (within T K) (owner v.1 val.stars.idem) (cut T g) (here T ρ) ∅
      (here T e) (here T χ) (here T p) u.2.1 (d-1) y)
    (s : 0 < d) (sep : Disjoint T G) :
    permitted G χ d T (receive (receiveArg x w y)) ∧
      ∃ B, Admitted K h ρ e χ p u.2.1 (.first T i g) B (receive (receiveArg x w y)) := by
  constructor
  · have x₀ := r.all
    have x₁ := r.blk
    rw [Fintype.card_coe,steps,Nat.sub_add_cancel s] at x₀
    rw [Partition.dark_cast,steps,Nat.sub_add_cancel s] at x₁
    rw [permitted,sdiff_eq_self_of_disjoint sep]
    exact ⟨x₀,x₁⟩
  obtain ⟨W,t,a,c⟩ := r.valid
  dsimp only [Seat.receive,receiveArg]
  rw [b.2.2.1]
  exact ⟨_,offered val.stars v.1 (unspent h₀) val.stored.color val.amount
    a c.correct c.supports i⟩

end NR15.Root.TF
