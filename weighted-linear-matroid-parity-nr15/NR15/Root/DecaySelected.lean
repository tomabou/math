import NR15.Root.DecayGains

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

variable {Z : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    (w : Passage K B h k ρ d S U T Z R V e t P)
    (mv : Moved K t R V P e v)
    (cs : Casts B k (change P V e) (reserve k T e) (fun i => K *ᵥ v i) Y)

local notation "s'₀" => axesNext k T e P V J
local notation "v'₀" => liveNext k T e P V J
local notation "e'₀" => current k T e P
local notation "slots" => change P V e
local notation "dead" => groups e slots

include w
theorem release_selected :
    Drops h χ S V e k (s'₀) (v'₀) (e'₀) (∑ j ∈ slots, chunk h e j)
      (∑ j ∈ slots, ink h χ e j) := by
  rw [←slot_total w,←slot_dark w]
  constructor
  · have u : left k (s'₀) (v'₀) (e'₀) ≤ left h (S \ dead) V e :=
      saved w (Subset.refl _) fun _ p => (retained_point w p).2.1
    apply (Nat.add_le_add_left u _).trans
    unfold left value
    rw [add_comm,sum_sdiff (sub_all w)]
  have a : right k χ (s'₀) (v'₀) (e'₀) ≤ right h χ (S \ dead) V e := by
    apply saved w (rich_sub ..)
    intro y z
    obtain ⟨m,b⟩ := in_rich.mp z
    obtain ⟨q,r,_⟩ := retained_point w m
    exact in_rich.mpr ⟨r,retreat_rich w.route q b⟩
  apply (Nat.add_le_add_left a _).trans
  unfold right value
  rw [rich_sdiff,add_comm,sum_sdiff (rich_mono (sub_all w))]

end NR15.Root.Decay
