import NR15.Root.DecayRetain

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

def chunk (h : I → I) (e : ℕ → Role I F) (j : ℕ) := (e j).area.card * height h (e j).area
def ink (h : I → I) (χ : I → Bool) (e : ℕ → Role I F) (j : ℕ) :=
  (rich h χ (e j).area).card * height h (e j).area

include w
theorem sub_all : dead ⊆ S := by
  intro x p
  obtain ⟨_,d,z⟩ := mem_biUnion.mp p
  exact w.bounded _ (mem_inter.mp (mem_change.mp d).1).2 z

theorem saved {A C : Finset I} (a : A ⊆ s'₀)
    (p : ∀ x ∈ A, retreat h k T x ∈ C) :
    value k (v'₀) (e'₀) A ≤ value h V e C := by
  have t : A.image (retreat h k T) ⊆ C := by
    intro x q
    obtain ⟨_,m,rfl⟩ := mem_image.mp q
    exact p _ m
  unfold value
  apply le_trans _ (sum_le_sum_of_subset t)
  have c : Set.InjOn (retreat h k T) A :=
    (retreat_inj w.route).mono fun _ d => (retained_point w (a d)).1
  rw [sum_image c]
  exact sum_le_sum (fun x d => (retained_point w (a d)).2.2)

theorem slot_total : left h dead V e = ∑ j ∈ slots, chunk h e j := by
  unfold left value groups
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro j d
    have y := (mem_inter.mp (mem_change.mp d).1).2
    unfold chunk
    rw [←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun _ p => level_at w.toFile y p)
  exact fun i a j b l => w.apart_at _ (mem_inter.mp (mem_change.mp a).1).1 _
    (mem_inter.mp (mem_change.mp b).1).1 l

theorem slot_dark : right h χ dead V e = ∑ j ∈ slots, ink h χ e j := by
  have eq : rich h χ dead = (slots).biUnion (fun j => rich h χ (e j).area) := by
    ext x
    simp only [groups,in_rich,mem_biUnion]
    exact ⟨fun ⟨⟨i,m,t⟩,d⟩ => ⟨i,m,t,d⟩,fun ⟨i,m,t,d⟩ => ⟨⟨i,m,t⟩,d⟩⟩
  unfold right value
  rw [eq,sum_biUnion]
  · apply sum_congr rfl
    intro j d
    have y := (mem_inter.mp (mem_change.mp d).1).2
    unfold ink
    rw [←smul_eq_mul,←sum_const]
    exact sum_congr rfl (fun _ p => level_at w.toFile y (in_rich.mp p).1)
  exact fun i a j b l => (w.apart_at _ (mem_inter.mp (mem_change.mp a).1).1 _
    (mem_inter.mp (mem_change.mp b).1).1 l).mono (rich_sub ..) (rich_sub ..)

end NR15.Root.Decay
