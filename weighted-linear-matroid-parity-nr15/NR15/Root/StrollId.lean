import NR15.Root.StrollCount

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}

variable (o : Vault.Pointed ι Q s)
include o
theorem length : s.1 = Q.card := o.2.2.trans (card_image_iff.mpr o.1)

variable (y₀ : Yard K h Q) (r₁ : Vault.Names ι h Q own)
include y₀ r₁

theorem count_id (p : x ∈ Q) :
    counts s own s.1 (ι x) = (Q.filter fun j => h j = x).card := by
  let T := (range s.1).filter fun j => own (s.2 j) = ι x
  have z : T.image s.2 = (Q.filter (fun j => h j = x)).image ι := by
    ext i
    constructor
    · intro m
      obtain ⟨j,w,rfl⟩ := mem_image.mp m
      obtain ⟨u,q⟩ := mem_filter.mp w
      obtain ⟨k,t,b⟩ := mem_image.mp (o.2.get (mem_range.mp u))
      rw [←b,r₁ _ t] at q
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨t,o.1 (y₀.all _ t _ (y₀.idem _)) p q⟩,b⟩
    intro m
    obtain ⟨j,w,rfl⟩ := mem_image.mp m
    obtain ⟨u,q⟩ := mem_filter.mp w
    obtain ⟨k,t,b⟩ := o.2.exists (mem_image_of_mem _ u)
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr t,by rw [b,r₁ _ u,q]⟩,b⟩
  rw [count_at,←card_image_iff.mpr (show Set.InjOn s.2 T from o.2.inj.mono (filter_subset ..)),
    z,card_image_iff.mpr (o.1.mono (filter_subset ..))]

theorem fork_count (p : x ∈ Q) : Fork h x ↔ 2 < counts s own s.1 (ι x) := by
  rw [count_id o y₀ r₁ p]
  let A := Q.filter (fun i => h i = x)
  have w (z : I) (m : z ∈ Q) (g : h z = x) : UnitStar h x A := by
    constructor
    · exact g ▸ (show h (h z) = h z from y₀.idem z)
    intro j
    rw [mem_filter]
    exact ⟨And.right,fun e => ⟨y₀.all _ m _ (e.trans g.symm),e⟩⟩
  constructor
  · rintro ⟨y,z,b,c,e,d,u⟩
    have q := w y (y₀.all x p y (b.trans ((show h x = x by rw [←b,y₀.idem]).symm))) b
    have r : 1 < (A.erase x).card :=
      one_lt_card.mpr ⟨y,mem_erase.mpr ⟨e,(q.2 _).mpr b⟩,z,mem_erase.mpr ⟨d,(q.2 _).mpr c⟩,u⟩
    change 2 < A.card
    have := card_erase_add_one q.mem
    omega
  intro h
  change 2 < A.card at h
  obtain ⟨z,m⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨p,q⟩ := mem_filter.mp m
  exact flag_fork (w z p q) h

end NR15.Root.Stroll
