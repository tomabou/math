import NR15.Root.PileTip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {d : Deck} {Q : Finset I} {a₁ : I}

variable (w : Packed K h ρ S U W R V H e ι χ m r z B Y t b d)
include w

variable (u : Hall.Last K h ρ S U R V H e i)
include u
local notation "top" => Role.area (e i)
local notation "r₁" => Hall.below e (top) R
local notation "v₁" => Hall.below e (top) V
local notation "h₁" => Hall.below e (top) H
local notation "old" => retire B (last d) t

theorem Packed.support_iff :
    j ∈ support (last d) ↔ j ∈ plus r (V ∩ H) ∧ key Y j = key Y i := by
  rw [(w.sorted u).list.1,in_group]

theorem Packed.support_more : support (last d) ⊆ plus r H :=
  fun _ p => Pipe.mono inter_subset_right ((w.support_iff u).mp p).1

theorem Packed.support_eq :
    j ∈ support (last d) ↔ j ∈ plus r H ∧ key Y j = key Y i := by
  refine ⟨fun h => ⟨w.support_more u h,((w.support_iff u).mp h).2⟩,?_⟩
  rintro ⟨p,f⟩
  obtain ⟨k,y,t,a⟩ := w.real p (Subset.refl _)
  have x := u.drop (w.surface.exposed.sub y)
    ((w.shot.label.group _ y _ u.here).mp (a.symm.trans f))
  apply (w.support_iff u).mpr
  refine ⟨?_,f⟩
  rcases t with rfl|rfl
  · exact more (mem_inter.mpr ⟨x,y⟩)
  exact lift (mem_inter.mpr ⟨x,y⟩)

theorem Packed.shrunk (p : T ⊆ H) :
    plus r (Hall.below e (top) T) = plus r T \ support (last d) := by
  ext j
  rw [mem_sdiff,w.support_eq u]
  constructor
  · intro q
    obtain ⟨k,y,_,a⟩ := w.real q ((filter_subset ..).trans p)
    obtain ⟨z,b⟩ := in_below.mp y
    exact ⟨Pipe.mono (filter_subset ..) q,
      fun t => b ((w.shot.label.group _ (p z) _ u.here).mp (a.symm.trans t.2))⟩
  rintro ⟨q,z⟩
  obtain ⟨k,y,g,a⟩ := w.real q p
  have h : k ∈ Hall.below e (top) T := in_below.mpr ⟨y,fun c =>
    z ⟨Pipe.mono p q,a.trans ((w.shot.label.group _ (p y) _ u.here).mpr c)⟩⟩
  rcases g with rfl|rfl
  · exact more h
  exact lift h

theorem Packed.cut : Display.Cut H V (h₁) r (last d) := by
  refine ⟨filter_subset ..,?_,?_,fun _ q => ((w.support_iff u).mp q).1⟩
  · rw [w.shrunk u (Subset.refl _),Finset.sdiff_sdiff_eq_self (w.support_more u)]
  intro j a k c
  rw [w.shrunk u (Subset.refl _)] at a
  obtain ⟨x,y⟩ := mem_sdiff.mp a
  obtain ⟨g,p,q,b⟩ := w.real x (Subset.refl _)
  obtain ⟨m,l⟩ := (w.support_eq u).mp c
  have d₀ : (e g).area ≠ (top) :=
    fun n => y ((w.support_eq u).mpr ⟨x,b.trans ((w.shot.label.group _ p _ u.here).mpr n)⟩)
  have d₁ := u.earlier (in_below.mpr ⟨w.surface.exposed.sub p,d₀⟩)
  have h := w.layout.mono _ (w.shot.panel.active (more p)) _
    (w.shot.panel.active (more u.here)) d₁.le
  by_contra! n
  have g₁ := w.layout.mono _ (w.shot.panel.active m) _
    (w.shot.panel.active x) n
  rw [l,b] at g₁
  exact d₀ ((w.shot.label.group _ p _ u.here).mp (le_antisymm h g₁))

end NR15.Root.Pile
