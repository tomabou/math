import NR15.Root.PileFingers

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

variable {s : Stack} {values : Mem ℕ} {paint : Mem Bool}

variable {ctrl : Mem F} {q : Section I F} {j₀ : Flag.Label F}

theorem another (a : Yard K h S) (p : x ∈ S) : ∃ y ∈ S, y ≠ x := by
  by_cases b : h x = x
  · obtain ⟨y,q,t⟩ := a.arms _ p
    exact ⟨_,a.all _ p _ q,by rwa [←b]⟩
  exact ⟨_,a.hub p,b⟩

theorem nonempty (a : Yard K h S) (p : Section.Cert K h (.first S x f))
    (q : Normal K h S f ρ L) : 0 < L.length := by
  obtain ⟨y,z,p₀⟩ := another a (show x ∈ S from p.atPin)
  by_contra! n
  have g : Lost (axis F y) L := by
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero n)]
    simp [Lost]
  have t := p.2.2 _ ((Hall.complete a q).mp g) _
    (p.2.1.correction (on_axis z))
  rw [axis_dot] at t
  simp [axis,p₀] at t

theorem arm_length (a : Yard K h S) {D₁ : List I} (u : Arms h ρ S x D₁) :
    0 < D₁.length := by
  obtain ⟨y,p,v⟩ := another a u.star.mem
  exact List.length_pos_of_mem ((u.all y).mpr ⟨p,v⟩)

def crop : Section I F → Section I F
  | .first S x f => .first S x (trim S f)
  | .second S x => .second S x

theorem crop_axes : (crop q).axes = q.axes := by cases q <;> rfl

theorem crop_slice : Flag.slice S (trim S f) = Flag.slice S f := by
  ext x
  change (On S x ∧ _ = 0) ↔ (On S x ∧ _ = 0)
  exact and_congr_right fun y => by rw [trim_fst y]

theorem crop_later : (crop q).W = q.W := by
  cases q with
  | first => exact crop_slice
  | second => rfl

theorem crop_cert (d : Section.Cert K h q) : Section.Cert K h (crop q) := by
  cases q with
  | second => exact d
  | first S x f =>
    refine ⟨d.1,⟨d.2.1.on,by rw [trim_fst d.2.1.on,d.2.1.norm]⟩,?_⟩
    intro y u z g
    rw [crop_slice] at g
    apply d.2.2 _ _ _ g
    intro X p v
    exact u _ p (fun w c r t =>
      v w c (by rwa [trim_fst (c.1.mono p.1)] at r) t)

theorem crop_spell (d : Spells ι q j₀) : Spells ι (crop q) j₀ := by
  cases q with
  | second => exact d
  | first =>
    exact ⟨d.1,d.2.1,d.2.2.1,fun i p => (d.2.2.2 i p).trans (trim_in p _).symm⟩

theorem crop_mono (d : Flag.M1.Tint χ (fun _ => 0) (.first S x f)) :
    Hubs.MonoRow χ (χ x) (trim S f) := by
  intro i p
  have h : i ∈ S := by_contra fun y => p (trim_on S _ i y)
  rw [trim_in h] at p
  exact (d _ h p).1

end NR15.Root.Pile
