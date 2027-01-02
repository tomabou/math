import NR15.Flag.LaceView
import NR15.Flag.WeaveEnd
/-! A single call moves the archived closed and current labels
through an arbitrary contiguous interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}

variable {N K : ℕ} {s : Fin N → ℤ} {c : Bool}
    {D : Mem (Sluice.Entry F)} {uid : Fin N → ℕ} {Z : ℕ → Beam.Surface F N}
    {J : ℕ → Fin N} {Ψ : ℕ → Module.Dual F (Fin N → F)} {x : Source F}


open Weave Ordered
abbrev Vectors (F : Type) (N : ℕ) := ℕ → Mem (Fin N → F)
def measured (X : Mem Bundle.Packet) (Y : Vectors F N) (c : Bool) (s : Fin N → ℤ)
    (Ψ : ℕ → Module.Dual F (Fin N → F)) (t : ℕ) (b : Ids) (G : Grid F) :=
  ∀ j ∈ Tile.names b, seen X c Y (Beam.probe s c (Ψ j)) t (G j)

variable {X : Mem Bundle.Packet} {Y : Vectors F N}
    {S : ℕ → Set ℕ} {R : ℕ → ℕ → Claim F} {z w : Mem ℕ}
    (y : View s uid n D Z J o K r x Ψ)
local notation "col₀" => (cols (Prod.fst (Prod.fst x)))
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "len₀" => (depth job₀)
local notation "back₀" => (Sluice.back job₀)
local notation "proj₀" => (fun j => Beam.probe s c₀ (Ψ j))

def startAt (o : ℕ) (x : Source F) := if Sluice.back x.1.1 then o+depth x.1.1 else o
def stopAt (o : ℕ) (x : Source F) := if Sluice.back x.1.1 then o else o+depth x.1.1

def reserved (_S : ℕ → Set ℕ) (o m : ℕ) (R : ℕ → Claim F) : Claim F :=
  fun G => ∀ t, o ≤ t → t < o+m → R t G

variable (a : Weave.Track (events D) (x.1.2.1) n X z w)
include y a
theorem View.transfer
    (local₀ : ∀ j ∈ Tile.names col₀, ∀ i, o ≤ i → i < o+len₀ →
      Weave.Local (events D) X c₀ (fun t => proj₀ j ∘ Y t) S (R j) x.1.2.2 back₀ i)
    (held : ∀ j ∈ Tile.names col₀, ∀ G H, hold (rangeOf S o (o+len₀)) G H →
      reserved S o len₀ (R j) G → reserved S o len₀ (R j) H)
    (ready : ∀ j ∈ Tile.names col₀, reserved S o len₀ (R j) (setup (page x) j))
    (input : measured X Y c₀ s Ψ (startAt o x) col₀ (setup (page x)))
    (pre : back₀ = false → ∀ j ∈ Tile.names col₀,
      warm X c₀ (fun t => proj₀ j ∘ Y t) S o (o+len₀) (setup (page x) j))
    (disjoint : ∀ i ∈ saved X c₀ (stopAt o x), i ∉ Tile.names (rows job₀)) :
    measured X Y c₀ s Ψ (stopAt o x) col₀ (finalGrid x) := by
  let P j := Weave.left X c₀ Y (proj₀ j) S o (o+len₀) (reserved S o len₀ (R j))
  let Q j := Weave.right X c₀ Y (proj₀ j) (o+len₀) (reserved S o len₀ (R j))
  have st (j) (h : j ∈ Tile.names col₀) : beginAt back₀ (P j) (Q j) (setup (page x) j) := by
    have u := input j h
    by_cases m : back₀ = true
    · rw [beginAt,ite_eq_left m]
      rw [startAt,ite_eq_left m] at u
      exact ⟨u,ready j h⟩
    rw [beginAt,ite_eq_right m]
    rw [startAt,ite_eq_right m] at u
    exact ⟨u,pre (Bool.eq_false_iff.mpr m) j h,ready j h⟩
  intro j v
  have b := (y.apply (P:=P) (Q:=Q) (fun i f => endpoints a (local₀ i f)
    (fun _ h w _ g => g _ h w) (held i f) y.window.enough) st v).1
  have f : seen X c₀ Y (proj₀ j) (stopAt o x) (result x j) := by
    rw [beginAt] at b
    rw [stopAt]
    split
    next t => rw [ite_eq_left t] at b;exact b.1
    next t => rw [ite_eq_right t] at b;exact b.1
  intro i p
  rw [at_arm v (disjoint i p)]
  exact f _ p

end NR15.Flag.Aux.Lace

