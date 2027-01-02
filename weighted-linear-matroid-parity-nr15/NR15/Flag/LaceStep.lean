import NR15.Flag.LaceCriteria
import NR15.Flag.CrossHop
/-! Single-site proof obligations for a simultaneous run. Private
preconditions need not be exposed in the global state. -/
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
variable {X : Mem Bundle.Packet} {Y : Vectors F N}
    {S : ℕ → Set ℕ} {R : ℕ → ℕ → Claim F} {z w : Mem ℕ}
    {A B : ℕ → Beam.Surface F N}
    (y : View s uid n D (Beam.fill B (A n) n) J o K r x Ψ)
local notation "col₀" => (cols (Prod.fst (Prod.fst x)))
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst x)))
local notation "job₀" => (Prod.fst (Prod.fst x))
local notation "len₀" => (depth job₀)
local notation "back₀" => (Sluice.back job₀)
local notation "proj₀" => (fun j => Beam.probe s c₀ (Ψ j))


def Works (d : Mem (Event F)) (t l : ℕ) (back c : Bool)
    (X Y : Bundle.Packet) (a b : Mem F) (S U : Set ℕ) (G : Mem F) :=
  (∃ R, Hop d t l back c X Y a b S R ∧ R G ∧
    ∀ H H', hold U H H' → R H → R H') ∧
    (back = false → sees (support Y c \ S) b G)

def works (D : Mem (Entry F)) (s : Fin N → ℤ) (X : Mem Bundle.Packet)
    (Y : Vectors F N) (S : ℕ → Set ℕ) (Ψ : ℕ → Dual F N)
    (x : Source F) (o j t : ℕ) :=
  Works (events D) t x.1.2.2 (Sluice.back x.1.1) x.1.2.1 (X t) (X (t+1))
    (Beam.probe s x.1.2.1 (Ψ j) ∘ Y t) (Beam.probe s x.1.2.1 (Ψ j) ∘ Y (t+1))
    (S t) (rangeOf S o (o+depth x.1.1)) (setup (page x) j)

variable (a : Weave.Track (events D) (x.1.2.1) n X z w)
include a y

theorem View.fuse
    (h : ∀ j ∈ Tile.names col₀, ∀ t, sub o x t → works D s X Y S Ψ x o j t)
    (input : measured X Y c₀ s Ψ (startAt o x) col₀ (old job₀))
    (free : ∀ i ∈ saved X c₀ (startAt o x), clear D o x i)
    (disjoint : ∀ i ∈ saved X c₀ (stopAt o x), i ∉ Tile.names (rows job₀)) :
    measured X Y c₀ s Ψ (stopAt o x) col₀ (finalGrid x) := by
  let R j t : Claim F := if e : j ∈ Tile.names col₀ ∧ sub o x t then
    (h j e.1 t e.2).1.choose else fun _ => True
  have f (j) (hj : j ∈ Tile.names col₀) (t) (ht : sub o x t) :
      Hop (events D) t x.1.2.2 back₀ c₀ (X t) (X (t+1))
          (proj₀ j ∘ Y t) (proj₀ j ∘ Y (t+1)) (S t) (R j t) ∧
      R j t (setup (page x) j) ∧
      ∀ G H, hold (rangeOf S o (o+len₀)) G H → R j t G → R j t H := by
    dsimp only [R]
    rw [dif_pos (And.intro hj ht)]
    exact (h j hj t ht).1.choose_spec
  refine y.transfer (S:=S) (R:=R) a ?_ ?_ ?_ ?_ ?_ disjoint
  · exact fun j hj t u v => (f j hj t ⟨u,v⟩).1.localize
  · exact fun j hj G H g p t u v => (f j hj t ⟨u,v⟩).2.2 G H g (p t u v)
  · exact fun j hj t u v => (f j hj t ⟨u,v⟩).2.1
  · intro j hj i hi
    rw [y.passive (free i hi)]
    exact input j hj i hi
  exact fun e j hj t u v => (h j hj t ⟨u,v⟩).2 e

end NR15.Flag.Aux.Lace
