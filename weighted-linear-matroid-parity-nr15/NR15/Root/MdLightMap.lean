import NR15.Root.MdAligned
import NR15.Root.MdQuietEq
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}

namespace Colors
variable (w : Colors n₀ x₁ f j B D base Γ src.tape low.tape dst.tape Δ s' c ρ π π₀ H u σ)
include w

open NR15 NR15.Root.Slice NR15.Root.Tidy Cut
variable {N₂ H₂ b₀ : ℕ} {u₂ : Mem Bool}
local notation "th" => NR15.Root.Slice.sort N₂ H₂ b₀
local notation "old₁" => (fun k => ¬heavy n src.tape f (th) k)
local notation "old₂" => unmarked n low.tape (fun i => i ∈ Δ) j N₂ H₂ b₀
local notation "new₁" => unmarked n dst.tape (fun i => i ∈ Δ) u₂ N₂ H₂ b₀
variable (depth : Deep (Cut.big (NR15.Root.Slice.sort N₂ H₂ b₀) (Bands.colors n f)) c)
   (bits : Bands.colors n u₂ = s')


omit w in
private theorem same_bit {a b : Fin n → Bool} {i : Fin n}
    (z : signs a i = signs b i) : a i = b i := by
  simp only [signs] at z
  split_ifs at z with j k k <;> simp_all

theorem region (h : o < src.count) {i : Fin n} (z : i ∈ arm n src o)
    (a : i ∈ B.area g) : B.area g ⊆ arm n src o := by
  intro l b
  change i ∈ Old.area n src.tape o at z
  rw [w.top_area h,w.zones _ (w.top h).1] at z
  change l ∈ Old.area n src.tape o
  rw [w.top_area h,w.zones _ (w.top h).1]
  exact (w.maps.site (i:=l) (j:=i) (g₁:=g) h b a).trans z

theorem same_dark (away : Disjoint (arm n src o) c.hidden) :
    ∀ i ∈ arm n src o, Bands.colors n f i = s' i := by
  intro i z
  apply same_bit
  have l := Set.disjoint_left.mp away z
  have b : i ∉ Δ := fun h => l (w.source _ h)
  rw [w.hue]
  simp only [onSide,blend,b,l,mem_coe,ite_false]
  rfl

include depth

theorem open_of_small (h : o < src.count) (p : old₁ o) :
    o ∈ openSlots n src c := by
  refine ⟨h,Set.disjoint_left.mpr (fun i z d => ?_)⟩
  obtain ⟨g,a⟩ := w.maps.sync.all _ d
  obtain ⟨_,_,site,q⟩ := w.maps.sync.hit g
  exact p (upward _ _ (fun l b => w.region h z a ((q.zone l).mpr b)) (depth site))

include bits

theorem open_of_new (h : o < src.count) (p : new₁ (displace x₁ o)) :
    o ∈ openSlots n src c := by
  refine ⟨h,Set.disjoint_left.mpr (fun i z d => ?_)⟩
  obtain ⟨g,a⟩ := w.maps.sync.all _ d
  apply p.1
  change Cut.big (th) (Bands.colors n u₂) (Old.area n dst.tape _)
  rw [bits,← w.top_area h]
  exact upward _ _ (w.region h z a) (w.big depth g)

theorem above_iff (h : o < src.count) :
    old₁ o ↔ new₁ (displace x₁ o) := by
  have s (x : o ∈ openSlots n src c) : heavy n src.tape f (th) o ↔
      heavy n dst.tape u₂ (th) (displace x₁ o) := by
    change Cut.big (th) (Bands.colors n f) _ ↔ Cut.big (th) (Bands.colors n u₂) _
    rw [bits,← w.top_area h]
    exact NR15.Root.Pivot.big_same _ (w.same_dark x.2)
  constructor
  · intro v
    have q := w.open_of_small depth h v
    refine ⟨mt (s q).mpr v,?_⟩
    rintro ⟨i,y,z⟩
    rw [← w.top_area h] at y
    exact Set.disjoint_left.mp q.2 y (w.source _ z)
  exact fun y => mt (s (w.open_of_new depth bits h y)).mp y.1

end Colors
end NR53.Wedge.Spin.Deferred.Nested


