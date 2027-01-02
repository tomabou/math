import NR15.Root.CarrierBook

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}

def ask (K : Grid F) (e : I → ℕ) (k : ℕ) := fun i => K k (e i)

structure Shown (e : I → ℕ) (χ : I → Bool) (m t : ℕ) (h : ℕ → Finset I → Prop)
    (C : Book F) (l : ℕ) (K V : Grid F) : Prop where
  real : ∀ i < t, ∀ j < m, V i j = K i j
  zero : ∀ i < t, ∀ j, m ≤ j → Spare C l j → V i j = 0
  read : ∀ a y, Held C l a y → ∀ {S W}, Feeds e χ S W y →
    ∀ i < t, h i S → ∀ j (b : j < W.length),
      V i (addr a (len y) j) = ask K e i ⬝ᵥ W[j].1

variable (u : Legal e χ m Z C l k p q)
  (g₀ : Shown e χ m t h₀ C l U₀ V₀)
include g₀

theorem Shown.move {C₁ : Book F} (d : ∀ i < l, C₁ i = C i) :
    Shown e χ m t h₀ C₁ l U₀ V₀ := by
  have h (a : ℕ) (y : Wires.Result F) : Held C₁ l a y ↔ Held C l a y := by
    constructor <;> rintro ⟨i,v,w⟩
    · exact ⟨i,v,(d i v).symm.trans w⟩
    exact ⟨i,v,(d i v).trans w⟩
  refine ⟨g₀.real,fun i v j b x => g₀.zero i v j b
    (fun a y k => x a y ((h a y).mpr k)),fun a y x => g₀.read a y ((h a y).mp x)⟩

theorem Shown.narrow {h₁ : ℕ → Finset I → Prop} (d : ∀ i S, h₁ i S → h₀ i S) :
    Shown e χ m t h₁ C l U₀ V₀ :=
  ⟨g₀.real,g₀.zero,fun a y b _ _ f i v x => g₀.read a y b f i v (d i _ x)⟩

include u
theorem Shown.add {V₁ : Grid F} (b : C l = (k,y))
    (o : ∀ i < t, ∀ j, j < k ∨ k + len y ≤ j → V₁ i j = V₀ i j)
    (r : ∀ {S W}, Feeds e χ S W y → ∀ i < t, h₀ i S → ∀ j (b : j < W.length),
      V₁ i (addr k (len y) j) = ask U₀ e i ⬝ᵥ W[j].1) :
    Shown e χ m t h₀ C (l+1) U₀ V₁ := by
  refine ⟨fun i v j m => (o i v j (.inl (m.trans_le u.start))).trans (g₀.real _ v _ m),
    fun i v j m x => (o i v j (x _ _ ((held_succ b).mpr (.inr ⟨rfl,rfl⟩)))).trans
      (g₀.zero i v j m (fun _ _ z => x _ _ ((held_succ b).mpr (.inl z)))),?_⟩
  intro a y₀ p S W f i v x j n
  rcases (held_succ b).mp p with h|⟨rfl,rfl⟩
  · exact (o i v _ (.inl ((addr_hi (n.trans_eq f.size.symm)).trans_le
      (u.bounds h).2))).trans (g₀.read _ _ h f i v x j n)
  exact r f i v x j n

end NR15.Root.Carrier
