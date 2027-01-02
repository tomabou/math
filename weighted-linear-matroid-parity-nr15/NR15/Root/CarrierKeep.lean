import NR15.Root.CarrierShown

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

structure Base (e : I → ℕ) (χ : I → Bool) (m : ℕ) (s : Stack) (U : Grid F)
    (h : ℕ → Finset I → Prop) : Prop where
  list : ∃ T, Stack.Lists s T
  scope : ∀ i S, h i S → Scope e S m
  blank : ∀ i < m, ∀ j, m ≤ j → U i j = 0
  off : ∀ i S, h i S → i ∉ support s → ∀ x ∈ S, χ x = false → U i (e x) = 0

def control (e : I → ℕ) (m : ℕ) (_ : ℕ) (S : Finset I) := Scope e S m

theorem init (bs : Base e χ m s U₀ h₀) :
    Shown e χ m m h₀ C 0 U₀ U₀ :=
  ⟨fun _ _ _ _ => rfl,fun i w j v _ => bs.blank i w j v,
    by rintro _ _ ⟨_,v,_⟩; omega⟩

def cutGrid (m t : ℕ) (V : Grid F) :=
  tab (fun _ => 0) t (fun i => tab 0 m (V i))

theorem start : Shown e χ m t (control e m) C 0 V₀ (cutGrid m t V₀) := by
  refine ⟨?_,?_,by rintro _ _ ⟨_,v,_⟩; omega⟩
  · intro i w j v; rw [cutGrid,tab_in _ _ w,tab_in _ _ v]
  intro i w j v _; rw [cutGrid,tab_in _ _ w,tab_out _ _ v]

variable (u : Legal e χ m Z C l k p q)
include u

theorem Legal.sweep (b : C l = (k,y)) (d : Feeds e χ S W y) (bs : Base e χ m s U₀ h₀)
    (g₀ : Shown e χ m m h₀ C l U₀ V₀) :
    Shown e χ m m h₀ C (l+1) U₀ (Carrier.sweep y k m s V₀) := by
  obtain ⟨_,l₀⟩ := bs.list
  have x : Stack.Lists s (support s) := by simpa only [l₀.1] using l₀
  refine Shown.add u g₀ b (fun _ m _ => d.out x m) ?_
  intro S W f i h t j v
  apply f.entry x h v _ (fun z a => g₀.real _ h _ (bs.scope i S t _ a))
  intro r c
  have yz := u.start.trans (addr_lo (n:=len y) (j:=j))
  rw [g₀.zero i h _ yz (u.spare addr_lo)]
  symm
  apply Finset.sum_eq_zero
  intro z _
  by_cases n : W[j].1 z = 0
  · rw [n,mul_zero]
  have zs : z ∈ S := by by_contra p; exact n (f.on _ v z p)
  change U₀ i (e z) * W[j].1 z = 0
  rw [bs.off _ _ t r _ zs ((f.color _ v z n).trans c),zero_mul]

theorem Legal.spread (b : C l = (k,y))
    (g₀ : Shown e χ m t (control e m) C l U₀ V₀) :
    Shown e χ m t (control e m) C (l+1) U₀ (Carrier.spread y k t V₀) := by
  refine Shown.add u g₀ b (fun _ h _ => spread_out h) ?_
  intro S W f i h c j v
  exact f.spread h v (fun z a => g₀.real i h _ (c z a))

end NR15.Root.Carrier
