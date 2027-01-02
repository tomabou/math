import NR15.Ledge.Bound
import NR15.Flag.RidgeFlow
import NR15.Ledge.Route
import NR15.Mouth.Weight
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cliff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Ledge
open NR15.Flag.Aux NR15.Root.High NR15.Root.High.Logbook NR15.Tangent
open NR53.Branched NR53.Branched.Refill NR53.Repair.Actual NR15.Canopy NR15.Cedar
open NR53.Phys.Bands.Level (boundary depth)
open NR15.Tier.Fold (Slot Body top hub)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b N R H k : ℕ}
  {x y : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {pay cap : Fin n → ℕ} {u : Log}
  {p : Mouth.Scale} {a c : Node n} {f g h : Replace.Packet F}
  {e : Fin m ↪ Fin n} {fee v : Fin m → ℕ}
local notation "L₀" => Level.count x
local notation "A" => nodes n x
local notation "bd" => fun z : Fin n => boundary x i.val z.val
local notation "edge₀" => second x (Level.count x) Z
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 380000

theorem disjoint_iff (w : Level.Sound n x) (m₀ : i ∈ region x a) :
    Disjoint (region x a : Set (Fin n)) Z ↔ risk x Z i ≤ a.2 := by
  rw [Set.disjoint_left,risk,Finset.sup_le_iff]
  simp only [Set.mem_toFinset,mem_coe,region,Level.cell_iff w.own w.order (Set.mem_toFinset.mp m₀)]
  exact ⟨fun h z v => le_of_not_gt fun t => h t v,fun h _ b r => (h _ r).not_gt b⟩

theorem group (w : Level.Sound n x) (m₀ : i ∈ region x a)
    (s : risk x Z i ≤ a.2) (l₀ : a.2 < edge₀ i) :
    black x a = univ.filter fun z : Fin n => z.val < L₀ ∧ risk x Z i < boundary x i.val z.val := by
  ext z
  simp only [black,mem_filter,mem_univ,true_and,region,Set.mem_toFinset,
    Level.cell_iff w.own w.order (Set.mem_toFinset.mp m₀)]
  exact ⟨fun h => ⟨h.2,s.trans_lt h.1⟩,fun h => ⟨l₀.trans_le (small h.1 h.2),h.1⟩⟩

theorem label (w : Level.Sound n x) (u₀ : listed x a) :
    ∃ q : Slot x, a = (hub w q,top q) := by
  obtain ⟨q,d,h⟩ := u₀
  exact ⟨q,Prod.ext (Fin.ext h.symm) d.symm⟩

theorem identify (b₀ : i ∈ region x a)
    (d₀ : i ∈ region x c) (h₀ : a.2 = c.2) : a = c := by
  have m := (Set.mem_toFinset.mp b₀).2
  have y := (Set.mem_toFinset.mp d₀).2
  rw [h₀] at m
  exact Prod.ext (Fin.ext (m.symm.trans y)) h₀


end NR15.Cliff
