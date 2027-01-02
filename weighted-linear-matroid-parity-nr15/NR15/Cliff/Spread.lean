import NR15.Cliff.First

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cliff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Ledge
open NR15.Flag.Aux NR15.Root.High NR15.Root.High.Logbook NR15.Tangent
open NR15.Flag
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
variable {C : Finset (Node n)}

variable {μ : Fin m → Prop}


def support (e : Fin m ↪ Fin n) (x : Cabinet F) (a : Node n) : Set (Fin m) :=
  {j | e j ∈ Aux.region x a}

theorem mem_support {j : Fin m} : j ∈ (support e x a).toFinset ↔ e j ∈ Aux.region x a :=
  Set.mem_toFinset

structure Census (e : Fin m ↪ Fin n) (x : Cabinet F) (Z : Set (Fin n))
    (p : Mouth.Scale) : Prop where
  trace : ∀ a ∈ nodes n x, (Aux.region x a : Set (Fin n)) ⊆ Set.range e
  side : ∀ j, e j ∉ Z → ((e j).val < Level.count x ↔ j.val < p.2.1)

theorem Census.weigh (u₀ : Census e x Z p) (m₀ : a ∈ A)
    (h₀ : Disjoint (Aux.region x a : Set (Fin n)) Z) :
    Aux.scaled p.1.1 p.1.2 x a = Mouth.mass p (support e x a) := by
  have b : Aux.region x a = ((support e x a).toFinset).map e := by
    ext i
    simp only [mem_map,mem_support]
    constructor
    · intro m
      obtain ⟨j,rfl⟩ := u₀.trace a m₀ m
      exact ⟨_,m,rfl⟩
    rintro ⟨j,v,rfl⟩
    exact v
  have v : black x a =
      ((support e x a).toFinset.filter fun j => j.val < p.2.1).map e := by
    rw [black,b]
    ext i
    simp only [mem_filter,mem_map,mem_support]
    constructor
    · rintro ⟨⟨j,y,rfl⟩,r⟩
      exact ⟨_,⟨y,(u₀.side _ (Set.disjoint_left.mp h₀ y)).mp r⟩,rfl⟩
    rintro ⟨j,⟨y,r⟩,rfl⟩
    exact ⟨⟨_,y,rfl⟩,(u₀.side _ (Set.disjoint_left.mp h₀ y)).mpr r⟩
  rw [Aux.scaled,b,v,card_map,card_map,Mouth.measure]

theorem trace_of (c₀ : Catalog n x f) (s : Level.Sound n x)
    (b : ∀ k < f.1, P k ⊆ Set.range e) (a : Node n) (y : a ∈ A) :
    (Aux.region x a : Set (Fin n)) ⊆ Set.range e := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,r,l,_⟩ := Crag.available c₀ s y
  simpa only [Aux.region,Set.coe_toFinset,l] using b k r


end NR15.Cliff
