import NR15.Cliff.Spread
import NR15.Cliff.Flat
import NR15.Survey.Bounds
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


def CorrespondsTo (e : Fin m ↪ Fin n) (f g : Replace.Packet F) (x : Cabinet F) (a : Node n) (l : ℕ) :=
  ∃ k, Course e f g k l ∧ Old.area n f k = (Aux.region x a : Set (Fin n)) ∧
    ∀ i ∈ Old.area n f k, above f i f.1 k = a.2

theorem single (b₀ : CorrespondsTo e f g x a l) (b₁ : CorrespondsTo e f g x c l)
    (s : Level.Sound n x) (m₀ : a ∈ A) : a = c := by
  obtain ⟨k,h,r,z⟩ := b₀
  obtain ⟨t,q,v,y⟩ := b₁
  have b : a.1 ∈ Aux.region x a := Set.mem_toFinset.mpr (Logbook.owner s m₀)
  have i : a.1 ∈ P k := r.symm ▸ b
  have g₀ := i
  rw [h.zone] at g₀
  obtain ⟨j,r₀,_⟩ := g₀
  have p : k = t := Logbook.unique (h.mem.mpr r₀) (q.mem.mpr r₀)
    ((h.count j r₀).trans (q.count j r₀).symm)
  subst t
  exact identify b (show a.1 ∈ (Aux.region x c : Set (Fin n)) from v ▸ i) ((z _ i).symm.trans (y _ i))

theorem point (b₀ : CorrespondsTo e f g x a l) : support e x a = Q l := by
  obtain ⟨k,h,r,_⟩ := b₀
  ext i
  change e i ∈ (Aux.region x a : Set (Fin n)) ↔ _
  rw [←r,h.mem]

structure Bound (e : Fin m ↪ Fin n) (f g h : Replace.Packet F) (x : Cabinet F)
    (Z : Set (Fin n)) (μ : Fin m → Prop) (pay cap : Fin n → ℕ) (v : Fin m → ℕ)
    (u : Log) (p : Mouth.Scale) : Prop where
  start : Catalog n x f
  good : Level.Sound n x
  place : Census e x Z p
  cut : Exact f (Level.count x) Z pay cap u
  flow : Route e f g h (Level.count x) Z pay cap v
  mask : ∀ j, μ j → e j ∈ Z

namespace Bound
variable (B : Bound e f g h x Z μ pay cap v u p)
include B

theorem late (m₀ : a ∈ A) (b₀ : ¬keeps u a) (d₀ : Disjoint (Aux.region x a : Set (Fin n)) Z)
    (y : ¬early x Z pay a) : ∃ l ∈ extant g μ v, CorrespondsTo e f g x a l := by
  obtain ⟨k,t,r,_,z⟩ := Crag.available B.start B.good m₀
  have q : P k = (Aux.region x a : Set (Fin n)) := by rw [Aux.region,Set.coe_toFinset]; exact r
  unfold early at y
  push Not at y
  obtain ⟨i,b,s,o⟩ := y
  have g₀ : i ∈ P k := q.symm ▸ b
  have v₀ : Reach f L₀ Z (pay i) k i :=
    (reaches B.start B.good t g₀).mpr (by rw [z _ g₀];exact o)
  obtain ⟨l,c⟩ := B.flow.pass k t i g₀ v₀
  have d : Disjoint (P k) Z := q.symm ▸ d₀
  refine ⟨l,mem_filter.mpr ⟨mem_range.mpr c.right,?_,?_⟩,_,c,q,z⟩
  · intro v₁
    have h₀ : a.1 ∈ P k := r.symm ▸ Logbook.owner B.good m₀
    have g₁ := g₀
    rw [c.zone] at g₁
    obtain ⟨j,t₀,rfl⟩ := g₁
    have b₁ : Good f L₀ Z pay cap k (e j) := by
      refine ⟨by rw [z _ g₀]; exact s,v₀,?_⟩
      rw [c.count _ t₀,B.flow.code]
      exact v₁.2 _ t₀
    have r₀ := (B.cut _ t _ h₀).mpr (B.flow.shared t g₀ b₁ h₀)
    rw [Admits,z _ h₀] at r₀
    exact b₀ r₀
  · rintro ⟨i,m,t⟩
    exact Set.disjoint_left.mp d (c.mem.mpr m) (B.mask _ t)
end Bound


end NR15.Cliff
