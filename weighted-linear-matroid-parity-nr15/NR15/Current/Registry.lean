import NR15.Root.HiWeight
import NR15.Pine.Form

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

theorem rank₂ (h : Pine.Shape n f) (l : t ≤ f.1) (a : k < t) (m : i ∈ P k) (q : j ∈ P k) :
    above f i t k = above f j t k := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases (Nat.le_of_lt_succ a).eq_or_lt with rfl|c
    · simp [above]
    have v := ih (Nat.le_of_succ_le l) c
    have e₁ := up m c
    have e₂ := up q c
    have e₃ := up m a
    have e₄ := up q a
    have eq : i ∈ P t ↔ j ∈ P t := by
      exact ⟨fun y => h.nested c.le l m y q,
        fun y => h.nested c.le l q y m⟩
    by_cases d : i ∈ P t
    · rw [succ d] at e₃
      rw [succ (eq.mp d)] at e₄
      omega
    rw [equal d] at e₃
    rw [equal (eq.not.mp d)] at e₄
    omega

structure Registry (n : ℕ) (x : Cabinet F) (f : Replace.Packet F) : Prop where
  marked : Pine.Shape n f
  read : ∀ i : Fin n, film f i.val = path (x.2 i.val) (x.1.1.1.1.2.1 i.val)

namespace Registry
variable (c : Registry n x f)
include c

theorem height (i : Fin n) : count f i U = Level.depth x i.val :=
  (congrArg List.length (c.read i)).trans (length ..)

theorem value (d : k < U) (r : i ∈ P k) :
    item f k i.val = shaft (x.2 i.val) (x.1.1.1.1.2.1 i.val) (count f i k) := by
  have a := at_level r d
  change (film f i.val)[_]? = _ at a
  rw [c.read] at a
  exact Option.some.inj (a.symm.trans (peek ((up r d).trans (c.height i)) _))

theorem position (d : k < U) (r : i ∈ P k) :
    (f.2.1.2 k).1 = Level.label x i.val (above f i U k) :=
  (congrArg Prod.fst (c.value d r)).trans (shaft_label ((up r d).trans (c.height i)))

theorem bound (d : k < U) (r : i ∈ P k) : above f i U k < Level.depth x i.val := by
  have := (up r d).trans (c.height i);omega

theorem row (i : Fin n) (h : a < Level.depth x i.val) :
    ∃ k < U, i ∈ P k ∧ above f i U k = a := by
  rw [← c.height] at h
  obtain ⟨k,d,v,e⟩ := selected (i:=i) (f:=f) (t:=U)
    (a:=count f i U-(a+1)) (by omega)
  have := up v d
  exact ⟨k,d,v,by omega⟩

theorem uniform (k₀ : k < U) (a₀ : i ∈ P k) (l₀ : l < U) (b₀ : j ∈ P l)
    (s₀ : (f.2.1.2 k).1 = (f.2.1.2 l).1)
    (q : above f i U k = above f j U l) : k = l := by
  obtain ⟨m,e,g⟩ := c.marked.named k k₀
  obtain ⟨m',e',g'⟩ := c.marked.named l l₀
  have same : m = m' := Fin.ext (g.symm.trans (s₀.trans g'))
  subst m'
  rw [rank₂ c.marked le_rfl k₀ a₀ e,rank₂ c.marked le_rfl l₀ b₀ e'] at q
  have := up e k₀;have := up e' l₀
  exact unique e e' (by omega)

theorem group (a₀ : Level.Own x n) (a₁ : Ordered n x)
    (d : k < U) (r : i ∈ P k) (h : (f.2.1.2 k).1 = j.val) :
    P k = Level.cell x (above f i U k) j := by
  ext u
  constructor
  · intro q
    rw [rank₂ c.marked le_rfl d r q]
    exact ⟨(c.bound d q).le,(c.position d q).symm.trans h⟩
  intro q
  have m : i ∈ Level.cell x (above f i U k) j :=
    ⟨(c.bound d r).le,(c.position d r).symm.trans h⟩
  have b : above f i U k < Level.depth x u.val :=
    (Level.step ((Level.layers a₀ a₁ _).tree j ⟨i,m⟩) m (c.bound d r)).1 u q
  obtain ⟨l,z,b₀,q₀⟩ := c.row u b
  have o := c.position z b₀
  rw [q₀] at o
  rw [c.uniform d r z b₀ (h.trans (q.2.symm.trans o.symm)) q₀.symm]
  exact b₀

end Registry

variable {φ : Set (Fin n) → ℕ}
namespace Registry
variable (c : Registry n x f) (y₀ : Level.Sound n x)
include c y₀

theorem bill (h : k < U) (m : i ∈ P k) :
    Meter.bill φ (Ridge.deck n x) i (above f i U k) =
    (f.2.1.2 k).2.2.2.1.toNat * φ (P k) := by
  obtain ⟨j,r,v⟩ := c.marked.named _ h
  have a := c.group y₀.own y₀.order h m v
  have w : i ∈ Level.cell x (above f i U k) j := a ▸ m
  have q : (f.2.1.2 k).2.2.2.1.toNat = Ridge.duration (x.2 i.val) (above f i U k) :=
    (congrArg (fun v : Entry F => v.2.1) (c.value h m)).trans (tm ((up m h).trans (c.height i)) _)
  rw [Meter.bill,NR15.Root.High.zone_eq y₀ w,← a,q]
  rfl

theorem mass (i : Fin n) :
    massAt φ f i = Meter.value φ (Ridge.deck n x) i := by
  rw [massAt,← sum_filter,Meter.value]
  apply sum_bij (fun k _ => above f i U k)
  · intro k e
    obtain ⟨h,m⟩ := mem_filter.mp e
    exact mem_range.mpr (c.bound (mem_range.mp h) m)
  · intro k e l t v
    obtain ⟨h,m⟩ := mem_filter.mp e
    obtain ⟨w,z⟩ := mem_filter.mp t
    have := up m (mem_range.mp h)
    have := up z (mem_range.mp w)
    exact unique m z (by omega)
  · intro l e
    obtain ⟨k,h,m,q⟩ := c.row i (mem_range.mp e)
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr h,m⟩,q⟩
  intro k e
  obtain ⟨h,m⟩ := mem_filter.mp e
  exact (c.bill y₀ (mem_range.mp h) m).symm

end Registry
end Logbook
end NR15.Root.High
