import FastLDMI.Global.Finder.Apply
import FastLDMI.Global.Finder.Issued

/-! # From discrete intervals on live labels to billable integer intervals -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}

def Spans (C : Finset V) (q : V → ℤ) (x : V → K) (p : ℤ) :=
  (∃ i ∈ C, x i ≠ 0 ∧ q i ≤ p) ∧ (∃ i ∈ C, x i ≠ 0 ∧ p ≤ q i)

open scoped Classical in
def volume (C : Finset V) (q : V → ℤ) (x : V → K) (p : ℤ) :=
  if Spans C q x p then (1:ℕ) else 0

def strip (C : Finset V) (x : V → K) (i : V) := if i ∈ C then x i else 0

theorem expands (C : Finset V) (q : V → ℤ) (x : V → K) :
    ∃ r s, Parcel.InRange q (strip C x) r s ∧ Parcel.bill r s = volume C q x := by
  classical
  let D := C.filter fun i => x i ≠ 0
  by_cases h : D.Nonempty
  · obtain ⟨i,ci,lo⟩ := exists_min_image D q h
    obtain ⟨j,cj,hi⟩ := exists_max_image D q h
    refine ⟨q i,q j,fun k n => ?_,?_⟩
    · have a : k ∈ D := by
        by_cases m : k ∈ C
        · exact mem_filter.mpr ⟨m,by simpa [strip,m] using n⟩
        exact (n (if_neg m)).elim
      exact ⟨lo k a,hi k a⟩
    funext p
    have a := mem_filter.mp ci
    have b := mem_filter.mp cj
    have e : q i ≤ p ∧ p ≤ q j ↔ Spans C q x p := by
      refine ⟨fun v => ⟨⟨i,a.1,a.2,v.1⟩,⟨j,b.1,b.2,v.2⟩⟩,?_⟩
      rintro ⟨⟨t,r,s,u⟩,⟨w,m,n,z⟩⟩
      exact ⟨(lo _ (mem_filter.mpr ⟨r,s⟩)).trans u,z.trans (hi _ (mem_filter.mpr ⟨m,n⟩))⟩
    simp only [Parcel.bill,volume,e]
  have a (i : V) (r : i ∈ C) : x i = 0 :=
    by_contra fun t => h ⟨i,mem_filter.mpr ⟨r,t⟩⟩
  refine ⟨1,0,fun i u => ?_,?_⟩
  · exact (u (by by_cases v : i ∈ C <;> simp [strip,v,a])).elim
  funext p
  have e : ¬Spans C q x p := by rintro ⟨⟨i,v,w,_⟩,_⟩; exact w (a _ v)
  rw [volume,if_neg e,Parcel.bill,if_neg (by omega)]

end
end FastLDMI.Global.Delivery
