import FastLDMI.Global.Delivery.Interval

/-! # Overlaps at integer gaps are witnessed by live labels -/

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

abbrev Shot (V W K : Type) := Heavy.Band V K × (W → K)

def term (C : Finset V) (s : Shot V W K) : Shear.Term V W K := (s.2,strip C s.1.coeff)

def debtAt (l : List (Shot V W K)) (C : Finset V) (q : V → ℤ) (p : ℤ) :=
  (l.map fun x => volume C q x.1.coeff p).sum

variable {l : List (Shot V W K)}

theorem spread (q : V → ℤ) (C : Finset V) (l : List (Shot V W K)) :
    Parcel.Spread q (l.map (term C)) (debtAt l C q) := by
  induction l with
  | nil => exact .nil
  | cons h l ih =>
    obtain ⟨r,t,e,u⟩ := expands C q h.1.coeff
    change Parcel.Spread _ (term C h :: _) (fun p => volume C q h.1.coeff p + debtAt l C q p)
    rw [← u]
    exact .cons e ih

theorem limits (s : ∀ i ∈ C, debtAt l C q (q i) ≤ R) (p : ℤ) :
    debtAt l C q p ≤ R := by
  classical
  by_cases b : (C.filter fun j => p ≤ q j).Nonempty
  · obtain ⟨i,ci,u⟩ := exists_min_image _ q b
    obtain ⟨c,t⟩ := mem_filter.mp ci
    refine le_trans ?_ (s i c)
    clear s
    induction l with
    | nil => exact le_rfl
    | cons h l ih =>
      refine Nat.add_le_add ?_ ih
      change volume C q h.1.coeff p ≤ volume C q h.1.coeff (q i)
      rw [volume,volume]
      split
      · rename_i e
        obtain ⟨⟨k,r,v,y⟩,⟨j,a,w,z⟩⟩ := e
        rw [if_pos ⟨⟨k,r,v,y.trans t⟩,⟨j,a,w,u j (mem_filter.mpr ⟨a,z⟩)⟩⟩]
      exact Nat.zero_le _
  have h (x : V → K) : ¬Spans C q x p := by
    rintro ⟨_,⟨j,a,_,v⟩⟩
    exact b ⟨j,mem_filter.mpr ⟨a,v⟩⟩
  simp [debtAt,volume,h]

end
end FastLDMI.Global.Delivery
