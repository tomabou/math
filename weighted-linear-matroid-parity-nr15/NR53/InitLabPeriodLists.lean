import NR53.InitLabPeriodRows
import NR53.ReserveTell

/-! Read all cut branches or just the virtual ones. The axis lists for distinct roots have total length at most the physical width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {B : Plate F n} {P : FamilyOut F (Fin n)}
variable {H : ℕ}
open Tables
open scoped Classical

def leavesOf (n r D H : ℕ) (x : Cabinet F) :=
  univ.filter fun j : Fin n => ∃ d, Virtual r H x D d j

theorem list_virtual (q : Verified x C root s) (l : r ≤ n) (D H : ℕ) :
    let a := Tables.leaves (tables n r D H x)
    ∃ f : Fin a.1 → Fin n, Labels (leavesOf n r D H x) f ∧ ∀ i, (f i).val = a.2 i.val := by
  apply (enumerate_spec (virtualMask (tables n r D H x)) n).labels
  intro i
  simp only [leavesOf,mem_filter,mem_univ,true_and,virtual_iff q l]

/-! A virtual leaf starts with at least four times the size threshold in row axes. Their total population is bounded by one row prefix. -/
section
open Nested.Seats

theorem population_sum (x : Cabinet F) (r D H : ℕ) (g : Finset (Fin n)) :
    (∑ j ∈ g, populations (tables n r D H x) j.val) ≤ r := by
  let f := owners (tables n r D H x)
  change (∑ j ∈ g, (counts f r).1 j.val) ≤ _
  simp only [hist,freq,card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => 1) (fun i _ => ?_)) (by simp)
  rw [← card_filter]
  apply card_le_one.mpr
  intro j a k b
  exact Fin.ext ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

theorem volume (q : Verified x C root s) (l : r ≤ n) (D H : ℕ) :
    (leavesOf n r D H x).card * (4*H) ≤ r := by
  apply le_trans _ (population_sum x r D H (leavesOf n r D H x))
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j h
  exact ((virtual_at q).mp ((virtual_iff q l).mpr (mem_filter.mp h).2)).2

theorem virtual_count (q : Verified x C root s) (l : r ≤ n)
    (v : 5*r ≤ u^12) (w : 0 < u) (D : ℕ) :
    (leavesOf n r D (u^4) x).card ≤ u^8 := by
  have e := volume q l D (u^4)
  apply le_of_mul_le_mul_right _ (pow_pos w 4)
  have y : u^8 * u^4 = u^12 := by ring
  rw [y]
  rw [mul_left_comm] at e
  omega

theorem virtual_length (q : Verified x C root s) (l : r ≤ n)
    (v : 5*r ≤ u^12) (w : 0 < u) (D : ℕ) :
    (Tables.leaves (tables n r D (u^4) x)).1 ≤ u^8 := by
  obtain ⟨_,h,_⟩ := list_virtual q l D (u^4)
  rw [← h.card]
  exact virtual_count q l v w D

end

/-! An original pair is hidden precisely when either of its two axes belongs to a virtual cell. The two tests always agree. -/
def inVirtual (a : Tables) (i : ℕ) := virtualMask a (owners a i)

theorem in_virtual (q : Verified x C root s) (l : r ≤ n) :
    inVirtual (tables n r D H x) i.val = true ↔
      ∃ (j : Fin n) (d : ℕ), Virtual r H x D d j ∧ i ∈ cell x d j := by
  rw [inVirtual,owner_at]
  constructor
  · intro e
    have v : cutName n D x i.val < n := by
      by_contra z
      simp [virtualMask,tables,heavy,tab,z] at e
    let j : Fin n := ⟨_,v⟩
    obtain ⟨d,a⟩ := (virtual_iff (j:=j) q l).mp e
    exact ⟨j,d,a,(q.by_cut a.1).mp rfl⟩
  rintro ⟨j,d,v,g⟩
  rw [(q.by_cut v.1).mpr g]
  exact (virtual_iff q l).mpr ⟨d,v⟩

theorem pair_virtual (q : Verified x C root s) (l : r ≤ n)
    (e : root i = root a) (D H : ℕ) :
    inVirtual (tables n r D H x) i.val = inVirtual (tables n r D H x) a.val := by
  apply Bool.eq_iff_iff.mpr
  rw [in_virtual q l,in_virtual q l]
  constructor
  · rintro ⟨j,d,v,g⟩
    exact ⟨j,d,v,q.closed g e⟩
  rintro ⟨j,d,v,g⟩
  exact ⟨j,d,v,q.closed g e.symm⟩

end NR53.Branched.Rescan.Period
