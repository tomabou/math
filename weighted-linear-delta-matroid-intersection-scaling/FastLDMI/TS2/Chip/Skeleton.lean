import FastLDMI.TS2.Chip.Matrix

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Chip

open Compress
open Pulse (fill fill_val fill_time cell cell_val cell_time read ref put roll tab
  bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n m l k : ℕ} {L M : List V} {w : V → ℕ} {x y h : V}
    {B : Matrix V V K} {s : Slots V} {f : V → K}
    {d : Axis V} {e : Fin m → V} {R : Finset V}
    {P : Front.Picks V K (m+2)}

variable [Fintype V]

/-- The first signature coordinate reserves the parent pivot.  If the pivot
already lies on the rim, a constant one instead guarantees a retained arm
whenever the heavy side contains an arm. -/
def signature (s : Slots V) (h : V) (e : Fin m → V) (B : Matrix V V K)
    (f : V → K) (x : V) := σ e B f x (decide (x ∈ Rim s h))

def Good (s : Slots V) (h : V) (e : Fin m → V) (B : Matrix V V K)
    (f : V → K) (w : V → ℕ) (x : V) (P : Front.Picks V K (m+2)) :=
  Front.Choice w (signature s h e B f x) (Rim s h)ᶜ P

def Dense (s : Slots V) (h : V) (e : Fin m → V) := Function.Injective e ∧
  univ.image e = Rim s h

theorem Dense.mem (v : Dense s h e) : x ∈ Rim s h ↔ ∃ i, e i = x := by
  rw [←v.2];simp

theorem Good.pin (z : Good s h e B f w x P) :
    x ∈ Core s h (Front.keys P) := by
  by_contra n
  obtain ⟨a,b⟩ := off_core.mp n
  have r := Front.Choice.row z (mem_compl.mpr a) 0
  have c : ∀ j ∈ Front.keys P, signature s h e B f x j 0 = 0 := by
    intro j m
    have t : j ≠ x := by rintro rfl;exact b m
    simp [signature,σ,a,t]
  rw [sum_eq_zero (fun j m => by rw [c j m,mul_zero])] at r
  simp [signature,σ] at r

theorem Good.frame (z : Good s h e B f w x P) (a : s.Total B f) (p : s.hub h = h)
    (v : Dense s h e) :
    Skeleton s h (Front.keys P) w B f (Front.coeff P (signature s h e B f x)) := by
  have t₀ := z.pin
  unfold Good at z
  refine ⟨a,p,fun i t => mem_compl.mp (z.subset t),?_,?_,?_⟩
  · intro i t
    have l := z.row (mem_compl.mpr (off_core.mp t).1) 0
    by_contra k
    rw [not_nonempty_iff_eq_empty.mp k,sum_empty] at l
    rw [Core,mem_union] at t₀
    have y := t₀.resolve_right (fun r => k ⟨_,r⟩)
    simp [signature,σ,y] at l
  · intro i t
    have l := z.row (mem_compl.mpr (off_core.mp t).1)
    refine ⟨l (Fin.succ 0),?_⟩
    intro j r
    obtain ⟨k,rfl⟩ := v.mem.mp r
    exact l (Fin.succ (Fin.succ k))
  exact fun _ t _ => z.bound_cost (mem_compl.mpr (off_core.mp t).1)

def major (e : Fin m → V) (P : Front.Picks V K (m+2)) :=
  (List.finRange m).map e ++ P.map Prod.fst

theorem major_ok (v : Dense s h e) (z : Good s h e B f w x P) :
    (major e P).Nodup ∧ (major e P).toFinset = Core s h (Front.keys P) ∧
      (major e P).length ≤ 2*m+2 := by
  unfold Good at z
  refine ⟨?_,?_,?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_finRange _ |>.map v.1,z.unique,?_⟩
    intro i h₁ j h₂ a
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h₁
    apply (mem_compl.mp (z.subset (List.mem_toFinset.mpr h₂)))
    exact v.mem.mpr ⟨k,a⟩
  · have t : ((List.finRange m).map e).toFinset = Rim s h := by
      ext i
      simp [v.mem]
    rw [major,List.toFinset_append,t]
    rfl
  simp only [major,List.length_append,List.length_map,List.length_finRange]
  have := z.bound
  omega

end Chip

end
end FastLDMI.TS2
