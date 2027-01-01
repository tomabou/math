import FastLDMI.TS2.Transfer.Locate

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype I] [DecidableEq I] {s : Slots V} {B : Matrix V V K}
    {h : V → V} {f r : V → K} {D E : Finset V} {u : Axis V} {p : Strip.Rig I (V ⊕ V)}
    {m n k l N : ℕ} {β : MM.Bank}

def combine (a : Axis V) (h : V → V) (W : V → Finset V) (Z : Finset (V ⊕ V)) := do
  let p ← tab a ref
  let q ← locate h Z p a.indices
  mask a (select h W Z q)

theorem combine_time (a : Axis V) (h : V → V) (W : V → Finset V) (Z : Finset (V ⊕ V)) :
    (combine a h W Z).time ≤ 13 + a.len*55 := by
  simp only [combine,bind_time]
  have x := tab_le a (n:=1) (p:=ref) (fun _ => le_rfl)
  have y := locate_time h Z (tab a ref).val a.indices
  have z := mask_le a (select_time h W Z (locate h Z (tab a ref).val a.indices).val)
  change _ ≤ 3 + a.len * 23 at y
  omega

theorem combine_val (a : Axis V) {W : V → Finset V} {Z : Finset (V ⊕ V)}
    (g : ∀ i j, j ∈ W i → h i = h j) (v : Port.Distinct h Z.toRight) :
    (combine a h W Z).val = Z.toRight.biUnion W := by
  ext i
  simp only [combine,bind_val,mask_val,Axis.mem_bits,select,bit,Pulse.read,ref_val,
    test_val,decide_eq_true_eq,mem_biUnion,mem_toRight]
  split
  next y => rw [decide_eq_true_eq]; exact ⟨fun e => ⟨_,y,e⟩,fun ⟨j,t,e⟩ => by
    rw [← g j i e,locate_val v _ t (a.contains j)]
    exact e⟩
  next n =>
    refine ⟨by simp,?_⟩
    rintro ⟨j,t,e⟩
    apply False.elim ∘ n
    rw [← g j i e,locate_val v _ t (a.contains j)]
    exact t


end
end FastLDMI.TS2.Transfer
