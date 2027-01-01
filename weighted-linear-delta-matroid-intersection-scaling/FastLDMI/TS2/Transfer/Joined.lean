import FastLDMI.TS2.Transfer.Union
import FastLDMI.TS2.Genuine.Panel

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

variable {P : Input V K} {x : Bed V K} {L : Matrix V V K} {X : Info V K}

theorem internal (d : Genuine.Open P All x L X) (i j : V) (e : j ∈ X.output i) :
    x.m i = x.m j := by
  by_contra b
  exact (d.blocks trivial b).1 e

theorem paired (a : Surface P All x L) (d : Genuine.Open P All x L X) (i : V) :
    P.paired id (X.output i) := by
  let j := name x.m i
  let v : Part (name x.m) j := ⟨i,rfl⟩
  obtain ⟨_,⟨_,m,_⟩,_⟩ := (d.sound (heads:=a.ports) a (Span.all V) (fun _ => rfl) j).actual v
    (mem_univ _)
  change P.paired Subtype.val (univ.filter fun y : Part (name x.m) j => y.val ∈ X.output i) at m
  intro k e
  let z : Part (name x.m) j := ⟨k,name_eq.mpr (internal d i k e).symm⟩
  obtain ⟨w,o,g,n⟩ := m z (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact ⟨w.val,(mem_filter.mp o).2,g,fun b => n (Subtype.ext b)⟩

theorem in_combined (a : Axis V) (h : V → V) (W : V → Finset V) (Z : Finset (V ⊕ V)) (i : V) :
    i ∈ (combine a h W Z).val ↔
      let q := (locate h Z (tab a ref).val a.indices).val (h i)
      inr q ∈ Z ∧ i ∈ W q := by
  simp only [combine,bind_val,mask_val,Axis.mem_bits,select,bit,Pulse.read,ref_val,
    test_val,decide_eq_true_eq]
  split <;> simp_all

theorem joined (u : Axis V) (a : Surface P All x L) (d : Genuine.Open P All x L X)
    (Z : Finset (V ⊕ V)) : P.paired id (combine u x.m X.output Z).val := by
  intro i m
  obtain ⟨t,v⟩ := (in_combined _ _ _ _ i).mp m
  obtain ⟨j,e,q,n⟩ := paired a d _ _ v
  have s : x.m i = x.m j := a.mates (Span.all V) i j q
  refine ⟨j,?_,q,n⟩
  rw [in_combined,← s]
  exact ⟨t,e⟩


end
end FastLDMI.TS2.Transfer
