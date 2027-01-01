import FastLDMI.Hunt.Round

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

namespace Reads
variable (g : Reads D o) {p b z : List V}
include g

theorem handle_commit (d : Axis V) (p l : List V) (dz : z.Nodup)
    (e : lookup D t i z = none) :
    (handle d o D.c p t i l z).val = .inr (Hunt.save D t i z,l) ∧
    (handle d o D.c p t i l z).time ≤ 3600*(z.length+1) := by
  simp only [handle,bind_val,bind_time,g.find_val,e,Pulse.cases,again,Pulse.join,ref_val,
    ref_time,g.save_val _ _ dz,true_and]
  have := g.find_le d D.c t i z; have := g.save_le D.c t i z; omega

theorem handle_resolve (d : Axis V) (p l : List V) (e : lookup D t i z = some a) :
    (handle d o D.c p t i l z).val = .inr ((resolve d p t i a).val,p) ∧
    (handle d o D.c p t i l z).time ≤ 2400*(z.length+1)+160*(p.length+1) := by
  simp only [handle,bind_val,bind_time,g.find_val,e,Pulse.cases,again,Pulse.join,ref_val,
    ref_time,true_and]
  have := g.find_le d D.c t i z; have := resolve_le d p t i a; omega
end Reads

theorem trial_lists (i : V) {p b : List V} (y : Order C p) (z : Order (small D C h) b) :
    let l := if D.hub i = h then b else p
    Covers D C i l ∧ l.Nodup ∧ l.length + 1 = spanCost D C h i := by
  simp only [spanCost]
  split
  · rename_i e
    exact ⟨fun j m n => (z.mem j).mpr (mem_filter.mpr ⟨m,e ▸ n⟩),z.nodup,by rw [z.length]⟩
  · exact ⟨fun j m _ => (y.mem j).mpr m,y.nodup,by rw [y.length]⟩


end
end FastLDMI.Hunt.Code
