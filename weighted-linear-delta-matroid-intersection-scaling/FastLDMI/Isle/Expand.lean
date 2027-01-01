import FastLDMI.Isle.Mask

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

namespace Extend
variable (z : Forest P (inside C) x L)
include z

theorem keeps (i : V) : pad C x.m i ∈ C ↔ i ∈ C := by
  by_cases m : i ∈ C
  · rw [pad,if_pos m]; exact iff_of_true (z.internal m) m
  · rw [pad,if_neg m]

theorem fix (i : V) : pad C x.m (pad C x.m i) = pad C x.m i := by
  by_cases m : i ∈ C
  · rw [pad,if_pos ((keeps z i).mpr m),pad,if_pos m,z.fixed i m]
  · rw [pad,if_neg (mt (keeps z i).mp m)]

theorem outside (p : i ∉ C) (j : V) : pad C x.m j = i ↔ j = i := by
  refine ⟨fun t => ?_,by rintro rfl; exact if_neg p⟩
  have n : j ∉ C := fun e => p (t ▸ (keeps z j).mpr e)
  exact (show pad C x.m j = j from if_neg n).symm.trans t

theorem fiber (p : i ∈ C) :
    (fun j => pad C x.m j = x.m i) = region (inside C) x.m (x.m i) := by
  ext j
  constructor
  · intro u
    have m := (keeps z j).mp (by rw [u]; exact z.internal p)
    exact ⟨m,(show pad C x.m j = x.m j from if_pos m).symm.trans u⟩
  · intro u; rw [pad,if_pos (show j ∈ C from u.1),u.2]

theorem localMap : LocalTo (pad C x.m) (diagonal C L) := by
  intro i j n
  by_cases e : i = j
  · rw [e]
  by_cases b : i ∈ C ∧ j ∈ C
  · rw [pad,if_pos b.1,pad,if_pos b.2]
    exact z.block i j b.1 b.2 (fun u => n (by simp [diagonal,b,u]))
  exact (n (by simp [diagonal,b,Matrix.one_apply,e])).elim

theorem real (i : V) :
    Real (subproblem C P) (fun j => (expand C x).m j = (expand C x).m i) ((expand C x).m i)
      x.q (diagonal C L) ((expand C x).nodes ((expand C x).m i)) := by
  by_cases m : i ∈ C
  · have u : x.m i ∈ C := z.internal m
    simp only [expand,show pad C x.m i = x.m i from if_pos m,if_pos u]
    have a := ((agreement C P).forest z).stored i m
    exact a.congr (fiber z m)
      ⟨fun _ _ => rfl,fun _ _ p q => if_pos ⟨p.1,q.1⟩⟩
  simp only [expand,show pad C x.m i = i from if_neg m,if_neg m]
  exact .point ⟨outside z m,if_neg m,by simp [diagonal,m]⟩

theorem unit (a : Alt P.mat) : IsUnit (diagonal C L).det := by
  apply (localMap z).unit
  intro k
  by_cases b : ∃ i, pad C x.m i = k
  · obtain ⟨i,rfl⟩ := b
    exact ((real z i).face (alt a C)).unit (Span.subtype _)
  rw [unit_iff]
  exact fun _ _ => funext fun j => (b ⟨_,j.property⟩).elim

theorem contact (a : Alt P.mat) :
    cut C x.B = exterior (pad C x.m) (diagonal C L) (cut C P.mat) := by
  ext i j
  by_cases b : i ∈ C ∧ j ∈ C
  · classical
    let s := Span.subtype (inside C)
    have t := sub_exterior (m:=pad C x.m) (A:=cut C P.mat) (border C L) (unit z a) s
    rw [diag_sub s,cut_sub s,pad_sub s,← z.contact s,← cut_sub s x.B] at t
    exact congrFun (congrFun t.symm ⟨i,b.1⟩) ⟨j,b.2⟩
  exact (if_neg b).trans (no_contact (border C L) (not_and_or.mp b)).symm

theorem forest (a : Alt P.mat) : Forest (subproblem C P) All (expand C x) (diagonal C L) := by
  refine Forest.of_all (alt a C) (fix z) (localMap z) (unit z a) (contact z a) ?_ (real z)
  intro i j n
  change cut C x.B i j ≠ 0 at n
  rw [cut,of_apply] at n
  split at n
  · rename_i p; exact z.price i j p.1 p.2 n
  · contradiction
end Extend


end
end FastLDMI.Isle
