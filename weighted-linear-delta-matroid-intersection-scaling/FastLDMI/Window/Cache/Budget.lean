import FastLDMI.Window.Cache.Fetch

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Warm
variable (u₀ : Warm C z E M q c p κ n P R s y (fun i => (w i).cut))
include u₀

theorem fetch_ok (a : Archive E D (C.plan z E) g w) (d : Compass C z E D g keep)
    (e : D.hub j = j) (v : s.mode j ≠ .full) :
    Interval D s g j (fetch C y w g keep p j).value ∧
    (fetch C y w g keep p j).cost ≤ unit κ*(1+Fintype.card V*anchor C z j) := by
  have x := u₀.book
  have m := minimum κ
  have k : y.state.rank = s.rank := funext u₀.operating.program.rank
  simp only [fetch,x.past.hub,x.now.hub,pulled_eq,k,steps,List.length_nil,List.length_cons]
  split
  · rename_i f
    have o := (a _ (x.opens.proper.fix j) f.2).1
    have l := u₀.probe_ok e v o
    refine ⟨?_,?_⟩
    · have z := u₀.inherited a d f.1 e f.2 l
      simp only [Roster.update] at z
      split_ifs at * <;> exact z
    have y₀ : z.on (E.hub j) := o
    by_cases d : seekHub C j = true
    · have h := (u₀.operating.program.lookup x.now u₀.operating.context (E.hub j)).2
      have r := h.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (u₀.operating.program.tape.upper _) _))
      simp only [if_pos d,anchor,d,x.past.hub,y₀,true_and,if_true,mul_one,
        unit,mul_add,add_mul,mul_assoc,one_mul] at r ⊢
      omega
    simp only [if_neg d,anchor,d,Bool.false_eq_true,false_and,if_false,mul_zero,add_zero,mul_one]
    omega
  refine ⟨Interval.initial ..,?_⟩
  exact le_trans (by decide : 18 ≤ 1000) (m.trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem point_kept (v : Archive E D (C.plan z E) g w)
    (a : keep j = true) (l : h = E.hub j) (b : 0 < (w h).cut) :
    keepCut C y keep w j ≤ s.last ∧
      Roster.Cut s y.marks.slot (w h).cut (keepCut C y keep w j) := by
  rw [keepCut,u₀.book.past.hub,← l,if_pos ⟨a,b⟩]
  exact u₀.point h

end Warm

end
end FastLDMI.Gliding
