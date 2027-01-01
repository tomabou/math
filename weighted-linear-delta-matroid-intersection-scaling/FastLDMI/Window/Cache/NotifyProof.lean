import FastLDMI.Window.Cache.Notify

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Seen
variable (v : Seen M q c p R g w (h::l) s d) (b : e.Serves D κ)
include v

theorem skip (x : ∀ i, D.hub i = h → ¬s.starts i) : Seen M q c p R g w l s d :=
  ⟨v.valid,v.plays,v.frozen,fun i m =>
    (List.mem_cons.mp (v.todo i m)).resolve_left (fun e => x _ e m)⟩

theorem skip_fixed (x : ¬ (D.hub h = h ∧ s.mode h = .off)) : Seen M q c p R g w l s d := by
  apply v.skip
  intro i m t
  subst h
  exact x ⟨v.valid.valid.facts.prop.fix i,(State.has_tag (v.valid.valid.shape.star i)).1.trans t.1⟩

theorem moved (y : D.hub i = h) (a : s.starts i) :
    Notified D (s.wake D i) l := by
  intro j m
  have u := v.valid.valid
  have n := u.wake_live a m.1
  apply (List.mem_cons.mp (v.todo j ⟨n,m.2⟩)).resolve_left
  intro k
  have b := m.1
  rw [(u.new_state (k.trans y.symm)).2,State.kindOf] at b
  split at b <;> contradiction

include b

theorem stir (f : D.hub h = h) (m : s.mode h = .off) (x : (w h).hit = some (i,a)) :
    Seen M q c p R g w l (s.wake D i) (d.stir e p h i a).value ∧
      Notice D w s (s.wake D i) ∧
      (d.stir e p h i a).cost+64 ≤ unit κ*(1+Fintype.card V*claim D s w h) := by
  have u := v.valid.valid
  obtain ⟨r,t,j⟩ := v.frozen.choose u f m x
  have k := Notice.wake (w := w) u t
  have y : Seen M q c p R g w l (s.wake D i) (d.wake D.hub i (some a) (Desk.record s h)).value := by
    have p := v.plays.awaken u t
    rw [r,j] at p
    exact ⟨v.valid.next (.wake i t),p,v.frozen.wake u t,v.moved r t⟩
  simp only [Desk.stir,b.hub,Desk.wake_cost,steps,List.length_nil,List.length_cons,
    claim,f,m,true_and,if_true,x]
  have z := minimum κ
  by_cases q : i = h
  · subst i
    rw [j] at y
    simp only [if_pos rfl,if_true,mul_zero,add_zero,mul_one]
    exact ⟨y,k,by omega⟩
  obtain ⟨p,r⟩ := v.plays.lookup b v.valid h
  simp only [if_neg q,p,mul_one]
  have a₀ := r.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (v.plays.tape.upper h) _))
  refine ⟨y,k,?_⟩
  simp only [unit,mul_add,add_mul,mul_one,one_mul,mul_assoc] at a₀ ⊢
  omega

theorem notify :
    ∃ t, Seen M q c p R g w l t (d.notify e p w h).value ∧ Notice D w s t ∧
      (d.notify e p w h).cost+25 ≤ unit κ*(1+Fintype.card V*claim D s w h) := by
  have t : 1000 ≤ unit κ*(1+Fintype.card V*claim D s w h) :=
    (minimum κ).trans (Nat.le_mul_of_pos_right _ (by omega))
  simp only [Desk.notify,b.hub,v.plays.mode,steps,List.length_nil,List.length_cons]
  split
  · rename_i m
    cases r : (w h).hit with
    | none => exact ⟨s,v.skip (v.frozen.empty v.valid.valid m.1 m.2 r),Notice.refl ..,by exact (show 2+32+25 ≤ 1000 by decide).trans t⟩
    | some j =>
      obtain ⟨i,a⟩ := j
      obtain ⟨k,x,y⟩ := v.stir b m.1 m.2 r
      exact ⟨_,k,x,le_trans (Nat.add_le_add_left (show 32+25 ≤ 64 by decide) (d.stir e p h i a).cost) y⟩
  exact ⟨s,v.skip_fixed (by assumption),Notice.refl ..,by exact (show 2+32+25 ≤ 1000 by decide).trans t⟩

end Seen

end
end FastLDMI.Gliding
