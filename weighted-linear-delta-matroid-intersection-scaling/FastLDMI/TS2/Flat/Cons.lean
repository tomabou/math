import FastLDMI.TS2.Flat.Deck

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

theorem Deck.prepend (z : Deck h B t f l L) (a : Link h B f X t)
    (q : F.Rule h B X) (e : TF.Good E F l) (b : Ready F (ask L (B X.pivot)).val H) :
    Deck h B (X.zone ∪ t) f l ((E,List.ofFn H)::L) := by
  constructor
  · rw [cards_cons,List.length_append,List.length_ofFn,List.length_cons,
      card_union_of_disjoint a.cross.disjoint]
    have u := z.count
    have v := q.dim
    omega
  · intro Z m
    rw [cards_cons] at m
    rcases List.mem_append.mp m with u|u
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
      refine ⟨b.nodup i,?_⟩
      rw [b.pick]
      have p := q.pick i
      have v := (Route.Answer.ends a.viable (z.answer _)).1.valid
      exact ⟨union_subset_union p.sub v.1,p.whole.join v.2,p.nonempty.mono subset_union_left⟩
    obtain ⟨p,v⟩ := z.legal _ u
    exact ⟨p,v.sub.trans subset_union_right,v.whole,v.nonempty⟩
  · intro r
    rw [ask_cons]
    rcases find_one q e r H with ⟨u,j⟩|⟨i,u,j⟩
    · rw [u]
      exact a.skip j (z.answer r)
    rw [u,Option.getD_some,b.pick]
    exact a.take q (z.answer _) i j
  · intro r
    rw [ask_cons,cards_cons]
    rcases find_one q e r H with ⟨u,j⟩|⟨i,u,j⟩
    · rw [u]
      exact fun n => List.mem_append_right _ (z.used r n)
    rw [u,Option.getD_some]
    exact fun _ => List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  intro r
  rw [ask_step,card_union_of_disjoint a.cross.disjoint,← q.dim,mul_add]
  have v := find_time e r (List.ofFn H)
  have y := z.fee r
  nlinarith

end Flat

end
end FastLDMI.TS2
