import FastLDMI.Crossing.Through

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

namespace Pass
variable (r : Pass w Z m)
include r

theorem incoming (t : b ≤ a) :
    (depart m Z b.castSucc ∩ (s a).scope).image (target m b.castSucc) =
      live m Z b.succ ∩ (s a).scope := by
  ext i
  constructor
  · intro h
    obtain ⟨j,d,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_inter.mp d
    exact mem_inter.mpr ⟨r.arrive u,(same_fan (w:=w) t (r.move u).2).mpr v⟩
  intro h
  obtain ⟨u,v⟩ := mem_inter.mp h
  obtain ⟨j,d,rfl⟩ := r.leave u
  exact mem_image.mpr ⟨j,mem_inter.mpr ⟨d,(same_fan (w:=w) t (r.move d).2).mp v⟩,rfl⟩

theorem local_count (t : b ≤ a) :
    (live m Z b.succ ∩ (s a).scope).card + (joined m Z b.castSucc ∩ (s a).scope).card =
      (live m Z b.castSucc ∩ (s a).scope).card := by
  rw [← r.incoming t,card_image_of_injOn
    (fun _ h _ u => r.inject (mem_inter.mp h).1 (mem_inter.mp u).1)]
  have e : depart m Z b.castSucc ∩ (s a).scope =
      (live m Z b.castSucc ∩ (s a).scope) \ (joined m Z b.castSucc ∩ (s a).scope) := by
    ext i; simp only [depart,mem_inter,mem_sdiff]; tauto
  rw [e]
  exact card_sdiff_add_card_eq_card (inter_subset_inter_right (joined_sub ..))

theorem local_pairs (t : b ≤ a) :
    Paired (target m b.castSucc) (joined m Z b.castSucc ∩ (s a).scope) := by
  refine (r.pairs _).restrict inter_subset_left ?_
  intro i h
  obtain ⟨u,v⟩ := mem_inter.mp h
  have g := Fin.castSucc_lt_succ.trans_le (Fin.succ_le_succ_iff.mpr t)
  exact mem_inter.mpr ⟨(r.pairs _).mem u,(same_meet w g (r.contact u).1).mp v⟩

theorem prior (e : Stable P.mate Z) (t : n ≤ a.succ) :
    (live m Z n ∩ (s a).scope).card ≤ (Z ∩ (s a).scope).card ∧
    (live m Z n ∩ (s a).scope).card % 2 = 0 := by
  induction n using Fin.induction with
  | zero => rw [initial]; exact ⟨le_rfl,(paired w e _).even⟩
  | succ b ih =>
    have u := Fin.succ_le_succ_iff.mp t
    have c := r.local_count u
    have z := (r.local_pairs u).even
    obtain ⟨p,q⟩ := ih (Fin.castSucc_lt_succ.le.trans t)
    omega

theorem even_live (e : Stable P.mate Z) (a : Fin k) :
    (live m Z a.succ ∩ (s a).scope).card % 2 = 0 :=
  (r.prior e le_rfl).2

theorem live_size (e : Stable P.mate Z) (h : Mark s Z a) :
    2 ≤ (live m Z a.succ ∩ (s a).scope).card := by
  have z := r.even_live e a
  have v := card_pos.mpr (r.through h)
  omega

theorem blank (e : Stable P.mate Z) (h : ¬ Mark s Z a) :
    live m Z a.succ ∩ (s a).scope = ∅ := by
  have v := (r.prior (a:=a) e le_rfl).1
  rw [not_nonempty_iff_eq_empty.mp h,card_empty] at v
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero v)
end Pass


end
end FastLDMI.Crossing
