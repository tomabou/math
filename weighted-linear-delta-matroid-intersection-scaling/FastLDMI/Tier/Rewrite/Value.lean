import FastLDMI.Tier.Rewrite.Record

/-! # Computing the exact correction of the saved value -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional Numeric Scaling Traverse
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}


variable {y : Axes T I → ℤ}

theorem support (a : Witness S.book c U p w) (g : S.Together All)
    (e : ∀ i, inl i ∈ S.pick ↔ i ∈ t) :
    S.pick = axes t (hits S.pick) := by
  ext i
  rcases i with i|(i|i)
  · exact (e i).trans mem_terminal.symm
  · simp [hits]
  have b := g (inr (inr i)) trivial
  rw [a.mate] at b
  simpa [hits,FastLDMI.mate] using b

theorem sum_bill (S : Selection (Axes T I) K) :
    (∑ i, S.bill i) = ∑ i ∈ S.pick, S.amount i := by
  rw [←sum_filter_of_ne (p:=fun i => i ∈ S.pick)]
  · simp [Selection.bill]
  simp [Selection.bill]; grind

theorem bill (a : Witness S.book c U p w) (f : S.pick = axes t d)
    (m : ∀ i ∈ t, S.terminal (inl i) = -(2*p i)) :
    (∑ i, S.bill i) = 2 * (∑ i ∈ d, change c.saved w i) - 2 * (∑ i ∈ t,p i) := by
  rw [sum_bill,f,axes,sum_disjSum,sum_disjSum]
  simp only [Selection.amount,a.mate,a.pay,FastLDMI.mate,Sum.map_inl,Sum.map_inr,
    Sum.swap_inl,Sum.swap_inr,id_eq,Sum.elim_inr,Sum.elim_inl,if_pos rfl]
  simp only [inr.injEq,reduceCtorEq,if_false,if_true]
  rw [sum_congr rfl m,sum_neg_distrib,←mul_sum]
  ring

theorem correction (a : Seat A c U p w P u₀.toBed M) (b : Witness S.book c U p w)
    (g : Outcome S P Y u N o) (f : S.pick = axes t d)
    (m : ∀ i ∈ t, S.terminal (inl i) = -(2*p i)) :
    (∑ i, (S.updated o).offset i) = (stamped c C d t p w).offset := by
  change (∑ i, o i) = _
  rw [g.balance,a.correct,bill b f m,stamped]
  dsimp only
  omega

theorem seat (a : Seat A c U p w P u₀.toBed M) (b : Witness S.book c U p w)
    (g : Outcome S P Y u N o) (f : S.pick = axes t d)
    (m : ∀ i ∈ t, S.terminal (inl i) = -(2*p i))
    (l : ∀ i ∈ C, S.book.visible (inr (inl i)))
    (r : ∀ i ∈ U \ t, u.q (inl i) = -(2*p i))
    (e : t ⊆ U)
    (y : Represents (slide u.B * N) (Matrix.of A) (S.pick ∆ Tier.target U c)) :
    Seat A (stamped c C d t p w) (U \ t) p w (S.updated o) u.toBed N := by
  refine ⟨g.cache.toSheet,?_,l,correction a b g f m,r,?_⟩
  · have t₀ := b.next S.terminal o d t C
    rw [← f] at t₀
    exact t₀
  rwa [f,stamped_target (C:=C) (p:=p) (w:=w) e] at y

end
end FastLDMI.Tier.Rewrite
