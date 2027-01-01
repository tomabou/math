import FastLDMI.Unroll.Parent
import FastLDMI.Unroll.Total

/-! # Prices and the physical scopes at each creation time -/
open Finset Matrix LDMI Sum
namespace FastLDMI.Unroll
open Arbor
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] {k : ℕ}
  {P : Input V K} {D : Finset V} {s : Fin k → Event V K} {a b : Fin k} {i j : V}
  {x y : Stripe V K} {L M : Matrix V V K} {t : Event V K}

theorem Valid.parity (v : Valid P D x L) (h : x.m i = x.m j) :
    x.q i % 2 = x.q j % 2 := by
  have u := v.real j
  generalize x.nodes (x.m j) = f at u
  have l : group x j i := h
  have r : group x j j := rfl
  cases u with
  | point k =>
    rw [show i = j from ((k.singleton _).mp l).trans ((k.singleton _).mp r).symm]
  | pair k =>
    have z (b : V) (n : group x j b) : x.q (x.m j) % 2 = x.q b % 2 := by
      rcases (k.two _).mp n with q|q
      · rw [q]
      rw [q]; exact k.parity
    exact (z i l).symm.trans (z j r)
  | @fork C g q L l' f u N c z _ =>
    have m (a : V) (p : group x j a) : x.q a % 2 = (u.q (x.m j) + l') % 2 := by
      have := z.parity a p
      rw [z.prices _ p]
      split <;> omega
    exact (m i l).trans (m j r).symm

theorem Step.preprice (a : Step P D x L t y M) (b : i ∈ t.scope) :
    x.q i = t.low.q i := by
  rw [a.scope] at b
  cases a; exact if_pos b

theorem Step.postprice (a : Step P D x L t y M) :
    y.q t.hub = t.low.q t.hub + t.len := by
  rw [a.price,if_pos a.hub,if_pos rfl,a.preprice a.hub]

theorem Step.minimal (a : Step P D x L t y M) (b : t.row i ≠ 0) :
    x.q t.hub ≤ x.q i := by
  have c := a.mask b
  rw [a.preprice a.hub,a.preprice c]
  rw [a.scope] at c
  cases a with
  | branch o =>
    simp only [emit] at c b ⊢
    rw [if_pos c] at b
    exact o.branch.ready.2 i c b

theorem Step.merged (a : Step P D x L t y M) (i : V) :
    y.m i = if i ∈ t.scope then t.hub else x.m i := by
  split
  next h => exact (a.scope _).mp h
  next h => exact a.outside h

theorem Step.fewer (a : Step P D x L t y M) : count y < count x := by
  cases a with | branch o => exact o.progress

theorem Path.fewer (w : Path P D s) (n : ℕ) (h : n ≤ k) :
    count (w.x n)+n ≤ count (w.x 0) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have m := (w.step (⟨n,h⟩ : Fin k)).fewer
    have := ih (by omega)
    simp only at m
    omega

theorem Path.length {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {S : Chart T I K} {U : Finset (Axes T I)} {f : Fin k → Event (Axes T I) K}
    {X : Store (Axes T I) K} {C : Matrix (Axes T I) (Axes T I) K}
    (w : Path (plant S) U f) (q : w.x k = stripe X)
    (h : Forest (plant S) All X C) : k ≤ 2*Fintype.card I := by
  have m := w.fewer k le_rfl
  rw [q] at m
  have z : Fintype.card T ≤ count (stripe X) := by
    let g : T → Axes T I := inl
    rw [← card_univ,← card_image_of_injective _ (show Function.Injective g from inl_injective)]
    apply card_le_card
    intro a u
    obtain ⟨t,_,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨inl t,mem_univ _,h.single trivial rfl⟩
  have d := count_le (w.x 0)
  simp only [Axes,Fintype.card_sum] at d
  omega

end
end FastLDMI.Unroll
