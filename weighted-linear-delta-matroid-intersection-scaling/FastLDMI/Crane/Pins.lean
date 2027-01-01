import FastLDMI.Crane.Pairing
import FastLDMI.Dale.Main

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Crane
open Global.Finder Arms Polar Star
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq


def context (S : Slots U) (B : Matrix U U K) (q : U → ℤ) (h k p : U)
    (l : List U) (r : Fin l.length → U) (M : List (V l)) :=
  Lagoon.frame S q k p inl (proj l) (aux l) (mate l r) (hub S l) (form l r B)
    (star S h l) (arms S h l M)

theorem from_aux (m : b ∈ aux l) : ∃ y, b = inr y := by
  rcases b with i|y
  · simp [aux] at m
  exact ⟨y,rfl⟩

include w
theorem mono (l : List U) (r : Fin l.length → U) :
    TJ.Mono univ (price l r q) (lift l f) := by
  have z : ∀ b, lift l f b ≠ 0 → price l r q b = a := by
    rintro (i|y) n
    · exact w.row i (by simpa using n)
    simp at n
  exact fun i _ v j _ u => (z _ v).trans (z _ u).symm

theorem colors (l : List U) (r : Fin l.length → U) :
    TJ.Colors (form l r B) univ (price l r q) := by
  rintro (i|y) _ (j|z) _ n
  · exact w.matrix i j n
  · change (if i = r z then (1:K) else 0) ≠ 0 at n
    by_cases u : i = r z
    · exact show q i + -q (r z) = 0 by rw [u,add_neg_cancel]
    exact (n (if_neg u)).elim
  · change (if j = r y then (-1:K) else 0) ≠ 0 at n
    by_cases u : j = r y
    · exact show -q (r y) + q j = 0 by rw [u,neg_add_cancel]
    exact (n (if_neg u)).elim
  exact (n rfl).elim

include t
theorem sparse : Coast.Pins (hub S l) (form l r B) univ (star S h l) (aux l) (mate l r) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro b _ v c _ u eq
    obtain ⟨y,rfl⟩ := from_aux v
    obtain ⟨z,rfl⟩ := from_aux u
    exact eq
  · intro b _ v c _ u
    obtain ⟨y,rfl⟩ := from_aux v
    rcases c with i|z
    · by_cases e : i = r y
      · exact congrArg inl e
      exact (u (if_neg e)).elim
    exact (u rfl).elim
  · intro b _ v c _ u eq
    obtain ⟨y,rfl⟩ := from_aux v
    obtain ⟨z,rfl⟩ := from_aux u
    exact congrArg inr (Plan.pred_inj (w:=w) (t:=t) (inl.inj eq))
  · intro b _ v
    obtain ⟨y,rfl⟩ := from_aux v
    exact star_right
  · intro b _ v n
    obtain ⟨y,rfl⟩ := from_aux v
    exact Plan.pred_out (w:=w) (t:=t) y ((star_left.mp n).2)
  intro b _ v
  obtain ⟨y,rfl⟩ := from_aux v
  exact Plan.distinct (w:=w) (t:=t) y

theorem empty_star (b : V l) (m : b ∈ star S h l) (x : V l) (n : x ∈ star S h l) :
    form l r B b x = 0 := by
  rcases b with i|i
  · rcases x with j|j
    · exact w.off i j ((star_left.mp m).2.trans (star_left.mp n).2.symm)
    exact (star_right n).elim
  exact (star_right m).elim

end
end FastLDMI.Crane
