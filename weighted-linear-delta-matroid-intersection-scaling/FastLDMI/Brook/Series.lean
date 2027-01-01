import FastLDMI.Brook.Hide

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}


def series (n : ℕ) (δ : Finset V) (m : V → V) (A : Site V K) (o : TJ.Extended.Reply V K) :=
  (List.finRange n).filter fun i => kept δ m A o i.val

@[simp] theorem mem_series : i ∈ series n δ m A o ↔ kept δ m A o i.val := by
  simp only [series,List.mem_filter,List.mem_finRange,true_and]

theorem order (z : series n δ m A o = P ++ i :: R) :
    kept δ m A o i.val ∧ (∀ j ∈ P, j < i) ∧
    (∀ j : Fin n, j < i → kept δ m A o j.val → j ∈ P) := by
  have t : (series n δ m A o).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  rw [z] at t
  obtain ⟨l,u,v⟩ := List.pairwise_append.mp t
  refine ⟨mem_series.mp (by rw [z];simp),fun j y => v j y i (.head _),?_⟩
  intro j e b
  have y := (mem_series (i:=j)).mpr b
  rw [z,List.mem_append,List.mem_cons] at y
  exact y.resolve_right (by
    rintro (rfl|p)
    · exact lt_irrefl _ e
    exact e.not_ge ((List.pairwise_cons.mp u).1 j p).le)

theorem preceding (z : series n δ m A o = P ++ i :: R) (j : i' ∈ P) :
    kept δ m A o i'.val := mem_series.mp (by rw [z];exact List.mem_append_left _ j)

namespace Built
include w

theorem usable (z : series n δ m A o = P ++ i :: R) :
    ∃ g, blank δ g ∧ (∀ j ∈ P, g ⬝ᵥ F.arm j = 0) ∧ g ⬝ᵥ F.arm i ≠ 0 := by
  obtain ⟨x,b,d⟩ := w.hidden.survives i (Bool.eq_false_iff.mpr
    (fun y => kept_eq.mp (order z).1 (Or.inl y)))
  obtain ⟨g,y,t⟩ := w.revise b
  exact ⟨_,y,fun j v => (t j (preceding z v)).trans (d.1 _ ((order z).2.1 _ v)),
    by rw [t _ (order z).1];exact d.2⟩

theorem starts (b : blank δ g) (z : series n δ m A o = P ++ i :: R)
    (a : ∀ j ∈ P, g ⬝ᵥ F.arm j = 0) (t : g ⬝ᵥ F.arm i ≠ 0) : F.starts g i := by
  refine ⟨fun j y => ?_,t⟩
  by_cases n : Removed δ m A o j.val
  · exact w.vanishes b n
  exact a j ((order z).2.2 j y (kept_eq.mpr n))

theorem zeroes (b : blank δ g) (a : ∀ j ∈ series n δ m A o, g ⬝ᵥ F.arm j = 0) :
    F.silent g := by
  intro j
  by_cases n : Removed δ m A o j.val
  · exact w.vanishes b n
  exact a j (mem_series.mpr (kept_eq.mpr n))

end Built


end
end FastLDMI.Brook
