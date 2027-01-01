import FastLDMI.Global.Signal.Child

/-! # Testing a selected local coordinate under the physical source -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V G K : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Field K]
    {k i j : V} {s : Slots V} {B : Matrix V V K} {f x y : V → K}
    {u : Record V K} {m : Heavy.Machine V K} {D : Finset V} {q : V → ℤ} {a : ℤ}
    {g : V → G} {h : Heads g} {R : Table.Tables g K} {w : Shelf h K}
    {T : Table V K} {W : Finset V → Prop} {A : Arms.Allowed g} {l : ℤ}
    {p : Arms.Point k K}


def Tracks (u : Record V K) (s : Slots V) (B : Matrix V V K) (f : V → K)
    (d : Finset V) (j : V) :=
  s.Allowed d ∧ ∃ x, s.Success B f d x ∧ x ⬝ᵥ u.vector j ≠ 0 ∧
    ∀ i ∈ u.indices, i ≠ j → x ⬝ᵥ u.vector i = 0

theorem Tracks.purify {γ : ℕ} {h : V} (t : Tracks u s B f D i)
    (e : Heavy.Issued k s B f h q a u m γ) (z : s.Total B f) (n : i ≠ k) :
    Heavy.Witness s B f q u m i D := by
  obtain ⟨legal,x,w,y,r⟩ := t
  let b (j : V) := if q j = m.price i then x j else 0
  have eq (j) (jv : j ∈ u.indices) : b ⬝ᵥ u.vector j = x ⬝ᵥ u.vector j := by
    have g : b ⬝ᵥ u.vector j = if m.price j = m.price i then x ⬝ᵥ u.vector j else 0 := by
      unfold dotProduct
      split
      · rename_i w
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases k : u.vector j l = 0
        · simp [k]
        simp [b,e.pure j (fun h => e.spare (h ▸ jv)) l k,w]
      rename_i w
      apply Finset.sum_eq_zero
      intro l _
      by_cases k : u.vector j l = 0
      · simp [k]
      simp [b,e.pure j (fun h => e.spare (h ▸ jv)) l k,w]
    rw [g]; split
    · rfl
    exact (r j jv (by rintro rfl;contradiction)).symm
  have z' := z.spans (b-x) (by
    intro d vd u'
    obtain ⟨j,jv,m⟩ := e.covers d vd _ u'
    exact m (by rw [sub_dotProduct,eq j jv,sub_self]))
  obtain ⟨c,h⟩ := z'
  refine ⟨legal,b,?_,?_,?_,?_⟩
  · simpa [← h] using Slots.shift w c
  · rintro ⟨j,jv,p,v⟩
    exact v ((eq j jv).trans (r j jv (fun q => (lt_irrefl _) (q ▸ p))))
  · rwa [eq i (by rw [e.covers_all];exact mem_erase.mpr ⟨n,mem_univ _⟩)]
  exact fun j p => of_not_not (fun q => p (if_neg q))

end
end FastLDMI.Global.Signal
