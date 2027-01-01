import FastLDMI.Basin.Tone

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}


namespace Fit
include w

theorem price (y : Colors B univ Q) (i : Fin a) : Scoped A.zone Q (v i) := by
  obtain ⟨X,m,k⟩ := w.links.all i
  obtain ⟨_,f,_⟩ := w.links.grade y m (subset_univ _) (mem_univ _) k
  refine ⟨(w.links.supported w.march (Nat.zero_le _)).mono sdiff_subset,?_⟩
  exact fun _ _ m _ _ n => f.mono _ (mem_univ _) m _ (mem_univ _) n

theorem pure (y : Colors B univ Q) (i : Seat a) : Scoped A.zone Q (place p v i) := by
  rcases split i with ⟨i,rfl⟩|rfl|rfl
  · rw [place,at_seat];exact w.price y _
  · rw [place,at_hub];exact unit w.mem
  simp [place,Scoped,Supp,Mono]

theorem entry (y : Colors B univ Q) (g : Stop.ok l e) :
    Scoped A.zone Q (Stop.col F e) := by
  cases e with
  | inl i =>
    obtain ⟨_,x,z⟩ := Loom.grade_exists (w.toGrown.mono Q y i) (w.book.inside i)
      (subset_union_right.trans w.plan.sub)
    exact ⟨z,x.mono⟩
  | inr i => exact unit (w.plan.key i ((w.fielding.mem i).mp g).1)

theorem main (i : Seat a) :
    (close a B A (flat N) p).1 i = A.normal ⬝ᵥ place p v i := by
  rcases split i with ⟨i,rfl⟩|rfl|rfl
  · obtain ⟨_,j,t⟩ := w.links.all i
    obtain ⟨_,_,k⟩ := List.append_of_mem j
    simp only [close,base,at_seat,place]
    exact w.grid.line _ _ _ k _ t
  · simp only [close,base,at_hub,place,tip]
  simp [close,base,place]

def index (a : ℕ) (p : V) (U : List (TF.Entry V K)) :=
  lift (fun j => (cells a p U j).pivot) p p

omit w [DecidableEq K] in
theorem tip_entry (i : Seat a)
    (h : (tip B f (cells a p (flat N)) x).row i ≠ 0) :
    B (index a p (flat N) i) ⬝ᵥ x ≠ 0 := by
  rcases split i with ⟨i,rfl⟩|rfl|rfl
  · simp only [tip,at_seat,body] at h
    split at h
    · simpa only [index,at_seat] using h
    contradiction
  · simp [tip] at h
  simp [tip] at h

theorem contact (i j : Seat a) (u : (close a B A (flat N) p).2 i j ≠ 0) :
    B (index a A.pivot (flat N) j) ⬝ᵥ place p v i ≠ 0 := by
  rcases split i with ⟨i,rfl⟩|rfl|rfl
  · rcases split j with ⟨j,rfl⟩|rfl|rfl
    · simp only [close,base,at_seat] at u
      simp only [index,place,at_seat]
      exact (table_row w.grid w.march (w.links.table _) u).2
    · simp [close,base] at u
    simp [close,base] at u
  · rw [place,at_hub]
    simp only [close,base,at_hub] at u
    exact tip_entry _ u
  simp [close,base] at u

end Fit


end
end FastLDMI.Basin
