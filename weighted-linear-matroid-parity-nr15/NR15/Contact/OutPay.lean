import NR15.Contact.Address

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}

def toll (δ : ℝ) (h g : ℕ) (y : Branched.Sheet F) (π : Aux.Table F) :=
  Panel.fee δ h g (total (feed y,π))

structure Limits (y : Branched.Sheet F) (π : Aux.Table F) (h g : ℕ) : Prop where
  room : Room (feed y,π) h g
  cols : (header y).size ≤ total (feed y,π)
  pairs : (header y).pairs ≤ total (feed y,π)
  axes : (header y).rows ≤ total (feed y,π)
  width : y.2.1.1.2.2 ≤ total (feed y,π)
  aux : Aux.height π ≤ h*h
  rows : Contact.rows (sent y) ≤ h*h
  labels : size (sent y) ≤ total (feed y,π)

theorem paid_out (Y : I → Branched.Sheet F) (P : I → Aux.Table F)
    (H G : I → ℕ) (d : 0 < δ) (q : ∀ i, Limits (Y i) (P i) (H i) (G i)) :
    Paid F (fun i => (Y i,P i)) (fun i => (out (Y i) (P i),pos (sent (Y i))))
      (fun i => toll δ (H i) (G i) (Y i) (P i)) := by
  let T₀ := fun i => toll δ (H i) (G i) (Y i) (P i)
  have b (i) {k : ℕ} (e : k ≤ total (feed (Y i),P i)) : (k:ℝ) ≤ T₀ i :=
    (Nat.cast_le.mpr e).trans ((q i).room.length d)
  have w : Restart.Room (fun i => header (Y i)) T₀ :=
    ⟨fun i => (q i).room.floor d,fun i => b i (q i).cols,fun i => b i (q i).pairs,
      fun i => b i (q i).axes⟩
  have m i := b i (q i).width
  have k := Paid.input (F:=F) (a:=fun i => (Y i,P i)) (T:=T₀)
  have u := k.fst.seq (paid_handles Y w m
    (fun i => b i (show (feed (Y i)).1.1 ≤ _ from Nat.le_add_right _ _)))
  have v := (k.fst.seq (paid_feed Y w m)).pair k.snd
  exact ((v.pair u.fst).seq (paid_move _ _ H G d (fun i => (q i).room)
    fun i => ⟨(q i).aux,(q i).rows,(q i).labels⟩)).pair u.snd


end NR15.Contact
