import NR15.Tier.Weighted
import NR53.ProfileProgram

/-! Payment for profiles on arbitrary signed column priorities. The
machine sees the actual arrays, with no presorted permutation input. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Profile
open NR53 NR53.Elim
variable {F : Type} [Field F] [DecidableEq F]
  {I : Type*} {ε : ℝ} {n w : I → ℕ}

theorem indexed_paid (slack : 0 < ε) (hn : ∀ i, 0 < n i) (hw : ∀ i, 0 < w i)
    (X : I → Grid F) (v : I → Mem ℤ) :
    Paid F (fun i => (((n i,w i),X i),v i))
      (fun i => indexed (n i) (w i) (X i) (v i))
      (fun i => time ε (n i) (w i)) := by
  let s := (9:ℝ)/4 + ε
  have hs : 2 < s := by unfold s; linarith
  have P := square_product F ε slack
  let a := fun i => (((n i,w i),X i),v i)
  let T := fun i => time ε (n i) (w i)
  let r := fun i => min (n i) (w i)
  have l (i : I) : (r i:ℝ) ≤ T i := (bounds slack (hn i) (hw i)).1
  have b : Budget T := (Budget.of_nat (fun i => lt_min (hn i) (hw i))).grow l
  have x := Paid.input (F := F) (a := a) (T := T)
  have k := Fixed.var (F := F) (X := NR53.Raw F × Mem ℤ)
  have width : Paid F a r T :=
    ((Fixed.by_test (k.fst.fst.snd.lt k.fst.fst.fst) k.fst.fst.snd k.fst.fst.fst).paid a b).congr
      (fun i => by
        change (if w i < n i then w i else n i) = min (n i) (w i)
        split <;> omega)
  let Y := fun i => if w i < n i then short (n i) (w i) (X i) else X i
  have tall : Paid F a Y T := by
    have flag := (k.fst.fst.snd.lt k.fst.fst.fst).paid a b
    apply Paid.congr (b := fun i => if decide (w i < n i)
      then short (n i) (w i) (X i) else X i)
    · apply Paid.choose b flag
      · let J := {i // decide (w i < n i) = true}
        let f : J → I := Subtype.val
        have le (j : J) : w (f j) ≤ n (f j) := (of_decide_eq_true j.property).le
        exact (x.fst.pull f).seq
          ((paid_short P hs (n ∘ f) (w ∘ f) (X ∘ f) (fun j => hw _) le).mono
            (fun j => by
              change wideTime s (w (f j)) (n (f j)) ≤ T (f j)
              simp [T,time,s,min_eq_right (le j),max_eq_left (le j)]))
      · exact x.fst.snd.pull Subtype.val
    · intro i
      simp [Y]
  have scale (i : I) : wideTime s (r i) (w i) ≤ T i :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right _ _)) (by positivity)
  have query := ((width.pair (x.fst.fst.snd.pair x.fst.fst.snd)).pair tall).pair x.snd
  have p : Paid F a (fun i => weighted (n i) (w i) (X i) (v i)) T :=
    (query.seq ((Priced.paid_profile P hs r w w Y v
      (fun i => lt_min (hn i) (hw i)) (fun _ => le_rfl) (fun _ => min_le_right _ _)).mono
      scale)).fst
  have slots := ((width.pair x.fst.fst.snd).pair p.fst).seq
    (paid_slots F r w (fun i => (weighted (n i) (w i) (X i) (v i)).1) b l)
  exact width.pair (p.pair slots)

end NR15.Tier.Profile
