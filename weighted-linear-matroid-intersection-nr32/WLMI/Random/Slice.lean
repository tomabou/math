import WLMI.Distances.HalfRenew

/-! # Restricting a shared random tape without independence assumptions -/
noncomputable section
namespace WLMI.LV
open Model Model.Build
variable {K X Y : Type} [Field K] [DecidableEq K] {m n N l a : ℕ}

def slice (hn : n ≤ N) (w : Bits N l) : Bits n l :=
  fun i j => w i (Fin.castLE hn j)

def paired (n m l : ℕ) : Bits (n+m) l ≃ Bits n l × Bits m l where
  toFun := fun w => (slice (Nat.le_add_right n m) w,fun i j => w i (Fin.natAdd n j))
  invFun := fun z i => Half.join (z.1 i) (z.2 i)
  left_inv := by
    intro w; funext i j
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
    cases j <;> simp [slice]
    rfl
  right_inv := by
    intro z; apply Prod.ext
    · funext i j
      exact Half.joinL (z.1 i) (z.2 i) j
    · funext i j
      exact Half.joinR (z.1 i) (z.2 i) j

theorem mass_fst [Fintype X] [Fintype Y] {Z : Type} [Fintype Z] (e : Z ≃ X × Y)
    (P : X → Prop) : mass (fun z => P (e z).1) = mass P * Fintype.card Y := by
  classical
  let f : {z : Z // P (e z).1} ≃ {x // P x} × Y :=
    ⟨fun z => (⟨(e z.val).1,z.property⟩,(e z.val).2),
      fun w => ⟨e.symm (w.1.val,w.2),by simpa using w.1.property⟩,
      by intro z; simp,by intro w; simp⟩
  unfold mass
  rw [← Fintype.card_subtype,← Fintype.card_subtype,Fintype.card_congr f,Fintype.card_prod]

theorem Likely.slice {P : Bits n l → Prop} (h : Likely P a) (hn : n ≤ N) :
    Likely (fun w : Bits N l => P (LV.slice hn w)) a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold Likely
  change 2^l * mass (fun z => ¬P ((paired n m l) z).1) ≤ _
  rw [mass_fst (paired n m l) (fun x => ¬P x),Fintype.card_congr (paired n m l),
    Fintype.card_prod,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

def sliceCode (hn : n ≤ N) (hN : 0 < N) :
    Build K (@slice n N l hn) (1+l*(10+n*40)) := by
  apply Build.limit
  · unfold slice
    apply table; apply table; apply Build.read
    · scalar
    · exact (atom .snd).seq (Sketch.castCode hn hN)
  · ring_nf; omega

end WLMI.LV
