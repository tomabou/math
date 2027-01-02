import NR53.LiveSlots

/-! P.1.2. Final form of the compression theorem. The labels, the
cost vector and the witness of equality are never inputs to the code. -/
set_option autoImplicit false
namespace NR53.Bundle
open Forest Phase
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : I → Bundle F} {s : ℝ}

abbrev Capsule (F : Type) := (ℕ × Grid F) × TreeData
def pack (x : Bundle F) : Capsule F :=
  ((x.compress.h,x.compress.2.1),repack x.compress.2.2)

def Certified (x : Bundle F) (L : Mat F x.r x.p) (w : Fin x.p → ℤ)
    (J : Selection x.p) (y : Capsule F) : Prop :=
  let A := asMat (x.r+y.1.1+y.1.1) (x.p+y.1.1) y.1.2
  let D := readTree (x.r+y.1.1+y.1.1) y.2
  Compact L w J A D ∧ Stamp L w J A D ∧ y.1.1 ≤ x.h ∧
    D.live.card = y.2.1 ∧ y.2.1+1 ≤ 12*x.r

omit [DecidableEq F] in
theorem package_small (x : Bundle F)
    {L : Mat F x.r x.p} {w : Fin x.p → ℤ} {J : Selection x.p}
    (pos : 0 < x.r) {k : ℕ} (A : Grid F) (t : TreeData)
    (q : k ≤ x.h)
    (c : Compact L w J (asMat (x.r+k+k) (x.p+k) A) (readTree (x.r+k+k) t))
    (d : Stamp L w J (asMat (x.r+k+k) (x.p+k) A) (readTree (x.r+k+k) t)) :
    x.Certified L w J ((k,A),repack t) := by
  have h := c.height pos
  have z := d.rows
  obtain ⟨f,l,e⟩ := repack_spec (x.r+k+k) t
  have m : (readTree (x.r+k+k) t).live.card = count t := l.card
  dsimp only [Certified]
  rw [e]
  have eq : ((readTree (x.r+k+k) t).select f).live = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => by
      have t := Prices.mem_live.mp (l.member i)
      exact Prices.mem_live.mpr t)
  refine ⟨c.select l,(c.select l).stamp d.small,q,?_,?_⟩
  · exact (congrArg Finset.card eq).trans (by rw [Finset.card_univ,Fintype.card_fin]; rfl)
  · change count t + 1 ≤ 12*x.r
    omega

theorem pack_spec (x : Bundle F)
    {L : Mat F x.r x.p} {w : Fin x.p → ℤ} {J : Selection x.p}
    (pos : 0 < x.r) (a : Sheet L w J x.a x.d) : x.Certified L w J x.pack := by
  obtain ⟨q,_,c,d⟩ := x.compress_spec a pos
  exact x.package_small pos x.compress.2.1 x.compress.2.2 q c d

theorem paid_pack (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (a : ∀ i, (x i).Prepared) :
    Paid F x (fun i => (x i).pack) (fun i => fullRate s (x i)) := by
  have u := paid_compress P hs a
  have q := square_rate hs a
  have b := q.budget
  have l : Budget (fun i => (logFactor (x i).m:ℝ)) := Budget.of_nat (fun _ => logFactor_pos _)
  have h : Budget (fun i => fullRate s (x i)) := b.mul l
  have len (i) : ((x i).compress.e:ℝ) ≤ fullRate s (x i) := by
    obtain ⟨pos,L,w,J,r⟩ := a i
    rw [((x i).compress_spec r pos).2.1]
    exact (q.line _ (show (x i).e ≤ (x i).cap by unfold e cap; omega)).trans
      (le_mul_of_one_le_right (b.nonneg i) (l i))
  exact (u.fst.snd.snd.pair u.snd.fst).pair (u.snd.snd.seq (paid_repack h len))

end NR53.Bundle
