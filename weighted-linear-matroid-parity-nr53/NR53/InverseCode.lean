import NR53.Slots
import NR53.FastElimination

/-! P.2, inversion and the singularity test without any assumption on
leading minors. -/
set_option autoImplicit false
namespace NR53.Elim
section
open Finset Matrix
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {X : Grid F} {A : Table F}

def reordered (n : ℕ) (A : Table F) : Grid F :=
  let b := back n n A.1
  rectangle n n (fun i j => A.2 (b i) (n+j))

def invert (n : ℕ) (X : Grid F) : Bool × Grid F :=
  let B := rowOps n n X
  (decide (tally n B.1 n = n),reordered n B)

omit [DecidableEq F] in
theorem Reduced.onto (a : Reduced n n A) (full : (live n n A).card = n) (j : Fin n) :
    ∃ k : Fin n, A.1 k.val = j.val := by
  have h : live n n A = univ := eq_univ_of_card _ (by simpa using full)
  have b (i : Fin n) : A.1 i.val < n := (live_iff _).mp (by rw [h]; exact mem_univ _)
  let f : Fin n → Fin n := fun i => ⟨A.1 i.val,b i⟩
  have inj : Function.Injective f := fun i k e =>
    Fin.ext (a.inj i.isLt k.isLt (b i) (congrArg Fin.val e))
  obtain ⟨k,e⟩ := Finite.surjective_of_injective inj j
  exact ⟨k,congrArg Fin.val e⟩

omit [DecidableEq F] in
theorem Reduced.reorder (a : Reduced n n A) (full : (live n n A).card = n)
    (h : transform n n A * block n n X = block n n A.2) :
    block n n (reordered n A) * block n n X = 1 := by
  ext i j
  obtain ⟨k,hk⟩ := a.onto full i
  obtain ⟨l,hl⟩ := a.onto full j
  have g : A.1 k.val < n := hk.symm ▸ i.isLt
  have b : back n n A.1 i.val = k.val := hk ▸ a.back_hit k.isLt g
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) F => M k j) h
  change (transform n n A * block n n X) k j = A.2 k.val j.val at e
  have p : A.2 k.val j.val = if i = j then 1 else 0 := by
    rw [← hl,a.pivot _ l.isLt (by rw [hl]; exact j.isLt) _ k.isLt]
    have eq : k.val = l.val ↔ i = j := by
      constructor
      · intro u
        exact Fin.ext (hk.symm.trans ((congrArg A.1 u).trans hl))
      · intro u
        exact a.inj k.isLt l.isLt g (hk.trans ((congrArg Fin.val u).trans hl.symm))
    simp only [eq]
  rw [Matrix.one_apply]
  apply Eq.trans _ (e.trans p)
  simp only [Matrix.mul_apply,block,transform,Matrix.of_apply,reordered,
    rectangle_in _ i.isLt (Fin.isLt _),b]

theorem invert_spec (n : ℕ) (X : Grid F) :
    let y := invert n X
    (y.1 = true ↔ IsUnit (block n n X)) ∧
      (y.1 = true → block n n y.2 = (block n n X)⁻¹) := by
  let A := rowOps n n X
  obtain ⟨red,_,ht,_,rank⟩ := rowOps_spec n n X
  have e : (invert n X).1 = true ↔ (live n n A).card = n := by
    simp [invert,tally_eq,A]
  have inv (h : (invert n X).1 = true) := red.reorder (e.mp h) ht
  constructor
  · constructor
    · intro h
      have eq := congrArg Matrix.det (inv h)
      rw [Matrix.det_mul,Matrix.det_one] at eq
      apply (Matrix.isUnit_iff_isUnit_det _).mpr
      exact isUnit_of_mul_isUnit_right (show IsUnit _ by rw [eq]; exact isUnit_one)
    · intro h
      exact e.mpr (rank.symm.trans ((Matrix.rank_of_isUnit _ h).trans (Fintype.card_fin n)))
  · exact fun h => (Matrix.inv_eq_left_inv (inv h)).symm

end

/-! P.2. No free rank test, permutation, identity or inverse. -/
section
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

abbrev Raw (F : Type) := (ℕ × ℕ) × Grid F

theorem paid_ops (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (n w : I → ℕ) (X : I → Grid F) (hn : ∀ i, 0 < n i) :
    Paid F (fun i => ((n i,w i),X i))
      (fun i => rowOps (n i) (w i) (X i))
      (fun i => wideTime s (n i) (w i+n i)) := by
  let a := fun i => ((n i,w i),X i)
  let t := fun i => w i+n i
  have u : ∀ i, n i ≤ t i := fun i => Nat.le_add_left _ _
  have h := wide_budget hn u hs.le
  have b := Fixed.var (F := F) (X := Raw F)
  have r := b.fst.fst
  have m := b.fst.snd
  have tw := m.inc r
  have v := Fixed.var (F := F) (X := (Raw F × ℕ) × ℕ)
  have y := v.fst.fst
  have i := v.fst.snd
  have j := v.snd
  have c := y.fst.snd
  have cell := Fixed.by_test (j.lt c) ((y.snd.get i).get j)
    (Fixed.by_test (j.eq (c.inc i)) (.lit 1) (.lit 0))
  have copy := Fixed.payRect r tw cell a h (fun l => wide_box (hn l) (u l) hs.le)
  have dims := (r.pair (m.pair tw)).paid a h
  exact (dims.pair copy).seq (paid_eliminate P hs n w t
    (fun l => appendId (n l) (w l) (X l)) hn (fun _ => Nat.le_add_right _ _) u)

theorem paid_invert (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (n : I → ℕ) (X : I → Grid F) (hn : ∀ i, 0 < n i) :
    Paid F (fun i => (n i,X i)) (fun i => invert (n i) (X i))
      (fun i => (n i:ℝ)^s) := by
  let T := fun i => (n i:ℝ)^s
  have h : Budget T := (Budget.of_nat hn).pow (by linarith)
  have x := Paid.input (F := F) (a := fun i => (n i,X i)) (T := T)
  have u := (x.fst.pair x.fst).pair x.snd
  have a := (paid_ops P hs n n X hn).grow (U := T) 2 (by
    intro i
    unfold wideTime T
    rw [Nat.cast_add,← two_mul,Nat.cast_ofNat,← mul_assoc,mul_comm _ 2,mul_assoc,
      ← Real.rpow_add_one (by exact_mod_cast (hn i).ne' : (n i:ℝ) ≠ 0),sub_add_cancel])
  have b := u.seq a
  have q := (u.fst.pair b.fst).seq (paid_slots F n n _ h
    (fun i => (box_le (hn i) (hn i) le_rfl le_rfl (pow_cover (hn i) hs.le)).1))
  have ok := (q.fst.pair x.fst).thenFixed
    (Fixed.left.eq Fixed.right) h
  have v := Fixed.var (F := F) (X := ℕ × Mem ℕ × Grid F)
  have j := Fixed.var (F := F) (X := ((ℕ × Mem ℕ × Grid F) × ℕ) × ℕ)
  have y := j.fst.fst
  have cell := (y.snd.snd.get (y.snd.fst.get j.fst.snd)).get (y.fst.inc j.snd)
  have src := x.fst.pair (q.snd.pair b.snd)
  exact ok.pair (src.seq (Fixed.payRect v.fst v.fst cell _ h
    (fun i => box_le (hn i) (hn i) le_rfl le_rfl (pow_cover (hn i) hs.le))))

end

end NR53.Elim
