import NR53.ArmOutput

/-! Costs for preparing the entrance arrays and writing the batch. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}

theorem fixed_dropTag : Fixed F dropTag := by
  have v := Fixed.var (F := F) (X := Arms)
  exact Fixed.by_test (v.fst.eq v.snd.fst)
    ((v.snd.snd.fst.snd.get (.num 0)).inc (.num 1)) (.num 0)

theorem paid_orient (v : I → Ends) (h : Budget T)
    (le : ∀ i, (((v i).2.2.1.1 + (v i).2.2.2.1 : ℕ) : ℝ) ≤ T i) :
    Paid F v (fun i => orient (v i)) T := by
  have a := Paid.input (F := F) (a := v) (T := T)
  have z := (Fixed.num 0).paid (F := F) v h
  have b := Tape.fixed_nil.paid (F := F) v h
  have p := (b.pair (a.snd.snd.fst.pair z)).seq (Tape.paid_glue _ h fun i => by
    simp only [Tape.glueSize,Tape.nil,Nat.sub_zero,zero_add]
    exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (le i))
  have q := (b.pair (a.snd.snd.snd.pair z)).seq (Tape.paid_glue _ h fun i => by
    simp only [Tape.glueSize,Tape.nil,Nat.sub_zero,zero_add]
    exact (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans (le i))
  have r := (p.pair (a.snd.snd.snd.pair z)).seq (Tape.paid_glue _ h fun i => by
    simpa only [Tape.glueSize,Tape.glue,Tape.nil,Nat.sub_zero,zero_add] using le i)
  exact a.fst.pair (a.snd.fst.pair (p.pair (q.pair r)))

theorem paid_distribute (a : I → ArmIndex) (w : I → Shelves) (x y : I → ℕ) (q : I → Arms)
    (h : Budget T) (u : Budget U) (high : ∀ i, ((q i).2.2.1.1:ℝ) ≤ T i)
    (size : ∀ i, ((q i).2.2.2.2.1:ℝ) ≤ U i)
    (vol : ∀ i, ((q i).2.2.2.2.1:ℝ)*U i ≤ T i)
    (le : ∀ i, ((((w i).2.2 (x i)).2.1+((w i).2.2 (y i)).2.1 : ℕ):ℝ) ≤ U i) :
    Paid F (fun i => (a i,w i,x i,y i,q i))
      (fun i => distribute (a i) (w i) (x i) (y i) (q i)) T := by
  have r := Paid.input (F := F) (T := T) (a := fun i => (a i,w i,x i,y i,q i))
  have s := r.snd.fst
  have b := s.snd.snd
  have z := r.snd.snd.snd.snd
  have j := z.thenFixed fixed_dropTag h
  have d := z.snd.snd.fst.seq (Tape.paid_mark id Fixed.var _ h high)
  have p := (b.pair r.snd.snd.fst).thenFixed (Fixed.left.get Fixed.right) h
  have l := (b.pair r.snd.snd.snd.fst).thenFixed (Fixed.left.get Fixed.right) h
  have v := p.pair (l.pair (d.pair (r.fst.snd.snd.fst.pair b)))
  have g := (r.fst.pair (j.pair z.snd.snd.snd.snd)).seq (paid_arrange _ _ _ h u size vol)
  exact (v.pair (s.pair (g.pair j))).seq (paid_give
    (fun i => switchOn (a i) (w i) (x i) (y i) (q i).2.2.1) w
    (fun i => arrange (a i) (dropTag (q i)) (q i).2.2.2.2) _ h u vol le)

end NR53.Ordinary.HI
