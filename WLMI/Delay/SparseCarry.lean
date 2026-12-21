import WLMI.Delay.SparseTicketCost

/-! # Dispatch on the decision, executing only the selected subroutine -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

abbrev Job := State J × ℕ × Mode r n
abbrev Return := Job J ⊕ State J
abbrev Arguments := (Bits n l × State J × ℕ) × Ticket r n
abbrev After1 := Arguments J × (Ask r n ⊕ ((Fin n × Ask r n) ⊕ Stack r n))
abbrev After2 := After1 J × ((Fin n × Ask r n) ⊕ Stack r n)

def output (L T : ℕ) (o : Maps r n) (w : Bits n l) : Exit K r n → Return J
  | .inl (z,d,u) => .inl (encode J L T o z w,d,u)
  | .inr z => .inr (encode J L T o z w)

def gotoCode : Build K (fun z : Arguments J × Option (Mode r n) =>
    match z.2 with
    | none => (Sum.inr z.1.1.2.1 : Return J)
    | Option.some u => Sum.inl (z.1.1.2.1,z.1.1.2.2,u)) 100 := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Arguments J × Option (Mode r n) => z.2)
      (f := fun z => (Sum.inr z.1.1.2.1 : Return J))
      (g := fun z u => (Sum.inl (z.1.1.2.1,z.1.1.2.2,u) : Return J)) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · scalar
    · intro z; cases z.2 <;> rfl
  · decide

def missCode : Build K (fun z : After1 J × Ask r n =>
    (Sum.inl (removeI J z.1.1.1.2.1 z.2.1 z.1.1.1.2.2,
      z.1.1.1.2.2+1,resumeAt z.2.2) : Return J)) (200+editFee h l*n) := by
  apply Build.limit
  · apply left
    apply pair
    · apply Build.seq (q := removeICode J)
        (f := fun z : After1 J × Ask r n => (z.1.1.1.2.1,z.2.1,z.1.1.1.2.2)); scalar
    · apply pair
      · apply nadd _ (atom .oneNat) <;> scalar
      · exact (atom .snd).proj₂.seq resumeCode
  · omega

def skipCode : Build K (fun z : After2 J × Fin n × Ask r n =>
    (Sum.inl (removeE J z.1.1.1.1.2.1 z.2.1 z.1.1.1.1.2.2,
      z.1.1.1.1.2.2+1,Option.some z.2.2) : Return J)) (200+editFee h l*r) := by
  apply Build.limit
  · apply left
    apply pair
    · apply Build.seq (q := removeECode J)
        (f := fun z : After2 J × Fin n × Ask r n => (z.1.1.1.1.2.1,z.2.1,z.1.1.1.1.2.2))
      scalar
    · apply pair
      · apply nadd _ (atom .oneNat) <;> scalar
      · scalar
  · omega

def extract : Build K (fun z : After2 J × Stack r n =>
    (z.1.1.1.1.1,z.2,z.1.1.1.1.2.1)) 50 := by apply Build.limit; scalar; decide

def saved : Build K (fun z : After2 J × Stack r n => (z.1.1.1.1.2.2,(none : Mode r n)))
    50 := by apply Build.limit; scalar; decide

def dispatch (L T : ℕ) (M : Shapes) : Cmd K (Arguments J) (Return J) :=
  .sum (.atom .snd) (gotoCode J).program
    (.sum (.atom .snd) (missCode J).program
      (.sum (.atom .snd) (skipCode J).program
        (.seq (.pair (.seq (extract J).program (undoCode J L T M)) (saved J).program)
          (.atom .left))))

variable {g : Ticket r n}

theorem dispatch_ok (M : Shapes) (hz : Kept L T p o z) (hl : 0 < L)
    (hg : Fits L z.U d g) (w : Bits n l) :
    let v := carry T z d g
    let out := (dispatch J L T M).run ((w,encode J L T o z w,d),g)
    out.1 = output J L T o w v ∧ out.2 + reserve M h l (current v).1 ≤
      300+editFee h l*r+fail g*(editFee h l*n)+piv g*perPivot M h l n r+
        reserve M h l z.1 := by
  rcases g with (g | (u | (⟨e,u⟩ | s)))
  · let x : Arguments J × Option (Mode r n) :=
      (((w,encode J L T o z w,d),.inl g),g)
    obtain ⟨he,ht⟩ := (gotoCode J).spec x
    dsimp only [x] at he ht
    simp only [dispatch,Cmd.run,Atom.ticks,addCost,he,piv,fail,zero_mul]
    cases g <;> dsimp only [carry,output,current] <;> exact ⟨rfl,by omega⟩
  · let x : After1 J × Ask r n :=
      ((((w,encode J L T o z w,d),.inr (.inl u)),.inl u),u)
    obtain ⟨he,ht⟩ := (missCode J).spec x
    simp only [dispatch,Cmd.run,Atom.ticks,addCost]
    refine ⟨he.trans ?_,?_⟩
    · dsimp only [x,output,carry]
      rw [removeI_eq J hz hg.1]
    · dsimp only [x] at ht
      dsimp only [carry,current,lowered,fail,piv]
      rw [one_mul,zero_mul]; omega
  · let x : After2 J × Fin n × Ask r n :=
      (((((w,encode J L T o z w,d),.inr (.inr (.inl (e,u)))),.inr (.inl (e,u))),
        .inl (e,u)),e,u)
    obtain ⟨he,ht⟩ := (skipCode J).spec x
    simp only [dispatch,Cmd.run,Atom.ticks,addCost]
    refine ⟨he.trans ?_,?_⟩
    · dsimp only [x,output,carry]
      rw [removeE_eq J hz hg]
    · dsimp only [x] at ht
      dsimp only [carry,current,killed,fail,piv]
      rw [zero_mul,zero_mul]; omega
  · let x : After2 J × Stack r n :=
      (((((w,encode J L T o z w,d),.inr (.inr (.inr s))),.inr (.inr s)),.inr s),s)
    obtain ⟨he,ht⟩ := (extract J).spec x
    obtain ⟨ha,hb⟩ := (saved J).spec x
    dsimp only [x] at he ht ha hb
    simp only [dispatch,Cmd.run,Atom.ticks,addCost,he,ha,carry,output,current,piv,fail,zero_mul]
    obtain ⟨hx,hy⟩ := undo_ok J M hz hl w s
    rw [hx]
    exact ⟨rfl,by omega⟩

end WLMI.Sparse
