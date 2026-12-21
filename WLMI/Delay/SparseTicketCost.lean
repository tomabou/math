import WLMI.Delay.SparseAmortize

/-! # A single paired pivot for every arc actually popped -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

abbrev RewindIn := Bits n l × Stack r n × State J
abbrev Pop := RewindIn J × Triple r n × Stack r n × State J

def moveOf (s : Pop J) : CommitIn J :=
  ((s.1.1,s.2.2.2),s.2.1,s.2.2.1.head?.map fun t => t.2.1)

def moveCode : Build K (moveOf J) 75 := by
  apply Build.limit
  · unfold moveOf
    apply pair
    · scalar
    · apply pair
      · scalar
      · apply mapO (g := fun _ (u : Triple r n) => u.2.1)
        · apply headCode; scalar
        · scalar
  · decide

variable (L T : ℕ) (M : Shapes)

def popCode : Cmd K (Pop J) (State J) :=
  ((moveCode J).meter.seq (commitCode J L T M)).program

def popRun (x : RewindIn J) (g : Triple r n) (s : Stack r n) (v : State J) :=
  (popCode J L T M).run (x,g,s,v)

def undoCode : Cmd K (RewindIn J) (State J) :=
  .unwind (.seq (.atom .snd) (.atom .fst)) (.seq (.atom .snd) (.atom .snd))
    (popCode J L T M)

variable {L T}

theorem pop_ok (hz : Kept L T p o z) (hl : 0 < L) (x : RewindIn J)
    (g : Triple r n) (st : Stack r n) :
    let v := pushArc T z g.1 g.2.1 g.2.2 (st.head?.map fun t => t.2.1)
    let out := popRun J L T M x g st (encode J L T o z x.1)
    out.1 = encode J L T o v x.1 ∧
      out.2 + 3 + reserve M h l v.1 ≤ perPivot M h l n r + reserve M h l z.1 := by
  obtain ⟨he,ht⟩ := ((moveCode J).meter.seq (commitCode J L T M)).spec
    (x,g,st,encode J L T o z x.1)
  dsimp only [moveOf] at he ht
  refine ⟨he.trans (commit_eq J hz hl x.1 ..),?_⟩
  have hh := pair_step M J.pos J.size h l z.1 g.1 g.2.1 g.2.2
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right ht 3) _)
    ((Nat.add_le_add_right (show 75+pivotCost M h l z.1+3 ≤ pivotCost M h l z.1 + 100
      by omega) _).trans hh)

theorem unwind_ok (hz : Kept L T p o z) (hl : 0 < L) (x : RewindIn J) (s : Stack r n) :
    let v := undo T s z
    let out := unwindRun (popRun J L T M x) s (encode J L T o z x.1)
    out.1 = encode J L T o v x.1 ∧ out.2 + reserve M h l v.1 ≤
      1+s.length*perPivot M h l n r+reserve M h l z.1 := by
  induction s generalizing z with
  | nil => simp [unwindRun,undo]
  | cons g s ih =>
    rcases g with ⟨i,j,e⟩
    have hx := pop_ok J M hz hl x (i,j,e) s
    obtain ⟨he,ht⟩ := ih (hz.after hl i j e (s.head?.map fun t => t.2.1))
    dsimp only [unwindRun,addCost,List.length_cons,Nat.succ_mul,undo]
    rw [hx.1]
    refine ⟨he,?_⟩
    have ht' := hx.2
    dsimp only at ht' ⊢
    rw [Nat.succ_mul]; omega

theorem undo_ok (hz : Kept L T p o z) (hl : 0 < L) (w : Bits n l) (s : Stack r n) :
    let v := undo T s z
    let out := (undoCode J L T M).run (w,s,encode J L T o z w)
    out.1 = encode J L T o v w ∧ out.2 + reserve M h l v.1 ≤
      8+s.length*perPivot M h l n r+reserve M h l z.1 := by
  have hx := unwind_ok J M hz hl (w,s,encode J L T o z w) s
  simp only [undoCode,Cmd.run,Atom.ticks,addCost]
  dsimp only [popRun] at hx
  refine ⟨hx.1,?_⟩
  have ht := hx.2
  rw [Nat.add_assoc (_+1)]
  exact (Nat.add_le_add_left ht 5).trans (by omega)

end WLMI.Sparse
end

/-! # The constant-size decision preceding each stack operation -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

abbrev Ask (r n : ℕ) := Fin r × Stack r n
abbrev Ticket (r n : ℕ) :=
  Option (Mode r n) ⊕ (Ask r n ⊕ ((Fin n × Ask r n) ⊕ Stack r n))

def startTicket (L : ℕ) (g : Info r n) : Ticket r n :=
  .inl ((first g.2.2.1 (fun i => g.1.1 i = none ∧ L ≤ g.2.2.1 i)).map
    (fun i => Option.some (i,[])))

def hitTicket (a : Names r n) (u : Ask r n) (e : Fin n) (j : Fin r) : Ticket r n :=
  let st := (u.1,j,e)::u.2
  match a.2 j with
  | none => .inr (.inr (.inr st))
  | Option.some f => .inl (Option.some (Option.some ((locate a.1 f).getD u.1,st)))

def testTicket (a : Names r n) (u : Ask r n) (e : Fin n) : Option (Fin r) → Ticket r n
  | none => .inr (.inr (.inl (e,u)))
  | Option.some j => hitTicket a u e j

def ticket (L : ℕ) (g : Info r n)
    (A : Fin r → Option (Fin n)) (B : Fin n → Option (Fin r)) : Mode r n → Ticket r n
  | none => startTicket L g
  | Option.some u => match A u.1 with
    | none => .inr (.inl u)
    | Option.some e => testTicket g.1 u e (B e)

def ideal (L : ℕ) (p q : Wt n) (z : Thin K r n) :=
  ticket L z.2.1 (chooseL L z.pair z.X p z.C) (chooseR L z.pair z.Y q z.V)

def decideMove (L : ℕ) (p q : Wt n) (v : State J) :=
  ticket L v.1.2.1 (selectL J p v) (selectR J q v)

def risk (r n : ℕ) := r*(2*n-1)+n*(2*r-1)

theorem decide_ok (hz : Kept L T p o z)
    (hg : Layer.Good z.pair z.X z.Y z.U z.V z.C p q T) (u : Mode r n) :
    Likely (fun w : Bits n l =>
      decideMove J L p q (encode J L T o z w) u = ideal L p q z u) (risk r n) := by
  have ha := Likely.all (fun i => left_ok J hz hg i)
  have hb := Likely.all (fun e => right_ok J hz hg e)
  rw [Fintype.card_fin] at ha hb
  apply (ha.and hb).map
  rintro w ⟨hl,hr⟩
  unfold decideMove
  rw [funext hl,funext hr]; rfl

def piv : Ticket r n → ℕ
  | .inr (.inr (.inr s)) => s.length
  | _ => 0

def fail : Ticket r n → ℕ
  | .inr (.inl _) => 1
  | _ => 0

abbrev Cursor (K : Type) (r n : ℕ) := Thin K r n × ℕ × Mode r n
abbrev Exit (K : Type) (r n : ℕ) := Cursor K r n ⊕ Thin K r n

def carry (T : ℕ) (z : Thin K r n) (d : ℕ) : Ticket r n → Exit K r n
  | .inl none => .inr z
  | .inl (Option.some u) => .inl (z,d,u)
  | .inr (.inl u) => .inl (lowered z u.1 d,d+1,resumeAt u.2)
  | .inr (.inr (.inl (e,u))) => .inl (killed z e d,d+1,Option.some u)
  | .inr (.inr (.inr s)) => .inl (undo T s z,d,none)

def project : Exit K r n → Outcome K r n
  | .inl (z,d,u) => .inl (z.frame,d,u)
  | .inr z => .inr z.frame

variable {u : Mode r n}

theorem carry_ok (hz : Kept L T p o z) (hl : 0 < L) (hv : Valid D F z.pair)
    (u : Mode r n) (d : ℕ) :
    project (carry T z d (ideal L p q z u)) = Layer.advance L T p q (z.frame,d,u) ∧
    piv (ideal L p q z u) = inserted (z.frame,d,u) L p q := by
  cases u with
  | none =>
    have he : ideal L p q z none = Sum.inl
        ((Layer.root L z.pair z.U).map (fun i => Option.some (i,[]))) := rfl
    rw [he]
    simp only [piv,inserted,Layer.advance]
    change project _ = (match Layer.root L z.pair z.U with
      | none => Sum.inr z.frame
      | Option.some i => .inl (z.frame,d,Option.some (i,[]))) ∧ _
    cases Layer.root L z.pair z.U <;> exact ⟨rfl,trivial⟩
  | some u =>
    rcases u with ⟨i,st⟩
    simp only [ideal,ticket,Layer.advance,visit,inserted,Thin.frame]
    cases ha : chooseL L z.pair z.X p z.C i with
    | none =>
      simp only [carry,project,piv,lowered,Thin.frame]
      refine ⟨?_,trivial⟩
      change Sum.inl ((z.pair,(z.X,z.Y),update z.U i d,lower z.names z.V i d,z.C),
        d+1,resumeAt st) = _
      rw [lower_eq hv]
    | some e =>
      dsimp only
      cases hb : chooseR L z.pair z.Y q z.V e with
      | none => exact ⟨rfl,rfl⟩
      | some j =>
        simp only [testTicket,hitTicket]
        have aux (b : Option (Fin n)) : b = none ∨ ∃ f, b = Option.some f := by
          cases b <;> simp
        rcases aux (z.2.1.1.2 j) with hc|⟨f,hc⟩
        · simp only [Thin.pair,Thin.names,hc,carry,project,piv,ite_true,List.length_cons]
          exact ⟨congrArg (fun y => Sum.inl (y,d,none)) (hz.undo_ok hl ((i,j,e)::st)).2,trivial⟩
        · simp [carry,project,piv,hc,Thin.frame,Thin.pair,Thin.names]

end WLMI.Sparse
end

/-! # Only a failing live row pays for the more expensive row erasure -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
open Finset
variable {u : Mode r n} {g : Ticket r n}

def Fits (L : ℕ) (a : Height r) (d : ℕ) : Ticket r n → Prop
  | .inr (.inl u) => d < L ∧ L ≤ a u.1
  | .inr (.inr (.inl _)) => d < L
  | _ => True

omit [DecidableEq K] in
theorem fits (hr : Running D F p q L T (z.frame,d,u)) :
    Fits L z.U d (ideal L p q z u) := by
  cases u with
  | none => trivial
  | some u =>
    rcases u with ⟨i,st⟩
    have hv := hr.ready
    dsimp only [Layer.Ready,Thin.frame] at hv
    have ha := hv.1.height hr.good hv.2
    have hb := hr.room
    dsimp only [Thin.frame,live] at ha hb
    have hd : d < L := by omega
    simp only [ideal,ticket]
    cases chooseL L z.pair z.X p z.C i with
    | none => exact ⟨hd,hv.2⟩
    | some e =>
      dsimp only
      cases chooseR L z.pair z.Y q z.V e with
      | none => exact hd
      | some j =>
        simp only [testTicket,hitTicket]
        cases z.2.1.1.2 j <;> trivial

theorem alive_set (L : ℕ) (a : Height r) (i : Fin r) (T : ℕ) :
    alive L (update a i T) ≤ alive L a + 1 := by
  apply le_trans _ (card_insert_le i (univ.filter fun j => L ≤ a j))
  apply card_le_card
  intro j hj
  by_cases he : j = i
  · exact mem_insert.mpr (.inl he)
  · exact mem_insert.mpr (.inr (by simpa [he] using hj))

theorem undo_alive (L T : ℕ) (z : Thin K r n) (s : Stack r n) :
    alive L (undo T s z).U ≤ alive L z.U + s.length := by
  induction s generalizing z with
  | nil => exact le_rfl
  | cons u s ih =>
    rcases u with ⟨i,j,e⟩
    rw [undo,List.length_cons]
    refine (ih _).trans ?_
    change alive L (update z.U i T) + _ ≤ _
    have := alive_set L z.U i T; omega

def current : Exit K r n → Thin K r n
  | .inl c => c.1
  | .inr z => z

theorem carry_kept (hz : Kept L T p o z) (hl : 0 < L) (hg : Fits L z.U d g) :
    Kept L T p o (current (carry T z d g)) ∧
    alive L (current (carry T z d g)).U + fail g ≤ alive L z.U + piv g := by
  rcases g with ((_ | u) | (u | (v | s)))
  · exact ⟨hz,le_rfl⟩
  · exact ⟨hz,le_rfl⟩
  · exact ⟨hz.lowered_ok hg.1 _,le_of_eq (retire hg.2 hg.1)⟩
  · exact ⟨hz.kill hg _,le_rfl⟩
  · exact ⟨(hz.undo_ok hl _).1,undo_alive ..⟩

end WLMI.Sparse
end

/-! # Costed control decisions -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

def startCode (L : ℕ) : Build K (@startTicket r n L) (100+400*r) := by
  apply Build.limit
  · unfold startTicket
    apply left
    apply mapO (g := fun _ (i : Fin r) => Option.some (i,([] : Stack r n)))
    · apply firstCode _ (proj₁ (proj₂ (atom .snd)))
      apply both
      · scalar
      · apply natLE (natural L); scalar
    · exact Build.some (pair (atom .snd) (atom .emptyList))
  · norm_num; ring_nf; omega

abbrev HitIn (r n : ℕ) := Names r n × Ask r n × Fin n × Fin r

def hitCode : Build K (fun z : HitIn r n =>
    hitTicket z.1 z.2.1 z.2.2.1 z.2.2.2) (500+400*r) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : HitIn r n => z.1.2 z.2.2.2)
      (f := fun z => (Sum.inr (.inr (.inr ((z.2.1.1,z.2.2.2,z.2.2.1)::z.2.1.2))) : Ticket r n))
      (g := fun z f => (Sum.inl (Option.some (Option.some ((locate z.1.1 f).getD z.2.1.1,
        (z.2.1.1,z.2.2.2,z.2.2.1)::z.2.1.2))) : Ticket r n)) _ _ _).equal _
    rotate_left 3
    · scalar
    · apply right; apply right; apply right; apply Build.push <;> scalar
    · apply left; apply Build.some; apply Build.some; apply pair
      · apply getD
        · apply locateCode <;> scalar
        · scalar
      · apply Build.push <;> scalar
    · intro z; unfold hitTicket; cases z.1.2 z.2.2.2 <;> rfl
  · omega

abbrev TryIn := Wt n × State J × Ask r n × Fin n

def tryCode : Build K (fun z : TryIn J =>
    testTicket z.2.1.1.2.1.1 z.2.2.1 z.2.2.2 (selectR J z.1 z.2.1 z.2.2.2))
    (1100+400*r+entryFee h l*r) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : TryIn J => selectR J z.1 z.2.1 z.2.2.2)
      (f := fun z => (Sum.inr (.inr (.inl (z.2.2.2,z.2.2.1))) : Ticket r n))
      (g := fun z j => hitTicket z.2.1.1.2.1.1 z.2.2.1 z.2.2.2 j) _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := rightCode J) (f := fun z : TryIn J =>
        (z.1,z.2.1,z.2.2.2)); scalar
    · scalar
    · apply Build.seq (q := hitCode) (f := fun z : TryIn J × Fin r =>
        (z.1.2.1.1.2.1.1,z.1.2.2.1,z.1.2.2.2,z.2)); scalar
    · intro z; cases selectR J z.1 z.2.1 z.2.2.2 <;> rfl
  · omega

abbrev NodeIn := Wt n × Wt n × State J × Ask r n

def nodeCode (L : ℕ) : Build K (fun z : NodeIn J =>
    decideMove J L z.1 z.2.1 z.2.2.1 (Option.some z.2.2.2))
    (1700+400*r+2*entryFee h l*r) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : NodeIn J => selectL J z.1 z.2.2.1 z.2.2.2.1)
      (f := fun z => (Sum.inr (.inl z.2.2.2) : Ticket r n))
      (g := fun z e => testTicket z.2.2.1.1.2.1.1 z.2.2.2 e (selectR J z.2.1 z.2.2.1 e))
      _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := leftCode J) (f := fun z : NodeIn J =>
        (z.1,z.2.2.1,z.2.2.2.1)); scalar
    · scalar
    · apply Build.seq (q := tryCode J) (f := fun z : NodeIn J × Fin n =>
        (z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2)); scalar
    · intro z; simp only [decideMove,ticket]; cases selectL J z.1 z.2.2.1 z.2.2.2.1 <;> rfl
  · ring_nf; omega

abbrev Decision := Wt n × Wt n × State J × Mode r n

def decideCode (L : ℕ) : Build K (fun z : Decision J =>
    decideMove J L z.1 z.2.1 z.2.2.1 z.2.2.2)
    (3*editFee h l*r) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Decision J => z.2.2.2)
      (f := fun z => startTicket L z.2.2.1.1.2.1)
      (g := fun z t => decideMove J L z.1 z.2.1 z.2.2.1 (Option.some t)) _ _ _).equal _
    rotate_left 3
    · scalar
    · exact (atom .snd).proj₂.proj₁.proj₁.proj₂.proj₁.seq (startCode L)
    · apply Build.seq (q := nodeCode J L)
        (f := fun z : Decision J × Ask r n => (z.1.1,z.1.2.1,z.1.2.2.1,z.2)); scalar
    · intro z; cases z.2.2.2 <;> rfl
  · have ht := edit_le J.pos le_rfl h l
    rw [max_eq_right (by omega)]
    ring_nf at ht ⊢; omega

end WLMI.Sparse
end
