import WLMI.ThreadBits.SparsePotential

/-! # The actual transition preserves the dictionary and pending-stack potential -/
noncomputable section
namespace WLMI.ThreadBits.SparseChecks
open WLMI.History WLMI.Sparse WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c : ℕ}
    {J : Kit K r n h l} {A B : Mat K r n}

set_option maxRecDepth 1200
set_option maxHeartbeats 150000

section
variable {X U V Y Z : Type}

theorem takeL (a : Cmd K ((X × (U ⊕ V)) × U) Y)
    (b : Cmd K ((X × (U ⊕ V)) × V) Y) (x : X) (u : U) :
    ((Cmd.sum (.atom .snd) a b).run (x,.inl u)).1 = (a.run ((x,.inl u),u)).1 := by
  simp only [Cmd.run,addCost]

theorem takeR (a : Cmd K ((X × (U ⊕ V)) × U) Y)
    (b : Cmd K ((X × (U ⊕ V)) × V) Y) (x : X) (v : V) :
    ((Cmd.sum (.atom .snd) a b).run (x,.inr v)).1 = (b.run ((x,.inr v),v)).1 := by
  simp only [Cmd.run,addCost]

theorem pairLeft (a : Cmd K X U) (b : Cmd K U V) (c : Cmd K X Y) (x : X) :
    ((Cmd.seq (.pair (.seq a b) c) (.atom .left)).run x).1 =
      (Sum.inl (β:=Z) ((b.run (a.run x).1).1,(c.run x).1)) := by
  simp only [Cmd.run,addCost]

theorem sequential (a : Cmd K X U) (b : Cmd K U V) (x : X) :
    ((Cmd.seq a b).run x).1 = (b.run (a.run x).1).1 := by
  simp only [Cmd.run,addCost]
end

theorem resultDone (z : Sparse.State J) (v : ℕ) (hz : Reached A B z c) (hc : c ≤ b) :
    Result A B b (.inl (z,v,none) : Return J) := ⟨c,hz,hc⟩

theorem Reached.dispatch (d t : ℕ) (F : Shapes) (x : Arguments J)
    (hx : Reached A B x.1.2.1 c) (hc : c+load x.2 ≤ b) :
    Result A B b ((Sparse.dispatch J d t F).run x).1 := by
  generalize hy : ((Sparse.dispatch J d t F).run x).1 = y
  obtain ⟨⟨w,z,v⟩,g⟩ := x
  change Reached A B z c at hx
  change c+load g ≤ b at hc
  rcases g with (g | (u | (⟨e,u⟩ | s)))
  · let x : Arguments J × Option (Mode r n) := (((w,z,v),.inl g),g)
    have he := ((gotoCode J).spec x).1
    dsimp only [x] at he
    rw [Sparse.dispatch,takeL,he] at hy
    subst y
    cases g with
    | none => exact hx.mono hc
    | some y => exact ⟨c,hx,hc⟩
  · let x : After1 J × Ask r n := ((((w,z,v),.inr (.inl u)),.inl u),u)
    have he := ((missCode J).spec x).1
    dsimp only [x] at he
    rw [Sparse.dispatch,takeR,takeL,he] at hy
    subst y
    exact ⟨c,hx,hc⟩
  · let x : After2 J × Fin n × Ask r n :=
      (((((w,z,v),.inr (.inr (.inl (e,u)))),.inr (.inl (e,u))),.inl (e,u)),e,u)
    have he := ((skipCode J).spec x).1
    dsimp only [x] at he
    rw [Sparse.dispatch,takeR,takeR,takeL,he] at hy
    subst y
    exact ⟨c,hx,hc⟩
  · let x : After2 J × Stack r n :=
      (((((w,z,v),.inr (.inr (.inr s))),.inr (.inr s)),.inr s),s)
    have he := ((extract J).spec x).1
    have ha := ((saved J).spec x).1
    dsimp only [x] at he ha
    rw [Sparse.dispatch,takeR,takeR,takeR,pairLeft,he,ha] at hy
    subst y
    have hu := Reached.undo (J:=J) (A:=A) (B:=B) (c:=c) d t F (w,s,z) hx
    exact resultDone (J:=J) (A:=A) (B:=B) (c:=c+s.length) (b:=b)
      ((Sparse.undoCode J d t F).run (w,s,z)).1 v hu hc

theorem Sound.preserve (hs : Sound C J) (L : Laws C) (hm : Mirror C J)
    (d t : ℕ) (F : Shapes) (x : StepIn J)
    (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : Good A B c x.2) (hc : c+1 ≤ b) :
    C.safe (Pending.historyFee C F r a b) (tree (Sparse.stepCode J d t F))
      ((domainOf (Twin.Proofs.WLMI.Sparse.stepCode C.link J J hm d t F)).repr x) ∧
    Result A B (c+1) ((Sparse.stepCode J d t F).run x).1 := by
  obtain ⟨i,hi,hh⟩ := hx
  let g := decideMove J d x.1.1 x.1.2.1 x.2.1 x.2.2.2
  have hg : load g ≤ depth x.2.2.2 + 1 :=
    ticket_le d _ (selectL J x.1.1 x.2.1) (selectR J x.1.2.1 x.2.1) x.2.2.2
  have hv : i+load g ≤ c+1 := by omega
  refine ⟨hs.step L hm d t F x ha hb hi ((Nat.add_le_add_left (piv_le g) i).trans (hv.trans hc)),?_⟩
  rw [Sparse.stepCode,sequential,((Sparse.askCode J d).spec x).1]
  exact Reached.dispatch (J:=J) d t F ((x.1.2.2,x.2.1,x.2.2.1),g) hi hv

end WLMI.ThreadBits.SparseChecks
end
