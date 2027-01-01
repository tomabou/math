import WLMI.ThreadBits.SpineDispatch
import WLMI.ThreadBits.SparsePreserve

/-! # The cached stack and the single-dictionary potential -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value)
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Near (Stored)
open WLMI.PivotBits.TraceCheck (plain cat fork)
open SparseChecks (load takeL takeR pairLeft sequential piv_le)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j c : ℕ} {J : Kit K n h} {M : Motor K n r h l}
    {A : Mat K n (n+n)}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


def Good (A : Mat K n (n+n)) (c : ℕ) (z : Job J r l) : Prop :=
  ∃ i, Reached A z.1 i ∧ i+depth z.2.2 ≤ c

def Result (A : Mat K n (n+n)) (c : ℕ) : Return J r l → Prop
  | .inl z => Good A c z
  | .inr z => Reached A z c

theorem move_le (d : ℕ) (x : StepIn J r l) :
    load (decideMove J d x.1.1 x.1.2.1 x.2.1 x.2.2.2) ≤ depth x.2.2.2+1 := by
  cases x.2.2.2 with
  | none =>
    simp only [decideMove,depth]
    cases Spine.first J.race x.2.1.2.2.1 <;> simp [load,depth]
  | some u =>
    simp only [decideMove]
    cases leftTarget J x.1.1 x.2.1 u.1 with
    | none =>
      simp only [load,resumeAt]
      cases he : u.2 <;> simp [depth,he]
    | some e =>
      simp only [Spine.test]
      cases rightTarget J d x.1.2.1 x.2.1 e with
      | none => simp [load]
      | some j =>
        simp only [Spine.hit]
        cases x.2.1.1.1.2.1.2 j <;> simp [load,depth]

theorem resultDone (z : Cache J r l) (v : ℕ) (hz : Reached A z c) (hc : c ≤ b) :
    Result A b (.inl (z,v,none) : Return J r l) := ⟨c,hz,hc⟩

theorem Reached.dispatch (d t : ℕ) (M : Motor K n r h l) (x : Arguments J r l)
    (hx : Reached A x.1.2.1 c) (hc : c+load x.2 ≤ b) :
    Result A b ((Spine.dispatch J d t M).run x).1 := by
  generalize hy : ((Spine.dispatch J d t M).run x).1 = y
  obtain ⟨⟨w,z,v⟩,g⟩ := x
  change Reached A z c at hx
  change c+load g ≤ b at hc
  rcases g with (g | (u | (⟨e,u⟩ | s)))
  · let x : Arguments J r l × Option (Mode n (n+n)) := (((w,z,v),.inl g),g)
    have he := ((gotoCode J).spec x).1
    dsimp only [x] at he
    rw [Spine.dispatch,takeL,he] at hy
    subst y
    cases g with
    | none => exact hx.mono hc
    | some y => exact ⟨c,hx,hc⟩
  · let x : After1 J r l × Sparse.Ask n (n+n) := ((((w,z,v),.inr (.inl u)),.inl u),u)
    have he := ((missCode J).spec x).1
    dsimp only [x] at he
    rw [Spine.dispatch,takeR,takeL,he] at hy
    subst y
    exact ⟨c,hx,hc⟩
  · let x : After2 J r l × Fin (n+n) × Sparse.Ask n (n+n) :=
      (((((w,z,v),.inr (.inr (.inl (e,u)))),.inr (.inl (e,u))),.inl (e,u)),e,u)
    have he := ((skipCode J).spec x).1
    dsimp only [x] at he
    rw [Spine.dispatch,takeR,takeR,takeL,he] at hy
    subst y
    exact ⟨c,hx,hc⟩
  · let x : After2 J r l × Stack n (n+n) :=
      (((((w,z,v),.inr (.inr (.inr s))),.inr (.inr s)),.inr s),s)
    have he := ((extract J).spec x).1
    have ha := ((saved J).spec x).1
    dsimp only [x] at he ha
    rw [Spine.dispatch,takeR,takeR,takeR,pairLeft,he,ha] at hy
    subst y
    have hu := Reached.undo (J:=J) (A:=A) (c:=c) d t M (w,s,z) hx
    exact resultDone (J:=J) (A:=A) (c:=c+s.length) (b:=b)
      ((Spine.undoCode J d t M).run (w,s,z)).1 v hu hc

theorem Sound.preserve (hs : Sound J) (L : Laws C) (hm : Mirror C J)
    (d t : ℕ) (hr : Ready C M (PivotBits.budget C.g n a) (Pending.cellsFee C n a b) j) (x : StepIn J r l)
    (ha : Height.Table C.g A a)
    (hx : Good A c x.2) (hc : c+1 ≤ b) :
    C.safe j (tree (Spine.stepCode J d t M))
      ((domainOf (Twin.Proofs.WLMI.Spine.stepCode C.link J J hm d t M M hr.twin)).repr x) ∧
    Result A (c+1) ((Spine.stepCode J d t M).run x).1 := by
  obtain ⟨i,hi,hh⟩ := hx
  let g := decideMove J d x.1.1 x.1.2.1 x.2.1 x.2.2.2
  have hg : load g ≤ depth x.2.2.2 + 1 :=
    move_le d x
  have hv : i+load g ≤ c+1 := by omega
  refine ⟨hs.step L hm d t hr x ha hi ((Nat.add_le_add_left (piv_le g) i).trans (hv.trans hc)),?_⟩
  rw [Spine.stepCode,sequential,((Spine.askCode J (r:=r) (l:=l) d).spec x).1]
  exact Reached.dispatch (J:=J) d t M ((x.1.2.2,x.2.1,x.2.2.1),g) hi hv

end WLMI.ThreadBits.SpineChecks
end
