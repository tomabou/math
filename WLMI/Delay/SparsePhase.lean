import WLMI.Delay.SparseInit

/-! # Block output, random bits and all costs up to the next distance adjustment -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

theorem loop_overhead {X Y : Type} (g : X → (X ⊕ Y) × ℕ) (a k : ℕ) (x : X) :
    let y := loopRun (fun v => addCost a (g v)) k x
    y.1 = (loopRun g k x).1 ∧ y.2 ≤ (loopRun g k x).2 + k*a := by
  induction k generalizing x with
  | zero => exact ⟨rfl,by simp [loopRun]⟩
  | succ k ih =>
    simp only [loopRun,addCost,Nat.succ_mul]
    cases g x with
    | mk y t =>
      cases y with
      | inr z => exact ⟨rfl,by dsimp; omega⟩
      | inl y =>
        obtain ⟨ha,hb⟩ := ih y
        dsimp only
        dsimp only [addCost] at hb
        exact ⟨ha,by omega⟩

def roundCode (T : ℕ) (M : Shapes) : Cmd K (InitIn K r n l) (Option (State J)) :=
  .repeatUntil (Layer.limit r n) (initCode J (floor r n) T).program
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) (stepCode J (floor r n) T M))

def phase (T : ℕ) (M : Shapes) : Cmd K (InitIn K r n l) (Thin K r n) :=
  .option (roundCode J T M) (.atom .snd) (.seq (.atom .snd) (unpackCode J).program)

def overhead (h l n r : ℕ) :=
  setupFee h l n r+Layer.limit r n*(workRate r h l+4)+r*(editFee h l*n)+
    (60+n*(100*(h+1)+3))

def phaseFee (h l n r : ℕ) := 200000000*scaleFactor h l*n*r

theorem overhead_le (hr : 0 < r) (hn : r ≤ n) :
    overhead h l n r ≤ phaseFee h l n r := by
  have ha : 1 ≤ n := hr.trans_le hn
  have hb := Nat.le_mul_of_pos_right n hr
  have hc := Nat.mul_le_mul_left h hb
  have hd : Layer.limit r n ≤ 5*n := by unfold Layer.limit; omega
  unfold overhead
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right (workRate r h l+4) hd) _) _) _)
  unfold setupFee phaseFee workRate editFee scaleFactor
  ring_nf at hb hc ⊢; omega

omit [Field K] [DecidableEq K] in
theorem bank_le (L : ℕ) (M : Shapes) (z : Thin K r n) :
    bank L M h l z ≤ reserve M h l z.1+r*(editFee h l*n) := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  exact (Finset.card_le_univ _).trans (by simp)

def badCount (r n : ℕ) := Layer.limit r n * risk r n

theorem phase_ok (M : Shapes) (hz : Honest z.1)
    (hs : Start D F p q T z.frame) :
    ∃ v : Thin K r n, Honest v.1 ∧ Layer.block T p q z.frame = v.frame ∧
    Likely (fun w : Bits n l =>
      let out := (phase J T M).run ((p,q,w),z)
      out.1 = v ∧ out.2 + reserve M h l v.1 ≤ phaseFee h l n r+
        count T p q z.frame*moveRate M h l n r+reserve M h l z.1) (badCount r n) := by
  let L := floor r n
  let k := Layer.limit r n
  let o := orders J p z
  have hr : remaining L (z.frame,1,none) < k := by
    dsimp only [remaining,depth,k,Layer.limit]
    have := live_le L z.frame.2.2.1 z.frame.2.2.2.2
    omega
  have hl : 0 < L := by unfold L floor; omega
  obtain ⟨v,hv,he,hh⟩ := loop_ok J M hl (initial J hz L T p) hs.running hr
  refine ⟨v,hv.honest,?_,hh.map ?_⟩
  · unfold Layer.block; rw [he]; rfl
  intro w hw
  let s : Job J := value J L T o w (z,1,none)
  let x : InitIn K r n l := ((p,q,w),z)
  have ha : ((roundCode J T M).run x).1 = Option.some (encode J L T o v w) ∧
      ((roundCode J T M).run x).2 ≤ setupFee h l n r+1+
        ((loopRun (stepRun J L T M p q w) k s).2+k*4) := by
    have h₁ := (initCode J L T).spec x
    have h₂ := loop_overhead (stepRun J L T M p q w) 4 k s
    unfold L at h₁
    simp only [roundCode,Cmd.run,Atom.ticks,addCost,h₁.1]
    exact ⟨h₂.1.trans hw.1,Nat.add_le_add (Nat.add_le_add_right h₁.2 1) h₂.2⟩
  change ((phase J T M).run x).1 = v ∧ ((phase J T M).run x).2 + _ ≤ _
  obtain ⟨hu,ht⟩ := (unpackCode J).spec (encode J L T o v w)
  simp only [phase,Cmd.run,Atom.ticks,addCost,ha.1,hu,unpack_ok]
  refine ⟨trivial,?_⟩
  have hx := hw.2
  have hy := bank_le (h := h) (l := l) L M z
  have hh' := overhead_le (h := h) (l := l) J.pos J.size
  have hb := ha.2
  unfold overhead at hh'
  rw [mul_add (Layer.limit ..)] at hh'
  unfold count
  unfold bank at hx
  dsimp only [s,o,k,L] at hb hx hy
  unfold bank at hy
  omega

end WLMI.Sparse
