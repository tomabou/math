import WLMI.WeightBits.SetupLoops

/-!
# A scalar trace of Setup.Gen.run

The recorder follows the same branches, loop accumulators and child
states as the original compiler. Its length is bounded by the compiler's
charged cost. The hypotheses involve only constants and the smaller
operand of each executed natural multiplication.
-/

namespace WLMI.WeightBits.SetupBits
open Setup Model

variable {X Y Z : SortTag} {k b n r : ℕ}

def history : {X Y : SortTag} → Gen X Y → X.El → List Tick
  | _,_,.atom p,x => [atomTick p x]
  | _,_,.seq p q,x => history p x ++ history q (p.run x).1
  | _,_,.pair p q,x => history p x ++ history q x
  | _,_,.branch c p q,x =>
    history c x ++ if (c.run x).1 then history p x else history q x
  | _,_,.fold n a u,x =>
    history n x ++ iterTrace (fun i y => u.run (x,i,y)) (fun i y => history u (x,i,y))
      (a.run x) (history a x) (n.run x).1
  | _,_,.walk n z a p m,x =>
    history n x ++ history z x ++
    walkTrace (fun i w => a.run (x,i,w)) (fun j i w => p.run (x,j,i,w))
      (fun j i u w => m.run (x,j,i,u,w)) (fun i w => history a (x,i,w))
      (fun j i w => history p (x,j,i,w)) (fun j i u w => history m (x,j,i,u,w))
      (n.run x).1 0 (z.run x).1

/-- A simultaneous bound on the result, every recorded scalar and the
number of records. The full input of an operation counts as part of its
peak even when the output discards it. -/
theorem history_out (p : Gen X Y) (x : X.El) (hx : valuePeak X x ≤ 2^b)
    (hs : Allowed k (history p x)) :
    Out k b (history p x) (valuePeak Y (p.run x).1) (p.run x).2 := by
  induction p generalizing b with
  | atom a => exact out_atom a x hx hs
  | seq p q ih ik =>
    rw [history,Allowed.append] at hs
    have h := ih x hx hs.1
    rw [history,Gen.run]
    exact h.pipe (ik _ h.value hs.2)
  | pair p q ih ik =>
    rw [history,Allowed.append] at hs
    have h := ih x hx hs.1
    rw [history,Gen.run,valuePeak]
    exact (h.join (ik x (spread hx (grow_ge ..)) hs.2)).same (by omega)
  | branch c p q ic ip iq =>
    rw [history,Allowed.append] at hs
    have h := ic x hx hs.1
    rw [history,Gen.run]
    by_cases f : (c.run x).1 = true
    · rw [ite_eq_left f]
      rw [ite_eq_left f] at hs
      rw [ite_eq_left f]
      exact (h.pipe (ip x (spread hx (grow_ge ..)) hs.2)).same (by simp only [addCost]; omega)
    · rw [ite_eq_right f]
      rw [ite_eq_right f] at hs
      rw [ite_eq_right f]
      exact (h.pipe (iq x (spread hx (grow_ge ..)) hs.2)).same (by simp only [addCost]; omega)
  | @fold X Y n a u ih ia iu =>
    rw [history,Allowed.append] at hs
    have h := ih x hx hs.1
    have hu := iter_out (fun i y => u.run (x,i,y)) (fun i y => history u (x,i,y))
      (a.run x) (history a x) (valuePeak Y) h.value
      (ia x (spread hx (grow_ge ..))) (by
        intro c i z hc hi hz hf
        exact iu _ (show valuePeak (X ⊠ₛ .num ⊠ₛ Y) (x,i,z) ≤ 2^c from
          max_le (spread hx ((grow_ge ..).trans hc)) (max_le hi hz)) hf) hs.2
    rw [history,Gen.run]
    exact (h.pipe hu).same (by simp only [addCost,valuePeak]; omega)
  | @walk X Y n z a p m ih iz ia ip im =>
    rw [history,Allowed.append,Allowed.append] at hs
    have h := ih x hx hs.1.1
    have hz := iz x (spread hx (grow_ge k b (n.run x).2)) hs.1.2
    have hp := h.join hz
    have hw := walk_out (fun i w => a.run (x,i,w)) (fun j i w => p.run (x,j,i,w))
      (fun j i v w => m.run (x,j,i,v,w)) (fun i w => history a (x,i,w))
      (fun j i w => history p (x,j,i,w)) (fun j i v w => history m (x,j,i,v,w))
      (valuePeak Y) (b:=grow k b ((n.run x).2+(z.run x).2))
      (by
        intro c i v hc hi hv hg
        exact ia _ (show valuePeak (X ⊠ₛ .num ⊠ₛ Y) (x,i,v) ≤ 2^c from
          max_le (spread hx ((grow_ge ..).trans hc)) (max_le hi hv)) hg)
      (by
        intro c j i v hc hj hi hv hg
        exact ip _ (show valuePeak (X ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y) (x,j,i,v) ≤ 2^c from
          max_le (spread hx ((grow_ge ..).trans hc)) (max_le hj (max_le hi hv))) hg)
      (by
        intro c j i v w hc hj hi hv hw hg
        exact im _ (show valuePeak (X ⊠ₛ .num ⊠ₛ .num ⊠ₛ Y ⊠ₛ Y) (x,j,i,v,w) ≤ 2^c from
          max_le (spread hx ((grow_ge ..).trans hc))
            (max_le hj (max_le hi (max_le hv hw)))) hg)
      (z.run x).1 le_rfl (max_le_iff.mp hp.value).1 (Nat.zero_le _)
      (max_le_iff.mp hp.value).2 hs.2
    rw [history,Gen.run]
    exact (hp.pipe hw).same (by simp only [addCost,valuePeak]; omega)

/-- Length requires no conditions on the compiler, its inputs or its
products. Use the history's largest charge as a vacuous exponent. -/
theorem history_length (p : Gen X Y) (x : X.El) :
    (history p x).length ≤ (p.run x).2 := by
  let l := history p x
  have hs : Allowed (l.map Tick.small).sum l := by
    intro a ha
    have h : a.small ≤ (l.map Tick.small).sum := by
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) a.small (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact h.trans Nat.lt_two_pow_self.le
  exact (history_out p x (Nat.lt_two_pow_self (n:=valuePeak X x)).le hs).length

/-- The dimensions can be bounded by their own binary input lengths.
All returned instruction, tape and loop parameters satisfy the same bound. -/
theorem compiler (p : Compiler) (hr : r ≤ 2^b) (hn : n ≤ 2^b)
    (hs : Allowed k (history p (r,n))) :
    let t := (p.run (r,n)).2
    let c := (p.run (r,n)).1
    let l := history p (r,n)
    l.length ≤ t ∧ (∀ a ∈ l, a.peak ≤ 2^(b+t*(k+2))) ∧
      drawPeak c.1 ≤ 2^(b+t*(k+2)) ∧ Within (b+t*(k+2)) c.2 := by
  have h := history_out p (r,n) (b:=b) (max_le hr hn) hs
  exact ⟨h.length,h.records,(max_le_iff.mp h.value).1,(max_le_iff.mp h.value).2⟩

end WLMI.WeightBits.SetupBits
