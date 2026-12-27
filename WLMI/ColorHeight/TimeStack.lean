import WLMI.Blocking.MenuPhase

/-! # The stack returned by any seeker, independently of the tape

The internal reader can fail or exhaust its budget. The top-level loop
can log at most one token per turn. Replaying a token can push at most one
element. Thus the subsequent real price updates have a uniform bound.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model WLMI.Flow Chase
variable {K U X V : Type} [Field K] [DecidableEq K]
    {ε n d l k τ h j t M χ b : ℕ}
set_option maxHeartbeats 1000000

theorem collect_length [DecidableEq V] (o : Site K U V ε) (z : Top.Now U X V) (h : ℕ) :
    Sum.elim (fun z => z.2.2.length) List.length (Top.collect h o z) ≤ z.1.2.2.length+1 := by
  unfold Top.collect
  split <;> simp only [Sum.elim_inl,Sum.elim_inr,Top.log] <;> split <;> simp

theorem drain_length [DecidableEq V] (o : Site K U V ε) (p : WLMI.Flow.Pull K X (Tok V))
    (x : U × X) (h d : ℕ) (z : Top.Out U X V) :
    ((loopRun (fun v => (Top.consumeCode h o p).program.run (x,v)) d z).1.getD []).length ≤
      z.2.2.length+d := by
  induction d generalizing z with
  | zero => simp [loopRun]
  | succ d ih =>
    have hv := collect_length o (z,(p.run z.2.1).1) h
    rw [loopRun]
    simp only [addCost,((Top.consumeCode h o p).spec (x,z)).1]
    split
    · rename_i w he
      rw [he] at hv
      simp only [Sum.elim_inl] at hv
      have := ih w
      omega
    · rename_i w he
      rw [he] at hv
      simp only [Sum.elim_inr] at hv
      simp only [Option.getD_some]
      omega

theorem consume_length [DecidableEq V] (o : Site K U V ε) (p : WLMI.Flow.Pull K X (Tok V))
    (x : U × X) (h d : ℕ) : ((Top.consume h d o p).run x).1.length ≤ d := by
  change (Top.endCode.program.run ((Top.drain h d o p).run x).1).1.length ≤ d
  rw [(Top.endCode.spec _).1,Top.finish,List.length_reverse]
  simp only [Top.drain,Cmd.run,addCost]
  simpa only [List.length_nil,zero_add] using! drain_length o p x h d (x.1,x.2,[])

theorem act_length (v : Info n) (z : Move n) (a : Tok (Node n)) :
    (answer (act v z a)).2.2.length ≤ (answer z).2.2.length+1 := by
  rcases a with ⟨t,i|e⟩
  · simp only [act,Sum.elim_inl,rootAction]
    split <;> simp [answer]
  · simp only [act,Sum.elim_inr,labelAction]
    split
    · cases he : z.2.2 with
      | none => simp [answer,he]
      | some p =>
        rcases p with ⟨i,_|⟨r,s⟩⟩ <;> by_cases ht : t = 1 <;> simp [answer,he,Layer.resumeAt,ht]
        omega
    · split <;> simp [answer]

theorem replay_length (v : Info n) (z : Move n) (s : List (Tok (Node n))) :
    (replay v z s).2.2.length ≤ (answer z).2.2.length+s.length := by
  induction s generalizing z with
  | nil => simp [replay]
  | cons a s ih =>
    change (replay v (act v z a) s).2.2.length ≤ _
    have h := ih (act v z a)
    have := act_length v z a
    rw [List.length_cons]
    omega

theorem handler_length (m : Handler K U n h ε j) (L : ℕ) (x : U × ℕ) :
    (m.search L x).2.2.length ≤ limit (size n) j := by
  apply (replay_length _ _ _).trans
  change 0+((Top.pipeline m.site m.pipeline m.firstNode).run (m.traceIn L x)).1.length ≤ _
  rw [zero_add,Top.pipeline,Cmd.run]
  exact consume_length _ _ _ _ _

theorem seek_length {J : Bands.Rack K n h} (E : Epoch.Engine J d k l b j M χ τ)
    (L : ℕ) (x : Epoch.Raw J d k l) :
    ((Epoch.seek E L).run x).1.2.2.length ≤ limit (size n) j := by
  let m := Bands.handler J E.hn E.hh E.line
  change ((m.code L).program.run ((Epoch.prepareCode E L).program.run x).1).1.2.2.length ≤ _
  rw [((m.code L).spec _).1]
  exact handler_length _ _ _

end WLMI.ThreadBits.Digits.RealTime
