import WLMI.PivotBits.Guard
import WLMI.Blocking.PanelExecuted

/-!
# Guarded wide-panel commands in the field language

A rejected prefix can stop immediately. In the unwind combinator a rejection
is propagated as `none`, so no subsequent stack iteration performs arithmetic.
-/
noncomputable section
namespace WLMI.PivotBits.Wide
open WLMI.Panel WLMI.Layer WLMI.Model WLMI.Model.Build
open WLMI.Flag (Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k l τ m L T : ℕ}
    {w : Base K n d} {z : Journal K n d k} {i j : Fin n} {e : Fin (n+n)}
    {p q : Wt (n+n)} {a b : Layer.Height n} {c : Layer.Height (n+n)}
    {S : Pair K n (n+n)} {x y : Wt n}

theorem good_permit (hv : Within z (S,(x,y),a,b,c) p L T)
    (ha : BestArc S x y b c p q i j e) (he : L ≤ c e)
    (hd : span z + 2 ≤ d) : permit z i e = true := by
  refine permit_iff.mpr ⟨hd,fun _ hf => (hv.ready.off hf).not_ge he,?_⟩
  rw [hv.ready.exact]
  exact ha.left.1

variable (H : Press K l n d k τ) (hk : 0 < k) (T : ℕ)

def guardedClear (u : Roll K n d k l) :=
  if u.2.s+(k+k) ≤ d then Option.some (cleared H u.1 u.2) else none

def clearGuardCode : Build K (guardedClear H) (100+rolling n d k τ) := by
  let c : Build K (fun u : Roll K n d k l => decide (u.2.s+(k+k) ≤ d)) 50 := by
    apply Build.limit
    · exact natLE (nadd (atom .snd).proj₂.proj₁ (natural _)) (natural _)
    · decide
  refine ((Build.branch c (Build.some (Panel.clearCode H)) (atom .nil)).equal ?_).limit ?_
  · intro u; simp [guardedClear,cleared]
  · omega

theorem clear_some {α : Alphabet K l} (hist : Accepted H α hk w z m)
    {z' : Journal K n d k} (h : guardedClear H (α,z) = Option.some z') :
    Accepted H α hk w z' (m+1) := by
  unfold guardedClear at h
  split at h
  · cases h; exact hist.clear (by assumption)
  · contradiction

def allowed (u : PopIn K n d k l) : Bool := permit u.2.2.2.2 u.2.1.1 u.2.1.2.2

def guarded (u : PopIn K n d k l) :=
  if allowed u then Option.some (perform H hk T u) else none

def guardPop : Meter K (guarded H hk T)
    (fun u => (200+checkFee n d k) + popTime n d k τ u.2.2.2.2.count) := by
  have guard : Build K (@allowed K _ _ n d k l) (100+checkFee n d k) := by
    unfold allowed
    apply Build.seq (q:=checkCode hk)
      (f:=fun u : PopIn K n d k l => (u.2.2.2.2,u.2.1.1,u.2.1.2.2,0))
    apply Build.limit
    · scalar
    · decide
  apply (Meter.branch guard ((Panel.popCode H hk T).seq (Build.some (atom .copy)).meter)
    (atom .nil).meter).weaken
  intro u; split <;> omega

abbrev Ticket (K : Type) (n d k l : ℕ) :=
  RunIn K n d k l × Triple n (n+n) × Stack n (n+n) × Option (Walk K n d k)

def addWalk (u : Ticket K n d k l × Walk K n d k) : PopIn K n d k l :=
  (u.1.1,u.1.2.1,u.1.2.2.1,u.2)

def addWalkCode : Build K (@addWalk K n d k l) 100 := by
  apply Build.limit
  · unfold addWalk; scalar
  · decide

def protectedStep :=
  Meter.casesO (g:=fun (u : Ticket K n d k l) (v : Walk K n d k) =>
      guarded H hk T (addWalk (u,v))) (atom .snd).proj₂.proj₂
    (atom .nil).meter (addWalkCode.meter.seq (guardPop H hk T))

def inspect (u : RunIn K n d k l) (g : Triple n (n+n)) (s : Stack n (n+n))
    (v : Option (Walk K n d k)) := (protectedStep H hk T).program.run (u,g,s,v)

theorem inspect_none (u : RunIn K n d k l) (g : Triple n (n+n)) (s : Stack n (n+n)) :
    (inspect H hk T u g s none).1 = none := by
  unfold inspect
  exact ((protectedStep H hk T).spec (u,g,s,none)).1

theorem inspect_some (u : RunIn K n d k l) (g : Triple n (n+n)) (s : Stack n (n+n))
    (v : Walk K n d k) :
    (inspect H hk T u g s (Option.some v)).1 = guarded H hk T (u,g,s,v) ∧
    (inspect H hk T u g s (Option.some v)).2 ≤
      (400+checkFee n d k)+popTime n d k τ v.2.count := by
  unfold inspect
  have h := (protectedStep H hk T).spec (u,g,s,Option.some v)
  refine ⟨h.1,h.2.trans ?_⟩
  change 8+(100+((200+checkFee n d k)+popTime n d k τ v.2.count)) ≤ _
  omega

def guardedUndo : Cmd K (RunIn K n d k l) (Option (Walk K n d k)) :=
  .unwind (.seq (.atom .snd) (.atom .fst))
    (.seq (.seq (.atom .snd) (.atom .snd)) (.atom .some))
    (protectedStep H hk T).program

theorem undo_run (u : RunIn K n d k l) :
    (guardedUndo H hk T).run u =
      addCost 6 (unwindRun (inspect H hk T u) u.2.1 (Option.some u.2.2)) := by
  simp only [guardedUndo,Cmd.run,Atom.ticks,addCost]
  rfl

/-- A prefix, with arbitrary future stack entries still visible to the header. -/
theorem inspect_prefix (u : RunIn K n d k l) (s tail : Stack n (n+n))
    {v : Option (Walk K n d k)} (hist : ∀ w', v = Option.some w' → Accepted H u.1 hk w w'.2 m)
    {v' : Walk K n d k}
    (h : (unwindRun (fun g a => inspect H hk T u g (a++tail)) s v).1 = Option.some v') :
    Accepted H u.1 hk w v'.2 (m+s.length) := by
  induction s generalizing v m with
  | nil => rw [unwindRun] at h; exact hist v' h
  | cons g s ih =>
    rw [unwindRun,addCost] at h
    rw [List.length_cons,← Nat.add_assoc,add_right_comm]
    refine ih (v:=(inspect H hk T u g (s++tail) v).1) ?_ h
    intro j hj
    cases v with
    | none => rw [inspect_none] at hj; contradiction
    | some v =>
      rw [(inspect_some H hk T u g (s++tail) v).1,guarded] at hj
      split at hj
      · rename_i hp
        cases hj
        exact (hist v rfl).put hp _
      · contradiction

theorem undo_prefix {α : Alphabet K l} {s : Stack n (n+n)} {v v' : Walk K n d k}
    (hist : Accepted H α hk w v.2 m)
    (h : ((guardedUndo H hk T).run (α,s,v)).1 = Option.some v') :
    Accepted H α hk w v'.2 (m+s.length) := by
  rw [undo_run] at h
  refine inspect_prefix H hk T (α,s,v) s [] (v:=Option.some v) ?_ ?_
  · intro w' hw; cases hw; exact hist
  · simp only [List.append_nil]; exact h

variable {F : Layer.Frame K n (n+n)} {st : Stack n (n+n)} (α : Weave.Good K l)

def protectedFee (n d k : ℕ) := per n d k + checkFee n d k

/-- The valid paths from the search pay the same asymptotic charges and
have exactly the same effect on the header and journal. -/
theorem unwind_success (hl : 0 < L) (hv : Within z F p L T) (g : Panel.Path p q L T F st)
    (hd : span z+2*st.length ≤ d) (u : RunIn K n d k l) (hu : u.1 = α.val) :
    let v := unwindRun (inspect H hk T u) st (Option.some (small p F,z))
    ∃ z' f, Within z' (rewind T st F) p L T ∧ Writes z z' st.length f ∧
      v.1 = Option.some (small p (rewind T st F),z') ∧
      v.2 ≤ 1 + st.length * protectedFee n d k + f * rolling n d k τ := by
  dsimp only
  induction g generalizing z with
  | nil => exact ⟨z,0,hv,Writes.refl z,rfl,by simp [unwindRun]⟩
  | @arc S x y a b c i j e st g ha he tail ih =>
    let y₁ := st.head?.map fun t => t.2.1
    let w := put H hk α.val z i e (c e)
    let F := applyArc T (S,(x,y),a,b,c) i j e y₁
    let head := (small p (S,(x,y),a,b,c),z)
    have hcap : span z + 2 ≤ d := by rw [List.length_cons] at hd; omega
    have hw : Within w F p L T := hv.put_ok H α hk g ha hl he hcap y₁
    obtain ⟨f,hf,ef⟩ := Writes.single H hk α.val (c e) z i e
    have dh : span w + 2*st.length ≤ d := by
      rw [List.length_cons] at hd
      have : span w = span z + 2 * 1 := hf.span; omega
    obtain ⟨z',f',hw',hf',ev,et⟩ := ih hw dh
    have hp := inspect_some H hk T u (i,j,e) st head
    have ha' : allowed (u,(i,j,e),st,head) = true := good_permit hv ha he hcap
    have eg : (inspect H hk T u (i,j,e) st (Option.some head)).1 =
        Option.some (small p F,w) := by
      refine hp.1.trans ?_
      rw [guarded,ite_eq_left ha']
      simp only [head,perform,Panel.changes,hu,revise_ok]
      rfl
    rw [List.length_cons,rewind,unwindRun,eg]
    refine ⟨z',f+f',hw',by rw [add_comm st.length 1]; exact hf.trans hf',ev,?_⟩
    have hpt : (inspect H hk T u (i,j,e) st (Option.some head)).2 ≤
        (400+checkFee n d k)+popTime n d k τ z.count := hp.2
    unfold popTime at hpt
    rw [ef] at hpt
    dsimp only [addCost]
    rw [add_mul,one_mul,add_mul]
    have hd' : (400+checkFee n d k)+(3000*(n+1)+pushFee d k)+3 ≤
        protectedFee n d k := by unfold protectedFee per; omega
    change (inspect H hk T u (i,j,e) st (Option.some head)).2 + 3 +
      (unwindRun (inspect H hk T u) st (Option.some (small p F,w))).2 ≤ _
    change (unwindRun (inspect H hk T u) st (Option.some (small p F,w))).2 ≤ _ at et
    omega

theorem undo_success (hl : 0 < L) (hv : Within z F p L T) (g : Panel.Path p q L T F st)
    (hd : span z+2*st.length ≤ d) :
    let v := (guardedUndo H hk T).run (α.val,st,small p F,z)
    ∃ z' f, Within z' (rewind T st F) p L T ∧ Writes z z' st.length f ∧
      v.1 = Option.some (small p (rewind T st F),z') ∧
      v.2 ≤ 12 + st.length * protectedFee n d k + f * rolling n d k τ := by
  rw [undo_run]
  let u := (α.val,st,small p F,z)
  obtain ⟨z',f,hw,hf,eq,et⟩ := unwind_success H hk T α hl hv g hd u rfl
  refine ⟨z',f,hw,hf,eq,?_⟩
  refine (Nat.add_le_add_left et 6).trans ?_
  omega

end WLMI.PivotBits.Wide
