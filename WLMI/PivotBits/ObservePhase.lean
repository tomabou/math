import WLMI.PivotBits.Observe
import WLMI.Blocking.MenuPhase

/-! # Safety through the adaptive search, including timeout and retries -/
noncomputable section
namespace WLMI.PivotBits.Wide
open WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.Flag (Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l τ b j M χ : ℕ}
    {w : Base K n d} {J : Bands.Rack K n h}

abbrev SafeOutput (w : Base K n d) (v : Result J d k l) : Prop :=
  Sum.elim (fun y => Safe w y.1.2) (fun y => Safe w y.2) v

variable (E : Engine J d k l b j M χ τ) (L T : ℕ)

private theorem route_safe (an : Chase.Answer n) (v : Walk K n d k)
    (idx : Ribbon.Index J.tree (d+k) l) (hv : Safe w v.2) :
    SafeOutput w (route J an v idx) := by
  unfold route
  cases an.2.2.head? <;> exact hv

private theorem follow_safe (u : Reply J d k l)
    (hv : Safe w u.1.2.1.2) (hf : Exact E.press u.1.1.1) :
    SafeOutput w (follow E L T u) :=
  route_safe u.2 (rebuild E T u).1 (renew J L (u.1,(rebuild E T u).1))
    (undo_safe (parameters u) hv E.hk hf)

theorem step_safe (u : Raw J d k l) (hv : Safe w u.2.1.2) (hf : Exact E.press u.1.1) :
    SafeOutput w ((step E L T).run u).1 := by
  rw [(step_le E (T:=T) (L:=L) (u:=u) (an:=((seek E L).run u).1) rfl).1]
  exact follow_safe E L T _ hv hf

private theorem preserved {U V : Type} (f : U → (U ⊕ V) × ℕ)
    (A : U → Prop) (B : V → Prop)
    (hs : ∀ x, A x → Sum.elim A B (f x).1)
    {u : U} {v : V} {m : ℕ} (hu : A u) (he : (loopRun (fun x => addCost 4 (f x)) m u).1 = some v) :
    B v := by
  induction m generalizing u with
  | zero => contradiction
  | succ m ih =>
    have h := hs u hu
    cases ha : (f u).1 with
    | inl y =>
      rw [ha] at h
      simp only [loopRun,addCost,ha] at he
      exact ih h he
    | inr q =>
      rw [ha] at h
      simp only [loopRun,addCost,ha] at he
      cases he
      exact h

theorem rounds_safe (m : ℕ) (u : Raw J d k l) (hv : Safe w u.2.1.2)
    (hf : Exact E.press u.1.1) (v : Walk K n d k)
    (he : (rounds E L T m u).1 = Option.some v) : Safe w v.2 := by
  unfold rounds at he
  exact preserved (m:=m) (u:=u.2) (v:=v) (fun s => (step E L T).run (u.1,s))
    (fun s => Safe w s.1.2) (fun z => Safe w z.2)
    (fun s h => step_safe E L T (u.1,s) h hf) hv he

private theorem empty {X Y Z : Type} (m : ℕ)
    (p : Cmd K (X × Z × Y) ((Z × Y) ⊕ Z)) (u : X × Z × Y)
    (he : (loopRun (fun s => addCost 4 (p.run (u.1,s))) m u.2).1 = none) :
    ((readBack m p).run u).1 = u.2.1 := by
  simp only [addCost] at he
  simp only [readBack,Cmd.run,rep_eq,addCost,he]

private theorem compose {A X Y Z V : Type} {t c : ℕ} {f : A × X → Y} {q : A × Z → V}
    (a : Build K f t) (p : Cmd K Y Z) (e : Build K q c) (x : A × X) :
    let u := Cmd.seq (.pair (.atom .fst) (.seq a.program p)) e.program
    (u.run x).1 = q (x.1,(p.run (f x)).1) := by
  simp only [Cmd.run,addCost,(a.spec x).1,(e.spec _).1]

theorem epoch_safe (u : Raw J d k l) (hv : Safe w u.2.1.2) (hf : Exact E.press u.1.1) :
    Safe w ((Epoch.run E T).run u).1.2 := by
  cases he : (rounds E (bound n) T (steps n) u).1 with
  | none =>
    rw [Epoch.run,empty (steps n) (step E (bound n) T) u he]
    exact hv
  | some v =>
    rw [run_ok E he]
    exact rounds_safe E _ T _ u hv hf v he

private theorem close_walk (α : Alphabet K l) (v : Walk K n d k)
    (h : Safe w v.2) (hf : Exact E.press α) :
    let y := Epoch.close E.press (α,v)
    Saved w k y.2.1 y.2.2 := by
  rcases v with ⟨t,z⟩
  exact h.close hf t

private theorem close_after (p : Cmd K (Raw J d k l) (Walk K n d k))
    (u : Launch K n d l) (hf : Exact E.press u.1)
    (hs : Safe w (p.run (Epoch.start J E.hn k u)).1.2) :
    let q := Cmd.seq (.pair (.atom .fst) (.seq (Epoch.startCode J E.hn E.hh).program p))
      (closeCode E.press).program
    let y := (q.run u).1
    Saved w k y.2.1 y.2.2 := by
  let P := fun y : Station K n d => Saved w k y.2.1 y.2.2
  exact (congrArg P (compose (Epoch.startCode J E.hn E.hh) p (closeCode E.press) u)).mpr
    (close_walk E u.1 (p.run (Epoch.start J E.hn k u)).1 hs hf)

theorem phase_safe (u : Launch K n d l) (hs : Saved w k u.2.2.1.2.1 u.2.2.1.2.2)
    (hf : Exact E.press u.1) :
    let y := ((phase E T).run u).1
    Saved w k y.2.1 y.2.2 := by
  have h₁ : Safe w (Epoch.start J E.hn k u).2.1.2 := begin_safe E.hk hs
  exact close_after E (Epoch.run E T) u hf (epoch_safe E T (Epoch.start J E.hn k u) h₁ hf)

/- The selected menu entry is arbitrary. No input validity or correctness
of the probabilistic support search is assumed. -/
theorem menu_safe (W : Menu.Supply n d k h l χ)
    (u : Launch K n d l) (hs : Saved w k u.2.2.1.2.1 u.2.2.1.2.2)
    (α : Weave.Good K l) (hu : u.1 = α.val) :
    let y := ((Menu.program W T).run u).1
    Saved w k y.2.1 y.2.2 := by
  dsimp only [Menu.program]
  rw [(Menu.select W.toSizes (Menu.casesAt W T) u).1]
  let engine := (Menu.tableOf W (Menu.index u)).engine (Twin.world K)
  have hf : Exact engine.press u.1 := by rw [hu]; exact exact_good _ α
  exact phase_safe engine T u hs hf

end WLMI.PivotBits.Wide
