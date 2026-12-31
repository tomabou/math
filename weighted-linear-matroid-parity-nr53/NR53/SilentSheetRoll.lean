import NR53.SilentTransferFinish
import NR53.SilentSheetUnit

/-! The expansion boolean, cost, and entire queue update agree after a one-cell materialization. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}

theorem charge_touch (g : Bins) (o : Office F) (k : ℕ) (Y : Mem Bool) (z : Agenda) :
    added g o k (touchAt Y z (room o (peek z.1))) = added g o k (layer Y z) := by
  rw [added,added,grow_touch]
  rfl

theorem layer_store (Y y : Mem Bool) (d : Ids) (i : ℕ) :
    layer Y (d,store y i true) = (d,store (layer Y (d,y)).2 i true) := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases e : j = i
  · subst j
    simp [layer]
  simp only [layer,store_other _ _ e]

theorem expand_touch (g : Bins) (o : Office F) (k : ℕ) (Y : Mem Bool) (z : Agenda) :
    layer Y (expand g o k (touchAt Y z (room o (peek z.1)))) = expand g o k (layer Y z) := by
  let i := room o (peek z.1)
  have h := congrArg Prod.snd (layer_touch Y z i)
  unfold expand
  dsimp only
  rw [grow_touch]
  split
  · rw [layer_store]
    exact congrArg (fun b => (loadBin (pop z.1) (g i),store b i true)) h
  exact Prod.ext rfl h

/-! The virtual wide bits and the one-cell read agree on the fee, remaining work, and side effects. -/
theorem touch_price (a : Data F) (h : Settings F) (Y : Mem Bool) (f : LineUp F) :
    checkFee a h (touch a Y f) = checkFee a h (overlay Y f) :=
  congrArg (fun x => (x+1)*(h.1.2.2.2.2+1))
    (charge_touch h.2.1 (asOffice a f.1.1) h.1.2.2.2.2 Y f.2.1)

theorem touch_queue (a : Data F) (h : Settings F) (Y : Mem Bool) (f : LineUp F) :
    layer Y (queueAt a h (touch a Y f)) = queueAt a h (overlay Y f) :=
  expand_touch h.2.1 (asOffice a f.1.1) h.1.2.2.2.2 Y f.2.1

theorem touch_approved (a : Data F) (h : Settings F) (Y : Mem Bool) (f : LineUp F)
    (t : ℕ) (p : Tablet F) (d : Ids) :
    approval a h (touch a Y f) t p d = approval a h (overlay Y f) t p d :=
  let r := congrArg Prod.fst (touch_queue a h Y f)
  congrArg (fun m => Transmission a f.1.1 (marksAt h f).1 h.1.2.2.2.2 (keyOf f)
    (rowAtKey h f) m t p d) r

theorem touch_post (a : Data F) (h : Settings F) (Y : Mem Bool) (f : LineUp F)
    (p : Tablet F) (d : Ids) :
    overlay Y (accepted a h (touch a Y f) p d) = accepted a h (overlay Y f) p d :=
  let r := congrArg Prod.snd (touch_queue a h Y f)
  Prod.ext rfl (Prod.ext (Prod.ext rfl r) rfl)

theorem touch_ring (a : Data F) (h : Settings F) (Y : Mem Bool) (f : LineUp F) :
    overlay Y (reawaken a h f) = reawaken a h (overlay Y f) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change layer Y (ringAt (tableOf a f) h.1.2.2.2.2 f.2.2.1).2 =
    (ringAt (tableOf a (overlay Y f)) h.1.2.2.2.2 f.2.2.1).2
  have u : dormant (tableOf a (overlay Y f)) h.1.2.2.2.2 (peek f.2.2.1.1) =
      dormant (tableOf a f) h.1.2.2.2.2 (peek f.2.2.1.1) := rfl
  rw [ringAt,ringAt,u]
  split <;> rfl

/-! Simulation for all three possible local transitions, preserving the exact two cost indices. -/
theorem remove_overlay (v : Hop a h (overlay Y₀ f) f' t j) :
    ∃ y, Hop a h (touch a Y₀ f) y t j ∧ overlay Y₀ y = f' := by
  cases v with
  | ring d r =>
    refine ⟨_,.ring d r,?_⟩
    rw [touch_ring,overlay_touch]
  | drop d r =>
    rw [← touch_price]
    exact ⟨_,.drop d r,Prod.ext rfl (Prod.ext (touch_queue a h Y₀ f) rfl)⟩
  | accept d r e =>
    rw [← touch_approved] at e
    unfold acceptFee
    rw [← touch_price]
    exact ⟨_,.accept d r e,touch_post ..⟩

/-! Realize the whole run by keeping the initial tablet and an initially blank array of flags. -/
inductive Roll (a : Data F) (h : Settings F) (p : Tablet F) :
    LineUp F → LineUp F → ℕ → ℕ → ℕ → Prop where
  | stop {f : LineUp F} : checking f = false → Roll a h p f f 0 0 0
  | take {f f' f'' : LineUp F} {l t j k b : ℕ} :
    Hop a h (touched a h p f) f' t j → Roll a h p f' f'' l k b → Roll a h p f f'' (l+1) (t+k) (j+b)

theorem March.realize (v : March a h f f' l t j) (p : Tablet F)
    (s : f = overlay (readFlags a h p) f'') :
    ∃ y, Roll a h p f'' y l t j ∧ overlay (readFlags a h p) y = f' := by
  induction v generalizing f'' with
  | stop y =>
    rw [s] at y
    exact ⟨_,.stop y,s.symm⟩
  | take d _ ih =>
    rw [s] at d
    obtain ⟨y,r,e⟩ := remove_overlay d
    obtain ⟨z,m,n⟩ := ih e.symm
    exact ⟨z,.take r m,n⟩

/-! A counted loop using the frozen initial tablet and the ordinary stopping test. -/
section

namespace Outing

end Outing

end

/-! Only the initial physical line, numerical table, fixed rules, and alarm count are supplied. The name lookup sees precisely the final file. -/
def stamped (a : Data F) (h : Settings F) (f : LineUp F) :=
  overlay (readFlags a h f.1.1) f

/-! Locate and, if necessary, wake the parent of one old direction. All required reads are from the compact file. -/
section
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}

theorem paid_activateAt (b : Paid F x (fun i => dropGrid (B i)) T)
    (c : Paid F x C T) (u : Paid F x U T) (j : Paid F x J T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, ((C i).2.2.2:ℝ) ≤ T i) :
    Paid F x (fun i => activateAt (B i) (C i) (U i) (J i)) T := by
  have h : Budget T := fun i => (access_budget (fun j => (U j).1.1.1) i).trans (e i)
  have v := (c.pair j).thenFixed (fixed_stageKey Fixed.left Fixed.right) h
  have a := paid_hidden u.fst u.snd.fst v e
  have m := paid_card (B:=B) b u c.snd.snd.snd j e l
  have q := paid_awaken (B:=B) b u a.fst a.snd.fst h
  have p := Fixed.var (F:=F) (X:=ℕ × Tablet F × Tablet F)
  exact (m.snd.fst.pair (q.pair u)).thenFixed
    (Fixed.by_test (p.fst.eq (.num 0)) p.snd.fst p.snd.snd) h

theorem paid_seedDesk (b : Paid F x (fun i => dropGrid (B i)) T)
    (c : Paid F x C T) (u : Paid F x U T) (j : Paid F x J T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, ((C i).2.2.2:ℝ) ≤ T i) :
    Paid F x (fun i => seedDesk (B i) (C i) (U i) (J i)) T := by
  have y := paid_activateAt (B:=B) b c u j e l
  exact paid_withdraw y j (fun i => by rw [(activate_unchanged ..).1];exact e i)

/-! Form a physical queue with one item and constant blank flags. The logical initial flags are the view of the newly seeded file. -/
def unmarked (a : Data F) (c : Reserve.Config F) (p : Pause F) (i : ℕ) :=
  singletonLine (seedDesk a c p.1.1 i) p.1.2 i (fun _ => false) p.2

theorem mark_start (a : Data F) (h : Settings F) (p : Pause F) (i : ℕ) :
    stamped a h (unmarked a h.1.2 p i) = solitary a h.1.2 p.1.1 i p.1.2 p.2 := by
  simp only [stamped,overlay,layer,readFlags,unmarked,singletonLine,solitary,Bool.or_false]

theorem paid_unmarked (b : Paid F x (fun i => dropGrid (B i)) T)
    (c : Paid F x C T) (v : Paid F x Z T) (j : Paid F x J T)
    (e : ∀ i, (access (Z i).1.1.1.1.1:ℝ) ≤ T i) (l : ∀ i, ((C i).2.2.2:ℝ) ≤ T i) :
    Paid F x (fun i => unmarked (B i) (C i) (Z i) (J i)) T := by
  have h : Budget T := fun i => (access_budget (fun j => (Z j).1.1.1.1.1) i).trans (e i)
  have r := paid_seedDesk (B:=B) b c v.fst.fst j e l
  have y := ((Fixed.var (F:=F) (X:=ℕ)).pushId fixed_nil).pair (Fixed.bit false).empty
  exact (r.pair v.fst.snd).pair ((j.thenFixed y h).pair ((fixed_silent.paid x h).pair v.snd))

/-! Physical inputs shared across ranks and persistent local state. Only the next axis number varies at a call. -/
abbrev Manual (F : Type) := ((ℕ × OrderTree.Log.Book) × ShiftSource F) × Bins × Mem ℕ
abbrev PriorInput (F : Type) :=
  (((Data F × Manual F) × Plate F × ℕ) × ℕ) × Pause F × ℕ

def priorMap (m : Manual F) (y : Pause F) (i : ℕ) : Settings F :=
  ((m.1.1,m.1.2.1),m.2.1,badgePast y.1.1.2.1.2.1 m.1.1.2 i,m.2.2)

def priorInput (a : Data F) (m : Manual F) (v : Plate F) (ℓ d : ℕ) (y : Pause F) (i : ℕ) :
    PriorInput F := ((((dropGrid a,m),v,ℓ),d),y,i)

def oldStart (a : Data F) (m : Manual F) (y : Pause F) (i : ℕ) :=
  solitary a m.1.2.1 y.1.1 i y.1.2 y.2

def priorCost (a : Data F) (m : Manual F) (y : Pause F) (i ℓ t j : ℕ) :=
  lineTime (priorMap m y i) (oldStart a m y i) ℓ t j + 1 + Front.Look.toll m.1.2.1.2.2.2 y.1.1

theorem fixed_badgePast (u : Fixed F b₀) (q : Fixed F g₁) (j : Fixed F j₁) :
    Fixed F (fun i => badgePast (b₀ i) (g₁ i) (j₁ i)) :=
  ((Fixed.bit false).pair u).pair
    (q.pair ((q.fst.fst.fst.snd.fst.get (q.snd.fst.get j)).inc (.num 1)))

theorem fixed_priorMap {m : X → Manual F} {y : X → Pause F}
    (p : Fixed F m) (s : Fixed F y) (j : Fixed F j₁) :
    Fixed F (fun i => priorMap (m i) (y i) (j₁ i)) :=
  (p.fst.fst.pair p.fst.snd.fst).pair (p.snd.fst.pair
    ((fixed_badgePast s.fst.fst.snd.fst.snd.fst p.fst.fst.snd j).pair p.snd.snd))

theorem prior_floor (a : Data F) (m : Manual F) (y : Pause F) (i ℓ t j : ℕ) :
    let v := priorCost a m y i ℓ t j
    1 ≤ v ∧ access y.1.1.1.1.1 ≤ v ∧ m.1.2.1.2.2.2 ≤ v := by
  unfold priorCost Front.Look.toll
  dsimp only
  omega

end

end NR53.Reserve.Splice
