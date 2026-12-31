import NR53.BundleHopStep
import NR53.BundleLapPath
import NR53.SilentSheetRoll

/-! The excess of the expanded side over the representative file cancels at each transition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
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
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}

theorem save_idle (β t : ℕ) (s : Sides) (b : Directory) : Saves b β s s t t := by
  unfold Saves; omega

def sizeAt (s : Sides) (v : Bool) (β : ℕ) :=
  (sideAt s v).1.1 * (β+1)

theorem refund (q : Mem Bool) (v : Bool) (m : Organized b s) (β t : ℕ) :
    let y := putSide s v (gather q blank (sideAt s v).1)
    Saves b β s y (t + sizeAt s v β + sizeAt (contents b y) v β)
      (t + sizeAt (contents b s) v β) := by
  let z := gather q blank (sideAt s v).1
  have a := congrArg (fun k => k * (β+1)) (side_size s v z)
  have w := congrArg (fun k => k * (β+1))
    (side_size (contents b s) v (expand (choose b v) z.1))
  have e : z.1.1 * (β+1) ≤ (expand (choose b v) z.1).1.1 * (β+1) :=
    Nat.mul_le_mul_right _ ((m v).trim q).le
  dsimp only at a w ⊢
  rw [Nat.add_mul,Nat.add_mul] at a w
  unfold Saves listing sizeAt
  rw [contents_update,side_here]
  dsimp only [z] at a w e
  omega

theorem can_expand (c : Organized b s) (v : Bool) (k : ℕ) (l : 1 ≤ k) :
    listCost (choose b v) (sideAt s v).1 ≤ sizeAt (contents b s) v k := by
  rw [listCost_eq (c v),sizeAt,contents_side]
  have h := (c v).le
  rw [Nat.mul_succ]
  exact Nat.add_le_add ((Nat.le_mul_of_pos_right _ l)) h

/-! Replaying with just the surviving blocks produces the same ordered broadcast. The first pass supplies the new representative list. -/
def inspectAt (a : Data F) (h : Splice.Settings F) (f : LineUp F) (p : Tablet F) (d : Ids) :=
  dormant (Splice.entryAt a h f p d) h.1.2.2.2.2

def compactAt (a : Data F) (h : Splice.Settings F) (f : LineUp F) (p : Tablet F) (d : Ids) :=
  gather (inspectAt a h f p d) blank (sideAt f.2.2.2 (other h f)).1

theorem accepted_list (a : Data F) (h : Splice.Settings F) (f : LineUp F) (p : Tablet F) (d : Ids) :
    (accepted a h f p d).2.2.2 = putSide f.2.2.2 (other h f) (compactAt a h f p d) := rfl

theorem compact_same (t : Together a b) (o : Organized b f.2.2.2) (h : Splice.Settings F)
    (p : Tablet F) (d : Ids) :
    compactAt a h (virtual b f) p d =
      expand (choose b (other h f)) (compactAt a h f p d).1 := by
  change gather (inspectAt a h f p d) blank (sideAt (contents b f.2.2.2) (other h f)).1 = _
  rw [contents_side]
  exact filter_expand (o _).unique (t.tests _ (accepted a h f p d) _)

theorem compact_replay (t : Together a b) (o : Organized b f.2.2.2) (h : Splice.Settings F)
    (p : Tablet F) (d : Ids) :
    compactAt a h (presented f (replay b h f (accepted a h f p d))) p d =
      compactAt a h (virtual b f) p d := by
  change gather (inspectAt a h f p d) blank
      (sideAt (replay b h f (accepted a h f p d)) (other h f)).1 =
    gather (inspectAt a h f p d) blank (sideAt (contents b f.2.2.2) (other h f)).1
  rw [replay,side_here,part,accepted_list,side_here,contents_side]
  exact filter_again (o _).unique (t.tests _ (accepted a h f p d) _)

def toInbox (a : Data F) (h : Splice.Settings F) (f : LineUp F)
    (p : Tablet F) (d : Ids) (s : Shelf) :=
  broadcast (Splice.entryAt a h f p d) (rulesOf h) (priorityOf a h) (keyOf f) f.2.2.1 s.1

set_option maxHeartbeats 640000 in
theorem replay_same (t : Together a b) (o : Organized b f.2.2.2) (h : Splice.Settings F)
    (p : Tablet F) (d : Ids) :
    let z := accepted a h f p d
    virtual b (presented (accepted a h (presented f (replay b h f z)) p d) z.2.2.2) =
      accepted a h (virtual b f) p d := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · change toInbox a h f p d (compactAt a h (presented f (replay b h f
        (accepted a h f p d))) p d) = toInbox a h f p d (compactAt a h (virtual b f) p d)
    rw [compact_replay t o]
  change contents b (accepted a h f p d).2.2.2 =
    putSide (contents b f.2.2.2) (other h f) (compactAt a h (virtual b f) p d)
  rw [accepted_list,contents_update,compact_same t o]

/-! The two passes share a scalar upper bound. Each test of a discarded block is paid for by one old representative. -/
def postBase (a : Data F) (h : Splice.Settings F) (f : LineUp F) (t : ℕ) :=
  checkFee a h f + (amount h.1.2 (keyOf f) +
    feeAt (marksAt h f).1 h.1.2.2.2.2 (keyOf f) t)

theorem replay_fee (a : Data F) (b : Directory) (h : Splice.Settings F)
    (f z : LineUp F) (t : ℕ) :
    acceptFee a h (presented f (replay b h f z)) t = postBase a h f t +
      sizeAt (contents b z.2.2.2) (other h f) h.1.2.2.2.2 := by
  change postBase a h f t + sizeAt (replay b h f z) (other h f) _ = _
  rw [sizeAt,replay,side_here,sizeAt,contents_side]
  rfl

set_option maxHeartbeats 720000 in
theorem physical_accept (t₀ : Together a b) (o : Organized b f.2.2.2)
    (l : 1 ≤ h.1.2.2.2.2)
    (y : 0 < f.2.1.1.1) (r : Splice.ready a h f = true)
    (m : approval a h f t p d) :
    ∃ z n, Step a b h f z n (fileFee h f) ∧
      virtual b z = accepted a h (virtual b f) p d ∧ Organized b z.2.2.2 ∧
      Saves b h.1.2.2.2.2 f.2.2.2 z.2.2.2 n (acceptFee a h (virtual b f) t) := by
  let v := other h f
  let q := inspectAt a h f p d
  let z := accepted a h f p d
  let c := sizeAt (contents b z.2.2.2) v h.1.2.2.2.2
  let n := acceptFee a h f t + c
  have g : emit a h f = true := by simp [emit,y.ne',r]
  have u : preview a b h f z = replay b h f z := ite_eq_left g
  have s : Organized b z.2.2.2 := organized_update o v q
  let w := accepted a h (presented f (replay b h f z)) p d
  refine ⟨presented w z.2.2.2,n,?_,replay_same t₀ o h p d,s,refund q v o _ (postBase a h f t)⟩
  refine ⟨z,w,acceptFee a h f t,acceptFee a h (presented f (replay b h f z)) t,
    .accept y r m,?_,rfl,Nat.le_add_right ..,?_,?_⟩
  · rw [u]
    exact .accept y r m
  · rw [replay_fee]
    exact Nat.add_le_add_right (Nat.le_add_right ..) _
  · rw [work,ite_eq_left g]
    exact (can_expand s v _ l).trans (Nat.le_add_left ..)

/-! Each logical hop is implemented with the same next marks, vectors, notification order, and priority state. -/
theorem physical_hop (t₀ : Together a b) (o : Organized b f.2.2.2)
    (l : 1 ≤ h.1.2.2.2.2) (v : Hop a h (virtual b f) f' t j) :
    ∃ z n, Step a b h f z n j ∧ virtual b z = f' ∧ Organized b z.2.2.2 ∧
      Saves b h.1.2.2.2.2 f.2.2.2 z.2.2.2 n t := by
  cases v with
  | ring y r =>
    have u : emit a h f = false := by
      change f.2.1.1.1 = 0 at y
      simp [emit,y]
    refine ⟨reawaken a h f,_,⟨reawaken a h f,reawaken a h (presented f
      (preview a b h f (reawaken a h f))),_,_,.ring y r,.ring y r,rfl,le_rfl,le_rfl,?_⟩,
      rfl,o,save_idle ..⟩
    simp [work,u]
  | drop y r =>
    have u : emit a h f = false := by
      change Splice.ready a h f ≠ true at r
      simp [emit,r]
    refine ⟨takeOff a h f,_,⟨takeOff a h f,takeOff a h (presented f
      (preview a b h f (takeOff a h f))),_,_,.drop y r,.drop y r,rfl,le_rfl,le_rfl,?_⟩,
      rfl,o,save_idle ..⟩
    simp [work,u]
  | @accept p d t y r m =>
    exact physical_accept (t:=t) (p:=p) (d:=d) t₀ o l y r m

/-! Sum the corrections for the physical side lists over a complete traversal. No factor involving the number of batches appears. -/
theorem Saves.trans {s₀ s₁ s₂ : Sides} {β u v : ℕ} (m : Saves b β s₀ s₁ t u)
    (n : Saves b β s₁ s₂ k v) : Saves b β s₀ s₂ (t+k) (u+v) := by
  unfold Saves at *
  omega

theorem physical_route (t₀ : Together a b) (q : 1 ≤ h.1.2.2.2.2)
    (m : Roll a h p f f' l t j) (o : Organized b f''.2.2.2) (z : f = virtual b f'') :
    ∃ y k, Route a b h p f'' y l k j ∧ virtual b y = f' ∧ Organized b y.2.2.2 ∧
      Saves b h.1.2.2.2.2 f''.2.2.2 y.2.2.2 k t := by
  induction m generalizing f'' with
  | stop y =>
    rw [z] at y
    exact ⟨_,_,.stop y,z.symm,o,save_idle ..⟩
  | take d _ ih =>
    rw [z] at d
    obtain ⟨y,u,c,r,p₀,v⟩ := physical_hop (f:=touched a h p f'') t₀ o q d
    obtain ⟨w,t,d,r₀,o₀,z₀⟩ := ih p₀ r.symm
    exact ⟨_,_,.take c d,r₀,o₀,v.trans z₀⟩

theorem physical_march (t₀ : Together a b) (q : 1 ≤ h.1.2.2.2.2)
    (m : March a h f f' l t j) (o : Organized b f''.2.2.2)
    (z : f = overlay (readFlags a h p) (virtual b f'')) :
    ∃ y k, Route a b h p f'' y l k j ∧
      overlay (readFlags a h p) (virtual b y) = f' ∧ Organized b y.2.2.2 ∧
      Saves b h.1.2.2.2.2 f''.2.2.2 y.2.2.2 k t := by
  obtain ⟨v,l,r⟩ := m.realize p z
  obtain ⟨u,k,s,y,a₀,c⟩ := physical_route t₀ q l o rfl
  exact ⟨u,k,s,(congrArg _ y).trans r,a₀,c⟩

end NR53.Reserve.Bundle
