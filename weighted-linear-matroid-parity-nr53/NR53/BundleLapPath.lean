import NR53.BundleHopStep
import NR53.SilentSheetUnit

/-! Prepare only the relevant retained child list, using the actual acceptance bit. -/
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

theorem paid_preview (a : Paid F x (fun i => dropGrid (B i)) T)
    (p : Paid F x B₀ T) (m : Paid F x M T) (r : Paid F x E₁ T) (z : Paid F x E₂ T)
    (v : ∀ i, Available (M i) (E₁ i) (ℓ i) (T i))
    (w : ∀ i, (work (B i) (B₀ i) (M i) (E₁ i) (E₂ i):ℝ) ≤ T i) :
    Paid F x (fun i => preview (B i) (B₀ i) (M i) (E₁ i) (E₂ i)) T := by
  have e : Budget T := fun i => (v i).time
  have q := paid_ready (B:=B) a m r v
  have y : Paid F x (fun i => emit (B i) (M i) (E₁ i)) T :=
    (r.snd.fst.fst.fst.pair q).thenFixed ((Fixed.left.eq (.num 0)).neg.both Fixed.right) e
  have l := r.snd.fst.fst.thenFixed (fixed_peek Fixed.var) e
  have h := (m.fst.snd.pair l).thenFixed (fixed_across Fixed.left Fixed.right) e
  have t := (z.snd.snd.snd.pair h).thenFixed (fixed_side Fixed.left Fixed.right) e
  have g : Paid F x (fun i => choose (B₀ i) (other (M i) (E₁ i))) T :=
    (h.pair p).thenFixed (Fixed.left.branch Fixed.right.fst Fixed.right.snd) e
  apply Paid.choose e y
  · let J := {i // emit (B i) (M i) (E₁ i) = true}
    let u := fun j : J => j.val
    have l₀ (j : J) :
        (listCost (choose (B₀ j) (other (M j) (E₁ j))) (part (M j) (E₁ j) (E₂ j)):ℝ) ≤ T j :=
      by simpa only [work,ite_eq_left j.property] using w j
    have k := paid_expand (g.pull u) (t.fst.pull u) (fun j => e j.val) l₀
    exact ((h.pull u).pair k).thenFixed
      (fixed_putSide (fixed_blank.pair fixed_blank) Fixed.left Fixed.right) (fun i => e i.val)
  · exact ((fixed_blank.pair fixed_blank).paid x e).pull Subtype.val

/-! One executable step computes the preliminary transition and the replay. Both calls are charged. -/
theorem line_mono (h : Splice.Settings F) (f : LineUp F) (ℓ j : ℕ)
    (e : k ≤ t) : lineTime h f ℓ k j ≤ lineTime h f ℓ t j :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ e) _

theorem Step.positive (d : Step a b h f f' t j) : 0 < t := by
  obtain ⟨_,_,_,_,y,_,_,u,_⟩ := d
  exact lt_of_lt_of_le y.positive u

theorem Step.fee (d : Step a b h f f' t j) (ℓ : ℕ) : 1 ≤ lineTime h f ℓ t j :=
  Nat.le_trans d.positive ((Nat.le_mul_of_pos_right _ (line_pos h f ℓ)).trans (Nat.le_add_right ..))

set_option maxHeartbeats 800000 in
theorem paid_step (d : ∀ i, Step (B i) (B₀ i) (M i) (E₁ i) (E₂ i) (R₁ i) (R₂ i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (p : Paid F x B₀ T)
    (m : Paid F x M T) (f : Paid F x E₁ T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (l : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (g : ∀ i, (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ) ≤ T i) :
    Paid F x E₂ T := by
  choose y z n o a c eq u v s using d
  have e (i) := (Nat.cast_le (α:=ℝ)).mpr (line_mono (M i) (E₁ i) (ℓ i) (R₂ i) (u i))
  have q := paid_hop a h b m f r w l (fun i => (e i).trans (g i))
  have j := paid_preview (B:=B) b p m f q
    (fun i => (a i).available ((e i).trans (g i))) (fun i =>
      (Nat.cast_le.mpr ((s i).trans ((Nat.le_mul_of_pos_right _ (line_pos (M i) (E₁ i) (ℓ i))).trans
        (Nat.le_add_right _ (R₂ i))))).trans (g i))
  have y' := paid_hop c h b m (f.fst.pair (f.snd.fst.pair (f.snd.snd.fst.pair j))) r w l
    (fun i => (Nat.cast_le.mpr (line_mono (M i) (E₁ i) (ℓ i) (R₂ i) (v i))).trans (g i))
  exact (y'.fst.pair (y'.snd.fst.pair (y'.snd.snd.fst.pair q.snd.snd.snd))).congr
    (fun i => (eq i).symm)

/-! The shared flag overlay is read once for the physical step. Both passes receive that same value. -/
theorem Step.available (r : Step a b h f f' t j) (v : (lineTime h f ℓ₀ t j:ℝ) ≤ τ) :
    Available h f ℓ₀ τ := by
  obtain ⟨_,_,_,_,m,_,_,e,_⟩ := r
  exact m.available ((Nat.cast_le.mpr (line_mono _ _ _ _ e)).trans v)

theorem Step.follow (d : Step a b h f f' t j) (ℓ k b : ℕ) :
    lineTime h f ℓ t j + lineTime h f' ℓ k b = lineTime h f ℓ (t+k) (j+b) := by
  have p := d.height
  unfold lineHeight at p
  unfold lineTime lineRate perTest lengthFee
  rw [p]
  ring

theorem paid_local (d : ∀ i, Step (B i) (B₀ i) (M i) (touched (B i) (M i) (U i) (E₁ i))
      (E₂ i) (R₁ i) (R₂ i))
    (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T) (b₀ : Paid F x B₀ T)
    (u : Paid F x U T) (f : Paid F x E₁ T)
    (r : Paid F x V T) (w : Paid F x ℓ T) (l : ∀ i, 1 ≤ (M i).1.2.2.2.2)
    (a : ∀ i, (U i).1.1.1 = lineHeight (E₁ i))
    (g : ∀ i, (lineTime (M i) (E₁ i) (ℓ i) (R₁ i) (R₂ i):ℝ) ≤ T i) :
    Paid F x E₂ T := by
  have v (i) := (d i).available (ℓ₀:=ℓ i) (τ:=T i) (g i)
  have y := paid_touch (B:=B) b u m.fst.snd.snd.snd.snd f
    (fun i => by rw [a];exact (v i).key) (fun i => (v i).parents)
  exact paid_step d h b b₀ m y r w l g

/-! Repeat the physical operation until both queues empty, without exposing logical shelves. -/
inductive Route (a : Data F) (b : Directory) (h : Splice.Settings F) (p : Tablet F) :
    LineUp F → LineUp F → ℕ → ℕ → ℕ → Prop where
  | stop {f : LineUp F} : checking f = false → Route a b h p f f 0 0 0
  | take {f f' f'' : LineUp F} {l t j k c : ℕ} :
    Step a b h (touched a h p f) f' t j → Route a b h p f' f'' l k c → Route a b h p f f'' (l+1) (t+k) (j+c)

theorem Route.start (d : Route a b h p f f' l t j) (v : checking f = false) : f' = f := by
  cases d with
  | stop => rfl
  | take y =>
    have q : checking f = true := y.busy
    exact absurd q (by simp [v])

theorem Route.next (d : Route a b h p f f' l t j) (v : checking f = true) :
    ∃ z k c g e, Step a b h (touched a h p f) z k c ∧ Route a b h p z f' (l-1) g e ∧
      t = k+g ∧ j = c+e ∧ 0 < l := by
  cases d with
  | stop y => exact absurd v (by simp [y])
  | take y w => exact ⟨_,_,_,_,_,y,w,rfl,rfl,Nat.succ_pos _⟩

theorem Route.filtered (r : Route a b h p f f' l t j) : Head.Filtered f.2.2.2 f'.2.2.2 := by
  induction r with
  | stop => exact Head.Filtered.refl _
  | take w _ ih => exact w.shrinks.trans ih

theorem Route.size (r : Route a b h p f f' l t j) : l ≤ t := by
  induction r with
  | stop => exact le_rfl
  | take v _ ih => have := v.positive;omega

end NR53.Reserve.Bundle
