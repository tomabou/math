import NR53.ReserveEntryQuery
import NR53.ReserveDirect
import NR53.ReserveInvite
import NR53.ReserveSideCost
import NR53.ReservePaceBound
import NR53.ReserveRename
import NR53.ReserveGrants

/-! A whole bin of initial tests, including delivery and comparisons, is paid by the sum of per-axis query charges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}

section
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}
variable {M₁ M₂ : I → Mem Bool} {Z₁ Z₂ : I → Mem ℕ}

theorem paid_directPass (w : Paid F x W T) (p : Paid F x P T) (r : Paid F x A₁ T)
    (b : Paid F x M₁ T) (d : Paid F x D T)
    (h : Budget T)
    (y : ∀ i, (NR53.Tape.expense (D i) (queryCharge (W i) (P i).1 (M₁ i)):ℝ) ≤ T i) :
    Paid F x (fun i => directPass (W i) (P i) (A₁ i) (M₁ i) (D i)) T := by
  apply (w.pair (p.pair (r.pair (b.pair d)))).seq
  let z := fun i => (W i,P i,A₁ i,M₁ i,D i)
  refine paid_deliver (x:=z) (D:=D) (H₁:=fun _ => silent) (A₁:=A₁)
    (u:=fun i => queryCharge (W i) (P i).1 (M₁ i))
    (f:=fun i => entryAt (W i) (P i) (M₁ i))
    Paid.input.snd.snd.fst (fixed_silent.paid z h)
    Paid.input.snd.snd.snd.snd h (fun i j => by unfold queryCharge queryFee;omega) y ?_
  exact paid_entryAt Paid.input.fst.fst Paid.input.fst.snd.fst
    Paid.input.fst.snd.snd.snd.fst Paid.input.snd (fun _ => le_rfl)

/-! The second pass only checks one slot and reads two name arrays per index. The first pass already pays for the bin length. -/
theorem fixed_blocks (r : Fixed F r₂) (p : Fixed F v₂) (i : Fixed F i₁) :
    Fixed F (fun j => blocks (r₂ j) (v₂ j) (i₁ j)) :=
  (p.snd.eq (.num 0)).neg.both ((r.get i).lt (r.get p.fst))

theorem fixed_relay (w : Fixed F w₂) (p : Fixed F p₂) (r : Fixed F r₂)
    (b : Fixed F b₁) (o : Fixed F s₂) {t₃ : X → Mem ℕ} (n : Fixed F t₃)
    (u : Fixed F h₂) (i : Fixed F i₁) :
    Fixed F (fun j => relayAt (w₂ j) (p₂ j) (r₂ j) (b₁ j) (s₂ j) (t₃ j) (h₂ j) (i₁ j)) := by
  have a := fixed_room w.fst.fst i
  have e := ((fixed_allowed p i).both (fixed_indirect p.fst b i)).both
    (fixed_blocks r (u.snd.get a) i).neg
  exact a.pair (i.pair (e.branch (n.get (o.get i)) (.num 0)))

theorem paid_notifyRank (w : Paid F x W T) (p : Paid F x P T) (r : Paid F x A₁ T)
    (b : Paid F x M₁ T) (o : Paid F x Z₁ T) (n : Paid F x Z₂ T) (d : Paid F x D T)
    (h : Budget T) (l : ∀ i, ((D i).1:ℝ) ≤ T i)
    (y : ∀ i, (NR53.Tape.expense (D i) (queryCharge (W i) (P i).1 (M₁ i)):ℝ) ≤ T i) :
    Paid F x (fun i => notifyRank (W i) (P i) (A₁ i) (M₁ i) (Z₁ i) (Z₂ i) (D i)) T := by
  let u := fun i => directPass (W i) (P i) (A₁ i) (M₁ i) (D i)
  let z := fun i => (W i,P i,A₁ i,M₁ i,Z₁ i,Z₂ i,u i,D i)
  have j := paid_directPass w p r b d h y
  apply (w.pair (p.pair (r.pair (b.pair (o.pair (n.pair (j.pair d))))))).seq
  refine paid_deliver (x:=z) (D:=D) (H₁:=u) (A₁:=A₁) (u:=fun _ _ => 1)
    (f:=fun i => relayAt (W i) (P i) (A₁ i) (M₁ i) (Z₁ i) (Z₂ i) (u i))
    Paid.input.snd.snd.fst Paid.input.snd.snd.snd.snd.snd.snd.fst
    Paid.input.snd.snd.snd.snd.snd.snd.snd h (fun _ _ => le_rfl)
      (fun i => by simpa [NR53.Tape.expense] using l i) ?_
  let J := (Queue F × Policy F × Mem ℕ × Mem Bool × Mem ℕ × Mem ℕ × Inbox × Ids) × ℕ
  have v := Fixed.var (F:=F) (X:=J)
  have m := v.fst.snd.snd.snd
  exact (fixed_relay v.fst.fst v.fst.snd.fst v.fst.snd.snd.fst m.fst m.snd.fst
    m.snd.snd.fst m.snd.snd.snd.fst v.snd).paid _ (fun _ => by simp)

end

/-! The two scans on admission are linear in the length of the bin, including the side and velocity tests. -/
theorem fixed_selected (c : Fixed F c₂) (b : Fixed F b₂) (i : Fixed F i₁) :
    Fixed F (fun x => selected (c₂ x) (b₂ x) (i₁ x)) := by
  have v := rate_cost c.fst i
  have h := i.lt c.snd.fst
  exact ((v.le (.int 1)).both ((Fixed.int 1).le v)).both (b.branch h h.neg)

theorem paid_invite (c : Paid F x C T) (s : Paid F x Y₁ T) (d : Paid F x D T)
    (h : Budget T) (u : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => invite (C i) (Y₁ i) (D i)) T := by
  apply (c.pair (s.pair d)).seq
  let y := fun i => (C i,Y₁ i,D i)
  have m (b : Bool) : Paid F y
      (fun i => gather (selected (C i) b) (sideAt (Y₁ i) b) (D i)) T := by
    refine paid_gather (f:=fun i => selected (C i) b) (V:=fun _ => 1)
      ((fixed_side Fixed.var.snd.fst (.bit b)).paid y h) Paid.input.snd.snd h
        (fun _ => le_rfl) (by simpa using u) ?_
    exact (fixed_selected Fixed.var.fst.fst (.bit b) Fixed.right).paid _ (fun _ => le_rfl)
  exact (m true).pair (m false)

end

/-! Physical execution of a whole bin. Only arrays and counts are read. The cost index includes the two initial passes, the controller, and the update of parent names. -/
section
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}
variable {s₀ s₁' s₂' : Shelf} {f₂ : ℕ → Bool} {t₂ : Bool}
variable {sₐ s_b : Sides} {cₐ c_b : Bool}
variable {y₀ y₁ y₂ : Foyer F}
variable {rₐ r_b r_c : Mem ℕ} {bₐ : Mem Bool}

abbrev Rulebook (F : Type) := (Config F × Bins × ℕ) × Mem ℕ × Mem Bool × Mem ℕ × Shifts F
abbrev Cursor (F : Type) := Work F × Sides × Mem ℕ

def policyFor (c : Rulebook F) (z : Cursor F) (d : Ids) : Policy F :=
  (c.1.1,c.1.2.1,markAll z.1.1 d)

def batchStart (c : Rulebook F) (z : Cursor F) (d : Ids) : Foyer F :=
  let w := enqueue z.1.2 d
  (w,notifyRank w (policyFor c z d) c.2.1 c.2.2.1 c.2.2.2.1 z.2.2 d,invite c.1.1 z.2.1 d)

def logEnd (w : Queue F) := w.1.1.1.2.2

def batchEnd (c : Rulebook F) (z : Cursor F) (d : Ids) (y : Foyer F) : Cursor F :=
  (((policyFor c z d).2.2,y.1),y.2.2,
    rename c.1.1 c.2.2.2.2 y.1.1.1.1 (logEnd z.1.2) d z.2.2)

def startBill (c : Rulebook F) (z : Cursor F) (d : Ids) :=
  NR53.Tape.expense d (queryCharge z.1.2 c.1.1 c.2.2.1)

def rankFee (c : Rulebook F) (z : Cursor F) (d : Ids) (y : Foyer F) (k : ℕ) :=
  d.1 + startBill c z d + k + (logEnd y.1 - logEnd z.1.2) + 1

def RankAction (c : Rulebook F) (d : Ids) (z z' : Cursor F) (t : ℕ) :=
  ∃ y k, EmptyBoth (policyFor c z d) c.2.1 c.1.2.2 (batchStart c z d) y k ∧
    z' = batchEnd c z d y ∧ t = rankFee c z d y k

def noPins (z : Cursor F) : Foyer F := (z.1.2,silent,z.2.1)

theorem Choose.incr (e : Choose p₀ w₀ w₁ t) (i : ℕ) :
    degree w₀.1.2 i ≤ degree w₁.1.2 i := by
  cases e with
  | discard => exact le_rfl
  | send _ q =>
    dsimp only
    rw [q.1]
    exact (admit_more ..).bigger i

theorem Beat.incr (e : Beat p₀ r y₀ y₁ t) (i : ℕ) :
    degree y₀.1.1.2 i ≤ degree y₁.1.1.2 i := by
  unfold Beat at e
  split at e
  · rw [e.2.1]
    unfold wakeFront ringAt
    split <;> exact le_rfl
  obtain ⟨_,h,_⟩ := e
  exact h.incr i

theorem Pace.incr (e : Pace p₀ r y₀ y₁ k t) (i : ℕ) :
    degree y₀.1.1.2 i ≤ degree y₁.1.1.2 i := by
  induction e with
  | stop => exact le_rfl
  | take h _ ih => exact (h.incr i).trans ih

variable {zₐ z_b z_c : Cursor F} {pₐ : Rulebook F}

theorem RankAction.incr (e : RankAction pₐ d zₐ z_b t) (i : ℕ) :
    degree zₐ.1.2.1.2 i ≤ degree z_b.1.2.1.2 i := by
  obtain ⟨y,k,⟨_,h,_⟩,rfl,_⟩ := e
  exact h.incr i

theorem RankAction.positive (e : RankAction pₐ d zₐ z_b t) : 1 ≤ t := by
  obtain ⟨y,k,_,_,rfl⟩ := e
  exact Nat.succ_pos _

end

/-! A single program handles both ordinary and unrestricted bins, computing its own bound for the inner loop and updating only the current suffix. -/
section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}
variable {V₁ V₂ : I → Foyer F} {f₃ : X → Foyer F}
variable {M₁ M₂ : I → Mem Bool} {Z₁ Z₂ : I → Mem ℕ}
variable {Sₐ : I → Shifts F} {sₐ : X → Shifts F}
variable {Cₐ : I → Rulebook F} {G₁ G₂ : I → Cursor F} {g₁ : X → Cursor F}
  {b₃ : X → Rulebook F}

theorem paid_policyFor (c : Paid F x Cₐ T) (d : Paid F x D T) (z : Paid F x G₁ T)
    (h : Budget T) (l : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F x (fun i => policyFor (Cₐ i) (G₁ i) (D i)) T :=
  c.fst.fst.pair (c.fst.snd.fst.pair (paid_markAll z.fst.fst d h l))

theorem paid_batchStart (c : Paid F x Cₐ T) (d : Paid F x D T) (z : Paid F x G₁ T)
    (h : Budget T) (l : ∀ i, ((D i).1:ℝ) ≤ T i)
    (g : ∀ i, (startBill (Cₐ i) (G₁ i) (D i):ℝ) ≤ T i) :
    Paid F x (fun i => batchStart (Cₐ i) (G₁ i) (D i)) T := by
  have w := paid_enqueue z.fst.snd d h l
  have t := paid_notifyRank w (paid_policyFor c d z h l) c.snd.fst c.snd.snd.fst
    c.snd.snd.snd.fst z.snd.snd d h l g
  exact w.pair (t.pair (paid_invite c.fst.fst z.snd.fst d h l))

theorem paid_batchEnd (c : Paid F x Cₐ T) (d : Paid F x D T) (z : Paid F x G₁ T)
    (v : Paid F x V₁ T) (h : Budget T) (l : ∀ i, ((D i).1:ℝ) ≤ T i)
    (g : ∀ i, ((logEnd (V₁ i).1 - logEnd (G₁ i).1.2:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => batchEnd (Cₐ i) (G₁ i) (D i) (V₁ i)) T := by
  have a := paid_rename c.fst.fst c.snd.snd.snd.snd v.fst.fst.fst.fst
    z.fst.snd.fst.fst.fst.snd.snd d z.snd.snd h l g
  exact ((paid_policyFor c d z h l).snd.snd.pair v.fst).pair (v.snd.snd.pair a)

theorem paid_rankAction (e : ∀ i, RankAction (Cₐ i) (D i) (G₁ i) (G₂ i) (L i))
    (q : ∀ i, 1 ≤ (Cₐ i).1.1.2.2.2) (c : Paid F x Cₐ T) (d : Paid F x D T)
    (z : Paid F x G₁ T) (b : ∀ i, (L i:ℝ) ≤ T i) : Paid F x G₂ T := by
  have h : Budget T := fun i => le_trans (by exact_mod_cast (e i).positive) (b i)
  choose y k m f a using e
  have l (i) : ((D i).1:ℝ) ≤ T i := by
    apply le_trans _ (b i)
    rw [a i]
    exact Nat.cast_le.mpr (by unfold rankFee;omega)
  have v := paid_batchStart c d z h l (fun i => le_trans (Nat.cast_le.mpr
    (by rw [a i];unfold rankFee;omega)) (b i))
  have t := paid_emptyBoth m q (paid_policyFor c d z h l) c.snd.fst c.fst.snd.snd v
    (fun i => le_trans (by rw [a i]; exact_mod_cast
      (show k i + 1 ≤ rankFee (Cₐ i) (G₁ i) (D i) (y i) (k i) by unfold rankFee;omega)) (b i))
  exact (paid_batchEnd c d z t h l (fun i => le_trans (Nat.cast_le.mpr
    (by rw [a i];unfold rankFee;omega)) (b i))).congr fun i => (f i).symm

/-! A real counted loop for all ranks. The trace of state transitions is used only to verify the loop body and accumulated run time. -/
inductive Sequence (p : Rulebook F) (d : Bins) (z : Cursor F) :
    ℕ → Cursor F → ℕ → Prop where
  | init : Sequence p d z 0 z 0
  | next {l k t : ℕ} {y y' : Cursor F} : Sequence p d z l y t →
      RankAction p (d l) y y' k → Sequence p d z (l+1) y' (t+k)

abbrev StepCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (((Rulebook F × Bins) × ℕ) × Cursor F) (Cursor F)

structure Fits (p : StepCode F) (C : ℕ) : Prop where
  each : ∀ (c : Rulebook F) (d : Bins) (i : ℕ) (y y' : Cursor F) (k : ℕ),
    1 ≤ c.1.1.2.2.2 → RankAction c (d i) y y' k →
    (p.run (((c,d),i),y)).1 = y' ∧ (p.run (((c,d),i),y)).2 ≤ C*k

structure OneBin (F : Type) [Field F] [DecidableEq F] where
  c : Rulebook F
  d : Bins
  i : ℕ
  y : Cursor F
  z : Cursor F
  k : ℕ
  height : 1 ≤ c.1.1.2.2.2
  step : RankAction c (d i) y z k

theorem rank_body (F : Type) [Field F] [DecidableEq F] :
    ∃ p : StepCode F, ∃ C, Fits p C := by
  have h := Paid.input (F:=F) (T:=fun i : OneBin F => (i.k:ℝ))
    (a:=fun i => (((i.c,i.d),i.i),i.y))
  have v : Budget (fun i : OneBin F => (i.k:ℝ)) := fun i => by dsimp only;exact_mod_cast i.step.positive
  have d := h.fst.thenFixed (Fixed.left.snd.get Fixed.right) v
  obtain ⟨p,C,g⟩ := paid_rankAction (fun i : OneBin F => i.step) (fun i : OneBin F => i.height)
    h.fst.fst.fst d h.snd (fun _ => le_rfl)
  refine ⟨p,C,⟨fun c d i y z k l e => ?_⟩⟩
  have f := g ⟨c,d,i,y,z,k,l,e⟩
  dsimp only at f
  exact ⟨f.1,by exact_mod_cast f.2⟩

theorem Sequence.execute {p : StepCode F} {C : ℕ} {c : Rulebook F}
    {d : Bins} {z z' : Cursor F}
    (e : Sequence c d z k z' t) (f : Fits p C) (l : 1 ≤ c.1.1.2.2.2) :
    (iterations p.run (c,d) z k).1 = z' ∧
    (iterations p.run (c,d) z k).2 ≤ 1+(C+2)*t := by
  induction e with
  | init => simp [iterations]
  | next _ h ih =>
    obtain ⟨a,b⟩ := f.each _ _ _ _ _ _ l h
    simp only [iterations,ih.1]
    have := h.positive
    refine ⟨a,?_⟩
    rw [mul_add,add_mul C 2]
    nlinarith [ih.2]

theorem paid_sequence (e : ∀ i, Sequence (Cₐ i) (U i) (G₁ i) (N i) (G₂ i) (L i))
    (l : ∀ i, 1 ≤ (Cₐ i).1.1.2.2.2) :
    Paid F (fun i => (((Cₐ i,U i),N i),G₁ i)) G₂ (fun i => (L i:ℝ)+1) := by
  obtain ⟨p,C,g⟩ := rank_body F
  refine ⟨.loop p,C+2,fun i => ?_⟩
  obtain ⟨a,b⟩ := (e i).execute g (l i)
  refine ⟨a,?_⟩
  dsimp only
  exact_mod_cast (b.trans (show 1+(C+2)*L i ≤ (C+2)*(L i+1) by rw [mul_add];omega))

end

end NR53.Reserve
