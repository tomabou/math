import NR53.ReserveReleased

/-! It suffices to mention each touched part or the old passive axis of its current group. Enumerating all axes at every union is unnecessary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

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

def Marked (R : Hubs D H) (M : Table F H (Fin n)) (d : Fin n → Prop) (e : Ids) :=
  ∀ g, Hubs.hit M d g →
    occurs e (M g).pin.val ∧ (¬(M g).wide → mentioned R e g)

theorem Released.merged (w : Delayed.Sheet E M)
    (m : Includes d₁ d₂) (v : Marked R M D₀ d₂) (g₀ : H) :
    Released R M (Hubs.merge M g₀ D₀) d₁ d₂ := by
  refine ⟨m,fun k y => ?_,fun i p q => ?_⟩
  · rw [Hubs.merge];split
    · trivial
    · exact y
  by_cases t : Hubs.hit M D₀ (R.ofAxis i)
  · by_cases a : (M (R.ofAxis i)).wide
    · have e : i = (M (R.ofAxis i)).pin := by
        by_contra c
        exact q ⟨w.touched _ a,by rw [ite_eq_left a];exact c⟩
      exact .inl (e.symm ▸ (v _ t).1)
    exact .inr ⟨a,by rw [Hubs.merge,ite_eq_left t];trivial,(v _ t).2 a⟩
  exact (q (by simpa only [permits,Hubs.merge,ite_eq_right t] using p)).elim

theorem Released.woken (h : ¬(M (R.ofAxis a)).live)
    (w : Delayed.Sheet E M) (d : Ids) (t : ℕ) (y : Fin n → F) :
    Released R M (wake R M a t y) d (pushId (addr R (R.ofAxis a)) d) := by
  refine ⟨Includes.push _ _,?_,?_⟩
  · intro k u; rw [wake_live h (w.touched _ u)];exact u
  intro i p q
  by_cases l : R.ofAxis i = R.ofAxis a
  · have v : occurs (pushId (addr R (R.ofAxis a)) d) (R.hub (R.ofAxis i)).val :=
      occurs_push.mpr (.inr (by rw [l];rfl))
    by_cases e : (wake R M a t y (R.ofAxis i)).wide
    · exact .inr ⟨mt (w.touched _) (by rwa [l]),e,_,v,R.own _⟩
    have c := p.2
    rw [ite_eq_right e] at c
    exact .inl (by rw [congrArg Fin.val c];exact v)
  exact (q (by simpa only [permits,wake_away l] using p)).elim

/-! Recover every newly eligible axis after a parent step or after publication, without inspecting the membership list of any already wide group. -/
namespace Implements
variable (m₀ : Implements R z₀ k v) (w₀ : Delayed.Sheet E v.M)

include m₀ w₀

theorem announced (p : (v.M g₀).pin = R.label v.M a)
    (r : occurs d a.val ∧ occurs d (card z₀ k a.val).1) :
    occurs d (v.M g₀).pin.val ∧ (¬(v.M g₀).wide → mentioned R d g₀) := by
  rw [m₀.card_eq] at r
  refine ⟨by rw [p];exact r.2,fun h => ⟨a,r.1,?_⟩⟩
  have e : R.leader v.M g₀ = R.leader v.M (R.ofAxis a) := (same_name w₀).mpr p
  have v₀ := w₀.eq e
  rw [w₀.alone g₀ h,w₀.alone _ (by rwa [← v₀])] at e
  exact e.symm

theorem pull_announced (a b : Fin n) (e : Ids) :
    Released R v.M (pull R v.M a b) e (jot z₀ k (jot z₀ k e a.val) b.val) := by
  apply Released.merged w₀ ((jot_more _).trans (jot_more _))
  rintro g (p|p)
  · exact m₀.announced w₀ (a:=a) p
      ⟨jot_more _ _ jot_has.1,jot_more _ _ jot_has.2⟩
  exact m₀.announced w₀ (a:=b) p jot_has

theorem many_announced (h : Mates D L a d) (g₀ : H) (e : Ids) :
    Released R v.M (Delayed.finish R v.M L a g₀) e (notes z₀ k d e) := by
  have t := notes_spec z₀ k d e
  unfold Delayed.finish
  split
  · apply Released.merged w₀ t.2.1
    intro g p
    obtain ⟨b,u,r⟩ := h.test.mp p
    have y := t.2.2 _ u
    rw [Nat.add_sub_cancel] at y
    exact m₀.announced w₀ (a:=b) r y
  · exact Released.static t.2.1

end Implements

end

/-! Charge each emitted pair for one directory traversal and two appends. This can be run on an existing nonempty work list. -/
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

theorem paid_jot (z : Paid F x Z T) (k : Paid F x K T) (d : Paid F x D T)
    (a : Paid F x N T) (h : Budget T) (b : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => jot (Z i) (K i) (D i) (N i)) T :=
  ((paid_card z k a h b).fst.pair (a.pair d)).thenFixed
    (Fixed.left.pushId (Fixed.right.fst.pushId Fixed.right.snd)) h

theorem paid_notes (z : Paid F x Z T) (k : Paid F x K T)
    (d : Paid F x D T) (e : Paid F x D' T) (b : Charge K D T) :
    Paid F x (fun i => notes (Z i) (K i) (D i) (D' i)) T := by
  apply (z.pair (k.pair (d.pair e))).seq
  apply NR53.Tape.paid_fold
    (a:=fun i => (Z i,K i,D i,D' i)) (ids:=D) (z:=D')
    (f:=fun i v j => jot (Z i) (K i) v (j-1)) b.time b.floor
    Paid.input.snd.snd.fst Paid.input.snd.snd.snd b.length
  have h : Budget (fun j : I × Ids × ℕ => (K j.1:ℝ)) := fun j => b.floor j.1
  have p := Paid.input (F:=F) (T:=fun j : I × Ids × ℕ => (K j.1:ℝ))
    (a:=fun j : I × Ids × ℕ => ((Z j.1,K j.1,D j.1,D' j.1),j.2.1,j.2.2))
  exact paid_jot p.fst.fst p.fst.snd.fst p.snd.fst
    (p.snd.snd.thenFixed (Fixed.var.dec (.num 1)) h) h (fun _ => le_rfl)

end

/-! Instrument exactly the ascent loop. At each true guard append two old headers to the work list before executing the same directory update. -/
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

abbrev Messenger (F : Type) := Climber F × Ids
def raiseMore (w : Messenger F) := check w.1
def forward (w : Messenger F) : Messenger F :=
  let z := w.1.1
  let k := w.1.2.1
  let i := w.1.2.2.1
  (liftOne w.1,jot z k (jot z k w.2 i) (boss z k i - 1))

def Calls (q : Index) (k i : ℕ) (z z' : Office F) (t : ℕ) (d e : Ids) :=
  Guard.Trace raiseMore forward (launch z q k i,d) t (launch z' q k i,e)

theorem calls_project {x y : Messenger F} (p : Guard.Trace raiseMore forward x t y) :
    Guard.Trace check liftOne x.1 t y.1 ∧ y.2.1 = x.2.1 + 4*t := by
  induction p with
  | halt h => exact ⟨.halt h,by simp⟩
  | more h _ ih =>
    refine ⟨.more h ih.1,?_⟩
    have v := ih.2
    simp only [forward,jot_size] at v
    omega

theorem Calls.base (h : Calls q k i z₀ z₁ t d₁ d₂) :
    Ascent q k i z₀ z₁ t := (calls_project h).1
theorem Calls.size (h : Calls q k i z₀ z₁ t d₁ d₂) :
    d₂.1 = d₁.1 + 4*t := (calls_project h).2

def dispatch (z : Office F) (q : Index) (k i : ℕ) :=
  neighbors z.1.1 q (corrected z k i) i

def reports (z : Office F) (q : Index) (k i : ℕ) (d : Ids) :=
  notes z k (dispatch z q k i) d

theorem reports_le :
    (reports z₀ q k i d).1 ≤ d.1 + 2*(degree q (i+1)+1) := by
  rw [reports,(notes_spec ..).1]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 neighbor_length) _

end

/-! The charged guard is unchanged. Per traversed edge the program emits four indices and charges the corresponding root searches. -/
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

def toll (w : Messenger F) := depth w.1

theorem toll_one : Budget (toll (F:=F)) := fun i => depth_one i.1

theorem more_cost : Paid F id (raiseMore (F:=F)) toll :=
  Paid.input.fst.seq (check_cost.pull Prod.fst)

theorem forward_cost : Paid F id (forward (F:=F)) toll := by
  have h := Paid.input (F:=F) (a:=@id (Messenger F)) (T:=toll)
  have b := h.fst.fst
  have a := h.fst.snd.snd.fst
  have k := h.fst.snd.fst
  have e : ∀ w : Messenger F, (w.1.2.1:ℝ) ≤ toll w := fun _ => by simp [toll,depth]
  have j := (paid_boss b k a toll_one e).thenFixed (Fixed.var.dec (.num 1)) toll_one
  have u := paid_jot b k h.snd a toll_one e
  exact (h.fst.seq (lift_cost.pull Prod.fst)).pair (paid_jot b k u j toll_one e)

theorem paid_calls {W : I → Office F} {L C : I → ℕ}
    (h : ∀ i, Calls (Q i) (K i) (N i) (Z i) (W i) (L i) (D i) (D' i))
    (f : ∀ i, L i ≤ C i)
    (e : ∀ i, ((L i:ℝ)+1)*((K i:ℝ)+1) ≤ T i)
    (c : Paid F x C T) (d : Paid F x D T)
    (p : Paid F x (fun i => launch (Z i) (Q i) (K i) (N i)) T) :
    Paid F x (fun i => (W i,D' i)) T := by
  have w := Guard.trace_paid (b:=forward) toll_one (fun _ => rfl) more_cost forward_cost
    (fun i => (launch (Z i) (Q i) (K i) (N i),D i))
    (fun i => (launch (W i) (Q i) (K i) (N i),D' i)) L C h f
  exact ((p.pair d).pair c).seq ((w.fst.fst.pair w.snd).mono e)

end

/-! The augmented command projects to the original transaction and appends at most four times its degree and movement allowance. -/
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

def Broadcast (q : Index) (k i : ℕ) (z z' : Office F) (t : ℕ) (d e : Ids) :=
  t ≤ capacity z ∧ ∃ w f, Calls q k i z w t d f ∧ z' = commit w q k i ∧
    e = reports w q k i f

theorem Broadcast.base (h : Broadcast q k i z₀ z₁ t d₁ d₂) :
    DoneAt q k i z₀ z₁ t := by
  obtain ⟨l,z,_,a,c,_⟩ := h
  exact ⟨⟨z,a.base,c⟩,l⟩

theorem Broadcast.bound (h : Broadcast q k i z₀ z₁ t d₁ d₂) :
    d₂.1 ≤ d₁.1 + 4*feeAt q k i t := by
  obtain ⟨_,z,f,a,_,rfl⟩ := h
  have v : degree q (i+1)+t+2 ≤ feeAt q k i t :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact reports_le.trans (by have m := a.size;omega)

theorem Implements.ready_list (m₀ : Implements R z₀ k v)
    (g : Delayed.Frame E v.M v.L v.order) (p : R.permits v.M a)
    (s : ¬Pressure D R v.M v.L v.order a) (c : ¬v.L.used a)
    (u : Covers D q v.L a (R.ray v.M a)) :
    Mates D (v.L.add a (R.ray v.M a)) a (dispatch z₀ q k a.val) := by
  have e := m₀.writes.parent_key g p
  simp only [dispatch,corrected,boss,m₀.card_eq]
  exact m₀.writes.mates (m₀.writes.corrected g p e) u (E.source _ (g.issue p s)) c

end

end NR53.Reserve
