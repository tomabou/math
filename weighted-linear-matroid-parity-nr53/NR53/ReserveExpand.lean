import NR53.ReserveTell
import NR53.ReserveReleased

/-! The coverage invariant for the candidate stack. Unread parts may be represented by one item until the first scan of their whole bucket. -/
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

section
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}

abbrev Agenda := Ids × Mem Bool
def waiting (R : Hubs D H) (M : Table F H (Fin n)) (d : Agenda) (i : Fin n) :=
  occurs d.1 i.val ∨ (M (R.ofAxis i)).wide ∧ d.2 (addr R (R.ofAxis i)) = false ∧
    mentioned R d.1 (R.ofAxis i)

structure Pending (R : Hubs D H) (M : Table F H (Fin n)) (A : Set (Fin n)) (d : Agenda) :
    Prop where
  stamped : ∀ g, d.2 (addr R g) = true → (M g).wide
  all : ∀ i ∈ A, R.permits M i → waiting R M d i

theorem Pending.follows (p : Pending R M A (d₁,Y₀))
    (g : Released R M N d₁ d₂) (a : B ⊆ A) :
    Pending R N B (d₂,Y₀) := by
  refine ⟨fun _ h => g.wide _ (p.stamped _ h),?_⟩
  intro i l v
  by_cases u : R.permits M i
  · rcases p.all i (a l) u with e|⟨b,c,r⟩
    · exact .inl (g.keep _ e)
    exact .inr ⟨g.wide _ b,c,r.more g.keep⟩
  rcases g.each i v u with e|⟨b,c,r⟩
  · exact .inl e
  exact .inr ⟨c,Bool.eq_false_iff.mpr (mt (p.stamped _) b),r⟩

theorem Pending.grant (p : Pending R M A (d₁,Y₀))
    (h : ∀ i ∈ B, i ∈ A ∨ occurs d₂ i.val) (e : Includes d₁ d₂) :
    Pending R M B (d₂,Y₀) :=
  ⟨p.stamped,fun _ v a => (h _ v).elim
    (fun b => (p.follows (Released.static e) (Set.Subset.refl _)).all _ b a) Or.inl⟩

end

/-! Remove one index from a work stack and add a bucket with one charged push per member. Existing entries are never copied. -/
def pop (d : Ids) : Ids := (d.1-1,d.2)
def peek (d : Ids) := d.2 (d.1-1)
def loadBin (d e : Ids) := NR53.Tape.fold (fun a j => pushId j a) d e

theorem pop_size (h : 0 < d.1) : (pop d).1 + 1 = d.1 := Nat.sub_add_cancel h

theorem pop_iff (h : 0 < d.1) :
    occurs d i ↔ occurs (pop d) i ∨ peek d = i := by
  simp only [occurs,pop,peek]
  exact (by simpa only [Nat.sub_add_cancel h] using
    (Nat.exists_lt_succ_right (n:=d.1-1) (p:=fun l => d.2 l = i)))

theorem load_size (d e : Ids) : (loadBin d e).1 = d.1+e.1 := by
  obtain ⟨m,f⟩ := e
  induction m with
  | zero => rfl
  | succ m ih =>
    change (loadBin d (m,f)).1+1 = _
    rw [ih];rfl

theorem load_iff : occurs (loadBin d₁ d₂) i ↔ occurs d₁ i ∨ occurs d₂ i := by
  obtain ⟨m,f⟩ := d₂
  induction m with
  | zero =>
    change occurs d₁ i ↔ occurs d₁ i ∨ ∃ l < 0, f l = i
    simp
  | succ m ih =>
    change occurs (pushId (f m) (loadBin d₁ (m,f))) i ↔ occurs d₁ i ∨ ∃ l < m+1, f l = i
    rw [occurs_push,ih,Nat.exists_lt_succ_right,or_assoc];rfl

/-! An item triggers a bucket scan precisely when its own original part has become wide and has not been scanned before. -/
section
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}

def axisCount (z : Office F) := z.1.1.1.1.1
def room (z : Office F) (i : ℕ) := z.1.1.1.2.1 i

def grow (z : Office F) (k : ℕ) (d : Agenda) : Bool :=
  let i := peek d.1
  decide (i < axisCount z) && (card z k i).2.2 && !(d.2 (room z i))

def expand (B : Bins) (z : Office F) (k : ℕ) (d : Agenda) : Agenda :=
  let i := room z (peek d.1)
  if grow z k d then (loadBin (pop d.1) (B i),store d.2 i true)
  else (pop d.1,d.2)

def added (B : Bins) (z : Office F) (k : ℕ) (d : Agenda) :=
  if grow z k d then (B (room z (peek d.1))).1 else 0

theorem expand_size (h : 0 < a₀.1.1) :
    (expand B₀ z₀ k a₀).1.1 + 1 = a₀.1.1 + added B₀ z₀ k a₀ := by
  have l := pop_size h
  unfold expand added
  split
  · simp only [load_size];omega
  · simp only [Nat.add_zero];exact l

theorem expand_keeps : Includes (pop a₀.1) (expand B₀ z₀ k a₀).1 := by
  unfold expand;split
  · exact fun _ h => load_iff.mpr (.inl h)
  · exact .refl _

theorem grow_iff (m₀ : Implements R z₀ k v) :
    grow z₀ k a₀ = true ↔ ∃ i : Fin n, peek a₀.1 = i.val ∧
      (v.M (R.ofAxis i)).wide ∧ a₀.2 (addr R (R.ofAxis i)) = false := by
  simp only [grow,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,axisCount,
    m₀.writes.data.length]
  constructor
  · rintro ⟨⟨h,t⟩,s⟩
    let i : Fin n := ⟨peek a₀.1,h⟩
    exact ⟨i,rfl,(m₀.wide_iff i).mp t,by rw [addr,← m₀.writes.data.hub];exact s⟩
  · rintro ⟨i,e,t,s⟩
    rw [e,room,m₀.writes.data.hub]
    exact ⟨⟨i.isLt,(m₀.wide_iff i).mpr t⟩,s⟩

/-! After popping an item, every other eligible axis remains represented. The mark is set on the original part only after loading its member list. -/
def Files (R : Hubs D H) (B : Bins) := ∀ i : Fin n, occurs (B (addr R (R.ofAxis i))) i.val

theorem expand_stamp (m : Implements R z₀ k v) (u : Pending R v.M A a₀)
    (g : H) (l : (expand B₀ z₀ k a₀).2 (addr R g) = true) : (v.M g).wide := by
  unfold expand at l
  split at l
  next b =>
    obtain ⟨i,e,y,_⟩ := (grow_iff m).mp b
    simp only [e,room,m.writes.data.hub] at l
    by_cases d : g = R.ofAxis i
    · rwa [d]
    rw [store_other _ _ (show addr R g ≠ (R.hub (R.ofAxis i)).val from
      (addr_inj R).ne d)] at l
    exact u.stamped _ l
  exact u.stamped _ l

theorem expand_wait (m : Implements R z₀ k v) (f : Files R B₀)
    (h : 0 < a₀.1.1) (w : (v.M (R.ofAxis a)).wide) (b : a₀.2 (addr R (R.ofAxis a)) = false)
    (l : mentioned R a₀.1 (R.ofAxis a)) : waiting R v.M (expand B₀ z₀ k a₀) a := by
  obtain ⟨i,d,g⟩ := l
  by_cases r : grow z₀ k a₀ = true ∧ room z₀ (peek a₀.1) = addr R (R.ofAxis a)
  · exact .inl (by rw [expand,ite_eq_left r.1,r.2];exact load_iff.mpr (.inr (f _)))
  have q : peek a₀.1 ≠ i.val := by
    intro e
    exact r ⟨(grow_iff m).mpr ⟨i,e,by rwa [g],by rwa [g]⟩,
      by rw [e,room,m.writes.data.hub,g];rfl⟩
  refine .inr ⟨w,?_,i,expand_keeps _ ((pop_iff h).mp d |>.resolve_right q),g⟩
  rw [expand]
  split
  next u =>
    have e : addr R (R.ofAxis a) ≠ room z₀ (peek a₀.1) := fun e => r ⟨u,e.symm⟩
    simpa only [store_other _ _ e] using b
  exact b

theorem Pending.pop (p : Pending R v.M A a₀) (m : Implements R z₀ k v)
    (f : Files R B₀) (h : 0 < a₀.1.1) (u : B ⊆ A)
    (g : ∀ i ∈ B, R.permits v.M i → peek a₀.1 ≠ i.val) :
    Pending R v.M B (expand B₀ z₀ k a₀) := by
  refine ⟨expand_stamp m p,?_⟩
  intro i l e
  rcases p.all i (u l) e with d|⟨a,b,c⟩
  · exact .inl (expand_keeps _ ((pop_iff h).mp d |>.resolve_right (g i l e)))
  exact expand_wait m f h a b c

end

end

/-! The buckets are populated with a single scan. Loading one bucket appends its entries individually, including when the destination stack is long. -/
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

theorem fixed_nil : Fixed F (fun _ : X => nil) :=
  (Fixed.num 0).pair (Fixed.num 0).empty

theorem paid_groups (b : Fixed F x₁) (t₀ : Budget T)
    (e : ∀ i, ((x₁ (x i)).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => groups (x₁ (x i))) T := by
  have p := Fixed.var (F:=F) (X:=(X × ℕ) × Bins)
  have a := (p.fst.fst.seq b).snd.fst.get p.fst.snd
  exact b.fst.fst.payScan fixed_nil.empty (p.snd.put a (p.fst.snd.pushId
    (p.snd.get a))) x t₀ e

theorem paid_load (d : Paid F x D T) (e : Paid F x D' T) (t₀ : Budget T)
    (b : ∀ i, ((D' i).1:ℝ) ≤ T i) :
    Paid F x (fun i => loadBin (D i) (D' i)) T := by
  apply NR53.Tape.paid_fold (f:=fun _ a j => pushId j a)
    (U:=fun _ => 1) t₀ (fun _ => le_rfl) e d (by simpa using b)
  exact (Fixed.right.snd.pushId Fixed.right.fst).paid _ (fun _ => le_rfl)

theorem fixed_peek (d : Fixed F d₁) : Fixed F (fun i => peek (d₁ i)) :=
  d.snd.get (d.fst.dec (.num 1))
theorem fixed_pop (d : Fixed F d₁) : Fixed F (fun i => pop (d₁ i)) :=
  (d.fst.dec (.num 1)).pair d.snd
theorem fixed_room (z : Fixed F z₁) (a : Fixed F i₁) :
    Fixed F (fun i => room (z₁ i) (i₁ i)) := z.fst.fst.fst.snd.fst.get a

/-! A pop charges for the current group lookup and only the conditional bucket load. Stale entries do not pay for a second expansion. -/
theorem paid_grow (z : Paid F x Z T) (u : Paid F x K T)
    (d : Paid F x E₀ T) (h : Budget T) (b : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => grow (Z i) (K i) (E₀ i)) T := by
  have j := d.fst.thenFixed (fixed_peek Fixed.var) h
  have c := (paid_card z u j h b).snd.snd
  have p := Fixed.var (F:=F) (X:=Office F × ℕ × Bool × Mem Bool)
  have s := p.snd.fst
  have a := s.lt p.fst.fst.fst.fst.fst.fst
  have r := p.snd.snd.snd.get (fixed_room p.fst s)
  exact (z.pair (j.pair (c.pair d.snd))).thenFixed
    ((a.both p.snd.snd.fst).both r.neg) h

theorem paid_expand (u : Paid F x U T) (z : Paid F x Z T) (k : Paid F x K T)
    (d : Paid F x E₀ T) (h : Budget T) (b : ∀ i, (K i:ℝ) ≤ T i)
    (l : ∀ i, (added (U i) (Z i) (K i) (E₀ i):ℝ) ≤ T i) :
    Paid F x (fun i => expand (U i) (Z i) (K i) (E₀ i)) T := by
  have j := d.fst.thenFixed (fixed_peek Fixed.var) h
  have c := (z.pair j).thenFixed (fixed_room Fixed.left Fixed.right) h
  have p := d.fst.thenFixed (fixed_pop Fixed.var) h
  have r := (u.pair c).thenFixed (Fixed.left.get Fixed.right) h
  have a := (d.snd.pair c).thenFixed (Fixed.left.put Fixed.right (.bit true)) h
  apply Paid.choose h (paid_grow z k d h b)
  · apply Paid.pair _ (a.pull Subtype.val)
    exact paid_load (p.pull Subtype.val) (r.pull Subtype.val) (fun i => h i.val) fun i => by
      simpa only [added,ite_eq_left i.property] using l i.val
  · exact (p.pair d.snd).pull Subtype.val

end

end NR53.Reserve
