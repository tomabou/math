import GMP.Time.Search.MusterStart

/-!
# A complete orientation of the local scalar calendar
-/

namespace GMP.Search.Quay

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall
open Muster (Duo)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

structure Store (X : Type) where
  index : Duo
  cards : Harbor.World X

abbrev Data (X : Type) := Muster.PairData × Harbor.Board X
abbrev Info := ℕ × ℕ × Bool
abbrev Batch (X : Type) := Info × Data X
def Store.data (W : Store X) : Data X := (W.index.data,W.cards.data)

def scale (p : Library X) := Folio.charge p + 590
def tariff (p : Library X) (k h : ℕ) := 192 + scale p + Hall.entryPrice p k h (Harbor.rate p)
noncomputable def reserve (p : Library X) (m n : ℕ) (W : Store X) :=
  Harbor.balance p (n*n) m W.cards + scale p * W.index.value m

structure Good (p : Library X) (m n k : ℕ) (v : Bool) (d x : ℕ)
    (L : List Ticket) (C : Marks) (J : Mini.Rel) (W : Store X) : Prop where
  table : Muster.Good m n v L C W.index
  board : Harbor.Ready p k (n*n) m v d x J W.cards
  known : Stall.Known k n v C L W.cards.rows

def initial (X : Type) (k m n : ℕ) (v : Bool) (t : Mini.Kit) : Store X :=
  ⟨Duo.initial m,Harbor.initial k (n*n) m v t⟩

def begin (z : Mini.Kit × ℕ × ℕ) : Run (Data X) :=
  Cost.bind (Cost.mul z.2.2 z.2.2) fun K =>
  Cost.bind (Cost.frame Harbor.fresh (z.2.1,z.1,K,z.2.1)) fun w =>
  Cost.bind (Cost.frame Muster.start (w.2,w.1)) fun r => ret (r.2,r.1)

theorem begin_checked (p : Library X) : Checked Bit (begin (X:=X)) := by
  certify_cost [Harbor.fresh_checked p,Muster.start_checked]

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {X : Type} {p : Library X} {W W' : Store X} {J Y : Mini.Rel} {U V : Press.IDs}
  {P : Harbor.Payload} {h₀ : ℕ}

theorem begin_spec (p : Library X) (m n : ℕ) (v : Bool) {t : Mini.Kit}
    (w : Mini.Kit.Valid k t) (e : 0 < k) :
    let W := initial X k m n v t
    begin (t,m,n) = (W.data,76) ∧ Good p m n k v 0 0 [] Muster.empty Hall.none W ∧
      reserve p m n W = 0 := by
  refine ⟨?_,⟨Muster.initial_good ..,Harbor.initial_good _ _ _ _ w e,
    fun _ => blank_settle ..⟩,?_⟩
  · simp only [begin,Cost.bind,Cost.frame,Cost.mul,Harbor.fresh_eq k _ _ v,Muster.start_eq]
    rfl
  simp [reserve,initial,Harbor.initial_price,Muster.initial_value]

end GMP.Search.Quay

/-!
# Checked enrollment of one physical registration
-/

namespace GMP.Search.Quay

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall
open Muster (Duo)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {X : Type} {p : Library X} {W W' : Store X} {J Y : Mini.Rel} {U V : Press.IDs}
  {P : Harbor.Payload} {h₀ : ℕ}

def one (p : Library X) (z : Ticket × Batch X) : Run (Batch X) :=
  let b := z.2.2
  Cost.bind (Muster.inspect (b.1,z.2.1,z.1)) fun h =>
  Cost.bind (Cost.frame (Harbor.enroll p) ((z.2.1,b.1,h.1),b.2,h.1.2.2.1,h.2)) fun a =>
  let i := a.1.2.2
  Cost.bind (Cost.frame Muster.save ((a.1.1,a.2.1),a.1.2.1,i.1,i.2.1,i.2.2.1,a.2.2)) fun g =>
  ret (g.1.1,g.2,g.1.2)

theorem one_checked (p : Library X) : Checked Bit (one p) := by
  unfold one
  certify_cost [Muster.inspect_expr,Harbor.enroll_checked p,Muster.save_checked]

attribute [local irreducible] Muster.inspect Harbor.enroll Muster.save

theorem one_spec (s : Good p m n k v d x L C J W) (o : Order b m k n (L++[t]))
    (f : k ≤ 2^h₀) (u : Admit n v C d L t) :
    ∃ W' j, one p (t,(n,h₀,v),W.data) = (((n,h₀,v),W'.data),j) ∧
      Good p m n k v d x (L++[t]) C J W' ∧
      j+reserve p m n W' ≤ tariff p k h₀+reserve p m n W := by
  have l : t ∈ L++[t] := List.mem_append_right _ (List.mem_singleton_self _)
  have r := s.known (row n t)
  have a := r.install o f rfl u
  obtain ⟨b',h,j,w,g,_,e,c⟩ := Harbor.enroll_spec s.board (o.bounds l) a
  obtain ⟨i,z,k'⟩ := Muster.inspect_spec s.table h₀ t
  obtain ⟨v',h',a'⟩ := Muster.save_spec s.table r.toCode rfl (o.raw l)
  obtain ⟨_,_,kept⟩ := s.board.file.held (o.bounds l)
  have u := s.known.install (a:=h) (t:=t) e (fun p => lt_irrefl _ (kept.targets _ p))
  refine ⟨⟨W.index.save (role v t) (key t) (row n t) (W.cards.rows (row n t)).b.n,b'⟩,i+(j+(134+0+1)+1)+1,?_,⟨h',g,u⟩,?_⟩
  · simp only [one,Store.data,Cost.bind,Cost.frame,z,Muster.fields,w,v']
    rfl
  rw [r.size] at c
  have cost := Nat.mul_le_mul_left (scale p) a'
  rw [Nat.mul_add,Nat.mul_one] at cost
  simp only [reserve,tariff]
  omega

end GMP.Search.Quay

/-!
# Charging the scalar loop over a complete insertion log
-/

namespace GMP.Search.Quay

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall
open Muster (Duo)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {X : Type} {p : Library X} {W W' : Store X} {J Y : Mini.Rel} {U V : Press.IDs}
  {P : Harbor.Payload} {h₀ : ℕ}

def enter (p : Library X) := Each.run (one p) default

theorem ticket : Scalar Bit Ticket :=
  .pair (.pair .index .index) (.pair (.pair .index (.pair .bit .index)) Mini.sample_scalar)
theorem enter_checked (p : Library X) : Checked Bit (enter p) := Each.checked ticket (one_checked p) _

attribute [local irreducible] one

def All (n : ℕ) (v : Bool) (C : Marks) (d : ℕ) (L R : List Ticket) :=
  ∀ t ∈ R, Admit n v C d (L++R) t

theorem seq_spec (s : Good p m n k v d x L C J W) (o : Order b m k n (L++R))
    (f : k ≤ 2^h₀) (u : All n v C d L R) :
    ∃ W' j, Each.applyAll (one p) R ((n,h₀,v),W.data) = (((n,h₀,v),W'.data),j) ∧
      Good p m n k v d x (L++R) C J W' ∧
      j+reserve p m n W' ≤ (tariff p k h₀+1)*R.length+reserve p m n W := by
  induction R generalizing L W with
  | nil =>
    rw [List.append_nil]
    exact ⟨_,0,rfl,s,by simp⟩
  | cons t R ih =>
    have a := u t (.head _)
    have t' : Admit n v C d L t :=
      ⟨a.older,fun e _ z => a.early e (List.mem_append_left _ z)⟩
    have r : L++t::R = (L++[t])++R := by simp
    rw [r] at o ⊢
    obtain ⟨w,j,e,p',h⟩ := one_spec s (o.before ⟨_,rfl⟩) f t'
    have l : All n v C d (L++[t]) R := by
      intro s m
      rw [← r]
      exact u _ (.tail _ m)
    obtain ⟨w',k',h',g,c⟩ := ih p' o l
    refine ⟨_,j+k'+1,?_,g,?_⟩
    · simp only [Each.applyAll,e,Cost.bind,h']
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem enter_spec (s : Good p m n k v d x L C J W) (o : Order b m k n (L++A.toList))
    (f : k ≤ 2^h₀) (u : All n v C d L A.toList) :
    ∃ W' j, enter p (A,(n,h₀,v),W.data) = ((A,(n,h₀,v),W'.data),j) ∧
      Good p m n k v d x (L++A.toList) C J W' ∧
      j+reserve p m n W' ≤ 4+(tariff p k h₀+4)*A.size+reserve p m n W := by
  obtain ⟨w,j,e,g,c⟩ := seq_spec s o f u
  refine ⟨_,j+4+3*A.size,?_,g,?_⟩
  · rw [enter,Each.run_eq,e]
  rw [Array.length_toList] at c
  rw [Nat.add_mul] at c ⊢
  omega

end GMP.Search.Quay

/-!
# Physical high turns and prepasses in one orientation
-/

namespace GMP.Search.Quay

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall
open Muster (Duo)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {X : Type} {p : Library X} {W W' : Store X} {J Y : Mini.Rel} {U V : Press.IDs}
  {P : Harbor.Payload} {h₀ : ℕ}

def Replies (b n d : ℕ) (v : Bool) (L : List Ticket) (C : Marks)
    (Y : Mini.Rel) (P : Harbor.Payload) :=
  (∀ e, e ∈ P ↔ ∃ x y, Y x y ∧ e = Press.sentNow d x y) ∧
    (∀ ⦃x y⦄, Y x y → Join n v C L x y ∧ Relay.day b x y = d)

theorem replies (s : Good p m n k v d x L C J W) (o : Order b m k n L)
    (w : Harbor.Replies (n*n) d W.cards.rows Y P) : Replies b n d v L C Y P :=
  ⟨w.1,fun _ _ r => s.known.says o (w.2 r)⟩

def morning (p : Library X) (z : (Bool × ℕ) × Data X) :=
  Cost.bind (Cost.frame (Harbor.prepass p) (z.2.1,z.1,z.2.2)) fun a => ret ((a.1,a.2.1),a.2.2)

def turn (p : Library X) (z : (Bool × ℕ × ℕ) × Data X) :=
  Cost.bind (Cost.frame Muster.first ((z.1,z.2.2),z.2.1,z.1.2.2)) fun w =>
  Cost.bind (Cost.frame (Harbor.high p)
    (w.2.1,(w.2.2,w.1.1.1,w.1.1.2.1),w.1.2)) fun t =>
  ret ((t.1,t.2.1),t.2.2)

theorem morning_checked (p : Library X) : Checked Bit (morning p) := by
  unfold morning; certify_cost [Harbor.prepass_checked p]
theorem turn_checked (p : Library X) : Checked Bit (turn p) := by
  unfold turn; certify_cost [Muster.first_checked,Harbor.high_checked p]

attribute [local irreducible] Muster.first Harbor.prepass Harbor.high

theorem morning_spec (s : Good p m n k v d x L C J W) (o : Order b m k n L)
    (r : d < f) (u : f < m) (z : Gap b n v C L d f) :
    ∃ W' Y P c, morning p ((v,f),W.data) = ((W'.data,P),c) ∧
      Good p m n k v f 0 L C (Press.combine J Y) W' ∧ Replies b n f v L C Y P ∧
      c+reserve p m n W'+500*P.size ≤ 116+reserve p m n W := by
  obtain ⟨b',Y,P,c,e,h,_,z',g,p'⟩ := Harbor.prepass_spec s.board r u (s.known.gap o z)
  have a : Good p m n k v f 0 L C (Press.combine J Y) ⟨W.index,b'⟩ :=
    ⟨s.table,h,s.known.record z'⟩
  refine ⟨⟨W.index,b'⟩,Y,P,c+1,?_,a,replies a o g,?_⟩
  · simp only [morning,Store.data,Cost.bind,Cost.frame,e,ret,Nat.add_zero]
  simp only [reserve]
  omega

theorem turn_spec (s : Good p m n k v d x L C J W) (o : Order b m k n L)
    (p' : x < y) (u : y < m) (z : ¬C.H y → OnTime n v C d y L) :
    let T := C.set true y
    ∃ W' Y P c, turn p ((v,d,y),W.data) = ((W'.data,P),c) ∧
      Good p m n k v d y L T (Press.combine J Y) W' ∧ Replies b n d v L T Y P ∧
      (∀ i j, Y i j → y = i) ∧ c+reserve p m n W'+500*P.size ≤ 137+reserve p m n W := by
  have f : y ≠ 0 := by omega
  obtain ⟨T,A,i,g,l,w,t,a,c⟩ := Muster.first_spec s.table o f u
  obtain ⟨b',Y,P,j,e,h,_,z',m',k',r,p''⟩ :=
    Harbor.high_spec s.board t (w.request s.known o p' z) p'.le
  have ok : Good p m n k v d y L (C.set true y) (Press.combine J Y) ⟨T,b'⟩ :=
    ⟨l,h,w.raised s.known o f z' m'⟩
  refine ⟨⟨T,b'⟩,Y,P,i+(j+0+1)+1,?_,ok,replies ok o k',r,?_⟩
  · simp only [turn,Store.data,Cost.bind,Cost.frame,g,e,ret]
  simp only [reserve,← a,Nat.mul_add]
  simp only [scale,Nat.add_mul] at p'' ⊢
  omega

end GMP.Search.Quay

/-!
# Priming a birth and discovering original targets in Grow
-/

namespace GMP.Search.Quay

open GMP.Cost hiding combine
open GMP.Queries.Digit Desk Docket Guild Stall
open Muster (Duo)
open Wire.Locker (Ticket Tickets)
open Street (Pair)

variable {s t h : Ticket} {i j c d g m n k b x y r f : ℕ} {L L' R : List Ticket}
  {A : Tickets} {q q' : Card} {Q Q' : ℕ → Card} {v w : Bool} {a : Phase}
  {M : Mini.Rel} {l : List Pair}

variable {C C' : Marks} {E F : ℕ → Prop}

variable {X : Type} {p : Library X} {W W' : Store X} {J Y : Mini.Rel} {U V : Press.IDs}
  {P : Harbor.Payload} {h₀ : ℕ}

def prime (z : ℕ × Data X) : Run (Data X) :=
  Cost.bind (Cost.frame Muster.first (z.2.2,z.2.1,z.1)) fun w => ret (w.2.1,w.1)

def grow (p : Library X) (z : (Bool × ℕ) × Data X × Press.IDs) :=
  Cost.bind (Cost.frame Muster.last ((z.1.1,z.2.1.2,z.2.2),z.2.1.1,z.1.2)) fun w =>
  Cost.bind (Cost.frame (Harbor.low p) (w.2.1,(w.2.2,w.1.1),w.1.2)) fun a =>
  ret ((a.1,a.2.1),a.2.2)

theorem prime_checked : Checked Bit (prime (X:=X)) := by certify_cost [Muster.first_checked]
theorem grow_checked (p : Library X) : Checked Bit (grow p) := by
  unfold grow; certify_cost [Muster.last_checked,Harbor.low_checked p]

attribute [local irreducible] Muster.first Muster.last Harbor.low

theorem prime_spec (s : Good p m n k v d x L C J W) (o : Order b m k n L)
    (r : y ≠ 0) (u : y < m) (h : ∀ t ∈ L, key t ≠ y) :
    ∃ W' c, prime (y,W.data) = (W'.data,c) ∧
      Good p m n k v d x L (C.set true y) J W' ∧
      c+reserve p m n W' ≤ 121+reserve p m n W := by
  obtain ⟨T,A,i,g,l,w,_,a,c⟩ := Muster.first_spec s.table o r u
  have z : A.toList = [] := by
    rcases w with ⟨_,w⟩|⟨_,p⟩
    · rw [List.eq_nil_iff_forall_not_mem]
      rintro ⟨i,j⟩ m
      obtain ⟨t,e,_,p⟩ := (w _ _).mp m
      exact h t e.mem.1 p
    exact p
  have e : A.size = 0 := by rw [← Array.length_toList,z,List.length_nil]
  refine ⟨⟨T,W.cards⟩,i+1,?_,⟨l,s.board,w.raised s.known o r ?_ ?_⟩,?_⟩
  · simp only [prime,Store.data,Cost.bind,Cost.frame,g,ret,Nat.add_zero]
  · rw [z]
    exact fun _ _ e => nomatch e
  · exact fun _ _ => rfl
  simp only [reserve,← a,e,Nat.add_zero]
  omega

structure Found (n : ℕ) (v : Bool) (C : Marks) (L : List Ticket) (y : ℕ)
    (U V : Press.IDs) : Prop where
  prior : ∀ i ∈ U, i ∈ V
  sound : ∀ i ∈ V, i ∉ U → Grow n v L y i
  earliest : ∀ i, Grow n v L y i → (∀ j < y, C.L j → ¬Grow n v L j i) → i ∈ V

theorem grow_spec (s : Good p m n k v d x L C J W) (o : Order b m k n L)
    (r : y ≠ 0) (u : y < m) (h : Last C y) (z : Future n v C d y L) (U : Press.IDs) :
    ∃ W' V c, grow p ((v,y),W.data,U) = ((W'.data,V),c) ∧
      Good p m n k v d x L (C.set false y) J W' ∧ Found n v C L y U V ∧
      c+reserve p m n W'+Harbor.rate p*V.size ≤ 138+reserve p m n W+Harbor.rate p*U.size := by
  obtain ⟨T,A,i,g,l,w,t,a,c⟩ := Muster.last_spec s.table o r u (fun k => lt_irrefl _ (h _ k))
  obtain ⟨b',V,j,f,q,_,z',m',e,bill⟩ :=
    Harbor.low_spec s.board t (s.known.lower o w r h z) U
  refine ⟨⟨T,b'⟩,V,i+(j+0+1)+1,?_,⟨l,q,s.known.low o r w z' m'⟩,⟨?_,?_,?_⟩,?_⟩
  · simp only [grow,Store.data,Cost.bind,Cost.frame,g,f,ret]
  · exact fun i d => (e i).mpr (.inl d)
  · exact fun i k v => s.known.output w (((e i).mp k).resolve_left v)
  · exact fun i k v => (e i).mpr (.inr (s.known.earliest w k h v))
  simp only [reserve,← a,Nat.mul_add]
  simp only [scale,Nat.add_mul] at bill ⊢
  omega

end GMP.Search.Quay

