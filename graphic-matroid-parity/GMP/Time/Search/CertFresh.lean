import GMP.Time.Search.DeskEnter
import GMP.Time.Search.MiniPrepass
import GMP.Time.Search.MiniFollow
import GMP.Time.Search.LineStart

/-!
# Two independent partitions and a single prefix certificate
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

/-- The two arguments of the report relation are raw scan names. -/
def Said (b : System) (J : Mini.Rel) : Mini.Rel :=
  fun i j => b.edges i j ∧ J (b.index i) (b.index j)

def Before (b : System) (J : Mini.Rel) (d : ℕ) : Mini.Rel :=
  fun i j => Said b J i j ∧ b.date i j ≤ d

def During (b : System) (J : Mini.Rel) (d x : ℕ) : Mini.Rel :=
  fun i j => Said b J i j ∧ Relay.atTime (b.date i j) (b.index i) ≤ Relay.atTime d x

def limit (b : System) (i j : ℕ) :=
  toLex (b.date i j,b.priority i j)

def Until (b : System) (J : Mini.Rel) (i j : ℕ) : Mini.Rel :=
  fun x y => Said b J x y ∧ limit b x y ≤ limit b i j

def Span (R E : Mini.Rel) := ∀ B, Equivalence B → Included R B → Included E B
def Reaches (R : Mini.Rel) (i j : ℕ) := ∀ B, Equivalence B → Included R B → B i j

/-- The scan partition remembers only the fresh turns.  It can remain
strictly finer than the reservation partition, including between days. -/
structure Front (b : System) (d x : ℕ) (E C J : Mini.Rel) : Prop where
  large : Span (Before b J d) E
  small : Span (During b J d x) C
  internal : ∀ ⦃i j⦄, b.edges i j → b.date i j ≤ d → E i j
  prefixCert : ∀ ⦃i j⦄, b.edges i j → b.date i j ≤ d → Reaches (Until b J i j) i j

structure Kept (b c : System) : Prop where
  edges : Included b.edges c.edges
  date : ∀ {i j}, b.edges i j → b.date i j = c.date i j
  high : ∀ {i j}, b.edges i j → b.index i = c.index i
  low : ∀ {i j}, b.edges i j → b.index j = c.index j

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
  

theorem Span.mono (h : Span R E) (p : Included R R') : Span R' E :=
  fun _ e f => h _ e (p.trans f)

theorem Reaches.mono (h : Reaches R i j) (p : Included R R') : Reaches R' i j :=
  fun _ e f => h _ e (p.trans f)

theorem identity (R : Mini.Rel) : Span R Eq :=
  fun _ e _ i _ h => h ▸ e.refl i

theorem initial (empty : ∀ i j, ¬b.edges i j) : Front b d x Eq Eq J :=
  ⟨identity _,identity _,fun _ _ h => (empty _ _ h).elim,fun _ _ h => (empty _ _ h).elim⟩

theorem Kept.same (b : System) : Kept b b :=
  ⟨.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Kept.limit_eq (h : Kept b c) (p : b.edges i j) : limit b i j = limit c i j := by
  rw [limit,limit,System.priority,System.priority,h.date p,h.high p,h.low p]

theorem Kept.said (h : Kept b c) (p : Included J J') : Included (Said b J) (Said c J') := by
  rintro i j ⟨q,r⟩
  exact ⟨h.edges _ _ q,by rw [← h.high q,← h.low q]; exact p _ _ r⟩

theorem Kept.before (h : Kept b c) (p : Included J J') (v : d ≤ f) :
    Included (Before b J d) (Before c J' f) := by
  rintro i j ⟨q,r⟩
  exact ⟨h.said p _ _ q,by rw [← h.date q.1]; exact r.trans v⟩

theorem Kept.during (h : Kept b c) (p : Included J J') (v : Relay.atTime d x ≤ Relay.atTime f y) :
    Included (During b J d x) (During c J' f y) := by
  rintro i j ⟨q,r⟩
  exact ⟨h.said p _ _ q,by rw [← h.date q.1,← h.high q.1]; exact r.trans v⟩

theorem Kept.until (h : Kept b c) (p : Included J J') (u : b.edges i j) :
    Included (Until b J i j) (Until c J' i j) := by
  rintro x y ⟨q,r⟩
  exact ⟨h.said p _ _ q,by rw [← h.limit_eq u,← h.limit_eq q.1]; exact r⟩

end GMP.Search.Cert

/-!
# Transporting prefix certificates
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
  
theorem Front.travel (h : Front b d x E C J) (v : Kept b c) (m : Included J J')
    (u : d ≤ f) (t : Relay.atTime d x ≤ Relay.atTime f y)
    (g : ∀ ⦃i j⦄, c.edges i j → c.date i j ≤ f → b.edges i j ∧ b.date i j ≤ d) :
    Front c f y E C J' := by
  refine ⟨h.large.mono (v.before m u),h.small.mono (v.during m t),?_,?_⟩
  · intro i j p q
    obtain ⟨a,w⟩ := g p q
    exact h.internal a w
  intro i j p q
  obtain ⟨a,w⟩ := g p q
  exact (h.prefixCert a w).mono (v.until m a)

theorem Front.mono (h : Front b d x E C J) (m : Included J J')
    (t : x ≤ y) : Front b d y E C J' :=
  h.travel (.same b) m le_rfl (Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,t⟩))
    (fun _ _ p q => ⟨p,q⟩)

theorem until_today (u : d < b.date i j) : Included (Before b J d) (Until b J i j) :=
  fun _ _ p => ⟨p.1,Prod.Lex.toLex_le_toLex.mpr (.inl (p.2.trans_lt u))⟩

theorem until_turn (u : Relay.atTime d x < Relay.atTime (b.date i j) (b.index i)) :
    Included (During b J d x) (Until b J i j) := by
  rintro y z ⟨p,q⟩
  refine ⟨p,Prod.Lex.toLex_le_toLex.mpr ?_⟩
  rcases Prod.Lex.toLex_lt_toLex.mp (q.trans_lt u) with t|⟨e,t⟩
  · exact .inl t
  exact .inr ⟨e,Prod.Lex.toLex_le_toLex.mpr (.inl t)⟩

def Reports (b : System) (l : List Signal) (J : Mini.Rel) :=
  ∀ ⦃i j⦄, Offered b l i j → J (b.index i) (b.index j)

theorem at_limit (h : Output b R l E) (r : Reports b l J) (t : b.date i j = b.day)
    (m : Offered b l x y) (p : b.priority x y ≤ b.priority i j) : Until b J i j x y := by
  have q := h.legal _ m
  exact ⟨⟨q.2.2.1,r m⟩,Prod.Lex.toLex_le_toLex.mpr (.inr ⟨q.2.2.2.1.trans t.symm,p⟩)⟩

theorem Output_reaches (h : Output b R l E) (r : Reports b l J) (u : i < b.k) (v : j < b.k)
    (p : b.edges i j) (t : b.date i j = b.day) (a : Span (Until b J i j) R) :
    Reaches (Until b J i j) i j :=
  fun B q inc => h.cover i u j v p t B q (a B q inc)
    (fun _ _ k w => inc _ _ (at_limit h r t k w))

theorem Output_before (h : Output b R l E) (r : Reports b l J) :
    Included (Offered b l) (Before b J b.day) := by
  intro x y m
  have q := h.legal _ m
  exact ⟨⟨q.2.2.1,r m⟩,q.2.2.2.1.le⟩

end GMP.Search.Cert

/-!
# The old-position prepass advances an entire day
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
  
theorem Front.morning (h : Front b d x E C J) (p : d < b.day) (g : Good b)
    (m : Included J J') (q : Output b E l R) (r : Reports b l J')
    (a : ∀ {i j}, b.edges i j → b.date i j < b.day → E i j) :
    Front b b.day 0 R C J' := by
  have u := Kept.same b
  have v := h.large.mono (u.before m p.le)
  have z : Relay.atTime d x ≤ Relay.atTime b.day 0 :=
    Prod.Lex.toLex_le_toLex.mpr (.inl p)
  refine ⟨fun B e t => q.spans B e (v B e t) ((Output_before q r).trans t),
    h.small.mono (u.during m z),?_,?_⟩
  · intro i j e f
    rcases f.eq_or_lt with y|y
    · obtain ⟨i₁,j₁⟩ := g.range e
      exact q.cover i i₁ j j₁ e y R q.good q.monotone (fun _ _ t _ => q.emitted _ _ t)
    exact q.monotone _ _ (a e y)
  intro i j e f
  by_cases k : b.date i j ≤ d
  · exact (h.prefixCert e k).mono (u.until m e)
  have t := h.large.mono ((u.before m le_rfl).trans (until_today (lt_of_not_ge k)))
  rcases f.eq_or_lt with y|y
  · obtain ⟨i₁,j₁⟩ := g.range e
    exact Output_reaches q r i₁ j₁ e y t
  exact fun B w inc => t B w inc _ _ (a e y)

theorem Front.skip (h : Front b d x E C J) (p : d < b.day) (g : Good b)
    (w : Equivalence E) (a : ∀ {i j}, b.edges i j → b.date i j ≤ b.day → E i j) :
    Front b b.day 0 E C J :=
  h.morning p g (.refl _) (.stop w (fun _ _ _ _ e t => a e t.le))
    (fun _ _ e => False.elim (List.not_mem_nil e)) (fun e t => a e t.le)

end GMP.Search.Cert

/-!
# A singleton high turn extends the prefix certificate
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
  
structure Extension (b c : System) (r : ℕ) : Prop extends Kept b c where
  new : ∀ {i j}, c.edges i j → ¬ b.edges i j → i = r
  late : ∀ {j}, c.edges r j → c.day ≤ c.date r j

theorem sub (h : c.high r) : Kept (Desk.row c r) c := by
  refine ⟨?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  intro i j u
  have e : i = r := u.1
  exact ⟨e.symm ▸ h,u.2⟩

theorem Extension.single (a : Extension b c r) (g : Good c) (h : c.high r) :
    Turn.Single (Desk.row c r) := by
  have p := (sub h).edges
  refine ⟨⟨fun u v => g.ranked.higher (p _ _ u) (p _ _ v),
      fun u v => g.ranked.lower (p _ _ u) (p _ _ v),
      fun u v => g.ranked.high_unique (p _ _ u) (p _ _ v),
      fun u v => g.ranked.low_unique (p _ _ u) (p _ _ v)⟩,?_,?_⟩
  · intro i j k l u v
    exact Eq.trans (show i = r from u.1) (Eq.symm (show k = r from v.1))
  intro i j u
  have e : i = r := u.1
  subst i
  exact a.late (p _ _ u)

theorem Front.turn (h : Front b c.day x s.equiv C J) (a : Extension b c r) (g : Good c)
    (active : c.high r) (p : x < c.index r) (m : Included J J')
    (q : Turn.History (Desk.row c r) (stages s C) l w)
    (e : Equivalence s.equiv) (u : Equivalence C) (n : Reports (Desk.row c r) l J') :
    Front c c.day (c.index r) w.work w.scan J' := by
  let A := Desk.row c r
  have out := q.output (a.single g active) u
  obtain ⟨_,inc,rep,sp⟩ := q.work e
  have keep := a.toKept
  have mono := (sub active)
  have z : Relay.atTime c.day x < Relay.atTime c.day (c.index r) :=
    Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,p⟩)
  have old := h.large.mono (keep.before m le_rfl)
  have new := h.small.mono (keep.during m z.le)
  have res : Included (Offered A l) (Before c J' c.day) :=
    (Output_before out n).trans (mono.before (.refl _) le_rfl)
  have now : Included (Offered A l) (During c J' c.day (c.index r)) := by
    intro i j y
    have k := out.legal _ y
    have i₁ : i = r := k.2.2.1.1
    exact ⟨(res _ _ y).1,Prod.Lex.toLex_le_toLex.mpr (.inr ⟨k.2.2.2.1,by rw [i₁]⟩)⟩
  refine ⟨fun B e t => sp B e (old B e t) (res.trans t),
    fun B e t => out.spans B e (new B e t) (now.trans t),?_,?_⟩
  · intro i j v f
    by_cases b₀ : b.edges i j
    · exact inc _ _ (h.internal b₀ ((keep.date b₀).trans_le f))
    have eq := a.new v b₀
    subst i
    obtain ⟨a₁,d₁⟩ := g.range v
    have eye : A.edges r j := ⟨rfl,v.2⟩
    have reach := out.cover _ a₁ _ d₁ eye (le_antisymm f (a.late v))
    have subC : Included C s.equiv := h.small s.equiv e (by
      rintro i j ⟨t,r⟩
      exact h.internal t.1 (by
        rcases Prod.Lex.toLex_le_toLex.mp r with r|r
        · exact r.le
        exact r.1.le))
    exact reach _ (q.work e).1 (subC.trans inc) (fun _ _ k _ => rep _ _ k)
  intro i j v f
  by_cases b₀ : b.edges i j
  · exact (h.prefixCert b₀ ((keep.date b₀).trans_le f)).mono (keep.until m b₀)
  have eq := a.new v b₀
  subst i
  obtain ⟨a₁,d₁⟩ := g.range v
  have eye : A.edges r j := ⟨rfl,v.2⟩
  have date := le_antisymm f (a.late v)
  have ord : Relay.atTime c.day x < Relay.atTime (c.date r j) (c.index r) :=
    by rw [date]; exact z
  have p₀ := h.small.mono ((keep.during m le_rfl).trans (until_turn ord))
  exact fun B e t => out.cover _ a₁ _ d₁ eye date B e (p₀ B e t)
    (fun _ _ u v => t _ _ (mono.until (.refl _) eye _ _ (at_limit out n date u v)))

end GMP.Search.Cert

/-!
# Reservation credits are paid only for actual registrations
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
  
open Finset

theorem issued_edges (u : Paid b E R) : Included R b.edges := by
  obtain ⟨_,g⟩ := u
  intro i j v
  obtain ⟨_,_,q⟩ := g.history _ _ v
  exact q.1.1.1

theorem issued_bound (u : Paid b E R) :
    tally b.k R ≤ b.n * (3*(Nat.log 2 b.k + 1)) := by
  obtain ⟨p,h⟩ := u
  have sub := issued_edges (show Paid b E R from ⟨p,h⟩)
  let t : Table p b.n :=
    ⟨b.edges,b.index,fun e => b.in_range e,h.good.ranked.high_unique,
      h.good.ranked.low_unique,fun e r m => h.sorted _ _ e.2.1 r.2.1 m⟩
  have a : pairs b.k R ⊆ pairs b.n R := by
    rintro ⟨i,j⟩ q
    obtain ⟨_,_,r⟩ := mem_pairs.mp q
    obtain ⟨x,y⟩ := b.in_range (sub i j r)
    exact mem_pairs.mpr ⟨x,y,r⟩
  have z : tally b.k R ≤ tally b.n R := card_le_card a
  have v : tally b.n R ≤ Orbit.allowance b.n := by
    apply t.bound
    intro i _ j _ e
    obtain ⟨d,w,q⟩ := h.history i j e
    exact ⟨_,w,⟨q.1.1,fun _ k => q.1.2 _ (k.trans_le h.good.size)⟩,
      q.2.1,fun _ k => q.2.2 _ (k.trans_le h.good.size)⟩
  refine (z.trans v).trans ?_
  unfold Orbit.allowance
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.log_mono_right h.good.size) _))

def pad (n : ℕ) : Mini.Rel := fun x y => x = y ∨ x < n ∧ y < n

theorem pad_equiv (n : ℕ) : Equivalence (pad n) := by
  refine ⟨fun _ => .inl rfl,fun p => p.imp Eq.symm And.symm,?_⟩
  rintro i j k (rfl|p) (rfl|q)
  · exact .inl rfl
  · exact .inr q
  · exact .inr p
  exact .inr ⟨p.1,q.2⟩

theorem pad_classes (h : Included E (pad n)) : k-n ≤ classes k E := by
  have t : Ico n k ⊆ leaders k E := by
    intro i r
    obtain ⟨a,d⟩ := mem_Ico.mp r
    exact leaders_mem.mpr ⟨d,fun j e => ((h _ _ e).resolve_right (fun p => a.not_gt p.1)).le⟩
  simpa [classes] using card_le_card t

def per (k : ℕ) := 3*(Nat.log 2 k + 1)+2
def idle (k n : ℕ) := (k-n)*per k
noncomputable def fee (k n : ℕ) (E C R : Mini.Rel) := credit k E C R - idle k n

theorem Front.creditBound (h : Front b d x E C J) (q : Paid b E R) :
    fee b.k b.n E C R + idle b.k b.n = credit b.k E C R := by
  have a := issued_bound q
  obtain ⟨_,u⟩ := q
  have s : b.n ≤ b.k := u.good.size
  have l : b.k - b.n ≤ classes b.k E := pad_classes (h.large _ (pad_equiv _) (by
    intro i j e
    exact .inr (b.in_range e.1.1)))
  have m : b.k - b.n ≤ classes b.k C := pad_classes (h.small _ (pad_equiv _) (by
    intro i j e
    exact .inr (b.in_range e.1.1)))
  have bnd : Orbit.allowance b.k = b.k * (3*(Nat.log 2 b.k + 1)) := by
    unfold Orbit.allowance; rw [Nat.mul_left_comm]
  unfold fee
  apply Nat.sub_add_cancel
  unfold credit idle per
  rw [bnd,Nat.mul_add,Nat.sub_mul]
  omega

theorem fee_empty : fee k 0 Eq Eq (fun _ _ => False) = 0 := by
  rw [fee,initial_credit,idle,per,Orbit.allowance,Nat.sub_zero,Nat.mul_left_comm 3,Nat.mul_add k _ 2]
  omega

theorem fee_enter (k n : ℕ) (E C R : Mini.Rel) : fee k (n+1) E C R ≤ fee k n E C R + per k := by
  have p : k-n ≤ k-(n+1)+1 := by omega
  have t := Nat.mul_le_mul_right (per k) p
  rw [Nat.add_mul,one_mul] at t
  unfold fee idle
  omega

end GMP.Search.Cert

/-!
# Issued events and calendar invariants
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
   {u : Face} {v : Panel} {A : Events}

def Clock (b : System) (d : ℕ) : System := {b with day := d}

def Line (b : System) (l : List Signal) : Mini.Rel :=
  fun x y => ∃ i j, Offered b l i j ∧ b.index i = x ∧ b.index j = y

def union (J : Mini.Rel) (b : System) (l : List Signal) : Mini.Rel :=
  fun x y => J x y ∨ Line b l x y

def Firm (b : System) (s : Phase) := (∀ i j, ¬s.due i j) ∧ s.closed b

structure Batch (b : System) (R I : Mini.Rel) (l : List Signal) : Prop where
  legal : ∀ p ∈ l, ValidSignal b p
  booked : ∀ i j, I i j ↔ R i j ∨ (false,b.date i j,i,j) ∈ l

theorem Batch.empty : Batch b R R [] :=
  ⟨by simp,by simp⟩

theorem Batch.before (b : System) (J : Mini.Rel) (l : List Signal) : Included J (union J b l) :=
  fun _ _ h => .inl h

theorem Batch.reports (b : System) (J : Mini.Rel) (l : List Signal) :
    Reports b l (union J b l) :=
  fun i j h => .inr ⟨i,j,h,rfl,rfl⟩

theorem Batch.clean (h : Batch b E R l) (q : ∀ p ∈ l, p.1 = true) : E = R := by
  funext i j
  apply propext
  rw [h.booked]
  exact (or_iff_left (fun w => Bool.false_ne_true (q _ w))).symm

theorem Batch.move (h : Batch b E R l) (q : ∀ p ∈ l, p.1 = false) (d : ℕ) :
    Batch (Clock b d) E R l := by
  refine ⟨?_,h.booked⟩
  intro y z
  have a := h.legal _ z
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,fun p => (Bool.false_ne_true ((q _ z).symm.trans p)).elim⟩

theorem Clock.strong (b : System) (d : ℕ) : Kept b (Clock b d) :=
  ⟨.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Clock.ready (h : Ready b v) (d : ℕ) : Ready (Clock b d) v :=
  ⟨h.table,h.entries,h.levels⟩

theorem Clock.stored (h : Stored b s C u) (d : ℕ) : Stored (Clock b d) s C u := by
  obtain ⟨p,a⟩ := h.funds
  exact ⟨h.active,h.shown,h.copy,h.valid,p,⟨a.good.size,⟨a.good.ranked.higher,
      a.good.ranked.lower,a.good.ranked.high_unique,a.good.ranked.low_unique⟩,a.good.disjoint⟩,
    a.current,a.awake,a.sorted,a.history⟩

theorem Clock.front (h : Front b d x E C J) (f : ℕ) : Front (Clock b f) d x E C J :=
  ⟨h.large,h.small,h.internal,h.prefixCert⟩

theorem good (h : Stored b s C u) : Good b := by
  obtain ⟨_,a⟩ := h.funds
  exact a.good

theorem initially (g : ∀ i j, ¬b.edges i j) : Firm b plain :=
  ⟨fun _ _ p => p.elim,by rintro ⟨_,_,_,_,p⟩; exact g _ _ p.1.1.1.1⟩

theorem timelyZero (h : Stored b s C u) (c : ∀ i j, ¬s.due i j) :
    s.Timely (Clock b 0) :=
  ⟨fun _ _ =>
    ⟨fun p => (c _ _ p).elim,fun p => ((b.positive (issued_edges h.funds _ _ p.1)).ne' p.2).elim⟩,
    fun _ _ _ => Nat.zero_le _⟩

theorem end_closed (h : Phase.History b s l t) : Firm b (Desk.clear t) := by
  have done : t.done b := by
    induction h with
    | halt stop => exact stop
    | next _ _ ih => exact ih
  exact ⟨fun _ _ p => p.elim,done.1⟩

end GMP.Search.Cert

/-!
# Converting the table-level charges to live-slot credits
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
   {u : Face} {v : Panel} {A : Events}

noncomputable def balance (k n : ℕ) (s : Phase) (C : Mini.Rel) (r : ℕ) :=
  (226+r)*fee k n s.equiv C s.issued

theorem charge (p : Front b d x s.equiv C J) (q : Front b f y t.equiv E J')
    (h : Paid b s.equiv s.issued) (g : Paid b t.equiv t.issued)
    (v : a + (226+r)*credit b.k t.equiv E t.issued ≤
      n + (226+r)*credit b.k s.equiv C s.issued) :
    a + balance b.k b.n t E r ≤ n + balance b.k b.n s C r := by
  rw [← q.creditBound g,← p.creditBound h,Nat.mul_add,Nat.mul_add] at v
  unfold balance
  omega

theorem quiet (p : Front b d x s.equiv C J) (h : Stored b s C u) (g : Ready b v)
    (c : ∀ i j, ¬s.due i j) (r : ℕ) :
    ∃ z a t n, calendar (v,b.up,0,u) = ((v,z,a),n) ∧ Stored b t C z ∧
      Firm b t ∧ Front b d x t.equiv C J ∧ Batch b s.issued t.issued a.toList ∧
      (∀ y ∈ a, y.1 = false) ∧
      n+r*a.size+balance b.k b.n t C r ≤ 272+balance b.k b.n s C r := by
  have h₀ := Clock.stored h 0
  obtain ⟨z,a,t,n,w,u,k,l⟩ := calendar_spec (Clock.ready g 0) h₀ r
  obtain ⟨eq,_,all⟩ := k.quiet rfl c
  have q := k.output (good h₀).ranked (timelyZero h c) h.shown.good
  have batch : Batch (Clock b 0) s.issued t.issued a.toList := ⟨q.legal,k.log⟩
  have store : Stored b (Desk.clear t) C z := Clock.stored u b.day
  have fnt : Front b d x (Desk.clear t).equiv C J := by
    change Front b d x t.equiv C J
    rw [eq]
    exact p
  exact ⟨z,a,_,n,w,store,end_closed (b:=Clock b 0) k,fnt,batch.move all b.day,
    fun _ m => all _ (by simpa using m),charge p fnt h.funds store.funds l⟩

theorem morning (p : Front b d x s.equiv C J) (h : Stored b s C u) (g : Ready b v)
    (e : d < b.day) (c : s.Timely b) (r : ℕ) :
    ∃ z a t n, calendar (v,b.up,b.day,u) = ((v,z,a),n) ∧ Stored b t C z ∧
      Firm b t ∧ Front b b.day 0 t.equiv C (union J b a.toList) ∧
      Batch b s.issued t.issued a.toList ∧
      n+r*a.size+balance b.k b.n t C r ≤ 272+balance b.k b.n s C r := by
  obtain ⟨z,a,t,n,w,u,k,l⟩ := calendar_spec g h r
  have q := k.output (good h).ranked c h.shown.good
  have old : ∀ {i j}, b.edges i j → b.date i j < b.day → s.equiv i j := by
    intro i j m y
    obtain ⟨i₁,j₁⟩ := (good h).range m
    exact Classical.byContradiction fun r => y.not_ge (c.later i₁ j₁ ⟨m,r⟩)
  have nt := p.morning e (good h) (Batch.before b J a.toList) q (Batch.reports ..) old
  exact ⟨z,a,_,n,w,u,end_closed k,nt,⟨q.legal,k.log⟩,charge p (t:=Desk.clear t) nt
    h.funds u.funds l⟩

end GMP.Search.Cert

/-!
# Charging a fresh high without replaying old edges
-/

namespace GMP.Search.Cert

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit Desk

variable {b c e : System} {d f r n x y i j a k : ℕ} {J J' B C E R R' : Mini.Rel}
  {s t : Phase} {l : List Signal} {w : Turn.State}
   {u : Face} {v : Panel} {A : Events}

theorem charge_right (q : Front b d x t.equiv E J) (g : Paid b t.equiv t.issued)
    (v : a + (226+r)*credit b.k t.equiv E t.issued ≤
      n + (226+r)*credit b.k s.equiv C s.issued) :
    a + balance b.k b.n t E r ≤ n + balance b.k b.n s C r := by
  have e : credit b.k s.equiv C s.issued ≤
      fee b.k b.n s.equiv C s.issued + idle b.k b.n := by unfold fee; omega
  have u := Nat.mul_le_mul_left (226+r) e
  rw [← q.creditBound g,Nat.mul_add] at v
  rw [Nat.mul_add] at u
  unfold balance
  omega

theorem fresh (p : Front b c.day x s.equiv C J) (h : Stored c s C u) (g : Ready c v)
    (e : Extension b c i) (a : c.high i) (l : x < c.index i) (hi : i < c.k) (r : ℕ) :
    ∃ z v' w n, Desk.fresh ((v,c.up,c.day,u),i) = ((v,z,v'),n) ∧
      Stored c (across s w) w.scan z ∧
      Front c c.day (c.index i) w.work w.scan (union J c v'.toList) ∧
      Batch c s.issued s.issued v'.toList ∧
      (∀ p ∈ v', p.1 = true ∧ p.2.2.1 = i) ∧
      n+r*v'.size+balance c.k c.n (across s w) w.scan r ≤ 249+balance c.k c.n s C r := by
  obtain ⟨z,v',w,n,t,f,k,price⟩ := fresh_spec g h hi a r
  have o := k.output (e.single (good h) a) h.valid
  have nt := p.turn e (good h) a l (Batch.before c J v'.toList) k h.shown.good h.valid
    (Batch.reports c J v'.toList)
  refine ⟨z,v',w,n,t,f,nt,⟨?_,?_⟩,?_,charge_right (t:=across s w) nt f.funds price⟩
  · intro p m
    have q := o.legal _ m
    exact ⟨q.1,q.2.1,(sub a).edges _ _ q.2.2.1,q.2.2.2⟩
  · intro i j
    exact (or_iff_left (fun e => Bool.false_ne_true (k.all _ e))).symm
  intro p m
  have z : p ∈ v'.toList := by simpa using m
  exact ⟨k.all _ z,(o.legal _ z).2.2.1.1⟩

theorem noAgenda (p : Front b d x s.equiv C J) (h : Stored b s C u) (f : Firm b s)
    (e : d < b.day) (v : s.Timely b) : Front b b.day 0 s.equiv C J := by
  have g := good h
  have done : s.done b := ⟨f.2,by rintro ⟨_,_,_,_,q⟩; exact f.1 _ _ q.2⟩
  refine p.skip e g h.shown.good ?_
  intro i j q w
  by_contra k
  obtain ⟨i₁,j₁⟩ := g.range q
  exact v.complete g.ranked done ⟨_,i₁,_,j₁,⟨q,k⟩,le_antisymm w (v.later i₁ j₁ ⟨q,k⟩)⟩

theorem stamp_eligible (p : Front b d x s.equiv C J)
    (v : ∀ {i j}, i < b.k → j < b.k → (s.due i j ↔ s.issued i j ∧ b.date i j = b.day))
    (gap : ∀ {i j}, b.edges i j → d < b.date i j → b.day ≤ b.date i j) : s.Timely b :=
  ⟨v,fun _ _ g => gap g.1 (lt_of_not_ge fun q => g.2 (p.internal g.1 q))⟩

end GMP.Search.Cert

