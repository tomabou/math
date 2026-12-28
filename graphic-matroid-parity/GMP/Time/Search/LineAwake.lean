import GMP.Time.Search.TrayDue

/-!
# One orientation of physical contacts and its reserve
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

structure Port where
  web : Web
  high : Sparse
  low : Sparse
  queue : Sheet Pair

abbrev Data := Cabinet × Bags Pair

def Port.data (C : Port) : Data :=
  (cabinet C.web C.high C.low,C.queue.data)

def Open (D : System) (C : Port) (b : ℕ) (τ : Stamp) :=
  Pending D C.high C.low b τ

def Need (D : System) (C : Port) (b : ℕ) (τ σ : Stamp) :=
  ∃ i j, Open D C b τ i j ∧ Before C.high C.low b i j = σ

structure Good (D : System) (S T : Links) (C : Port) (b n : ℕ) (τ : Stamp) (J : Links) : Prop where
  stored : Stored C.web D
  state : State D S T C.high C.low b τ J
  index : Register C.queue D C.high C.low b n τ
  keys : SmallKeys S b n

def price (D : System) (C : Port) := Web.funds D.count C.web C.high C.low
def rows (n : ℕ) (C : Port) := mass (n*n) C.queue.rows
def count (n : ℕ) (H : Sheet ℕ) := mass n H.rows

def Valid (b n d x : ℕ) := valid n d x ∧ x ≠ 0 ∧ d < 2*height b x
def Static (b n : ℕ) (H : Sheet ℕ) := ∀ ⦃d x⦄, x ∈ H.rows d → Valid b n d x

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

theorem Good.clock (_h : Good D S T C b n τ J) (f : Need D C b τ σ) : τ < σ := by
  obtain ⟨_,_,p,rfl⟩ := f
  exact p.2

theorem Good.valid (h : Good D S T C b n τ J) (k : Need D C b τ (atTime d x)) :
    Valid b n d x := by
  obtain ⟨_,_,p,g⟩ := k
  have y := (h.index.head p g).1
  obtain ⟨rfl,rfl⟩ := time_same.mp g
  exact ⟨y,p.1.high,above p.1.side⟩

theorem Good.advance (h : Good D S T C b n τ J)
    (p : τ ≤ σ) (t : ∀ k, Need D C b τ k → σ < k) :
    Good D S T C b n σ J ∧ Need D C b σ = Need D C b τ := by
  have a : Gap D C.high C.low b τ σ := fun i j e => t _ ⟨i,j,e,rfl⟩
  exact ⟨⟨h.stored,a.advance p h.state,h.index.wait a p,h.keys⟩,
    by funext s; simp only [Need,Open,a.pending p]⟩

def Recorded (H : Sheet ℕ) (x : Stamp) := (ofLex x).2 ∈ H.rows (ofLex x).1

def Changes (D D' : System) (C C' : Port) (b : ℕ) (τ σ : Stamp)
    (K : Stamp → Prop) (H H' : Sheet ℕ) :=
  (∀ t, Recorded H t → Recorded H' t) ∧
  (∀ t, Need D' C' b σ t → Need D C b τ t ∨ Recorded H' t ∧ K t)

end GMP.Search.Line

/-!
# Paying for new keys while preserving older positions
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

structure Header (b n : ℕ) (H : Sheet ℕ) : Prop where
  ready : Ready H n
  static : Static b n H

structure Receipt (D D' : System) (C C' : Port) (b : ℕ) (τ σ : Stamp)
    (K : Stamp → Prop) (a : Array Ticket) : Prop where
  output : ∀ ⦃t⦄, t ∈ a → Need D' C' b σ (toLex t.1) ∧ K (toLex t.1)
  inserted : ∀ ⦃u⦄, Need D' C' b σ u → Need D C b τ u ∨ ∃ t ∈ a, toLex t.1 = u

theorem Receipt.fits (h : Receipt D D' C C' b τ σ K a)
    (g : Good D' S' T' C' b n σ J') :
    ∀ t ∈ a, Tray.fits n t :=
  fun _ t => (g.valid (h.output t).1).1

theorem Receipt.consume (h : Receipt D D' C C' b τ σ K a)
    (g : Good D' S' T' C' b n σ J') (f : Static b n H) :
    Static b n (included H a) ∧ Changes D D' C C' b τ σ K H (included H a) := by
  refine ⟨?_,fun _ k => (contains _ _ _ _).mpr (.inl k),?_⟩
  · intro d x p
    rcases (contains _ _ _ _).mp p with r | ⟨i,j,t⟩
    · exact f r
    exact g.valid (h.output t).1
  intro u s
  rcases h.inserted s with r | ⟨⟨⟨d,x⟩,i,j⟩,p,rfl⟩
  · exact .inl r
  exact .inr ⟨(contains H a d x).mpr (.inr ⟨_,_,p⟩),(h.output p).2⟩

theorem receipt_append (e : Adds D D' C.high C.low C'.high C'.low b τ L)
    (t : Delayed a C'.high C'.low b (Added L C'.high C'.low b))
    (k : ∀ i j, Added L C'.high C'.low b i j → K (Before C'.high C'.low b i j)) :
    Receipt D D' C C' b τ τ K a := by
  constructor
  · rintro ⟨⟨d,x⟩,i,j⟩ r
    obtain ⟨p,g⟩ := (ticket_iff t).mp r
    have v := slot_eq.mp g
    exact ⟨⟨i,j,e.new p,v⟩,(congrArg K v).mp (k _ _ p)⟩
  rintro _ ⟨i,j,p,rfl⟩
  rcases (e.pending _ _).mp p with r | r
  · obtain ⟨_,a,b⟩ := e.old r.1
    exact .inl ⟨i,j,r,by rw [Before,Before,a,b]⟩
  exact .inr ⟨ticket C'.high C'.low b (i,j),(t _).mpr ⟨r,rfl⟩,rfl⟩

end GMP.Search.Line

/-!
# Composing the two physical index writes
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

abbrev Book := Data × Bags ℕ

def scene (C : Port) (H : Sheet ℕ) : Book := (C.data,H.data)

abbrev Batch := (ℕ × Log) × Cabinet × Array Ticket
def supply (n : ℕ) (R : Sheet Pair) (H : Sheet ℕ) (C : Port) (a : Array Ticket) : Batch :=
  ((n,R.data,H.data),cabinet C.web C.high C.low,a)

def deliver (z : Batch) : Run Book :=
  Cost.bind (Cost.frame file (z.2.1,(z.2.2,z.1.1),z.1.2)) fun q =>
  ret ((q.1,q.2.1),q.2.2)

theorem deliver_checked : Checked Bit deliver := by certify_cost [file_checked]

theorem deliver_spec (e : Header b n H) (h : Ready R (n*n))
    (g : Good D' S' T' C' b n σ J') (p : C'.queue = deposit R n a)
    (k : Receipt D D' C C' b τ σ K a) :
    ∃ H' d, deliver (supply n R H C' a) = (scene C' H',d) ∧
      Header b n H' ∧ Changes D D' C C' b τ σ K H H' ∧
      count n H' = count n H + a.size ∧ rows n C' = mass (n*n) R.rows + a.size ∧
      d ≤ 11 + 278*a.size := by
  obtain ⟨d,v,_,y,u,r,m⟩ := file_spec h e.ready (k.fits g)
  obtain ⟨f,c⟩ := k.consume g e.static
  refine ⟨_,d+0+1,?_,⟨y,f⟩,c,r,by rwa [rows,p],by omega⟩
  simp only [supply,deliver,Cost.bind,Cost.frame,v,ret,scene,Port.data,p]

theorem added (e : Header b n H) (g : Good D S T C b n τ J)
    (k : Stored W D') (s : State D' S' T' P' m' b τ J)
    (p : SmallKeys S' b n) (l : Adds D D' C.high C.low P' m' b τ L)
    (r : Delayed a P' m' b (Added L P' m' b))
    (y : ∀ i j, Added L P' m' b i j → K (Before P' m' b i j)) :
    let Y : Port := ⟨W,P',m',deposit C.queue n a⟩
    Good D' S' T' Y b n τ J ∧
    ∃ H' d, deliver (supply n C.queue H Y a) = (scene Y H',d) ∧
      Header b n H' ∧ Changes D D' C Y b τ τ K H H' ∧
      count n H' = count n H + a.size ∧ rows n Y = rows n C + a.size ∧
      d ≤ 11+278*a.size := by
  have u := g.index.arrived l r (range_of_state s p)
  have t : Good D' S' T' ⟨W,P',m',deposit C.queue n a⟩ b n τ J := ⟨k,s,u,p⟩
  exact ⟨t,deliver_spec e g.index.ready t rfl (receipt_append l r y)⟩

end GMP.Search.Line

/-!
# Enrolling a new terminal with its dated tickets
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

abbrev Join := ((Dimensions × Pair) × Pair × Edges) × Book

def enter (z : Join) : Run Book :=
  let h := z.2
  let t := z.1.1
  let q := ((t.1,t.2.1),z.1.2)
  Cost.bind (Cost.frame Post.add ((t.2.2,h.1.2,h.2),q,h.1.1)) deliver

def enrollment (D : System) (C : Port) (H : Sheet ℕ) (b n r x : ℕ) (q : Edges) : Join :=
  (((D.dim,b,n),(r,x),q),scene C H)

theorem enter_checked : Checked Bit enter := by certify_cost [Post.add_checked,deliver_checked]

def At (x : ℕ) (t : Stamp) := (ofLex t).2 = x

theorem keys_high (g : SmallKeys S b n) (v : x ≠ 0 → Small b n x) (r : ℕ) :
    SmallKeys (Relay.extend S r x) b n := by
  rintro i y (p|⟨p,rfl,rfl⟩)
  · exact g p
  exact v p

attribute [local irreducible] Post.add deliver

theorem enter_spec (e : Header b n H) (g : Good D S T C b n τ J)
    (f : D.Grows D' c L) (s : Lists q.toList L) (v : x ≠ 0 → Small b n x)
    (a : Insertion D D' S T b τ r x) :
    ∃ Y H' fee, enter (enrollment D C H b n r x q) = (scene Y H',fee) ∧
      Good D' (Relay.extend S r x) T Y b n τ J ∧ Header b n H' ∧
      Changes D D' C Y b τ τ (At x) H H' ∧
      price D' Y ≤ price D C + 2*q.size ∧ rows n Y ≤ rows n C + q.size ∧
      count n H' ≤ count n H + q.size ∧ fee ≤ 178+62*D.tiers+1850*q.size := by
  obtain ⟨M,N,A,c₁,r₁,k,z,l,t,y,b₁,f₁,p⟩ := add_spec f g.stored g.state a s
  have recent : ∀ i j, Added L (Relay.put C.high r x) N b i j →
      At x (Before (Relay.put C.high r x) N b i j) := y
  obtain ⟨ok,Y,c₂,r₂,ready,change,h,j,u⟩ := added e g k z (keys_high g.keys v _) l t recent
  refine ⟨_,_,c₁+c₂+1,?_,ok,ready,change,f₁,j.le.trans (Nat.add_le_add_left b₁ _),
    h.le.trans (Nat.add_le_add_left b₁ _),by omega⟩
  simp only [Post.spec] at r₁
  simp only [supply] at r₂
  simp only [enter,enrollment,scene,Port.data,Cost.frame,Cost.bind,r₁]
  exact congrArg (fun x : Run Book => (x.1,c₁+x.2+1)) r₂

end GMP.Search.Line

/-!
# Consolidating Grow and low activation
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

abbrev Scan := ((ℕ × Pair) × Pair) × Book

def awaken (z : Scan) : Run (Book × Array ℕ) :=
  let h := z.2
  let t := z.1.1
  let q := ((t.1,t.2.1),z.1.2)
  Cost.bind (Cost.frame Post.activate ((t.2.2,h.1.2,h.2),q,h.1.1)) fun u =>
  Cost.bind (Cost.frame deliver (u.2.2,u.1,u.2.1)) fun v =>
  ret (v.2,v.1)

def enrollmentLow (D : System) (C : Port) (H : Sheet ℕ) (b n r y : ℕ) : Scan :=
  (((D.count,b,n),r,y),scene C H)

theorem awaken_checked : Checked Bit awaken := by
  certify_cost [Post.activate_checked,deliver_checked]

attribute [local irreducible] Post.activate deliver

theorem awaken_later (e : Header b n H) (g : Good D S T C b n τ J)
    (v : D.Safe c) (k : Activation D T b τ r y) (gap : d ≤ 2*height b y) :
    ∃ Y H' q z fee, awaken (enrollmentLow D C H b n r y) = ((scene Y H',z),fee) ∧
      Good D S (Extend T r y) Y b n τ J ∧ Header b n H' ∧
      Changes D D C Y b τ τ (fun s => d < (ofLex s).1) H H' ∧
      Relay.Change D C.web r y C.low Y.low q z ∧
      q.size + price D Y = 1 + price D C ∧ rows n Y ≤ rows n C + q.size ∧
      count n H' ≤ count n H + q.size ∧ z.size ≤ q.size ∧ fee ≤ 50+525*q.size := by
  obtain ⟨M,Q,Z,A,c₁,r₁,ch,t,l,u,k₁,z₁,a,p⟩ := activate_spec v g.stored g.state k
  have late : ∀ i j, Added (Incoming Q) C.high M b i j →
      d < (ofLex (Before C.high M b i j)).1 := by
    rintro i j ⟨p,_,n,h⟩
    rcases (ch.tasks (j,i)).mp p with t₀|⟨f,_⟩
    · have e' : (j,i) = (D.count,r) := by simpa using t₀
      exact (v.on_bound (t.low.legal n).1).ne.elim (congrArg Prod.fst e')
    have g : M.value j = y := (ch.label f).2.1
    change d < height b (C.high.value i) + height b (M.value j)
    unfold HighSide at h
    rw [g] at h ⊢
    omega
  obtain ⟨ok,Y,c₂,r₂,ready,change,h,j,pr⟩ :=
    added e g g.stored t g.keys l u (K:=fun s => d < (ofLex s).1) late
  refine ⟨_,_,_,Z,c₁+(c₂+0+1)+1,?_,ok,ready,change,ch,p,
    j.le.trans (Nat.add_le_add_left k₁ _),h.le.trans (Nat.add_le_add_left k₁ _),z₁,by omega⟩
  simp only [Post.data] at r₁
  simp only [supply] at r₂
  simp only [awaken,enrollmentLow,scene,Port.data,Cost.frame,Cost.bind,r₁,r₂,ret]

end GMP.Search.Line

