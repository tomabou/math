import NR53.RelayEngine

/-! Only the column side of the alarm is permuted. Its physical frame is accessed through the original column on each individual read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Renumber
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}
variable {Q V : Axis} {σ : Mem ℕ} {B : Grid F} {A : I → Drive F}
  {Y : I → X} {J : Jump} {v : Held.Frame F} {g : Routing} {S : I → Mem ℕ}

structure Order (u : Plan) (σ : Mem ℕ) : Prop where
  into : ∀ i < cols u, σ i < cols u
  onto : ∀ i < cols u, ∃ j < cols u, σ j = i
  inj : ∀ i < cols u, ∀ j < cols u, σ i = σ j → i = j

def axisAt (σ : Mem ℕ) (Q : Axis) : Axis :=
  fun b i => Q b (if b then i else σ i)

def board (σ : Mem ℕ) (B : Grid F) : Grid F := fun j i => B j (σ i)

theorem axis_flow (σ : Mem ℕ) (Q V : Axis) (d : ℕ) :
    flow (axisAt σ Q) (axisAt σ V) d = axisAt σ (flow Q V d) := by
  funext b i;rfl

theorem Order.in_range (q : Order u σ) (h : i < sources u b) :
    (if b then i else σ i) < sources u b := by
  cases b
  · exact q.into i h
  exact h

theorem Order.common (q : Order u σ) {e : ℤ} (s : Common u Q V e) :
    Common u (axisAt σ Q) (axisAt σ V) e :=
  fun b _ l => s b _ (q.in_range l)

theorem Order.check (q : Order u σ) (e : Agrees u a B) (j : ℕ) (r : j < rows u)
    (i : ℕ) (c : i < cols u) :
    delayAt a.2.2.1 (axisAt σ (frontPrice a)) (axisAt σ (frontSpeed a)) (board σ B) j i =
      delayAt a.2.2.1 (frontPrice a) (frontSpeed a) (frontTable a) j (σ i) := by
  simp only [delayAt,board,e j r _ (q.into _ c)];rfl

theorem Order.each (q : Order u σ) (e : Agrees u a B) (d : ℕ) :
    Each u a.2.2.1 (axisAt σ (frontPrice a)) (axisAt σ (frontSpeed a)) (board σ B) d ↔
      Each u a.2.2.1 (frontPrice a) (frontSpeed a) (frontTable a) d := by
  constructor
  · intro y j h i g
    obtain ⟨l,c,rfl⟩ := q.onto i g
    rw [← q.check e j h l c]
    exact y j h l c
  intro y j h i g
  rw [q.check e j h i g];exact y _ h _ (q.into i g)

theorem Order.touched (q : Order u σ) (h : i < cols u) :
    Touch u (axisAt σ Q) (axisAt σ V) d j i ↔ Touch u Q V d j (σ i) := by
  simp only [Touch,h,q.into _ h,true_and,axis_flow];rfl

/-! A reindexed clock has exactly the same positive deadline constraint. The proof compares every scalar delay in both directions. -/
section

structure Primed (u : Plan) (σ : Mem ℕ) (a : Drive F)
    (P : Clocks) (K : Keys) (z : Banks) (t : ℕ) : Prop where
  order : Order u σ
  dims : shape u a
  setup : Sized u
  space : Room u P (deadline a)
  tables : Both u P K z
  clocks : Synced u P K t (axisAt σ (frontPrice a)) (axisAt σ (frontSpeed a))
  parity : Common u (frontPrice a) (frontSpeed a) a.2.1
  pos : 0 < delta a

variable (q : Primed u σ a P K z t) (e : Agrees u a B)
  (h₀ : Found u P K z (blocks u (board σ B)) (2*(deadline a:ℤ)) f k)
include q e h₀

theorem duration_eq : duration f = delta a := by
  have op : Open u (axisAt σ (frontPrice a)) (axisAt σ (frontSpeed a)) (board σ B) :=
    open_of_unit ((q.order.each e 1).mpr (((ticks_rectangle (d:=1) q.dims).mp q.pos).2))
  have m (d) : d ≤ duration f ↔ d ≤ delta a :=
    (h₀.rectangle q.clocks op (deadline_le a) d).trans
      ((and_congr_right (fun _ => q.order.each e d)).trans (ticks_rectangle q.dims).symm)
  exact le_antisymm ((m _).mp le_rfl) ((m _).mpr le_rfl)

theorem time_exact : f.1 = 2*(delta a:ℤ) := by
  rw [h₀.twice (fun _ r _ _ => q.clocks.even (q.order.common q.parity) r),
    duration_eq q e h₀]

end

/-! Return every equality in the original numbering with the original side bit. Bijectivity preserves distinctness and all simultaneous ties. -/
def remap (σ : Mem ℕ) (x : Addr) : Addr :=
  directed x.1 (row x) (σ (col x))

def restore (σ : Mem ℕ) (v : Record) : Record :=
  (v.1,tab (false,0,0) v.1 fun i => remap σ (v.2 i))

def original (σ : Mem ℕ) (h : Jump) : Jump := (h.1,h.2.1,restore σ h.2.2)

theorem remap_dir (σ : Mem ℕ) (b : Bool) (i j : ℕ) :
    remap σ (directed b j i) = directed b j (σ i) := by
  unfold remap;rw [row_directed,col_directed];rfl

theorem restore_at (σ : Mem ℕ) (e : i < a₀.1) :
    (restore σ a₀).2 i = remap σ (a₀.2 i) :=
  tab_in (false,0,0) (fun j => remap σ (a₀.2 j)) e

def Reports (u : Plan) (Q V : Axis) (d : ℕ) (v : Record) :=
  ∀ j i, (∃ b, listed v (directed b j i)) ↔ Touch u Q V d j i

theorem Reports.limit (y : Reports u Q V d a₀) (h : i < a₀.1) : col (a₀.2 i) < cols u :=
  ((y _ _).mp ⟨_,i,h,(directed_of _).symm⟩).2.1

theorem Order.distinct (q : Order u σ) (a : distinct a₀) (g : Reports u Q V d a₀) :
    distinct (restore σ a₀) := by
  intro i r j s h
  change i < a₀.1 at r
  change j < a₀.1 at s
  rw [restore_at _ r,restore_at _ s] at h
  apply a.address r s
  · have eq := congrArg Prod.fst h
    exact eq
  · simpa only [remap,row_directed] using congrArg row h
  exact q.inj _ (g.limit r) _ (g.limit s) (by
    simpa only [remap,col_directed] using congrArg col h)

theorem Order.reports (q : Order u σ) (g : Reports u (axisAt σ Q) (axisAt σ V) d a₀) :
    Reports u Q V d (restore σ a₀) := by
  intro j i
  constructor
  · rintro ⟨b,l,t,h⟩
    change l < a₀.1 at t
    rw [restore_at _ t,remap] at h
    have w : row (a₀.2 l) = j := by simpa only [row_directed] using congrArg row h
    have z : σ (col (a₀.2 l)) = i := by simpa only [col_directed] using congrArg col h
    rw [← w,← z,← q.touched (g.limit t)]
    exact (g _ _).mp ⟨_,l,t,(directed_of _).symm⟩
  intro h
  obtain ⟨r,l,rfl⟩ := q.onto _ h.2.1
  obtain ⟨b,i,t,f⟩ := (g j r).mpr ((q.touched l).mpr h)
  exact ⟨b,i,t,by rw [restore_at _ t,f,remap_dir]⟩

/-! Restoring one listed pair takes constant scalar work. No comparison of two records or arrays is used. -/
theorem fixed_remap : Fixed F (fun t : Mem ℕ × Addr => remap t.1 t.2) := by
  have v := Fixed.var (F:=F) (X:=Mem ℕ × Addr)
  have r := v.snd.fst.branch v.snd.snd.snd v.snd.snd.fst
  have c := v.fst.get (v.snd.fst.branch v.snd.snd.fst v.snd.snd.snd)
  exact v.snd.fst.pair (v.snd.fst.branch (c.pair r) (r.pair c))

theorem paid_restore (S : I → Mem ℕ) (R : I → Record) (b : Budget T)
    (h : ∀ i, ((R i).1:ℝ) ≤ T i) :
    Paid F (fun i => (S i,R i)) (fun i => restore (S i) (R i)) T := by
  let Y := fun i => (S i,R i)
  have z := Fixed.var (F:=F) (X:=Mem ℕ × Record)
  have v := Fixed.var (F:=F) (X:=(Mem ℕ × Record) × ℕ)
  have f := (v.fst.fst.pair (v.fst.snd.snd.get v.snd)).seq fixed_remap
  have e := (Fixed.bit (F:=F) (X:=Mem ℕ × Record) false).pair ((Fixed.num 0).pair (Fixed.num 0))
  exact (z.snd.fst.paid Y b).pair (z.snd.fst.payTab e f Y b h)

theorem paid_original (S : I → Mem ℕ) (R : I → Jump) (b : Budget T)
    (h : ∀ i, ((R i).2.2.1:ℝ) ≤ T i) :
    Paid F (fun i => (S i,R i)) (fun i => original (S i) (R i)) T := by
  have v := Paid.input (F:=F) (a:=fun i => (S i,R i)) (T:=T)
  exact v.snd.fst.pair (v.snd.snd.fst.pair
    ((v.fst.pair v.snd.snd.snd).seq (paid_restore _ _ b h)))

/-! The returned time, contact record and bank accounting are all derived from the one result of the numerical search. -/
structure Step (u : Plan) (σ : Mem ℕ) (a : Drive F) (P : Clocks) (K : Keys)
    (t : ℕ) (r : Jump) (k : ℕ) : Prop where
  correct : r.1 = delta a
  distinct : Alarm.distinct r.2.2
  short : r.2.2.1 ≤ k
  ties : Reports u (frontPrice a) (frontSpeed a) r.1 r.2.2
  next : ∃ L, Both u (laterBoth P r.1) L r.2.1 ∧
    (stock u L).card + k = (stock u K).card ∧
    Synced u (laterBoth P r.1) L (t+r.1)
      (axisAt σ (flow (frontPrice a) (frontSpeed a) r.1)) (axisAt σ (frontSpeed a))

theorem Primed.complete (q : Primed u σ a P K z t) (e : Agrees u a B)
    (v : Found u P K z (blocks u (board σ B)) (2*(deadline a:ℤ)) f k) :
    Step u σ a P K t (original σ (advanceResult (delta a,f))) k := by
  have y := time_exact q e v
  have r : Reports u (axisAt σ (frontPrice a)) (axisAt σ (frontSpeed a)) (delta a) f.2.2 :=
    fun _ _ => v.contact q.clocks y q.pos
  exact ⟨rfl,q.order.distinct v.unique r,v.length,q.order.reports r,v.persist q.clocks y⟩

/-! Read the reindexed column by a single paid lookup, with no rebuilding of the routed matrix. -/
section
variable {M : X → Plan} {N : X → Mem ℕ} {R : I → Grid F}

theorem elements (w : Fixed F N) (q : ∀ i, Order (M (Y i)) (N (Y i)))
    (c : Held.Cells Y (fun i => rows (M (Y i))) (fun i => cols (M (Y i))) R T) :
    Held.Cells Y (fun i => rows (M (Y i))) (fun i => cols (M (Y i)))
      (fun i => board (N (Y i)) (R i)) T := by
  let Z := Held.Address (fun i => rows (M (Y i))) (fun i => cols (M (Y i)))
  let y (j : Z) := (Y j.1,j.2.1.val,j.2.2.val)
  let a := Fixed.var (X:=X × ℕ × ℕ) (F:=F)
  have d := (a.fst.seq w).get a.snd.snd
  exact ⟨c.budget,((c.pull (fun j : Z => j.1)).advance (y:=y) a.fst).get a.snd.fst d
    (fun j => j.2.1.isLt) (fun j => (q j.1).into _ j.2.2.isLt)⟩

end

/-! The reader pays per physical access, the numerical search is charged per removal, and translating the output costs at most that many address operations. -/
theorem search {M : X → Plan} {N : X → Mem ℕ} {R : I → Grid F}
    {P : I → Clocks} {K : I → Keys} {t : I → ℕ} {z : I → Banks}
    (l : Fixed F M) (o : Fixed F N) (w : ∀ i, Fits (M (Y i)) (T i))
    (u : ∀ i, Primed (M (Y i)) (N (Y i)) (A i) (P i) (K i) (z i) (t i))
    (y : Held.Cells Y (fun i => rows (M (Y i))) (fun i => cols (M (Y i))) R T)
    (e : ∀ i, Agrees (M (Y i)) (A i) (R i)) :
    ∃ (r : I → Jump) (k : I → ℕ),
      (∀ i, Step (M (Y i)) (N (Y i)) (A i) (P i) (K i) (t i) (r i) (k i)) ∧
      Paid F (fun i => (Y i,z i,deadline (A i))) r
        (fun i => scanCost (k i) (T i)) := by
  have c := elements (M:=M) o (fun i => (u i).order) y
  have d := read_cells l c
  obtain ⟨f,k,h,p⟩ := d.examine l (fun i => (u i).setup) w
    (fun i => (u i).tables) (fun i => (u i).space) (fun _ => le_rfl)
  let B := fun i => scanCost (k i) (T i)
  have b : Budget B := fun i => one_le_mul_of_one_le_of_one_le (by simp) (w i).one
  have v := Fixed.var (F:=F) (X:=X × Banks × ℕ)
  have q := v.fst.pair (v.snd.fst.pair (v.snd.snd.asInt.plus v.snd.snd.asInt))
  let Z := fun i => (Y i,z i,deadline (A i))
  have j := ((q.paid Z b).congr (f:=fun i => (Y i,z i,2*(deadline (A i):ℤ)))
    (fun i => by simp [Z,two_mul])).seq p
  have a := ((j.thenFixed (fixed_duration Fixed.var) b).congr
    (fun i => duration_eq (u i) (e i) (h i))).pair j
  let res := fun i => advanceResult (delta (A i),f i)
  have g := a.thenFixed fixed_advanced b
  have t₀ (i) : ((res i).2.2.1:ℝ) ≤ B i :=
    (Nat.cast_le.mpr (h i).length).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (w i).one))
  refine ⟨fun i => original (N (Y i)) (res i),k,
    fun i => (u i).complete (e i) (h i),?_⟩
  exact (((v.fst.seq o).paid Z b).pair g).seq (paid_original _ res b t₀)

/-! A single program for every field instance handles arbitrary valid physical frames and permutations, including changes of all input dimensions. -/
abbrev Port (F : Type) := Plan × Mem ℕ × Routing × Held.Frame F
abbrev Scanner (F : Type) [Field F] [DecidableEq F] :=
  Code F (Port F × Banks × ℕ) Jump

def Works (p : Scanner F) (C : ℕ) :=
  ∀ u σ a P K z t g v w (B : ℝ), Primed u σ a P K z t → Relay.Ready u a g v w →
    Fits u B → (w:ℝ) ≤ B →
    let y := p.run ((u,σ,g,v),z,deadline a)
    ∃ k, Step u σ a P K t y.1 k ∧ (y.2:ℝ) ≤ C * scanCost k B

structure Case (F : Type) [Field F] [DecidableEq F] where
  port : Port F
  banks : Banks
  num : Drive F
  prices : Clocks
  keys : Keys
  time : ℕ
  cap : ℕ
  fee : ℝ
  prep : Primed port.1 port.2.1 num prices keys banks time
  data : Relay.Ready port.1 num port.2.2.1 port.2.2.2 cap
  fits : Fits port.1 fee
  room : (cap:ℝ) ≤ fee

theorem engine (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Scanner F) (C : ℕ), Works p C := by
  have e := Fixed.var (F:=F) (X:=Port F)
  have b := live_cells (x:=Case.port (F:=F)) (u:=Prod.fst)
    e.snd.snd.fst e.snd.snd.snd (fun i => i.data.1) (fun i => i.data.2.1)
    (fun i => i.fits.one) Case.room
  obtain ⟨r,k,h,p,C,j⟩ := search (Y:=Case.port (F:=F)) (t:=Case.time)
    (A:=Case.num) (P:=Case.prices) (K:=Case.keys) (z:=Case.banks) (T:=Case.fee)
    e.fst e.snd.fst Case.fits Case.prep b (fun i => i.data.2.2)
  refine ⟨p,C,?_⟩
  intro u σ a P K z t g v w B d s b l
  let i : Case F := ⟨(u,σ,g,v),z,a,P,K,t,w,B,d,s,b,l⟩
  have y : (p.run ((u,σ,g,v),z,deadline a)).1 = r i := (j i).1
  exact ⟨k i,by rw [y];exact h i,(j i).2⟩

end NR53.Alarm.Renumber
