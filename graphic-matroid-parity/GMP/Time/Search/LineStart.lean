import GMP.Time.Search.HubActivate
import GMP.Time.Search.PostHigh
import GMP.Time.Search.LineAwake

/-!
# The original seed tasks are retained as an ordered prefix
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

variable {u : Sparse} {q : Edges} {z : Array ℕ} {p₀ : Pair}

variable {T T' : Links} {i₀ i₁ j₀ j₁ : ℕ}

attribute [local irreducible] tick raise

theorem process_prefix (h : Bounded guard e n c g) (w : Ready B n) (b : BoundedRows B n)
    (v : 0 < t) (r p : ℕ) (tr : Trace n B g t m a i u q z) :
    q.toList <+: (Cost.untilFrom (fun k y => tick guard (k,y)) p i
      (r,work e t B u q z)).1.2.2.1.1.2.toList := by
  induction p generalizing i u q z with
  | zero => exact ⟨[],List.append_nil _⟩
  | succ p ih =>
    by_cases l : i < q.size
    · obtain ⟨j,k,eqn⟩ : ∃ j k, q[i]? = some (j,k) := ⟨_,_,Array.getElem?_eq_some_iff.mpr ⟨l,rfl⟩⟩
      have m₁ := tr.fits (j,k) (Array.mem_iff_getElem?.mpr ⟨i,eqn⟩)
      obtain ⟨m₁',a₁,v₁,d,ex,st,_⟩ := raise_spec h w tr.size m₁ t q z
      have tc := tick_cost guard (y:=work e t B u q z) eqn r
      simp only [Cost.untilFrom,tc,ex,Bool.false_eq_true,ite_false]
      apply List.IsPrefix.trans _ (ih (tr.advance b v eqn st))
      cases st with
      | skip => exact ⟨[],List.append_nil _⟩
      | set =>
        rw [Array.toList_append]
        exact List.prefix_append ..
    have tc := tick_stop guard (y:=work e t B u q z) (i:=i) (Nat.le_of_not_gt l) r
    simp only [Cost.untilFrom,tc,ite_true]
    exact ⟨[],List.append_nil _⟩

theorem run_prefix (h : Bounded guard e n c g) (w : Ready B n) (b : BoundedRows B n)
    (v : 0 < t) (f : m.size = n) (seed : Fits a n)
    (ex : run guard (start e t B m a) = (work e t B u q z,r)) :
    a.toList <+: q.toList := by
  have g := congrArg (fun p : Run (Work F) => p.1.2.1.1.2.toList) ex
  simp only [run,Cost.bind,init_eq,drive,Cost.repeatUntil,ret] at g
  change _ = q.toList at g
  rw [← g]
  exact process_prefix h w b v (fuel B a) (fuel B a) (begin_trace f seed B _ t)

end GMP.Search.Hub

/-!
# Counting due records with multiplicity
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

theorem retained (w : Decoder) (U : Mail) (l : List Pair) : U.2.size ≤ (send w l U).2.size := by
  induction l generalizing U with
  | nil => exact le_rfl
  | cons p l ih =>
    apply le_trans _ (ih (update w.cut (value w p) U))
    unfold update
    split_ifs <;> simp

theorem all_due (w : Decoder) (U : Mail) (l : List Pair)
    (h : ∀ p ∈ l, (value w p).1 = true ∧ (value w p).2.1.1 = w.cut) :
    (send w l U).2.size = U.2.size + l.length := by
  induction l generalizing U with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,k⟩ := h _ (.head _)
    change (send _ _ (update w.cut (value w p) U)).2.size = _
    rw [ih _ (fun x m => h _ (.tail p m)),update,ite_eq_left a,ite_eq_left k]
    simp only [Array.size_push,List.length_cons]
    omega

theorem counted {a' : Edges} (s : Seeds D P m b τ d x a') (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J)
    (ex : Hub.run now (start (request m b d x) x W.front P a') =
        (work (request m b d x) x W.front P' q z,r))
    (f : Flow D W m b d x P a' P' q z) :
    a'.size ≤ (out (decoder false b d P' m) q).2.size := by
  have p := run_prefix (now_spec m b d x _) w.ready.1 (Stored_rows w v)
    (Nat.pos_of_ne_zero s.pos) h.high.size (s.fit v) ex
  let E := decoder false b d P' m
  have y : ∀ p ∈ a'.toList, (value E p).1 = true ∧ (value E p).2.1.1 = E.cut := by
    rintro ⟨i,j⟩ l
    have k : (i,j) ∈ a' := by simpa using l
    have t : (i,j) ∈ q := (f.tasks _).mpr (.inl k)
    obtain ⟨e,g⟩ := s.event w f t (s.label k).2
    change enabled b (P'.value i) (m.value j) = true ∧ day b (P'.value i) (m.value j) = d
    rw [enabled,decide_eq_true_iff]
    exact ⟨e.active,(time_same.mp g).1⟩
  obtain ⟨l,e⟩ := p
  rw [out,← e,send,List.foldl_append]
  refine le_trans ?_ (retained E (send E a'.toList (#[],#[])) l)
  rw [all_due _ _ _ y,Array.length_toList]
  exact Nat.le_add_left _ _

end GMP.Search.Post

/-!
# Length of the exposed high batch
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

attribute [local irreducible] Hub.run collect

theorem visit_count {q₀ : Edges} (s : Seeds D P m b τ d x q₀) (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J) :
    q₀.size ≤ (visit (highInput W P m b d x q₀)).1.2.2.size := by
  obtain ⟨N,Q,Z,fee,g,t,_,_⟩ := s.run w v h
  have k := counted s w v h g t
  obtain ⟨p,_,_⟩ := collect_spec Q (decoder false b d N m)
  simp only [visit,highInput,cabinet,Web.data,Cost.frame,Cost.bind,ret]
  simp only [start,work,pad,request] at g
  rw [g]
  simp only [decoder] at p ⊢
  rw [p]
  exact k

end GMP.Search.Post

/-!
# Every newly exposed request has a strictly later day
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

def Later (d : ℕ) (s : Stamp) := d < (ofLex s).1

def after (C : Port) (P' : Sparse) (R : Sheet Pair) : Port := ⟨C.web,P',C.low,R⟩

theorem receipt_visit {v₀ : Edges} (g : Good D S T C b n τ J)
    (s : Seeds D C.high C.low b τ d x q)
    (f : Flow D C.web C.low b d x C.high q P' v₀ z)
    (t : Delayed a P' C.low b (Repeat C.low b d x v₀)) (R : Sheet Pair) :
    Receipt D D C (after C P' R) b τ (atTime d x) (Later d) a := by
  constructor
  · rintro ⟨⟨e,u⟩,i,j⟩ p
    obtain ⟨k,h⟩ := (ticket_iff t).mp p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have y := (s.edge g.stored f k.1).2
    refine ⟨⟨i,j,(s.balance g.stored f _ _).mpr (.inr k),rfl⟩,?_⟩
    change d < day b (P'.value i) (C.low.value j)
    rw [y]
    exact k.2.2.2
  rintro _ ⟨i,j,h,rfl⟩
  rcases (s.balance g.stored f i j).mp h with p|p
  · refine .inl ⟨i,j,p.1,?_⟩
    change Before _ _ _ _ _ = Before P' C.low b i j
    rw [Before,Before,f.keep p.1.1.high]
  exact .inr ⟨ticket P' C.low b (i,j),(t _).mpr ⟨p,rfl⟩,rfl⟩

def withdraw (p : (ℕ × Pair) × Bags Pair) :=
  Cost.bind (Cost.mul p.1.1 p.1.2.1) fun t =>
  Cost.bind (Cost.add t p.1.2.2) fun i =>
  Pouch.drain (0,0) (p.2,i)

theorem withdraw_checked : Checked Bit withdraw := by
  certify_cost [drain_checked (0,0) (.pair .index .index)]

theorem withdraw_spec (h : Ready R (n*n)) (v : valid n d x) :
    withdraw ((n,d,x),R.data) =
      (((R.reset (addr n d x)).data,batch R n d x),97+9*(batch R n d x).size) := by
  simp only [withdraw,Cost.bind,Cost.mul,Cost.add,← show addr n d x = n*d+x from rfl,
    drain_spec (0,0) h (addr_lt v),Tray.batch,List.size_toArray,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Line

/-!
# A complete high-turn pulse
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

abbrev Input := (Pair × Pair) × Book

def turn (C : Port) (H : Sheet ℕ) (b n d x : ℕ) : Input := (((b,n),d,x),scene C H)

def strike (t : Input) : Run (Book × Edges) :=
  let h := t.1
  let g := t.2
  Cost.bind (Cost.frame withdraw (((h,g.2),g.1.1),(h.1.2,h.2),g.1.2)) fun p =>
  let z := p.1.1.1
  Cost.bind (Cost.frame Post.visit
    ((z.1.2,p.2.1,p.1.1.2),((z.1.1,z.2),p.2.2),p.1.2)) fun j =>
  Cost.bind (Cost.frame deliver (j.2.2.2,j.1,j.2.1,j.2.2.1)) fun w =>
  ret (w.2,w.1)

theorem strike_checked : Checked Bit strike := by
  certify_cost [withdraw_checked,visit_checked,deliver_checked]

def debt (D : System) (n : ℕ) (C : Port) := 2*price D C + rows n C

structure Pulse (D : System) (C Y : Port) (H H' : Sheet ℕ) (q : Edges) (n k t : ℕ) : Prop where
  price : t ≤ 141+572*k
  keys : count n H' ≤ count n H + k
  size : q.size ≤ k
  paid : k + debt D n Y ≤ debt D n C

theorem pulse {k c₀ a₀ t₀ : ℕ}
    (e : t₀ ≤ 141+9*c₀+285*k+278*a₀)
    (r : count n H' = count n H + a₀)
    (f : c₀ + rows n C' = rows n C + a₀)
    (s : a₀ + q.size ≤ k) (l : c₀ ≤ q.size)
    (p : k + price D C' = c₀ + price D C) : Pulse D C C' H H' q n k t₀ := by
  constructor <;> first | omega | unfold debt; omega

end GMP.Search.Line

/-!
# Each due ticket is paid for, including repeated tickets
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

def Marked (b d x : ℕ) (J : Links) :=
  ∀ ⦃u v⦄, J u v → u = x ∧ day b x v = d

attribute [local irreducible] withdraw Post.visit deliver
set_option maxHeartbeats 800000 in
theorem strike_spec (e : Header b n H) (g : Good D S T C b n τ J)
    (v : D.Safe c) (k : Valid b n d x) (l : τ < atTime d x)
    (t : ∀ s, Need D C b τ s → atTime d x ≤ s) :
    ∃ Y H' q J' k fee, strike (turn C H b n d x) = ((scene Y H',q),fee) ∧
      Good D S T Y b n (atTime d x) (Combine J J') ∧ Header b n H' ∧
      Changes D D C Y b τ (atTime d x) (Later d) H H' ∧
      Letters q J' ∧ Marked b d x J' ∧ Pulse D C Y H H' q n k fee := by
  have s := g.index.seeds k.1 l k.2.1 k.2.2 (fun i j u => t _ ⟨i,j,u,rfl⟩)
  obtain ⟨N,Q,Z,U,p,y,f,h,a,r,f₁,f₂,f₃⟩ := visit_spec s g.stored v g.state
  have z := visit_count s g.stored v g.state
  rw [y] at z
  have v₁ := g.index.balance k.1 s g.stored f a (range_of_state h g.keys)
  let B := C.queue.reset (addr n d x)
  let Y := after C N (deposit B n U.1)
  have h₁ : Good D S T Y b n (atTime d x) (Combine J (Output C.low b d x Q)) :=
    ⟨g.stored,h,v₁,g.keys⟩
  obtain ⟨H',p',h₂,y',a',r',d',t'⟩ := deliver_spec e (g.index.ready.reset (addr_lt k.1))
    h₁ rfl (receipt_visit g s f a _)
  let A := batch C.queue n d x
  let fee := 97+9*A.size+(p+(p'+0+1)+1)+1
  refine ⟨Y,H',U.2,_,Q.size,fee,?_,h₁,y',a',r,?_,?_⟩
  · simp only [highInput] at y
    simp only [supply,Y,after,B] at h₂
    simp only [strike,turn,scene,Port.data,Cost.bind,Cost.frame,ret,
      withdraw_spec g.index.ready k.1,y,h₂,fee,A,Y,after,B]
  · rintro i j ⟨w,u,v,_,b,rfl⟩
    exact ⟨w,(gate_iff.mp b).2⟩
  have r₁ := mass_erase C.queue.rows (addr_lt k.1)
  have m : A.size + rows n Y = rows n C + U.1.size := by
    rw [d',show A.size = (C.queue.rows (addr n d x)).length from List.size_toArray]
    change _ + (mass _ (erase _ _) + _) = mass _ _ + _
    omega
  apply pulse (a₀:=U.1.size) _ r' m f₁ z f₃
  unfold fee
  omega

end GMP.Search.Line

/-!
# Opening an empty orientation
-/

namespace GMP.Search.Line

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post Tray

variable {D D' : System} {L S T S' T' J J' : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H H' : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ} {C C' : Port} {K : Stamp → Prop}

def vacant (n : ℕ) (dim : Dimensions) : Port :=
  let c := (System.blank dim).count
  ⟨emptyWeb c,fresh c,fresh c,initial (0,0) (n*n)⟩

def openPort (p : Pair) : Run Data :=
  Cost.bind (Street.index.size p.1) fun k =>
  Cost.bind (Cost.mul p.2 p.2) fun j =>
  Cost.bind (Hub.boot k) fun y =>
  Cost.bind (Pouch.empty (0,0) j) fun z =>
  ret (y,z)

theorem open_checked : Checked Bit openPort := by
  certify_cost [Street.index.sized,Hub.boot_checked,Pouch.empty_checked (0,0) (.pair .index .index)]

theorem vacant_good (b n : ℕ) (dim : Dimensions) (τ : Stamp) :
    Good (System.blank dim) Hub.none Hub.none (vacant n dim) b n τ Hub.none :=
  ⟨empty_ready dim,State.empty ..,empty_register ..,fun _ _ h => False.elim h⟩

theorem vacant_none (n b : ℕ) (dim : Dimensions) (τ σ : Stamp) :
    ¬ Need (System.blank dim) (vacant n dim) b τ σ := by
  rintro ⟨i,j,e,_⟩
  exact e.1.edge

theorem vacant_price (n : ℕ) (dim : Dimensions) :
    debt (System.blank dim) n (vacant n dim) = 0 := by
  simp [debt,price,rows,vacant,empty_funds,mass,initial]

theorem open_eq (n : ℕ) (dim : Dimensions) :
    (openPort (dim.1,n)).1 = (vacant n dim).data ∧ (openPort (dim.1,n)).2 ≤ 866 := by
  have t := (Street.index.size_le dim.1).trans Street.index_cost
  simp only [openPort,Cost.bind,Cost.mul,Hub.boot_eq,(Pouch.empty_spec (0,0) (n*n)).2,ret]
  exact ⟨rfl,by omega⟩

theorem header (b n : ℕ) : Header b n (initial 0 n) :=
  ⟨ready_initial ..,fun _ _ h => False.elim (List.not_mem_nil h)⟩

end GMP.Search.Line

