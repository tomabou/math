import GMP.Time.Search.PostExact

/-!
# Program for a simultaneous insertion and issue batch
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

abbrev Request := ((Dimensions × ℕ) × Pair × Edges) × Cabinet

def label (z : Pair × Sparse) :=
  Cost.branch (Cost.eq z.1.2 0) (fun _ => ret z.2)
    (fun _ => Sparse.setAt (z.2,z.1))

def install (z : Request) : Run ((ℕ × Edges) × Cabinet) :=
  Cost.bind (Cost.frame label
    (((z.1.1,z.1.2.2),z.2.1.2,z.2.2),z.1.2.1,z.2.1.1)) fun v =>
  let w := v.1
  Cost.bind (Cost.frame recordInstall
    ((w.1.1.2,v.2),((w.1.1.1,w.1.2),w.2.1),w.2.2)) fun u =>
  ret ((u.1.1,u.2.1.1),(u.1.2,u.2.1.2),u.2.2)

def issue (f : Bool) (z : (ℕ × Edges) × Cabinet) : Run (Cabinet × Array Ticket) :=
  Cost.bind (Cost.frame collect (z.2.2,z.1.2,(f,z.1.1,0),z.2.1)) fun u =>
  ret ((u.2.1.2,u.1),u.2.2.1)

def add (z : Request) := Cost.bind (install z) (issue false)

theorem label_checked : Checked Bit label := by certify_cost [Sparse.setAt_checked (F:=Bit)]

theorem install_checked : Checked Bit install := by
  certify_cost [label_checked,recordInstall_checked]

theorem issue_checked (f : Bool) : Checked Bit (issue f) := by certify_cost [collect_checked]

theorem add_checked : Checked Bit add := by certify_cost [install_checked,issue_checked false]

theorem label_spec (b : x ≠ 0 → r < P.size) :
    (label ((r,x),P)).1 = Relay.put P r x ∧ (label ((r,x),P)).2 ≤ 38 := by
  by_cases e : x = 0
  · simp [label,Cost.branch,Cost.eq,e,ret,Relay.put]
  simp only [label,Cost.branch,Cost.eq,e,decide_false,Bool.false_eq_true,ite_false,
    Relay.put,set_eq (b e)]
  exact ⟨trivial,by decide⟩

theorem issue_spec (f : Bool) (b : ℕ) (q : Edges) (W : Web) (P m : Sparse) :
    ∃ l, issue f ((b,q),cabinet W P m) = ((cabinet W P m,(out (decoder f b 0 P m) q).1),l) ∧
      l ≤ 10+89*q.size ∧ (out (decoder f b 0 P m) q).1.size ≤ q.size := by
  obtain ⟨z,g,h⟩ := collect_spec q (decoder f b 0 P m)
  refine ⟨(collect (q,decoder f b 0 P m)).2+0+1,?_,by omega,?_⟩
  · simp only [issue,cabinet,Cost.bind,Cost.frame,ret,← show decoder f b 0 P m =
      ((f,b,0),P,m) from rfl,z]
    rfl
  unfold length at h
  omega

end GMP.Search.Post

/-!
# Accounting and correspondence at a simultaneous insertion
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

abbrev Price (D : System) (W : Web) := Web.funds D.count W

def spec (D : System) (W : Web) (P m : Sparse) (b r x : ℕ) (a : Edges) : Request :=
  (((D.dim,b),(r,x),a),cabinet W P m)

attribute [local irreducible] label recordInstall issue

theorem install_spec (e : D.Grows D' c L) (w : Stored W D)
    (h : State D S T P m b τ J) (u : Insertion D D' S T b τ r x)
    (t : Lists a.toList L) :
    ∃ W' q m' fee, install (spec D W P m b r x a) =
      (((b,q),cabinet W' (Relay.put P r x) m'),fee) ∧
      Stored W' D' ∧ Low D' T m' ∧ Painting D D' T m m' ∧
      q.size = a.size ∧ Lists q.toList L ∧
      Price D' W' (Relay.put P r x) m' ≤ Price D W P m + 2*a.size ∧
      fee ≤ 155 + 62*D.tiers + 1483*a.size := by
  obtain ⟨l,p⟩ := label_spec (u.bound e h.high)
  obtain ⟨Y,q,N,k,v,len,ok,lm,s,old,funds,price⟩ := recordInstall_spec e w t h.low P
  refine ⟨_,_,_,(label ((r,x),P)).2+(k+0+1)+1,?_,s,lm,⟨lm.size,lm.legal,old⟩,len,ok,
    (u.credit e h.high _ _).trans funds,by omega⟩
  simp only [install,spec,cabinet,Cost.bind,Cost.frame,ret,l,v]

attribute [local irreducible] install

theorem add_spec (e : D.Grows D' c L) (w : Stored W D)
    (h : State D S T P m b τ J) (u : Insertion D D' S T b τ r x)
    (t : Lists a.toList L) :
    let Y := Relay.put P r x
    ∃ W' m' A fee, add (spec D W P m b r x a) = ((cabinet W' Y m',A),fee) ∧
      Stored W' D' ∧ State D' (Relay.extend S r x) T Y m' b τ J ∧
      Adds D D' P m Y m' b τ L ∧ Delayed A Y m' b (Added L Y m' b) ∧
      (∀ i j, Added L Y m' b i j → Y.value i = x) ∧
      A.size ≤ a.size ∧ Price D' W' Y m' ≤ Price D W P m + 2*a.size ∧
      fee ≤ 166 + 62*D.tiers + 1572*a.size := by
  obtain ⟨Z,q,u',k,g,s,z,p,l,rr,b₁,c⟩ := install_spec e w h u t
  obtain ⟨j,v,y,a₁⟩ := issue_spec false b q Z (Relay.put P r x) u'
  refine ⟨_,_,_,k+j+1,?_,s,u.enter e h z p,u.adds e h p,new_batch (forward rr),
    fun _ _ b => (u.unseen e h p b).2.2,a₁.trans_eq l,b₁,by omega⟩
  simp only [add,Cost.bind,g,v]

end GMP.Search.Post

/-!
# Issuing activation tickets and the Grow discovery list together
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

abbrev Wake := (Pair × Pair) × Cabinet

def data (D : System) (W : Web) (P m : Sparse) (b r y : ℕ) : Wake :=
  (((D.count,b),(r,y)),cabinet W P m)

def started (z : (Wake × Edges) × Unit) : Run ((ℕ × Sparse × Bags ℕ) × Hub.Input Unit) :=
  let t := z.1
  let h := t.1.2
  ret ((t.1.1.1.2,h.1.1,h.2.1),(z.2,t.1.1.2.2),(h.2.2,t.2),h.1.2)

def wrap (z : Wake × Edges) := started (z,())

theorem started_checked : Checked Bit started := by certify_cost
theorem wrap_checked : Checked Bit wrap :=
  .input (p:=fun t : Wake × Edges => (t,())) (q:=started) (.save .unit (.lit .unit ())) started_checked

def prepare (z : Wake) : Run ((ℕ × Sparse × Bags ℕ) × Hub.Input Unit) :=
  Cost.bind (Cost.extend z 1 (z.1.1.1,z.1.2.1)) wrap
def activate (z : Wake) : Run ((Cabinet × Array Ticket) × Array ℕ) :=
  Cost.bind (prepare z) fun h =>
  Cost.bind (Cost.frame (Hub.run all) h) fun t =>
  let w := t.2.2
  let p := ((t.1.2.1,w.1.2),t.1.2.2,w.1.1.1)
  Cost.bind (Cost.frame (issue true) (w.2,(t.1.1,w.1.1.2),p)) fun v =>
  ret (v.2,v.1)

theorem prepare_checked : Checked Bit prepare := by certify_cost [wrap_checked]

theorem activate_checked : Checked Bit activate := by
  certify_cost [prepare_checked,Hub.run_checked all_expr,issue_checked true]

theorem prepare_data (D : System) (W : Web) (P m : Sparse) (b r y : ℕ) :
    prepare (data D W P m b r y) =
      (((b,P,W.front.data),start () y W.back m #[(D.count,r)]),5) := by
  simp only [prepare,wrap,started,data,cabinet,Web.data,Cost.bind,Cost.extend,Cost.alloc,
    Array.replicate_one,ret,start]

attribute [local irreducible] prepare issue Hub.run

theorem activate_spec (v : D.Safe c) (w : Stored W D) (h : State D S T P m b τ J)
    (a : Activation D T b τ r y) :
    ∃ m' q z A fee, activate (data D W P m b r y) = (((cabinet W P m',A),z),fee) ∧
      Change D W r y m m' q z ∧ State D S (Extend T r y) P m' b τ J ∧
      Adds D D P m P m' b τ (Incoming q) ∧ Delayed A P m' b (Added (Incoming q) P m' b) ∧
      A.size ≤ q.size ∧ z.size ≤ q.size ∧ fee ≤ 37+247*q.size ∧
      q.size + Price D W P m' = 1 + Price D W P m := by
  obtain ⟨N,Q,Z,fee,g,p,_,cost⟩ := h.low.activated v w.reverse a.last a.active
    w.ready.2 a.pos D.count
  obtain ⟨k,o,bound,l⟩ := issue_spec true b Q W P N
  refine ⟨_,_,_,_,5+(fee+(k+0+1)+1)+1,?_,p,activation_state v w h a p,
    activation_adds v w h a p,new_batch (incoming Q),l,p.bound,by omega,?_⟩
  · simp only [activate,Cost.bind,Cost.frame,prepare_data,g,work,pad,cabinet,Web.data,ret]
    simp only [cabinet,Web.data] at o
    rw [o]
  have x := p.account
  rw [Array.size_singleton] at x
  unfold Price Web.funds
  omega

end GMP.Search.Post

/-!
# Reporting a due high wave and generating its future tickets
-/

namespace GMP.Search.Post

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay

variable {m m' P P' : Sparse} {D D' : System} {L S T S' T' : Links}
  {W : Web} {i j k b c d x y r t u v : ℕ} {a q : Edges} {z : Array ℕ}
  {p : Pair} {τ σ : Relay.Stamp} {J : Links}

variable {f : Bool} {w : Decoder} {g : List Pair} {U V : Mail} {A : Array Ticket}

variable {K : Links} {t₀ : Ticket} {v₀ : Pair}

abbrev Hit := ((ℕ × Pair) × Edges) × Cabinet

def visit (t : Hit) : Run (Cabinet × Mail) :=
  let setup := (t.2.1.2,t.1.1)
  let z := ((setup,t.1.1.2.2),(t.2.2.1,t.1.2),t.2.1.1)
  Cost.bind (Cost.frame (Hub.run now) (t.2.2.2,z)) fun e =>
  let w := e.2.2.1
  let h := e.2.1.1
  Cost.bind (Cost.frame collect ((w.1.1,e.1),w.1.2,(false,h.2.1,h.2.2.1),w.2,h.1)) fun k =>
  ret ((k.2.1.2,k.1),k.2.2)

def highInput (W : Web) (P m : Sparse) (b d x : ℕ) (a : Edges) : Hit :=
  (((b,d,x),a),cabinet W P m)

theorem visit_checked : Checked Bit visit := by certify_cost [Hub.run_checked now_expr,collect_checked]

attribute [local irreducible] Hub.run collect

theorem visit_spec (s : Seeds D P m b τ d x a) (w : Stored W D) (v : D.Safe c)
    (h : State D S T P m b τ J) :
    ∃ P' q z U fee, visit (highInput W P m b d x a) = ((cabinet W P' m,U),fee) ∧
      Flow D W m b d x P a P' q z ∧
      State D S T P' m b (atTime d x) (Combine J (Output m b d x q)) ∧
      Delayed U.1 P' m b (Repeat m b d x q) ∧ Letters U.2 (Output m b d x q) ∧
      length U ≤ q.size ∧ fee ≤ 30 + 285*q.size ∧
      q.size + Price D W P' m = a.size + Price D W P m := by
  obtain ⟨N,Q,Z,fee,g,t,z',k⟩ := s.run w v h
  let e := decoder false b d N m
  obtain ⟨p,y,t₁⟩ := collect_spec Q e
  refine ⟨N,Q,Z,out e Q,fee+((collect (Q,e)).2+0+1)+1,?_,t,z',
    wave_batch s w v h t,wave_now s w t,t₁,by omega,?_⟩
  · simp only [visit,highInput,cabinet,Web.data,Cost.frame,Cost.bind,ret]
    simp only [start,work,pad,request] at g
    rw [g]
    simp only [e,decoder] at p ⊢
    rw [p]
  have x := t.account
  unfold Price Web.funds
  omega

end GMP.Search.Post

