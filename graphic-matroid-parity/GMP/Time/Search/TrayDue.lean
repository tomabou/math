import GMP.Time.Search.TrayHeads

/-!
# Basic facts about the physical turn index
-/

namespace GMP.Search.Tray

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post

variable {D D' : System} {L S T K J : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ}

def slot (P m : Sparse) (b i j : ℕ) := (day b (P.value i) (m.value j),P.value i)
def Range (P m : Sparse) (b n : ℕ) (K : Links) :=
  ∀ ⦃i j⦄, K i j → valid n (slot P m b i j).1 (slot P m b i j).2

def Index (R : Sheet Pair) (P m : Sparse) (b n : ℕ) (K : Links) :=
  ∀ ⦃d x⦄, valid n d x → ∀ i j, (i,j) ∈ R.rows (addr n d x) ↔ K i j ∧ (d,x) = slot P m b i j

structure Register (R : Sheet Pair) (D : System) (P m : Sparse) (b n : ℕ) (τ : Stamp) : Prop where
  ready : Ready R (n*n)
  bound : Range P m b n (Pending D P m b τ)
  eq : Index R P m b n (Pending D P m b τ)

theorem slot_eq {d x : ℕ} : (d,x) = slot P m b i j ↔ Before P m b i j = atTime d x := by
  exact ⟨fun e => congrArg toLex e.symm,fun v => (toLex.injective v).symm⟩

theorem ticket_iff (h : Delayed a P m b K) :
    ((d,x),i,j) ∈ a ↔ K i j ∧ (d,x) = slot P m b i j := by
  rw [h]
  exact and_congr_right fun _ => ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e rfl⟩

theorem good_entries (h : Delayed a P m b K) (e : Range P m b n K) :
    ∀ t ∈ a, fits n t := by
  rintro ⟨⟨d,x⟩,i,j⟩ r
  obtain ⟨t,r⟩ := (ticket_iff h).mp r
  have w := e t
  rwa [← r] at w

theorem Index.more (h : Index R P m b n J) (u : Delayed a P m b K)
    (v : Range P m b n K) : Index (deposit R n a) P m b n (Combine J K) := by
  intro d x w i j
  rw [deposited w (good_entries u v),h w,ticket_iff u,Combine,or_and_right]

theorem Register.wait (h : Register R D P m b n τ)
    (g : Gap D P m b τ σ) (l : τ ≤ σ) : Register R D P m b n σ := by
  refine ⟨h.ready,?_,?_⟩
  · rw [g.pending l]; exact h.bound
  rw [g.pending l]; exact h.eq

theorem Register.head (h : Register R D P m b n τ)
    (p : Pending D P m b τ i j) (t : Before P m b i j = atTime d x) :
    valid n d x ∧ (i,j) ∈ R.rows (addr n d x) := by
  have f := h.bound p
  have eq := slot_eq.mpr t
  rw [← eq] at f
  exact ⟨f,(h.eq f _ _).mpr ⟨p,eq⟩⟩

end GMP.Search.Tray

/-!
# Indexing an arrival or an activation batch
-/

namespace GMP.Search.Tray

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post

variable {D D' : System} {L S T K J : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ}

def Small (b n x : ℕ) := x < n ∧ 2*height b x < n

def SmallKeys (S : Links) (b n : ℕ) := ∀ ⦃i x⦄, S i x → Small b n x

theorem range_of_state (h : State D S T P m b τ J) (g : SmallKeys S b n) :
    Range P m b n (Pending D P m b τ) := by
  intro i j e
  obtain ⟨_,k,r,_⟩ := h.high.legal e.1.high
  exact ⟨(above e.1.side).trans (g r).2,(g r).1⟩

theorem Register.changed (h : Register R D P m b n τ)
    (e : Adds D D' P m P' m' b τ L) :
    Index R P' m' b n (Pending D P m b τ) := by
  intro d x w i j
  rw [h.eq w]
  apply and_congr_right
  intro p
  obtain ⟨_,k,l⟩ := e.old p.1
  rw [slot,slot,k,l]

theorem Register.arrived (h : Register R D P m b n τ)
    (e : Adds D D' P m P' m' b τ L)
    (t : Delayed a P' m' b (Added L P' m' b))
    (v : Range P' m' b n (Pending D' P' m' b τ)) :
    Register (deposit R n a) D' P' m' b n τ := by
  have x : Range P' m' b n (Added L P' m' b) := fun _ _ g => v (e.new g)
  obtain ⟨_,_,good,_⟩ := inscribe_spec h.ready (good_entries t x)
  have u : Pending D' P' m' b τ = Combine (Pending D P m b τ) (Added L P' m' b) := by
    funext i j
    exact propext (e.pending _ _)
  exact ⟨good,v,by rw [u]; exact (h.changed e).more t x⟩

def Earliest (D : System) (P m : Sparse) (b : ℕ) (τ σ : Stamp) :=
  ∀ ⦃i j⦄, Pending D P m b τ i j → σ ≤ Before P m b i j

def batch (R : Sheet Pair) (n d x : ℕ) := (R.rows (addr n d x)).toArray

theorem Register.seeds (h : Register R D P m b n τ)
    (v : valid n d x) (l : τ < atTime d x) (s : x ≠ 0) (g : d < 2*height b x)
    (t : Earliest D P m b τ (atTime d x)) :
    Seeds D P m b τ d x (batch R n d x) := by
  refine ⟨l,s,g,?_,?_⟩
  · intro i j p
    rw [batch,List.mem_toArray,h.eq v] at p
    exact ⟨p.1.1,slot_eq.mp p.2⟩
  intro i j p f
  rw [batch,List.mem_toArray,h.eq v]
  exact ⟨p,slot_eq.mpr (le_antisymm f (t p))⟩

end GMP.Search.Tray

/-!
# Withdrawing a complete due batch
-/

namespace GMP.Search.Tray

open GMP.Cost GMP.Queries.Digit Street Pouch Hub Relay Post

variable {D D' : System} {L S T K J : Links} {W : Web} {P P' m m' : Sparse}
  {i j b d x y u v r n c : ℕ} {a : Array Ticket} {R : Sheet Pair} {H : Sheet ℕ}
  {τ σ : Stamp} {t : Ticket} {q : Edges} {z : Array ℕ}

def remainder (R : Sheet Pair) (D : System) (P m : Sparse) (b n : ℕ)
    (τ : Stamp) (d x : ℕ) : Links :=
  fun i j => Pending D P m b τ i j ∧ (i,j) ∉ batch R n d x

theorem Register.remove (h : Register R D P m b n τ)
    (v : valid n d x) (s : Seeds D P m b τ d x (batch R n d x))
    (f : Flow D W m b d x P (batch R n d x) P' q z) :
    Index (R.reset (addr n d x)) P' m b n (remainder R D P m b n τ d x) := by
  intro u y k i j
  rw [erased,h.eq k,remainder]
  constructor
  · rintro ⟨t,p,g⟩
    have l := f.keep p.1.high
    refine ⟨⟨p,?_⟩,by rw [slot,l]; exact g⟩
    intro e
    have eq := (slot_eq.mpr (s.sound e).2).trans g.symm
    exact t ((addr_eq v k).mpr (Prod.mk.inj eq))
  rintro ⟨⟨p,r⟩,g⟩
  have l := f.keep p.1.high
  rw [slot,l] at g
  refine ⟨?_,p,g⟩
  intro t
  apply r
  rw [batch,List.mem_toArray,t,h.eq k]
  exact ⟨p,g⟩

theorem Register.balance (h : Register R D P m b n τ)
    (v : valid n d x) (s : Seeds D P m b τ d x (batch R n d x))
    (w : Stored W D) (f : Flow D W m b d x P (batch R n d x) P' q z)
    (t : Delayed a P' m b (Repeat m b d x q))
    (g : Range P' m b n (Pending D P' m b (atTime d x))) :
    Register (deposit (R.reset (addr n d x)) n a) D P' m b n (atTime d x) := by
  have y : Range P' m b n (Repeat m b d x q) :=
    fun _ _ l => g ((s.balance w f _ _).mpr (.inr l))
  obtain ⟨_,_,k,_⟩ := inscribe_spec (h.ready.reset (addr_lt v)) (good_entries t y)
  have e : Pending D P' m b (atTime d x) =
      Combine (remainder R D P m b n τ d x) (Repeat m b d x q) := by
    funext i j
    exact propext (s.balance w f _ _)
  exact ⟨k,g,by rw [e]; exact (h.remove v s f).more t y⟩

theorem empty_register (n b : ℕ) (dim : Dimensions) (τ : Stamp) (P m : Sparse) :
    Register (initial (0,0) (n*n)) (System.blank dim) P m b n τ := by
  refine ⟨ready_initial ..,fun _ _ p => False.elim p.1.edge,?_⟩
  intro d x h i j
  exact iff_of_false List.not_mem_nil (fun p => p.1.1.edge)

end GMP.Search.Tray

