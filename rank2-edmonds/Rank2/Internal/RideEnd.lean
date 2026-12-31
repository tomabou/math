import Rank2.Internal.Ride

/-! Two dense scans per row give a quadratic construction cost. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Ride
open Cut Frag

variable {m n : ℕ} {V S : Set (Fin m)} {l q x y : Fin m}
    {E : Fin m → Fin m → Prop} {a b : Fin m → Fin m}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def change (l : Fin m) : Code (Pair m) (Queue.Sheet m) :=
  let c : Code (Pair m) (Context m) := .seq .fst .fst
  let s := c.seq .snd
  let y : Code (Pair m) (AddrV m) := .seq .fst .snd
  let mat := (c.seq .fst).seq .snd
  .pair (.write (s.seq .fst) y (.flag true))
    (.pair (.tab (fun i => either (((s.seq .snd).seq .fst).atIdx i)
      ((mat.read y).atIdx i)))
      (.pair (.write (((s.seq .snd).seq .snd).seq .fst) (.addr l) .snd)
        (.write (((s.seq .snd).seq .snd).seq .snd) (.addr l) y)))

theorem change_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (q x y l : Fin m)
    (S : Set (Fin m)) (a b : Fin m → Fin m) :
    Cost g (change l) ((((q,graph E),pack E S a b),y),x)
      (pack E (insert y S) (Function.update a l x) (Function.update b l y)) (9*m+6) 0 := by
  have h := Peek.fst (A := Pick m) (B := AddrV m) g (((q,graph E),pack E S a b),y) x
  have hx := (Peek.snd (A := Pick m) (B := AddrV m) g (((q,graph E),pack E S a b),y) x).cost
    (h := 0) trivial
  have hy := h.right.cost (h := 0) trivial
  have hm := h.left.left.right.cost (h := 0) (fun _ _ => trivial)
  have hs := h.left.right.left.cost (low_mask g S)
  have hf := h.left.right.right.left.cost (low_mask g (fringe E S))
  have ha := h.left.right.right.right.left.cost (low_track g a)
  have hb := h.left.right.right.right.right.cost (low_track g b)
  have hs' := hs.set hy (Cost.flag g (A := Pair m) ((((q,graph E),pack E S a b),y),x) true)
  change Cost (A := Pair m) (B := Mask m) g _ _ (Function.update (included S) y true) _ _ at hs'
  rw [write_mask] at hs'
  have hf' := tab_mask (S := fringe E (insert y S)) (fun i =>
    ((at_mask hf i).either (at_mask (hm.read hy) i)).iff (fringe_insert E S y i).symm)
  exact (hs'.pair (hf'.pair ((ha.write hx l).pair (hb.write hy l)))).weaken (by omega) le_rfl

def advance (m : ℕ) : (n : ℕ) → n ≤ m → Code (Input m) (Queue.Sheet m)
  | 0,_ => init m
  | n+1,h => .keep (advance m n (by omega)) (.keep (choose m) (.keep (parent m) (change ⟨n,h⟩)))

def walked (E : Fin m → Fin m → Prop) (V : Set (Fin m)) (q : Fin m)
    (n : ℕ) (z : Queue.Sheet m K) :=
  ∃ a b, Trip E V q a b n ∧ z = pack E (seen q b n) a b

def traceW (m n : ℕ) := 9*m+3+n*(26*m+8)

theorem advance_ok (g : Gauge K) (n : ℕ) (hn : n ≤ m) (hq : q ∈ V)
    (hz : Zone E V) (hs : Spread E V) :
    Yields g (advance m n hn) (q,graph E) (walked E V q n) (traceW m n) 0 := by
  induction n with
  | zero =>
    rw [advance,traceW,zero_mul,add_zero]
    refine ⟨_,init_ok g E q,id,id,Trip.start E hq,?_⟩
    rw [seen_zero]
  | succ n ih =>
    obtain ⟨_,hc,a,b,ht,rfl⟩ := ih (by omega)
    obtain ⟨y,hy,hy'⟩ := choose_ok g ht hs
    obtain ⟨x,hx,hx'⟩ := parent_ok g a b hy' (.inl rfl)
    let l : Fin m := ⟨n,hn⟩
    have hp := change_ok g E q x y l (seen q b n) a b
    rw [advance]
    refine ⟨_,(hc.keep (hy.keep (hx.keep hp))).weaken ?_ le_rfl,_,_,
      Trip.grow (l := l) ht hz hy' hx',?_⟩
    · unfold traceW
      rw [Nat.succ_mul n]
      omega
    · rw [seen_next]

def build (m : ℕ) : Code (Input m) (Log m) :=
  .seq (advance m m le_rfl) (.seq .snd .snd)

theorem build_ok (g : Gauge K) (hq : q ∈ V) (hz : Zone E V) (hs : Spread E V) :
    ∃ a b, Tour E V q a b ∧ Cost g (build m) (q,graph E) (a,b) (traceW m m) 0 := by
  obtain ⟨_,hc,a,b,ht,rfl⟩ := advance_ok g m le_rfl hq hz hs
  refine ⟨a,b,ht.end,?_⟩
  have he := (Peek.snd (A := Mask m) (B := Both (Mask m) (Log m))
    g (included (seen q b m)) (included (fringe E (seen q b m)),a,b)).right.cost (h := 0)
      ⟨low_track g a,low_track g b⟩
  exact (hc.seq he).weaken le_rfl le_rfl

end Rank2.Internal.Star.Ride
