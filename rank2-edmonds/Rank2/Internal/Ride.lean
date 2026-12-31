import Rank2.Internal.Trip

/-! Uniform construction of a directed schedule. Each pass updates
the outgoing fringe and makes two scans for a new child and its parent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Ride
open Cut Frag

variable {m n : ℕ} {V S : Set (Fin m)} {l q x y : Fin m}
    {E : Fin m → Fin m → Prop} {a b : Fin m → Fin m}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

abbrev Input (m : ℕ) := Both (AddrV m) (Edges m)
abbrev Context (m : ℕ) := Both (Input m) (Queue.Sheet m)
abbrev Pick (m : ℕ) := Both (Context m) (AddrV m)
abbrev Pair (m : ℕ) := Both (Pick m) (AddrV m)
abbrev Log (m : ℕ) := Both (Track m) (Track m)

def graph (E : Fin m → Fin m → Prop) : Edges m K :=
  fun x => included {y | E x y}

def pack (E : Fin m → Fin m → Prop) (S : Set (Fin m)) (a b : Fin m → Fin m) :
    Queue.Sheet m K := (included S,included (fringe E S),a,b)

def init (m : ℕ) : Code (Input m) (Queue.Sheet m) :=
  .pair (.write (emptyMask m) .fst (.flag true))
    (.pair (.read .snd .fst) (.pair (identity m) (identity m)))

theorem init_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (q : Fin m) :
    Cost g (init m) (q,graph E) (pack E {q} id id) (9*m+3) 0 := by
  have hf := Peek.fst (A := AddrV m) (B := Edges m) g q (graph E)
  have hg := Peek.snd (A := AddrV m) (B := Edges m) g q (graph E)
  have hp := hf.cost (h := 0) trivial
  have he := hg.cost (h := 0) (fun _ _ => trivial)
  have hi := identity_ok (D := Input m) g (q,graph E) m
  have ht := (empty_ok (D := Input m) g (q,graph E) m).set hp
    (Cost.flag (A := Input m) g (q,graph E) true)
  change Cost (A := Input m) (B := Mask m) g _ _ (Function.update (included ∅) q true) _ _ at ht
  rw [write_mask,show insert q (∅ : Set (Fin m)) = {q} by ext; simp] at ht
  unfold pack
  rw [fringe_zero]
  have hh := ht.pair ((he.read hp).pair (hi.pair hi))
  exact hh.weaken (by omega) le_rfl

def child (i : Fin m) : Code (Context m) Flag :=
  both (.atIdx (.seq (.seq .snd .snd) .fst) i) (opposite (.atIdx (.seq .snd .fst) i))

def choose (m : ℕ) : Code (Context m) (AddrV m) := seek child .addr (.seq .fst .fst)

theorem choose_ok (g : Gauge K) (ht : Trip E V q a b n) (hs : Spread E V) :
    Yields g (choose m) ((q,graph E),pack E (seen q b n) a b)
      (Arrives E V (seen q b n) q) (m*9+1) 0 := by
  have h := Peek.snd (A := Input m) (B := Queue.Sheet m) g (q,graph E)
    (pack E (seen q b n) a b)
  have hf := h.right.left.cost (low_mask g (fringe E (seen q b n)))
  have hm := h.left.cost (low_mask g (seen q b n))
  have hp (i : Fin m) : Tests g (child i) ((q,graph E),pack E (seen q b n) a b)
      (i ∈ fringe E (seen q b n) ∧ i ∉ seen q b n) 8 0 :=
    (at_mask hf i).both (at_mask hm i).opposite
  have hh := (Peek.fst (A := Input m) (B := Queue.Sheet m) g (q,graph E)
    (pack E (seen q b n) a b)).left.cost (h := 0) trivial
  have H := Yields.seek (D := AddrV m) (A := Context m) (K := K) (q := fun x : Fin m => .addr x)
    (r := .seq .fst .fst) (R := Arrives E V (seen q b n) q) (w' := 1) hp
    (fun i hi => ⟨i,Cost.addr ..,.inl hi⟩)
    (fun hn => ⟨q,hh.weaken (by decide) le_rfl,ht.pad hs hn⟩)
  rw [Fintype.card_fin] at H; exact H

def father (i : Fin m) : Code (Pick m) Flag :=
  both (.atIdx (.seq (.seq .fst .snd) .fst) i)
    (.read (.atIdx (.seq (.seq .fst .fst) .snd) i) .snd)

def parent (m : ℕ) : Code (Pick m) (AddrV m) :=
  seek father .addr (.seq (.seq .fst .fst) .fst)

theorem parent_ok (g : Gauge K) (a b : Fin m → Fin m)
    (hy : Arrives E V S q y) (hq : q ∈ S) :
    Yields g (parent m) (((q,graph E),pack E S a b),y)
      (fun x => x ∈ S ∧ (x = y ∨ E x y)) (m*8+1) 0 := by
  have hf := Peek.fst (A := Context m) (B := AddrV m) g ((q,graph E),pack E S a b) y
  have hy' := (Peek.snd (A := Context m) (B := AddrV m) g ((q,graph E),pack E S a b) y).cost
    (h := 0) trivial
  have hp := hf.left.left.cost (h := 0) trivial
  have hm := hf.right.left.cost (low_mask g S)
  have he := hf.left.right.cost (h := 0) (fun _ _ => trivial)
  have hn (i : Fin m) : Tests g (father i) (((q,graph E),pack E S a b),y)
      (Parent E S i y) 7 0 :=
    (at_mask hm i).both (read_mask (he.get i) hy')
  have H := Yields.seek (D := AddrV m) (A := Pick m) (K := K) (q := fun x : Fin m => .addr x)
    (r := .seq (.seq .fst .fst) .fst) (R := fun x => x ∈ S ∧ (x = y ∨ E x y)) (w' := 1) hn
    (fun i hi => ⟨i,Cost.addr ..,hi.1,.inr hi.2⟩)
    (fun hh => ⟨q,hp.weaken (by decide) le_rfl,hy.pad hq hh⟩)
  rw [Fintype.card_fin] at H; exact H

end Rank2.Internal.Star.Ride
