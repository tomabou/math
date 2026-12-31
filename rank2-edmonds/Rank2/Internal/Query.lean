import Rank2.Internal.Challenge
import Rank2.Internal.Serial
import Rank2.Internal.Packing

/-! Uniform implementation of the directed predicate for any
costed table of boundary probes. The abstraction here is solely a
subroutine argument with a correctness, height and work contract. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

abbrev PairV (m : ℕ) := Both (AddrV m) (AddrV m)
abbrev Quad (m : ℕ) := Both (PairV m) (PairV m)
abbrev Query (D : Wire) (m : ℕ) := Code (Both D (Quad m)) Flag

variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D E : Wire} {x : D K} {y : E K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {i z u v : Fin m} {P X Y : Set (Fin m)} {f : Fin m → Fin m} {q : Query D m}

structure Valid (g : Gauge K) (q : Query D m) (x : D K) (G : Web (Fin m) A)
    (w h : ℕ) : Prop where
  low : Low g h D x
  probe : ∀ i z u v, Tests g q (x,(i,z),u,v) (G.Fits i z u v) w h

def ask (q : Query D m) (d : Code E D) (a b c e : SelectV E m) : Code E Flag :=
  .seq (.pair d (.pair (.pair a b) (.pair c e))) q

theorem Valid.ask {a b c e : SelectV E m} {d : Code E D}
    (hq : Valid g q x G w h) (hd : Cost g d y x 0 h) (ha : Cost g a y i 5 0)
    (hb : Cost g b y z 5 0) (hc : Cost g c y u 5 0) (he : Cost g e y v 5 0) :
    Tests g (ask q d a b c e) y (G.Fits i z u v) (20+w) h := by
  obtain ⟨a,hc',hr⟩ := hq.probe i z u v
  exact Tests.make (((hd.pair ((ha.pair hb).pair (hc.pair he))).seq hc').weaken
    le_rfl (by omega)) hr

abbrev Panel (D : Wire) (m : ℕ) := Both D (Both (PairV m) (Packing.Output m))

def columnTest (q : Query D m) (v : Fin m) : Code (Panel D m) Flag :=
  let iz : Code (Panel D m) (PairV m) := .seq .snd .fst
  let rows : Code (Panel D m) (Packing.Output m) := .seq .snd .snd
  serial (rows.seq .fst) (fun t => ask q .fst (iz.seq .fst) (iz.seq .snd)
    ((rows.seq .snd).atIdx t) (.addr v)) 0 m (by omega)

theorem Valid.column (hq : Valid g q x G w h) (hp : Packed P f) (hn : P.Nonempty)
    (i z v : Fin m) :
    Tests g (columnTest q v) (x,(i,z),P.ncard,f) (AllFit G i z P v)
      (P.ncard*(w+29)) h := by
  have hd := Cost.fst (B := D) (D := Both (PairV m) (Packing.Output m)) hq.low
    ((i,z),P.ncard,f)
  have hh := Peek.snd (A := D) (B := Both (PairV m) (Packing.Output m))
    g x ((i,z),P.ncard,f)
  have ha := (hh.left.left.cost (h := 0) trivial).weaken (W := 5) (by decide) le_rfl
  have hb := (hh.left.right.cost (h := 0) trivial).weaken (W := 5) (by decide) le_rfl
  have hv := (Cost.addr g (A := Panel D m) (x,(i,z),P.ncard,f) v).weaken
    (W := 5) (by decide) le_rfl
  have hc := hh.right.right.cost (low_track g f)
  have hs := serial_ok (P := fun t => G.Fits i z (f t) v)
    (hh.right.left.cost (h := 0) trivial) (fun t => hq.ask hd ha hb
      ((hc.get t).weaken (by decide) le_rfl) hv)
    (slots_le P) 0 m (by omega)
  refine (hs.iff ?_).weaken ?_ le_rfl
  · constructor
    · intro h u hu
      obtain ⟨t,ht,rfl⟩ := hp.onto _ hu
      exact h t (Nat.zero_le _) ht
    · exact fun h t _ ht => h _ (hp.valid _ ht)
  · have := (Set.ncard_pos ..).mpr hn
    simp only [Nat.sub_zero,Nat.mul_add]
    omega

def tryAll (q : Query D m) (o : Fin m) :
    Code (Both (Panel D m) (Mask m)) (Reply m) :=
  challenge o (columnTest q) (List.finRange m)

theorem Valid.tryAll (hq : Valid g q x G w h) (hp : Packed P f) (hn : P.Nonempty)
    (o i z : Fin m) (X : Set (Fin m)) :
    ∃ Y b u W, ReplyOK (AllFit G i z P) X Y b u ∧
      Cost g (tryAll q o) ((x,(i,z),P.ncard,f),included X) (b,u,included Y) W h ∧
      W+Y.ncard*(P.ncard*(w+29)) ≤ 2+m*7+(X.ncard+1)*(P.ncard*(w+29)) := by
  have hl : Low g h (Panel D m) (x,(i,z),P.ncard,f) :=
    ⟨hq.low,⟨trivial,trivial⟩,trivial,fun _ => trivial⟩
  have hc := challenge_ok (X := X) o hl (hq.column hp hn i z)
    (List.finRange m) (fun j _ => List.mem_finRange j)
  rw [List.length_finRange] at hc
  exact hc

end Rank2.Internal.Cut

