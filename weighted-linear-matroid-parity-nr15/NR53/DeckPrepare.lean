import NR53.DeckPorts
import NR53.DeckCost
import NR53.DeckTableCost
import NR53.PoolNode
import NR53.DeckDirectory

/-! Materialize every physical address tag and find both gate positions with two scalar scans. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
variable [DecidableEq F] {I : Type*} {T : I → ℝ} {X : Type}
open Pool

theorem fixed_axis {m : X → ℕ} {v w : X → Ids}
    (a : Fixed F v) (d : Fixed F w) (h : Fixed F m) :
    Fixed F (fun i => axisId (v i) (w i) (m i)) :=
  (h.lt a.fst).by_test (a.snd.get h) (d.snd.get (h.dec a.fst))

abbrev Labels := Deck × ℕ × Ids × Ids

theorem paid_tags (d : I → Deck) (m : I → ℕ)
    (w : ∀ i b, Limit (d i) b (T i)) :
    Paid F (fun i => (d i,m i)) (fun i => (d i).tags (m i)) T := by
  have h : Budget T := fun i => (w i true).one
  have v := Paid.input (F:=F) (a:=fun i => (d i,m i)) (T:=T)
  have l := fun b => v.fst.seq (paid_heads d (fun i => w i b))
  let q : I → Labels := fun i => (d i,m i,(d i).heads true,(d i).heads false)
  have a := Fixed.var (F:=F) (X:=Labels)
  have b := Fixed.var (F:=F) (X:=Labels × ℕ)
  have n := a.snd.snd.fst.fst.inc a.snd.snd.fst.fst
  have z := fixed_axis b.fst.snd.snd.fst b.fst.snd.snd.snd b.snd
  have p := b.fst.snd.fst
  have f := (z.lt p).by_test (((b.fst.fst.snd.get z).fst.snd.snd).branch
    (.num 1) ((Fixed.num 2).inc z)) (.num 0)
  have y : Budget (fun i => 2*T i) := fun i => by linarith [h i]
  have c (i) : ((((d i).heads true).1+((d i).heads true).1:ℕ):ℝ) ≤ 2*T i := by
    rw [Nat.cast_add,two_mul]
    exact add_le_add (w i true).heads (w i true).heads
  apply (v.fst.pair (v.snd.pair ((l true).pair (l false)))).seq
  apply Paid.grow (T:=fun i => 2*T i) _ 2 (fun i => by simp)
  exact ((n.argmax (z.eq (p.inc (.num 1))) (.int 0) q y c).pair
    (n.argmax (z.eq p) (.int 0) q y c)).pair (n.payTab (.num 0) f q y c)

/-! Attach exactly one stored callback descriptor to each selected header and assemble the two-sided numerical input. -/
section
variable {W : Type}

def targets (x : Deck) (b : Bool) (z : Mem W) :=
  tab (z 0) (x.n b) (fun i => z (x.owner (x.atSlot b i)))

theorem target_at (z : Mem W) (h : j < x.n b) :
    x.targets b z j = z (x.owner (x.atSlot b j)) :=
  tab_in _ (fun i => z (x.owner (x.atSlot b i))) h

def pack (l : Pool F) (z : Mem W) : Batch.Side F (Pool F × Mem W) :=
  (l.t,l.o,(l,z),l.start)

def prepare (x : Deck) (D : Grid F) (z : Mem W) (N j : ℕ) :
    Requests.Arg F (Mem W) (Mem W) :=
  ((x.n true,x.table D,pack (x.pool true F) (x.targets true z),
    pack (x.pool false F) (x.targets false z)),N,j,x.tags N)

theorem paid_targets (d : I → Deck) (m : I → Mem W)
    (w : ∀ i, Limit (d i) b (T i)) :
    Paid F (fun i => (d i,m i)) (fun i => (d i).targets b (m i)) T := by
  have h : Budget T := fun i => (w i).one
  have v := Paid.input (F:=F) (a:=fun i => (d i,m i)) (T:=T)
  have a := Fixed.var (F:=F) (X:=(Deck × Mem W) × Ids)
  have s := Fixed.var (F:=F) (X:=((Deck × Mem W) × Ids) × ℕ)
  apply (v.pair (v.fst.seq (paid_heads d w))).seq
  exact a.snd.fst.payTab (a.fst.snd.get (.num 0))
    (s.fst.fst.snd.get ((s.fst.fst.fst.snd.get (s.fst.snd.snd.get s.snd)).snd.fst)) _
    h (fun i => (w i).heads)

theorem paid_pack (d : I → Deck) (m : I → Mem W)
    (w : ∀ i, Limit (d i) b (T i)) :
    Paid F (fun i => (d i,m i))
      (fun i => pack ((d i).pool b F) ((d i).targets b (m i))) T := by
  have v := Paid.input (F:=F) (a:=fun i => (d i,m i)) (T:=T)
  have r := v.fst.seq (paid_pool d w)
  have a := Fixed.var (F:=F) (X:=Pool F × Mem W)
  exact (r.pair (paid_targets d m w)).thenFixed
    (a.fst.fst.snd.pair (a.fst.snd.fst.pair (a.pair a.fst.snd.snd.snd.snd.snd)))
    (fun i => (w i).one)

/-! Cost of constructing the exact invocation of the recursive cofactor solver from the virtual selection. The large-by-large omitted rectangle never appears in this input. -/
abbrev Feed (F W : Type) := Deck × Grid F × Mem W × ℕ × ℕ

def emit (q : Feed F W) := q.1.prepare q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

theorem paid_emit (q : I → Feed F W) (w : ∀ i b, Limit (q i).1 b (T i))
    (c : ∀ i, ((q i).1.t true:ℝ)*(q i).1.t false ≤ T i) :
    Paid F q (fun i => emit (q i)) T := by
  let d := fun i => (q i).1
  let g := fun i => (q i).2.1
  let m := fun i => (q i).2.2.1
  let l := fun i => (q i).2.2.2.1
  have a := Paid.input (F:=F) (a:=q) (T:=T)
  have s := a.fst.seq (paid_heads d (fun i => w i true))
  have z := (a.fst.pair a.snd.fst).seq (paid_table d g w c)
  have y := fun b => (a.fst.pair a.snd.snd.fst).seq
    (paid_pack d m (fun i => w i b))
  have r := (a.fst.pair a.snd.snd.snd.fst).seq (paid_tags d l w)
  exact (s.fst.pair (z.pair ((y true).pair (y false)))).pair
    (a.snd.snd.snd.fst.pair (a.snd.snd.snd.snd.pair r))

end

end Deck

end NR53.Recovery
