import WLMI.ColorHeight.DigitChain

/-! # Paid invariants for variable random tapes

The encoding is canonical for every proof relating the tape to itself.
Thus bounds stated for the source-level run are valid for every loaded tape.
-/
noncomputable section
namespace WLMI.ThreadBits.Digits
open History BodyHeight Model LV
open Twin (tree vec same Link)
open WeightBits (Ext)
variable {K X Y Z : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k q w D b a : ℕ} {s : WeightBits.State q}

def encode : {X : Type} → Source X → X → V
  | _, .empty, _ => .unit
  | _, .fair, x => .bit x
  | _, .pair p q, x => .prod (encode p x.1) (encode q x.2)
  | _, .array _ p, x => .array fun i => encode p (x i)

theorem encode_leaves (p : Source X) (x : X) : RealLeaves D b (encode p x) := by
  induction p with
  | empty => exact .unit
  | fair => exact .bit
  | pair _ _ ia ib => exact .prod (ia _) (ib _)
  | array _ _ ih => exact .array fun _ => ih _

theorem encode_repr {I : Link X Y} {p : Source X} {r : Source Y}
    (h : Twin.Tapes I p r) (x : X) : encode p x = I.repr x := by
  induction h with
  | empty => rfl
  | fair => rfl
  | pair _ _ ia ib => rw [encode,ia,ib]; rfl
  | array _ _ ih => simp only [encode,ih]; rfl

theorem encode_loaded {I : Link X X} {p : Source X}
    (h : Twin.Tapes I p p) (ξ : (Twin.draw p).Space) :
    ∃ x, (Twin.draw p).load (K:=ℚ) ξ = encode p x := by
  obtain ⟨e,he⟩ := h.loader ℚ
  exact ⟨e.symm ξ,by rw [encode_repr h,← he,Equiv.apply_symm_apply]⟩

def Good (C : Machine K) (k : ℕ) (I : Link X X) (p : Jet K X Y) (x : X) (u : p.Space) :=
  C.safe k (tree p.body) (.prod (I.repr x) (encode p.tape u))

structure JetBound (C : Machine K) (k q w : ℕ)
    (I : Link X X) (J : Link Y Y) (A : Inv q X) (B : Inv q Y) (p : Jet K X Y) : Prop where
  paired : Twin.Joint C.link I J p p
  bounded : ∀ (s : WeightBits.State q) (x : X) (u : p.Space),
    A s x → Good C k I p x u →
    ∃ t : WeightBits.State q, Ext s (w * (p.run x u).2) t ∧ B t (p.run x u).1

namespace JetBound
variable {I : Link X X} {J : Link Y Y} {H : Link Z Z}
  {A : Inv q X} {B : Inv q Y} {F : Inv q Z}
  {p : Jet K X Y} {d : Jet K Y Z}

theorem output (L : Laws C) (hp : Twin.Joint C.link I J p p) (x : X) (u : p.Space) :
    C.out (tree p.body) (.prod (I.repr x) (encode p.tape u)) = J.repr (p.run x u).1 := by
  obtain ⟨W,hw,hc⟩ := hp
  rw [encode_repr hw]
  exact L.run hc (x,u)

theorem checked (D : Ledger C k q w) (hp : Twin.Joint C.link I J p p)
    (x : X) (u : p.Space) (hx : RealLeaves s.den s.bound (I.repr x))
    (ok : Good C k I p x u) :
    ∃ t : WeightBits.State q, Ext s (w * (p.run x u).2) t ∧
      RealLeaves t.den t.bound (J.repr (p.run x u).1) := by
  obtain ⟨W,hw,hc⟩ := hp
  have ht : RealLeaves s.den s.bound (encode p.tape u) := encode_leaves _ _
  unfold Good at ok
  rw [encode_repr hw] at ok ht
  exact D.run hc (x,u) s ok (.prod hx ht)

theorem split (L : Laws C) (P : Pull C) (hp : Twin.Joint C.link I J p p)
    (x : X) (u : p.Space) (v : d.Space) (ok : Good C k I (p.link d) x (u,v)) :
    Good C k I p x u ∧ Good C k J d (p.run x u).1 v := by
  change C.safe k (.seq (.pair (.seq (.pair (.atom .fst)
    (.seq (.atom .snd) (.atom .fst))) (tree p.body))
    (.seq (.atom .snd) (.atom .snd))) (tree d.body))
    (.prod (I.repr x) (.prod (encode p.tape u) (encode d.tape v))) at ok
  obtain ⟨ha,hb⟩ := P.seq ok
  have he := (P.seq (P.pair ha).1).2
  simp only [C.out_pair,C.out_seq,C.out_fst,C.out_snd,Twin.Value.fst,Twin.Value.snd] at he hb
  rw [output L hp] at hb
  exact ⟨he,hb⟩

theorem link (L : Laws C) (P : Pull C)
    (hp : JetBound C k q w I J A B p) (hd : JetBound C k q w J H B F d) :
    JetBound C k q w I H A F (p.link d) := by
  refine ⟨Twin.Proofs.WLMI.LV.Jet.link C.link I J H p p hp.paired d d hd.paired,?_⟩
  intro s x uv hx ok
  obtain ⟨u,v⟩ := uv
  obtain ⟨ha,hb⟩ := split L P hp.paired x u v ok
  obtain ⟨t,ht,hy⟩ := hp.bounded s x u hx ha
  obtain ⟨r,hr,hz⟩ := hd.bounded t _ v hy hb
  rw [Jet.link_run]
  simp only [addCost]
  refine ⟨r,(ht.trans hr).more ?_,hz⟩
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  omega

theorem subinput (P : Pull C) {f : X → Y} (c : Build K f a)
    (hc : Twin.Program C.link I J c.program c.program) (x : X) (u : d.Space)
    (ok : Good C k I (d.input c) x u) : Good C k J d (f x) u := by
  change C.safe k (.seq (.pair (.seq (.atom .fst) (tree c.program)) (.atom .snd))
    (tree d.body)) (.prod (I.repr x) (encode d.tape u)) at ok
  have he := (P.seq ok).2
  rw [C.out_pair,C.out_seq,C.out_fst,C.out_snd] at he
  change C.safe k _ (.prod (C.out (tree c.program) (I.repr x)) (encode d.tape u)) at he
  rw [C.repr (p:=c) hc] at he
  exact he

theorem input (P : Pull C) (D : Ledger C k q w)
    {f : X → Y} (c : Build K f a) (hc : Twin.Program C.link I J c.program c.program)
    (hf : ∀ s x, A s x → ∃ t, Ext s 2 t ∧ B t (f x))
    (hd : JetBound C k q w J H B F d) :
    JetBound C k q w I H A F (d.input c) := by
  refine ⟨Twin.Proofs.WLMI.LV.Jet.input C.link I J H d d hd.paired c c hc,?_⟩
  intro s x u hx ok
  obtain ⟨t,ht,hy⟩ := hf s x hx
  obtain ⟨r,hr,hz⟩ := hd.bounded t (f x) u hy (subinput P c hc x u ok)
  rw [Jet.input_run c d x u]
  simp only [addCost]
  refine ⟨r,(ht.trans hr).more ?_,hz⟩
  rw [Nat.mul_add]
  apply Nat.add_le_add_right
  exact le_trans (by omega : 2 ≤ 1+(c.program.run x).2+1+1) (Nat.le_mul_of_pos_left _ D.speed)

end JetBound
end WLMI.ThreadBits.Digits
