import GMP.Tour.Links
import GMP.Tour.Arrange

/-!
# A simultaneous tour exchange

The input consists of the old ranks of the two tokens on each changing
edge. There are no edits at any other locations. The algorithm sorts
only the cuts, walks one circuit on the resulting pieces, and emits
both translation tables. It never scans the whole tour.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

namespace Swaps

def build (a : Points) (L bits k : ℕ) :=
  Cost.bind (Order.indices (key a) k bits) fun ids =>
  Cost.bind (Order.invert ids k) fun rev =>
  Cost.bind (scan (piece a ids rev L k) k 0) fun p =>
  arrange p L bits

theorem checkedBuild {E F : Type} [Field F] [DecidableEq F]
    {a : E → Points} {L bits k : E → ℕ} (ha : View F a) (hl : View F L)
    (ht : View F bits) (hk : View F k) :
    Checked F (fun z => keep z (build (a z) (L z) (bits z) (k z))) := by
  have first := Order.checkedIndices (readKey.focus ha) hk ht
  have second := Order.checkedInvert (E := E × Array ℕ) (.snd .arg) (.comp (.fst .arg) hk)
  let X := (E × Array ℕ) × Array ℕ
  have src : View F (fun z : X => z.1.1) := .fst (.fst .arg)
  have args : View F (fun z : X => (a z.1.1,z.1.2,z.2,L z.1.1,k z.1.1)) :=
    .pair (.comp src ha) (.pair (.snd (.fst .arg)) (.pair (.snd .arg)
      (.pair (.comp src hl) (.comp src hk))))
  have third := checkedScan (readPiece.focus args) (.comp src hk) (.lit .index 0)
  have fourth := checkedArrange (E := X × Points) (.snd .arg)
    (.comp (.fst .arg) (.comp src hl)) (.comp (.fst .arg) (.comp src ht))
  exact .pipe first (.pipe second (.pipe third
    (.output fourth (.split (.comp .fst (.comp .fst .fst)) .arg))))

def Result (L bits : ℕ) (a : Points) (f g : ℕ → ℕ) (z : Run Atlas) :=
  Movement L f g z.1 ∧ z.1.1.size = count a ∧
  (∀ x, Mark z.1.1 x ↔ x = 0 ∨ ∃ y, altered a y ∧ x = y+1) ∧
  z.2 ≤ 40+139*count a+bits*(126+144*count a)

private theorem price {a b c d k bits : ℕ} (ha : a ≤ 6+7*k+bits*(42+k*(2*13+34)))
    (hb : b ≤ 3+8*k) (hc : c ≤ 4+58*k) (hd : d ≤ 24+66*k+bits*(84+84*k)) :
    a+(b+(c+d+1)+1)+1 ≤ 40+139*k+bits*(126+144*k) := by
  have sum := Nat.add_le_add (Nat.add_le_add ha hb) (Nat.add_le_add hc hd)
  ring_nf at sum ⊢
  omega

variable {a : Points} {L bits : ℕ} {f g next : ℕ → ℕ}

private theorem stages
    (sort : Run (Array ℕ)) (inv : Array ℕ → Run (Array ℕ))
    (walk : Array ℕ → Array ℕ → Run Points)
    (final : Points → Run Atlas)
    (one : Order.Indexing (key a) (count a) sort.1 ∧
      sort.2 ≤ 6+7*count a+bits*(42+count a*(2*13+34)))
    (two : ∀ ids, Order.Indexing (key a) (count a) ids →
      Order.Inverse (count a) ids (inv ids).1 ∧ (inv ids).2 ≤ 3+8*count a)
    (three : ∀ ids rev, Order.Indexing (key a) (count a) ids →
      Order.Inverse (count a) ids rev →
      let z := walk ids rev
      Samples L f z.1 false ∧ z.1.size = count a ∧
      (∀ x, Present z.1 false x ↔ x = 0 ∨ ∃ y, altered a y ∧ x = y+1) ∧
      z.2 ≤ 4+58*count a)
    (four : ∀ p, Samples L f p false →
      let z := final p
      Movement L f g z.1 ∧ z.1.1.size = p.size ∧
      (∀ x, Mark z.1.1 x ↔ Present p false x) ∧
      z.2 ≤ 24+66*p.size+bits*(84+84*p.size)) :
    Result L bits a f g (Cost.bind sort fun ids =>
      Cost.bind (inv ids) fun rev => Cost.bind (walk ids rev) final) := by
  obtain ⟨o,c₁⟩ := one
  obtain ⟨v,c₂⟩ := two _ o
  obtain ⟨s,sz,loc,c₃⟩ := three _ _ o v
  obtain ⟨move,st,marks,c₄⟩ := four _ s
  rw [sz] at c₄
  exact ⟨move,st.trans sz,fun x => (marks x).trans (loc x),price c₁ c₂ c₃ c₄⟩

theorem build_spec (h : Swaps L next a) (r : Ranks L next 0 f g) (small : L ≤ 2^bits) :
    Result L bits a f g (build a L bits (count a)) := by
  have one := Order.indices_spec (key := key a) (n := count a) (bits := bits)
    (fun i _ => (key_eq a i).2)
    (fun i hi => (key_eq a i).1.trans_lt ((h.bound hi).trans_le small))
  exact stages (Order.indices (key a) (count a) bits) (fun ids => Order.invert ids (count a))
    (fun ids rev => scan (piece a ids rev L (count a)) (count a) 0)
    (fun p => arrange p L bits) one (fun _ o => Order.invert_spec o)
    (fun _ _ o v => h.scan_spec r o v) (fun _ s => arrange_spec r.perm s small)

end Swaps

def exchange (a : Points) (L bits : ℕ) :=
  Cost.bind (size a) fun n =>
  Cost.bind (Cost.mul 2 n) fun q =>
  Cost.bind (Cost.add q 1) fun k =>
  Swaps.build a L bits k

theorem checkedKeepMove {X Y E F : Type} [Field F] [DecidableEq F]
    {f : X → Run Y} {p : X → E}
    (h : Checked F (fun z => keep z (f z))) (m : Move F p) :
    Checked F (fun z => keep (p z) (f z)) :=
  .output h (.split m .arg)

theorem checkedExchange {E F : Type} [Field F] [DecidableEq F]
    {a : E → Points} {L bits : E → ℕ} (ha : View F a) (hl : View F L)
    (ht : View F bits) :
    Checked F (fun z => keep z (exchange (a z) (L z) (bits z))) := by
  unfold exchange
  apply letKeep
  · exact .size ha
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  have src : View F (fun z : ((E × ℕ) × ℕ) × ℕ => z.1.1.1) := by certify_cost
  have run := Swaps.checkedBuild (.comp src ha) (.comp src hl) (.comp src ht) (.snd .arg)
  have move : Move F (fun z : ((E × ℕ) × ℕ) × ℕ => z.1.1.1) := by certify_cost
  exact checkedKeepMove run move

theorem exchange_spec {a : Points} {L bits : ℕ} {f g next : ℕ → ℕ}
    (h : Swaps L next a) (r : Ranks L next 0 f g) (small : L ≤ 2^bits) :
    let z := exchange a L bits
    let k := 2*a.size+1
    Movement L f g z.1 ∧ z.1.1.size = k ∧
    (∀ x, Mark z.1.1 x ↔ x = 0 ∨ ∃ y, altered a y ∧ x = y+1) ∧
    z.2 ≤ 46+139*k+bits*(126+144*k) := by
  have spec := h.build_spec r small
  simp only [exchange,Cost.bind,Cost.size,Cost.mul,Cost.add]
  unfold Swaps.Result Swaps.count at spec
  generalize Swaps.build a L bits (2*a.size+1) = z at spec ⊢
  exact ⟨spec.1,spec.2.1,spec.2.2.1,by have := spec.2.2.2; omega⟩

end GMP.Tour
