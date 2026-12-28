import GMP.Panels.Decoder.Sequence

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


open GMP.Tour.Order

abbrev Ranks := (ℕ × ℕ) × Edges

def endpoint (t : Ranks) (i : ℕ) :=
  Cost.bind (Cost.div i 2) fun e =>
  Cost.bind (Cost.read t.2 e (0,0)) fun r =>
  Cost.bind (Cost.mod i 2) fun b =>
  branch (Cost.eq b 0) (fun _ => ret r.1) (fun _ => ret r.2)

def sortEvents (q : Ranks) := keep q (indices (endpoint q) q.1.1 q.1.2)

theorem endpoint_expr : ReadDigit Bit endpoint := by
  unfold ReadDigit
  certify_cost

theorem sortEvents_checked : Checked Bit sortEvents :=
  checkedIndices endpoint_expr (.fst (.fst .arg)) (.snd (.fst .arg))

variable {S : Stroke p} {bits : ℕ}

def RanksOf (S : Stroke p) (I : Edges) := Encodes I (fun i => (S.lo i,S.hi i))

theorem endpoint_spec (r : RanksOf S I) (e : Event p) :
    endpoint ((2*p,bits),I) (address e) = (S.rank e,8) := by
  simp only [endpoint,Cost.bind,Cost.div,Cost.read,address_div,r.2 e.1,
    Option.getD_some,Cost.mod,address_mod]
  rcases e with ⟨i,_|_⟩ <;> rfl

theorem sortEvents_spec (r : RanksOf S I) (fit : ∀ e, S.rank e < 2^bits) :
    let z := sortEvents ((2*p,bits),I)
    (∃ U : S.Timeline, U.order z.1.2) ∧ z.2 ≤ 6+14*p+bits*(42+100*p) := by
  let key := endpoint ((2*p,bits),I)
  have tm : ∀ i < 2*p, (key i).2 ≤ 8 := by
    intro i h
    obtain ⟨e,rfl⟩ := exists_address h
    exact le_of_eq (congrArg Prod.snd (endpoint_spec r e))
  have lim : ∀ i < 2*p, (key i).1 < 2^bits := by
    intro i h
    obtain ⟨e,rfl⟩ := exists_address h
    unfold key
    rw [endpoint_spec r]
    exact fit e
  obtain ⟨ord,c⟩ := indices_spec tm lim
  refine ⟨timeline ord (fun e => congrArg Prod.fst (endpoint_spec r e)),?_⟩
  change (indices key (2*p) bits).2 ≤ _
  ring_nf at c ⊢
  exact c

end GMP.Panels.Decoder

