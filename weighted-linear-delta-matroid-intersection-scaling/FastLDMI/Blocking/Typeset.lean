import FastLDMI.Blocking.Metadata

/-!
Concrete metadata arrays. Their whole contents are certified against
the fields of the mathematical layout, with table writes charged for
every address including padding.
-/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen Emit Emit.Dir MM
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {m d : ℕ} {D h : ℤ} {x : V T I R}



structure Detail (T I R K : Type) (m : ℕ) where
  mate : Deck.Addr m → Deck.Addr m
  price : Deck.Addr m → ℤ
  label : Deck.Addr m → V T I R
  source : Deck.Addr m → Bool
  member : Deck.Addr m → Bool
  items : Deck.Addr m → List I
  words : Deck.Addr m → Word (V T I R) K
  exit : Deck.Addr m → Option (V T I R × ℕ)
  out : Deck.Addr m → Option (Deck.Addr m)

variable [Field K]

def detail (q : Layout T I R K (Deck.Addr m)) (D h : ℤ)
    (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R)) (n : V T I R → ℕ) :
    Detail T I R K m where
  mate := q.mate
  price := Layout.grade q D h f
  label := Layout.key q x
  source := Layout.terminal q
  member := Layout.member q
  items := Layout.items q
  words := Layout.copy q
  exit := q.exitLabel
  out := q.outlet C n

namespace Print

def typeset (e : V T I R ≃ Fin d) (s : RackImage T I R K m) (D h : ℤ)
    (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R)) (n : V T I R → ℕ) :
    Result (Detail T I R K m) :=
  let a := Bound.given (m+m+1)
  let a0 := tabulate a (fun i => grade D h f (s.read i))
  let a1 := tabulate a (fun i => key x (s.read i))
  let a2 := tabulate a (fun i => origin (s.read i))
  let a3 := tabulate a (fun i => record (s.read i))
  let a4 := tabulate a (fun i => items (s.read i))
  let a5 := tabulate a (fun i => word e s (s.read i))
  let a6 := tabulate a (fun i => lastTag (s.read i))
  let a7 := tabulate a (fun i => send e s C n i)
  ⟨⟨s.mate,a0.value,a1.value,a2.value,a3.value,a4.value,a5.value,a6.value,a7.value⟩,
    1+1+1+5+a0.cost+3+a1.cost+2+a2.cost+2+a3.cost+2+a4.cost+4+a5.cost+2+a6.cost+5+a7.cost+1+9+
    -- Seven independent passes each read the row array and pass the row
    -- to a scalar subroutine. The outgoing-edge pass includes its own read.
    (m+m+1)*(7*(1+1+1))⟩

theorem typeset_spec (e : V T I R ≃ Fin d) (s : RackImage T I R K m) (D h : ℤ)
    (f : V T I R → ℤ) (x : V T I R) (C : Finset (V T I R)) (n : V T I R → ℕ)
    (hfit : Fits m s.dir) :
    let r := typeset e s D h f x C n
    r.value = detail s.model D h f x C n ∧ r.cost ≤ 20*(1+m)*priceAt m d := by
  let a := Bound.given (m+m+1)
  have b0 (i : Deck.Addr m) : (grade D h f (s.read i)).value = Layout.grade s.model D h f i ∧
      (grade D h f (s.read i)).cost ≤ 22 := grade_spec D h f s i
  obtain ⟨v0,k0⟩ := tabulate_spec a (fun i => grade D h f (s.read i)) (fun i => (b0 i).2)
  simp only [fun i => (b0 i).1] at v0
  have b1 (i : Deck.Addr m) : (key x (s.read i)).value = Layout.key s.model x i ∧
      (key x (s.read i)).cost ≤ 18 := key_spec s i x
  obtain ⟨v1,k1⟩ := tabulate_spec a (fun i => key x (s.read i)) (fun i => (b1 i).2)
  simp only [fun i => (b1 i).1] at v1
  have b2 (i : Deck.Addr m) : (origin (s.read i)).value = Layout.terminal s.model i ∧
      (origin (s.read i)).cost ≤ 9 := ⟨(bools s i).1,(bools s i).2.2.1⟩
  obtain ⟨v2,k2⟩ := tabulate_spec a (fun i => origin (s.read i)) (fun i => (b2 i).2)
  simp only [fun i => (b2 i).1] at v2
  have b3 (i : Deck.Addr m) : (record (s.read i)).value = Layout.member s.model i ∧
      (record (s.read i)).cost ≤ 8 := ⟨(bools s i).2.1,(bools s i).2.2.2⟩
  obtain ⟨v3,k3⟩ := tabulate_spec a (fun i => record (s.read i)) (fun i => (b3 i).2)
  simp only [fun i => (b3 i).1] at v3
  have b4 (i : Deck.Addr m) : (items (s.read i)).value = Layout.items s.model i ∧
      (items (s.read i)).cost ≤ 15 := items_spec s i
  obtain ⟨v4,k4⟩ := tabulate_spec a (fun i => items (s.read i)) (fun i => (b4 i).2)
  simp only [fun i => (b4 i).1] at v4
  have b5 (i : Deck.Addr m) : (word e s (s.read i)).value = Layout.copy s.model i ∧
      (word e s (s.read i)).cost ≤ priceAt m d + 60 := word_spec s i e hfit
  obtain ⟨v5,k5⟩ := tabulate_spec a (fun i => word e s (s.read i)) (fun i => (b5 i).2)
  simp only [fun i => (b5 i).1] at v5
  have b6 (i : Deck.Addr m) : (lastTag (s.read i)).value = s.model.exitLabel i ∧
      (lastTag (s.read i)).cost ≤ 13 := lastTag_spec s.model i
  obtain ⟨v6,k6⟩ := tabulate_spec a (fun i => lastTag (s.read i)) (fun i => (b6 i).2)
  simp only [fun i => (b6 i).1] at v6
  have b7 (i : Deck.Addr m) : (send e s C n i).value = s.model.outlet C n i ∧
      (send e s C n i).cost ≤ 2*priceAt m d := send_spec e s hfit C n i
  obtain ⟨v7,k7⟩ := tabulate_spec a (fun i => send e s C n i) (fun i => (b7 i).2)
  simp only [fun i => (b7 i).1] at v7
  unfold a at v0 v1 v2 v3 v4 v5 v6 v7 k0 k1 k2 k3 k4 k5 k6 k7
  simp only [typeset,v0,v1,v2,v3,v4,v5,v6,v7]
  refine ⟨rfl,?_⟩
  have v := price_pos m d
  simp only [loopCost,mul_add,add_mul,mul_one,one_mul,mul_assoc] at k0 k1 k2 k3 k4 k5 k6 k7 ⊢
  rw [mul_left_comm m 2] at k7
  have := Nat.mul_le_mul_left m v
  omega

end Print
end
end FastLDMI.Blocking.Regions
