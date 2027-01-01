import FastLDMI.Blocking.Flood

/-!
A complete sparse step of the high-grade graph. The intermediate
annotations decide all output tests. The returned forest carries actual
previous edges for reconstruction. In addition to linear input counts,
the time is charged for the row and column nonzeros of this layer only.
-/

namespace FastLDMI.Blocking.Forest
open Sparse MM
open Sparse.Step (fee)

variable {X I W K : Type} [Field K] {A : I → Prop} {B : I → X → K}
    {L : List (Branch X W)} {S : List (Note X I W)} {G : Graph X}

theorem Labelled.tests (k : Labelled A B L S) (z : X → K) :
    Satisfies A B (arcs L) z ↔
      ∀ e ∈ S, ∀ i, picked e.2.2 i → B i e.1.1 * z e.1.2 = B i e.1.2 * z e.1.1 := by
  rw [← k.graph]
  constructor
  · intro s e he
    exact ((k.basis _ he).eqn z).mp (s ⟨e,he,.inl rfl⟩)
  · rintro h x y ⟨e,he,u⟩
    have q := ((k.basis _ he).eqn z).mpr (h e he)
    rcases u with s|s <;> rw [s] at q
    · exact q
    exact q.symm

theorem Labelled.complete (k : Labelled A B L S) (c : Covers (live A B) (arcs L) G)
    (sym : ∀ ⦃x y⦄, G x y → G y x) (z : X → K) :
    Satisfies A B G z ↔
      ∀ e ∈ S, ∀ i, picked e.2.2 i → B i e.1.1 * z e.1.2 = B i e.1.2 * z e.1.1 :=
  (c.tests sym z).symm.trans (k.tests z)

variable [DecidableEq K] {n : ℕ} {a : Fin n → Bool} {M : Mat K n} {c t : Cols n}

def advanceRun (M : Mat K n) (c t : Cols n) (a : Fin n → Bool)
    (F : List (Branch (Fin n) W)) : Result (List (Tag n W) × List (Link n W)) :=
  let s := labelRun M c F
  let u := wiresRun M c t s.value
  let z := thinRun K a u.value
  ⟨(s.value,z.value),s.cost+1+u.cost+1+z.cost+2⟩

theorem advance_spec (h : Indexed (fun i => a i) M c) (m : Listed M t)
    {F : List (Branch (Fin n) W)} (d : Induced F)
    {G : Graph (Fin n)} (cert : Covers (live (fun i => a i) M) (arcs F) G)
    (sym : ∀ ⦃x y⦄, G x y → G y x) :
    let r := advanceRun M c t a F
    Labelled (fun i => a i) M F r.value.1 ∧
    Sound M F r.value.2 ∧ Induced r.value.2 ∧
    Covers (fun i => a i) (arcs r.value.2) (plies M G) ∧
    r.cost ≤ 6000*(1+n+mass t+mass c+F.length)*fee n := by
  obtain ⟨s,lc⟩ := labelRun_spec h d
  obtain ⟨u,q,k,wc⟩ := wires_spec s (s.induced d) m h
  obtain ⟨sub,cover,ind,tc⟩ := thinRun_spec K a
    (L := (wiresRun M c t (labelRun M c F).value).value)
  have cheap : (thinRun K a (wiresRun M c t (labelRun M c F).value).value).cost ≤
      1200*(1+(F.length+mass c+mass t))*fee n := tc.trans (by gcongr)
  have f := fee_ge n
  dsimp only [advanceRun]
  refine ⟨s,u.sub sub.subset,ind,cover.trans (q.trans (cert.propagate sym)),?_⟩
  simp only [mul_add,add_mul,mul_one,mul_assoc] at lc wc cheap ⊢
  omega

end FastLDMI.Blocking.Forest
