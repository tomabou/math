import WSCertGrid

/-!
# Instrumentation erasure for bounded support search

A direct program contains no operand heights. The lemmas below let a
higher-order scan accept different proofs and different bounds, provided
the supplied grid and predicate compile to the same two programs.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
open Carrier

variable {F X Y Z W : Type} [Field F]

abbrev With [Carrier F X] [Carrier F Y] (h : Height F) (P : X → Prop)
    (f : X → Y) (b : ℕ) : Type 1 :=
  letI := h
  Cert F P f b

def plain [Carrier F X] [Carrier F Y] {h : Height F} {P : X → Prop}
    {f : X → Y} {b : ℕ} (a : ℕ) (c : With h P f b) : Code F (Box F X F) (Box F Y F) :=
  letI := h
  (c.lower (direct F a)).code

namespace Erase

omit [Field F] in
lemma seq {u u' : Code F X Y} {v v' : Code F Y Z} (hu : u = u') (hv : v = v') :
    Code.seq u v = Code.seq u' v' := by rw [hu,hv]

omit [Field F] in
lemma two {u u' : Code F X Y} {v v' : Code F X Z} {w : Code F (Y × Z) W}
    (hu : u = u') (hv : v = v') : Code.two u v w = Code.two u' v' w := by rw [hu,hv]

omit [Field F] in
lemma branch {u u' : Code F X Bool} {v v' : Code F X Y} {w w' : Code F X Y}
    (hu : u = u') (hv : v = v') (hw : w = w') :
    Code.branch u v w = Code.branch u' v' w' := by rw [hu,hv,hw]

omit [Field F] in
lemma scan {ι : Type} [Fintype ι] [Index ι] {u u' : Code F (X × ι) (Option Y)}
    (hu : u = u') : Code.scan u = Code.scan u' := by rw [hu]

omit [Field F] in
lemma optCase {u u' : Code F X (Option Y)} {v v' : Code F X Z} {w w' : Code F (X × Y) Z}
    (hu : u = u') (hv : v = v') (hw : w = w') :
    Code.optCase u v w = Code.optCase u' v' w' := by rw [hu,hv,hw]

omit [Field F] in
lemma loop {m : ℕ} {u u' : Code F X Y} {v v' : Code F (X × Y) Y}
    (hu : u = u') (hv : v = v') :
    Code.loop m u v = Code.loop m u' v' := by rw [hu,hv]

end Erase

variable [Carrier F X] {h h' : Height F} {n g H H' r r' b b' a a' : ℕ}
  {P P' : X → Prop} {x : X → Fin g → F}

theorem erase_walk [Carrier F Y] {p : X → Point n F → Option Y} (L : ℕ)
    (hx : With h P x r) (bound : ∀ v, P v → ∀ j, h.ht (x v j) ≤ H)
    (hp : With h (fun q : X × Point n F => P q.1 ∧ ∀ i, h.ht (q.2 i) ≤ H)
      (fun q => p q.1 q.2) b)
    (hx' : With h' P' x r') (bound' : ∀ v, P' v → ∀ j, h'.ht (x v j) ≤ H')
    (hp' : With h' (fun q : X × Point n F => P' q.1 ∧ ∀ i, h'.ht (q.2 i) ≤ H')
      (fun q => p q.1 q.2) b')
    (ex : plain a hx = plain a' hx') (ep : plain a hp = plain a' hp') :
    plain a (letI := h; certWalk (p := p) (x := x) (P := P) (H := H) L hx bound hp) =
      plain a' (letI := h'; certWalk (p := p) (x := x) (P := P') (H := H') L hx' bound' hp') := by
  induction L generalizing X r r' b b' with
  | zero =>
    apply Erase.seq
    · rfl
    · exact ep
  | succ L ih =>
    apply Erase.scan (ι := Cmd n g)
    apply ih
    · exact Erase.seq rfl ex
    · apply Erase.seq
      · apply Erase.two
        · rfl
        · apply Erase.seq
          · exact Erase.two (Erase.two (Erase.seq rfl ex) rfl) rfl
          · rfl
      · exact ep

theorem erase_findSmall {p : X → Point n F → Bool} (L : ℕ)
    (hx : With h P x r) (bound : ∀ v, P v → ∀ j, h.ht (x v j) ≤ H)
    (hp : With h (fun q : X × Point n F => P q.1 ∧ ∀ i, h.ht (q.2 i) ≤ H)
      (fun q => p q.1 q.2) b)
    (hx' : With h' P' x r') (bound' : ∀ v, P' v → ∀ j, h'.ht (x v j) ≤ H')
    (hp' : With h' (fun q : X × Point n F => P' q.1 ∧ ∀ i, h'.ht (q.2 i) ≤ H')
      (fun q => p q.1 q.2) b')
    (ex : plain a hx = plain a' hx') (ep : plain a hp = plain a' hp') :
    plain a (letI := h; certFindSmall (p := p) (x := x) (P := P) (H := H) L hx bound hp) =
      plain a' (letI := h'; certFindSmall (p := p) (x := x) (P := P') (H := H') L hx' bound' hp') := by
  cases L with
  | zero => rfl
  | succ L =>
    apply erase_walk
    · exact ex
    · exact Erase.branch ep rfl rfl

end BoundedRank.WS
