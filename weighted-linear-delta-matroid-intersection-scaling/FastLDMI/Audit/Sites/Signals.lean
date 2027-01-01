import FastLDMI.Audit.Sites.ManyZone

/-!
The compile and lookup operators can only address a source via its
designation. The following congruences prove independence of all other
entries of the source array. This also covers the activity checks and
their charges.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
variable {A : Type} [LinearOrder A] [Fintype A]
    {π : A → V} {J Z : V → Board (Fin n) K} {H : Fin n → Fin n → K}
    {o : Order (Idx A (Fin n))} {W : List (Dag.Label (Idx A (Fin n)) K)}
    {T : List (Fin n × Fin n)} {a : Finset (Fin n)} {mask : ℕ → Bool}
    {U : List (TF.Entry V K)}

omit [DecidableEq V] [LinearOrder A] [Fintype A] in
theorem feed_congr (e : ∀ i, J (π i) = Z (π i)) (H : Fin n → Fin n → K) :
    TJ.Queue.feed π J H = TJ.Queue.feed π Z H := by
  unfold TJ.Queue.feed
  rw [show (fun a => J (π a)) = (fun a => Z (π a)) from funext e]

variable [DecidableEq K]
omit [DecidableEq V] in
theorem generate_congr (e : ∀ i, J (π i) = Z (π i)) {p : A}
    (q : TJ.Queue.Generate o π J H p T a W mask m) :
    TJ.Queue.Generate o π Z H p T a W mask m := by
  have g := feed_congr e H
  have h : TJ.Queue.flash o π J H = TJ.Queue.flash o π Z H := by
    simp only [TJ.Queue.flash,g]
  cases q with
  | run w y =>
    rw [g,h] at w y
    rw [h]
    exact .run w y

omit [DecidableEq V] in
theorem fetch_congr (e : ∀ i, J (π i) = Z (π i)) (axis : Axis A)
    (o : Order (Idx A (Fin n))) (H : Fin n → Fin n → K)
    (W : List (Dag.Label (Idx A (Fin n)) K)) (U : List (TF.Entry V K)) :
    FetchRows axis o π J H W U = FetchRows axis o π Z H W U := by
  have g := feed_congr e H
  funext i q m
  apply propext
  constructor
  · intro z
    cases z with
    | run x y t a =>
      rw [g] at x
      exact .run x y t a
  intro z
  cases z with
  | run x y t a =>
    rw [← g] at x
    exact .run x y t a

theorem reply_congr (e : ∀ i, J (π i) = Z (π i)) (xs : List V)
    (s D : Finset V) (u : V → V) (axis : Axis A)
    (o : Order (Idx A (Fin n))) (H : Fin n → Fin n → K)
    (W : List (Dag.Label (Idx A (Fin n)) K)) (U : List (TF.Entry V K)) (mask : ℕ → Bool) :
    answerRows xs s D u axis o π J H U W mask = answerRows xs s D u axis o π Z H U W mask := by
  simp only [answerRows,fetch_congr e]

end FastLDMI.Audit.Sites
