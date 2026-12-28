import GMP.Time.Search.OrbitClasses

/-!
# Telescoping credit of a local calendar
-/

namespace GMP.Search.Orbit

open Mini

open Mini.Local

def allowance (k : ℕ) := 3 * (k * (Nat.log 2 k + 1))

noncomputable def credit (k : ℕ) (work scan issued : Rel) :=
  allowance k - tally k issued + classes k work + classes k scan

variable {b : System} {l : List Signal} {s t : Phase} {k : ℕ} {R I S : Rel}

theorem initial_credit (k : ℕ) :
    credit k Eq Eq (fun _ _ => False) = allowance k + k + k := by
  rw [credit,classes_initial,zero_tally,Nat.sub_zero]

theorem prepass (h : Phase.History b s l t) (e : Equivalence s.equiv) :
    l.length + classes b.k t.equiv + tally b.k s.issued ≤
    classes b.k s.equiv + tally b.k t.issued := by
  induction h with
  | halt => simp
  | @next u _ _ _ _ act _ ih =>
    rw [List.length_cons]
    cases act with
    | @issue x y a d f =>
      have z := ih e
      simp only [Phase.reserve,increment a d f.2] at z
      omega
    | @merge x y _ a d f =>
      have drop := classes_join e a d f.1.1.1.2
      have z := ih (joinR.equiv e x y)
      simp only [Phase.join] at z
      omega

theorem scan {x y : Turn.State} (h : Turn.History b x l y) (e : Equivalence x.scan) :
    l.length + classes b.k y.scan ≤ classes b.k x.scan := by
  induction h with
  | halt => simp
  | @next u _ _ _ _ act _ ih =>
    rw [List.length_cons]
    cases act with
    | @merge i j a d f _ =>
      have drop := classes_join e a d f.1.1.2
      have z := ih (joinR.equiv e i j)
      simp only [Turn.join] at z
      omega

theorem credit_history (h : Phase.History b s l t) (z : Paid b s.equiv s.issued) (C : Rel) :
    l.length + credit b.k t.equiv C t.issued ≤ credit b.k s.equiv C s.issued := by
  obtain ⟨p,a⟩ := z
  have w := prepass h a.equiv
  have u := (Paid.history ⟨p,a⟩ h).bound
  unfold credit allowance
  omega

theorem credit_turn {x y : Turn.State} (h : Turn.History b x l y) (e : Equivalence x.scan)
    (g : Equivalence x.work) (I : Rel) :
    l.length + credit b.k y.work y.scan I ≤ credit b.k x.work x.scan I := by
  have w := scan h e
  have u := classes_mono b.k (h.work g).2.1
  unfold credit
  omega

theorem credit_replay (k : ℕ) (R S I : Rel) (x y : ℕ) :
    credit k R (joinR S x y) I ≤ credit k R S I := by
  have u := classes_mono (R:=S) (S:=joinR S x y) k (fun _ _ h => .inl h)
  unfold credit
  omega

end GMP.Search.Orbit

