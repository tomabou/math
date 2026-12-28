import GMP.Graphic.Terms

/-!
# Collapsing the complementary slice to one original coordinate

A contribution is one gate exit or the start. It may be absent, direct,
or the image of a child. The equal-height child has its own rule with
zero answer. The key counting bound is on multiplicity, so even two
occurrences of the same gate cannot require two readers.
-/

namespace GMP.Graphic.Shell

open Matrix UMP.Shell.Fold GMP.Panels.Geometry

variable {A : Type}

/-- A possible second coordinate and its multiplier, both before
the particular probe h is known. -/
abbrev Candidate (A : Type) := Option (A × Vec A)

variable [Fintype A]

def contribution (h r : Vec A) : Candidate A → Bit
  | none => 0
  | some (c,q) => (h ⬝ᵥ q) * r c

variable [DecidableEq A] {H K : Shell A} {e : A} {f : ℤ} {v : Vec H.I} {h : Vec A}

/-- Justification of the contribution of one fixed position. -/
inductive Part (H : Shell A) (e : A) (f : ℤ) (h : Vec A) :
    Vec H.I → Candidate A → Prop where
  | absent : Part H e f h 0 none
  | direct (c : A) :
      Part H e f h (h c • H.rep c) (some (c, Pi.single c 1))
  | earlier {K : Shell A} (r : Restriction H K) (c : A)
      (atLevel : K.t = H.day-f) (lt : K.t < H.t)
      (inside : r.inside c) (reader : K.Reader c) (edge : Access r f (h ᵥ* K.rep)) :
      Part H e f h ((h ᵥ* K.rep) ᵥ* r.R) (some (c,K.exposure))
  | same {K : Shell A} (a : Step H K e)
      (reader : K.ReadsLow e) (edge : Access a.toRestriction f (h ᵥ* K.rep)) :
      Part H e f h ((h ᵥ* K.rep) ᵥ* a.R) none

theorem Part.eval {x : Vec H.I} {q : Candidate A} (p : Part H e f h x q)
    (n : H.Normal e f v) (low : H.ReadsLow e) :
    x ⬝ᵥ v = contribution h (H.out v) q := by
  cases p with
  | absent => simp [contribution]
  | direct c => simp [contribution,smul_dotProduct,out,mulVec]
  | earlier r c atLevel _ inside reader edge =>
    rw [← dotProduct_mulVec,← dotProduct_mulVec]
    exact r.hit h n low edge atLevel c inside reader
  | same a reader edge =>
    rw [← dotProduct_mulVec,← dotProduct_mulVec]
    exact a.zero h n reader edge

/-- Values off the complementary level can be suppressed with
entrywise certificates, including the exceptional bud. -/
inductive Omit (H : Shell A) (f : ℤ) (h : Vec A) : Vec H.I → Prop where
  | aux {x : Vec H.I} (cert : H.Equivalent f x 0) : Omit H f h x
  | branch {K : Shell A} (r : Restriction H K) (edge : Access r f (h ᵥ* K.rep))
      (ne : K.t ≠ H.day-f) : Omit H f h ((h ᵥ* K.rep) ᵥ* r.R)

omit [DecidableEq A] in
theorem Omit.eval {x : Vec H.I} (p : Omit H f h x)
    (n : H.Normal e f v) (low : H.ReadsLow e) : x ⬝ᵥ v = 0 := by
  cases p with
  | aux cert => rw [cert.eval n.valid (n.low low),zero_dotProduct]
  | branch r edge ne =>
    rw [← dotProduct_mulVec,← dotProduct_mulVec]
    exact r.none h n low edge ne

omit [DecidableEq A] [Fintype A] in
theorem list_eval (l : List (Vec H.I)) (zero : ∀ i ∈ l, i ⬝ᵥ v = 0) :
    l.sum ⬝ᵥ v = 0 := by
  induction l with
  | nil => simp
  | cons x s ih =>
    rw [List.sum_cons,add_dotProduct,zero x List.mem_cons_self,zero_add]
    exact ih (fun i hi => zero _ (List.mem_cons_of_mem _ hi))

/-- An entrywise decomposition into the contractual levels supplied
by the matching, plus suppressed rows. -/
structure Landing (H : Shell A) (e : A) (f : ℤ) (h : Vec A) where
  D : ℕ
  F : Frame D A
  j : ℕ
  incoming : ℕ
  day : (D : ℤ) = H.day
  height : (F.height : ℤ) = H.t
  test : (incoming : ℤ) = f
  complement : j + incoming = D
  value : Option (Gate D A) → Vec H.I
  pick : Option (Gate D A) → Candidate A
  localPart : ∀ i ∈ F.positions j, H.Part e f h (value i) (pick i)
  rest : List (Vec H.I)
  off : ∀ x ∈ rest, H.Omit f h x
  split : H.Equivalent f (h ᵥ* H.rep) (((F.positions j).map value).sum + rest.sum)

namespace Landing

variable (L : H.Landing e f h)

def result := ((L.F.positions L.j).head?).bind L.pick

theorem eval (n : H.Normal e f v) (low : H.ReadsLow e) :
    h ⬝ᵥ H.out v = contribution h (H.out v) L.result := by
  have high : L.F.height < L.incoming := by
    have := n.above
    have := L.height
    have := L.test
    omega
  have one := L.F.unique high L.complement
  have left := list_eval (v := v) L.rest (fun i hi => (L.off i hi).eval n low)
  rw [out,dotProduct_mulVec,L.split.eval n.valid (n.low low),add_dotProduct,left,add_zero]
  unfold result
  cases p : L.F.positions L.j with
  | nil => simp [contribution]
  | cons i s =>
    have hs : s = [] := by
      rw [p,List.length_cons] at one
      exact List.length_eq_zero_iff.mp (by omega)
    have hit := L.localPart i (by rw [p]; exact List.mem_cons_self)
    simpa [hs,out] using hit.eval n low

end Landing
end GMP.Graphic.Shell
