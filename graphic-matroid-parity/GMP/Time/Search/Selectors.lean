import GMP.Time.Search.Signature

/-!
# Restricting a mask to bounded regions

A region is supplied by a scalar membership test. An edge-type
signature and a selector are integers below 2^k, where k counts
the candidates. The transfer from one region to a smaller one
never examines its underlying leaf set.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

def encode (s : Store) (q w : Mask) (k : ℕ) (t : Names k) :=
  selector s (crop q w) k t

def reveal (s : Store) (k : ℕ) (t : Names k) (z e : ℕ) :=
  Cost.bind (signature s e k t) fun a => dot k a z

def narrow (s : Store) (a : ℕ) (u : Names a) (z : ℕ)
    (q : Mask) (k : ℕ) (t : Names k) :=
  encode s q (reveal s a u z) k t

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {s : E → Store} {w q : E → Mask}

theorem exprEncode (v : View F s) (h : Reads F q) (r : Reads F w) (k : ℕ) :
    Expr F (fun z : E × Names k => encode (s z.1) (q z.1) (w z.1) k z.2) :=
  exprSelector v (exprCrop h r) k

theorem exprReveal (k : ℕ) :
    Reads F (fun z : Store × Names k × ℕ => reveal z.1 k z.2.1 z.2.2) := by
  unfold Reads
  change Expr F (fun z : (Store × Names k × ℕ) × ℕ =>
    reveal z.1.1 k z.1.2.1 z.1.2.2 z.2)
  unfold reveal
  apply letExpr
  · exact .input (.pair (.pair (.fst (.fst .arg)) (.snd .arg)) (.fst (.snd (.fst .arg))))
      (exprSignature k)
  exact .input (.pair (.snd .arg) (.snd (.snd (.fst (.fst .arg))))) (exprDot k)

theorem exprNarrow (v : View F s) (h : Reads F q) (a k : ℕ) :
    Expr F (fun z : (E × Names a × ℕ) × Names k =>
      narrow (s z.1.1) a z.1.2.1 z.1.2.2 (q z.1.1) k z.2) :=
  exprEncode (.comp (.fst .arg) v)
    (h.focus (.fst .arg)) ((exprReveal a).focus (.pair (.comp (.fst .arg) v) (.snd .arg))) k

end Syntax

variable {s : Store} {R A : Region} {W : ℕ → Bit} {q w : Mask}
    {N c d e k a z : ℕ} {t : Names k} {u : Names a}

def ValidOn (s : Store) (N : ℕ) (R : Region) (W : ℕ → Bit)
    (k : ℕ) (t : Names k) (z : ℕ) :=
  ∀ e ≤ N, R e → value (dot k (signature s e k t).1 z) = W e

def decodeWork (k : ℕ) := 41*k+1

theorem reveal_price (s : Store) (k : ℕ) (t : Names k) (z e : ℕ) :
    (reveal s k t z e).2 ≤ decodeWork k := by
  have := signature_le s e k t
  have := dot_le k (signature s e k t).1 z
  simp only [reveal,Cost.bind,decodeWork]
  omega

theorem encode_lt (s : Store) (q w : Mask) (k : ℕ) (t : Names k) :
    (encode s q w k t).1 < 2^k := selector_lt _ _ _ _

theorem encode_price (g : Incidence s N) (test : ReadsRegion N d R q)
    (input : ReadsMask N c W w) (small : ∀ x ∈ Tuple.names k t, x ≤ N+1) :
    (encode s q w k t).2 ≤ work (d+c+3) k := by
  classical
  exact selector_le g (test.crop input) small

theorem encode_spec (g : Incidence s N) (test : ReadsRegion N d R q)
    (input : ReadsMask N c W w) (cover : Covers s N R k t)
    (zero : W 0 = 0) (even : InternalEven s N R W) :
    ValidOn s N R W k t (encode s q w k t).1 := by
  classical
  have found : Candidates s N (restrict R W) k t :=
    ⟨cover.1, fun x hx odd => cover.2 x hx (even.restrict g zero x hx odd)⟩
  intro e he mem
  exact (identifies g (test.crop input) found (restrict_null R zero) he).trans (ite_eq_left mem)

theorem narrow_price (g : Incidence s N) (test : ReadsRegion N d R q)
    (small : ∀ x ∈ Tuple.names k t, x ≤ N+1) (a : ℕ) (u : Names a) (z : ℕ) :
    (narrow s a u z q k t).2 ≤ work (d+decodeWork a+3) k :=
  encode_price (W := fun e => value (reveal s a u z e)) g test
    (fun e _ => ⟨rfl,reveal_price _ _ _ _ e⟩) small

theorem ValidOn.narrow (ok : ValidOn s N A W a u z)
    (g : Incidence s N) (test : ReadsRegion N d R q) (cover : Covers s N R k t)
    (zero : W 0 = 0) (even : InternalEven s N A W)
    (sub : ∀ e ≤ N, R e → A e) :
    ValidOn s N R W k t (Geometry.narrow s a u z q k t).1 := by
  classical
  have found : Candidates s N (restrict R W) k t :=
    ⟨cover.1, fun x hx odd => cover.2 x hx
      ((even.subset (fun e he => sub e he.2)).restrict g zero x hx odd)⟩
  let V := fun e => value (reveal s a u z e)
  have raw : ReadsMask N (decodeWork a) V (reveal s a u z) :=
    fun e _ => ⟨rfl,reveal_price _ _ _ _ e⟩
  have look : ReadsMask N (d+decodeWork a+3) (restrict R W) (crop q (reveal s a u z)) := by
    intro e he
    obtain ⟨id,cost⟩ := test.crop raw e he
    refine ⟨id.trans ?_,cost⟩
    by_cases h : R e
    · rw [restrict,restrict,ite_eq_left h,ite_eq_left h]
      exact ok _ he (sub e he h)
    simp [restrict,h]
  intro e he mem
  exact (identifies g look found (restrict_null R zero) he).trans (ite_eq_left mem)

end GMP.Search.Geometry
