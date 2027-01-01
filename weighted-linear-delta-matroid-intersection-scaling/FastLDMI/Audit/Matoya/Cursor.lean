import FastLDMI.Audit.Matoya.Header

/-!
# Concrete cursors

Neither loop receives an enumeration. The active counter `j` is the
representation of the current index. The proof that its address equals
`j` only connects the representation to the source type. The same
counter determines the address of the next single-cell write.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open FieldCheck.Address

/-- The preceding contents of the destination are arbitrary, including
its out-of-range addresses. `Function.update` is a one-cell store. -/
inductive Fill (d : Axis I) (step : I → Report K B → Prop) (n : ℕ) :
    ℕ → Buffer B → Buffer B → Report K Unit → Prop
  | done (m) : Fill d step n n m m (.stop n ())
  | more {j i m m' a t} :
      j < n → d.address i = j → step i a →
      Fill d step n (j+1) (Function.update m j (some a.value)) m' t →
      Fill d step n j m m' (.write j n a t)

inductive Fold (d : Axis I) (step : B → I → Report K B → Prop) (n : ℕ) :
    ℕ → B → Report K B → Prop
  | done (b) : Fold d step n n b (.stop n b)
  | more {j i b a t} :
      j < n → d.address i = j → step b i a →
      Fold d step n (j+1) a.value t → Fold d step n j b (.next j n a t)

/-- A tabulation can take any available block. The report carries
the denoted table, while these steps write the actual slots. -/
def Materialized (d : Axis I) (step : I → Report K B → Prop) (n : ℕ)
    (v : I → B) (t : Report K Unit) :=
  ∀ m, ∃ m', Fill d step n 0 m m' t ∧ represents d v m'

variable {d : Axis I} {k : LoopBound d} {D : Dimensions} {h : Report K ℕ}
    {j n : ℕ} {l : List I} {i : I} {m m' : Buffer B}
    {step : I → Report K B → Prop} {t : Report K Unit}

theorem offset_injective (d : Axis I) : Function.Injective d.address := by
  rw [show d.address = Cursor.number d from funext (number d)]
  exact Cursor.inj d

def Aligned (d : Axis I) (l : List I) (j n : ℕ) :=
  n = j+l.length ∧ l.map d.address = List.range' j l.length

theorem aligned (x : HeaderStep D k h) : Aligned d k.indices 0 h.value :=
  ⟨by rw [Nat.zero_add,x.count],enumerate k⟩

theorem Aligned.nil (x : Aligned d [] j n) : n = j := x.1

theorem Aligned.more (x : Aligned d (i::l) j n) :
    j < n ∧ d.address i = j ∧ Aligned d l (j+1) n := by
  obtain ⟨e,v⟩ := x
  rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at v
  rw [List.length_cons] at e
  exact ⟨by omega,v.1,by omega,v.2⟩

theorem Fill.before (f : Fill d step n j m m' t) {s : ℕ} (x : s < j) : m' s = m s := by
  induction f with
  | done => rfl
  | more _ _ _ _ ih => exact (ih (by omega)).trans (Function.update_of_ne x.ne _ _)

end FastLDMI.Audit.Matoya
