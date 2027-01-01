import FastLDMI.Blocking.LinearIndex
import FastLDMI.Blocking.Directory

/-! A sparse dictionary keyed by a physical coordinate and a bounded
slot number. Both paths are accounted for on an access. -/
namespace FastLDMI.Blocking.Emit.Dir
open LDMI MM Sparse
variable {V U E K : Type} [DecidableEq V] [Field K] [DecidableEq K] {m n d : ℕ}


abbrev Table (V U : Type) := V × ℕ → Option U

def Fits (m : ℕ) (f : Table V U) : Prop := ∀ i j, m < j → f (i,j) = none

def compress (m : ℕ) (f : Table V U) := fun x (i : Fin (m+1)) => f (x,i.val)

def expand (m : ℕ) (f : V → Fin (m+1) → Option U) : Table V U :=
  fun p => if h : p.2 < m+1 then f p.1 ⟨p.2,h⟩ else none

variable {t : Table V U} {i : V} {k : ℕ}

def get (e : V ≃ Fin d) (m : ℕ) (t : Table V U) (i : V) (k : ℕ) : Result (Option U) :=
  if h : k < m+1 then
    let b := peek e (compress m t) i
    let r := lookup b.value ⟨k,h⟩
    ⟨r.value,1+1+1+3+b.cost+2+r.cost⟩
  else ⟨none,1+1+1+1⟩

def put (e : V ≃ Fin d) (m : ℕ) (t : Table V U) (i : V) (k : ℕ) (w : U) :
    Result (Table V U) :=
  if h : k < m+1 then
    let b := peek e (compress m t) i
    let r := edit b.value ⟨k,h⟩ (some w)
    let z := mark e (compress m t) i r.value
    ⟨expand m z.value,1+1+1+3+b.cost+2+3+r.cost+4+z.cost⟩
  else ⟨t,1+1+1+1⟩

def priceAt (m d : ℕ) := Step.fee (m+1) + Step.fee d

theorem price_pos (m d : ℕ) : 64 ≤ priceAt m d := by
  have := Sparse.price_pos (m+1)
  have := Sparse.price_pos d
  unfold priceAt Step.fee Core.fee
  omega

omit [DecidableEq V] in
theorem get_value (e : V ≃ Fin d) (h : Fits m t) (i : V) (k : ℕ) :
    (get e m t i k).value = t (i,k) := by
  unfold get
  split
  · simp only [peek_value]; rfl
  rename_i w
  exact (h i k (by omega)).symm

omit [DecidableEq V] in
theorem get_le (e : V ≃ Fin d) (m : ℕ) (t : Table V U) (i : V) (k : ℕ) :
    (get e m t i k).cost ≤ priceAt m d := by
  have a := price_pos m d
  have b := peek_le e (compress m t) i
  unfold get
  split
  · rename_i h
    have := lookup_le (peek e (compress m t) i).value (⟨k,h⟩ : Fin (m+1))
    have := price_le (m+1)
    simp only [priceAt,Step.fee,Core.fee]
    omega
  exact le_trans (show 4 ≤ 64 by decide) a

theorem put_value (e : V ≃ Fin d) (h : Fits m t) (p : k ≤ m) (i : V) (w : U) :
    (put e m t i k w).value = Function.update t (i,k) (some w) := by
  simp only [put,dif_pos (Nat.lt_succ_of_le p),mark_value,peek_value]
  funext ⟨j,c⟩
  by_cases a : c < m+1
  · by_cases b : j = i
    · subst j
      by_cases q : c = k
      · subst c
        simp [expand,a,edit]
      simp [expand,a,edit,compress,q,Fin.ext_iff]
    simp [expand,a,edit,compress,b]
  have nc : c ≠ k := by omega
  simp [expand,a,nc,h j c (by omega)]

omit [DecidableEq V] in
theorem put_le (e : V ≃ Fin d) (m : ℕ) (t : Table V U) (i : V) (k : ℕ) (w : U) :
    (put e m t i k w).cost ≤ 3*priceAt m d := by
  have a := price_pos m d
  have b := peek_le e (compress m t) i
  unfold put
  split
  · rename_i h
    have := edit_le (peek e (compress m t) i).value (⟨k,h⟩ : Fin (m+1)) (some w)
    have := mark_le e (compress m t) i
      (edit (peek e (compress m t) i).value (⟨k,h⟩ : Fin (m+1)) (some w)).value
    simp only [priceAt,Step.fee,Core.fee]
    omega
  simp only; omega

theorem fits (m : ℕ) (p : U → Option (Slot V E × Bool)) (L : List U) :
    Fits m (Deck.index (fun i => Deck.search m (p i)) L) := by
  intro i j k
  cases a : Deck.index (fun i => Deck.search m (p i)) L (i,j) with
  | none => rfl
  | some v =>
    have h : Deck.search m (p v) = some (i,j) :=
      Deck.index_value (f:=fun i => Deck.search m (p i)) a
    exact False.elim (k.not_ge (Deck.search_bound h))

theorem directory_fit (Z : List (Slot V E)) :
    Fits Z.length (Deck.directory Z) := fits _ _ _
end FastLDMI.Blocking.Emit.Dir
