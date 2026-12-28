import GMP.Reduction.Array.CheckPass

/-!
# Flat input format and scalar reads of the normalized key

The first input component is the number of vertices. The second is the
array of endpoint indices, with four consecutive cells for each input
label. Both dimensions are part of the ordinary run-time representation.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost GMP.Instance

abbrev Input := ℕ × Array ℕ
abbrev Edge := ℕ × ℕ
abbrev Pair := Edge × Edge

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

def edgeIndex (p : Fin n × Fin n) : Edge := (p.1.val,p.2.val)
def pairIndex (p : (Fin n × Fin n) × Fin n × Fin n) : Pair :=
  (edgeIndex p.1,edgeIndex p.2)

def atSlot (p : Pair) (j : ℕ) :=
  if j = 0 then p.1.1 else if j = 1 then p.1.2 else if j = 2 then p.2.1 else p.2.2

def raw (p : Fin m) : Pair :=
  pairIndex (G.edge (p,false),G.edge (p,true))

/-- Representation of the supplied input. It is not an extra operation in the solver. -/
def encode : Input :=
  (n,Array.ofFn fun i : Fin (4*m) =>
    atSlot (raw G ⟨i.val/4,by omega⟩) (i.val % 4))

@[simp] theorem encode_size : (encode G).2.size = 4*m := by simp [encode]

theorem encode_at (p : Fin m) {j : ℕ} (hj : j < 4) :
    load (encode G).2 (4*p.val+j) = atSlot (raw G p) j := by
  rw [load_eq (by rw [encode_size]; omega)]
  simp only [encode,Array.getElem_ofFn]
  congr 1
  · congr 1
    apply Fin.ext
    dsimp only
    omega
  · omega

def edgeAt (a : Array ℕ) (i : ℕ) : Run Edge :=
  Cost.bind (Cost.read a i 0) fun x =>
  Cost.bind (Cost.add i 1) fun j =>
  Cost.bind (Cost.read a j 0) fun y =>
  ret (x,y)

def readPair (a : Array ℕ) (p : ℕ) : Run Pair :=
  Cost.bind (Cost.mul 4 p) fun i =>
  Cost.bind (edgeAt a i) fun x =>
  Cost.bind (Cost.add i 2) fun k =>
  Cost.bind (edgeAt a k) fun y =>
  ret (x,y)

theorem edgeAt_eq (a : Array ℕ) (i : ℕ) :
    edgeAt a i = ((load a i,load a (i+1)),6) := rfl

theorem readPair_eq (p : Fin m) : readPair (encode G).2 p.val = (raw G p,18) := by
  simp only [readPair,Cost.bind,Cost.mul,Cost.add,ret,edgeAt_eq]
  have h0 := encode_at G p (j := 0) (by decide)
  rw [Nat.add_zero] at h0
  rw [h0,encode_at G p (j := 1) (by decide),show 4*p.val+2+1 = 4*p.val+3 by omega,
    encode_at G p (j := 2) (by decide),encode_at G p (j := 3) (by decide)]
  rfl

def oriented (e : Edge) : Run Edge :=
  branch (Cost.le e.1 e.2) (fun _ => ret e) (fun _ => ret (e.2,e.1))

def inOrder (e f : Edge) : Run Bool :=
  branch (Cost.eq e.1 f.1) (fun _ => Cost.le e.2 f.2) (fun _ => Cost.lt e.1 f.1)

def ordered (p : Pair) : Run Pair :=
  Cost.bind (oriented p.1) fun x =>
  Cost.bind (oriented p.2) fun y =>
  branch (inOrder x y) (fun _ => ret (x,y)) (fun _ => ret (y,x))

def readKey (a : Array ℕ) (p : ℕ) : Run Pair :=
  Cost.bind (readPair a p) ordered

theorem oriented_eq (e : Fin n × Fin n) :
    oriented (edgeIndex e) = (edgeIndex (orient e),2) := by
  rcases e with ⟨u,v⟩
  by_cases le : u ≤ v
  · simp [oriented,edgeIndex,branch,Cost.le,ret,orient,le]
  · have lt := lt_of_not_ge le
    simp [oriented,edgeIndex,branch,Cost.le,ret,orient,min_eq_right lt.le,max_eq_left lt.le,le]

theorem inOrder_eq (e f : Fin n × Fin n) :
    inOrder (edgeIndex e) (edgeIndex f) = (decide (toLex e ≤ toLex f),3) := by
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  by_cases he : a = c
  · subst c
    simp [inOrder,edgeIndex,branch,Cost.eq,Cost.le,Prod.Lex.le_iff]
  · have ne : a.val ≠ c.val := fun h => he (Fin.ext h)
    simp [inOrder,edgeIndex,branch,Cost.eq,Cost.lt,Prod.Lex.le_iff,he,ne]

theorem readKey_eq (p : Fin m) :
    readKey (encode G).2 p.val = (pairIndex (G.key p),29) := by
  simp only [readKey,Cost.bind,readPair_eq,raw,pairIndex,ordered,oriented_eq,inOrder_eq]
  unfold branch ret key canonical slot
  by_cases h : toLex (orient (G.edge (p,false))) ≤ toLex (orient (G.edge (p,true))) <;> simp [h]

def digit (proj : Pair → ℕ) (a : Array ℕ) (p : ℕ) : Run ℕ :=
  Cost.bind (readKey a p) fun t => ret (proj t)

theorem digit_realizes (proj : Pair → ℕ) (g : Fin m → Fin n)
    (h : ∀ p, proj (pairIndex (G.key p)) = (g p).val) :
    Realizes (digit proj (encode G).2) g 30 := by
  intro p
  rw [digit,readKey_eq]
  exact ⟨h p,le_rfl⟩

end GMP.Reduction.ArrayCode
