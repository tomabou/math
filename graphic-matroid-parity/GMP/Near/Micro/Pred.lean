import GMP.Near.Micro.Prepare

/-!
# Two table lookups and two individual ranks

The procedure is a checked scalar expression parameterized by a
checked expression reading a full key. Its cost is independent of
the number and the lengths of the keys.
-/

namespace GMP.Near.Micro.Pred

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit

variable {X : Type} {v : X → ℕ → ℕ}

abbrev Pad (X : Type) := Probe × X
abbrev Indices (X : Type) := Pad X × ℕ × ℕ
abbrev Neighbors (X : Type) := Indices X × ℕ × ℕ

def access (k : ℕ) (v : X → ℕ → ℕ) (z : Pad X) :=
  let i := initial k z.1
  let args := z.1.2
  let advice := hint args.2.2.1 args.2.2.2 i (v z.2 (i-1)) (v z.2 i)
  compute k (z.1,advice)

def prompts (z : Neighbors X) :=
  let a := z.1.1.1.2
  hint a.2.2.1 a.2.2.2 z.1.2.2 z.2.1 z.2.2

def advised (z : Neighbors X) : Hint :=
  let a := z.1.1.1.2
  let x := a.2.2.2
  let i := z.1.2.2
  let l := z.2.1
  let r := z.2.2
  if decide (0 < i) && decide (x ≤ l) then (1,l,x,l)
  else if decide (i < a.2.2.1) && decide (r < x) then (2,r,r,x)
  else (0,x,0,0)

def promptFormula (X : Type) : Formula Bit (prompts (X := X)) := by
  have eq : prompts (X := X) = advised := by
    funext v
    simp only [prompts,advised,hint,Bool.and_eq_true,decide_eq_true_eq]
  rw [eq]
  exact (show Formula Bit (advised (X := X)) from by fixed_formula)

def accessFormula (k : ℕ) (p : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    Formula Bit (access k v) := by
  let get := Formula.focus (h := fun z : Pad X => z.1) (.fst .arg) (initialFormula k)
  let indices := get.comp (h := fun i => (i-1,i)) (by fixed_formula)
  let l := Formula.focus (h := fun z : Indices X => (z.1.2,z.2.1)) (by certify_cost) p
  let r := Formula.focus (h := fun z : Indices X => (z.1.2,z.2.2)) (by certify_cost) p
  let advice := promptFormula X
  let last := Formula.focus (h := fun z : Neighbors X × Hint => (z.1.1.1.1,z.2))
    (by certify_cost) (computeFormula k)
  exact indices.save ((l.pair r).save (advice.save last))

variable {s A n a m x i w l r : ℕ} {t : Tile} {g : Guide.Lookup}

theorem initial_eq (h : Built s t) (g : Guide.Lookup) (k m w a x) :
    initial k ((t,g),m,w,a,x) = Guide.rank g a w (short (s*k) m x) := by
  rw [initial,h.extract]
  rfl

theorem compute_eq (h : Built s t) (g : Guide.Lookup) (k m w a x i l r) :
    compute k (((t,g),m,w,a,x),hint a x i l r) =
      Guide.rank g a w (adjust (s*k) a m x i l r) := by
  simp only [compute,together,h.extract,h.difference,clip,finish]
  unfold hint adjust
  split
  · rfl
  split <;> rfl

theorem access_eq (h : Built s t) (g : Guide.Lookup) (k m w a x)
    (v : X → ℕ → ℕ) (z : X) :
    access k v (((t,g),m,w,a,x),z) = select (s*k) a m x (v z) (Guide.rank g a w) := by
  simp only [access,initial_eq h,compute_eq h,select]

theorem access_spec {k : ℕ} {z : X} (h : Built s t) (store : Guide.Built A g)
    (idx : Index (s*k) a m (v z)) (le : a ≤ A) (fit : x < 2^(s*k)) :
    Boundary a (v z) x (access k v
      (((t,g),m,Guide.book A (s*k) m a (v z),a,x),z)) := by
  rw [access_eq h]
  exact idx.rank fit (store.lookup idx le)

end GMP.Near.Micro.Pred
