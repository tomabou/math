import WLMI.Pairs.Skin

/-! # Inverting a perturbation with two rectangular terms -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Wood
open Matrix Function WLMI.Flag Gauss Finset
variable {K : Type} [Field K] {r s n m : ℕ}

def side (X : Mat K n r) (U : Mat K n s) : Mat K n (r+s) :=
  Matrix.of fun i => catV (X i) (U i)
def stack (Y : Mat K r n) (V : Mat K s n) : Mat K (r+s) n :=
  (side Yᵀ Vᵀ)ᵀ
def left (X : Mat K n (r+s)) : Mat K n r := X.submatrix id (lo s)
def right (X : Mat K n (r+s)) : Mat K n s := X.submatrix id (hi r)

@[simp] theorem side_lo (X : Mat K n r) (U : Mat K n s) (i j) :
    side X U i (lo s j) = X i j := cat_first ..
@[simp] theorem side_hi (X : Mat K n r) (U : Mat K n s) (i j) :
    side X U i (hi r j) = U i j := cat_last ..
@[simp] theorem stack_lo (Y : Mat K r n) (V : Mat K s n) (i j) :
    stack Y V (lo s i) j = Y i j := cat_first ..
@[simp] theorem stack_hi (Y : Mat K r n) (V : Mat K s n) (i j) :
    stack Y V (hi r i) j = V i j := cat_last ..

theorem times (X : Mat K n r) (U : Mat K n s) (Y : Mat K r m) (V : Mat K s m) :
    side X U * stack Y V = X*Y + U*V := by
  ext i j
  rw [mul_apply,← Equiv.sum_comp (slot r s),Fintype.sum_sum_type]
  change (∑ a, side X U i (lo s a)*stack Y V (lo s a) j)+
    (∑ a, side X U i (hi r a)*stack Y V (hi r a) j) = _
  simp [Matrix.mul_apply]

theorem left_side (P : Mat K m n) (X : Mat K n r) (U : Mat K n s) :
    left (P * side X U) = P * X := by ext; simp [left,mul_apply]
theorem right_side (P : Mat K m n) (X : Mat K n r) (U : Mat K n s) :
    right (P * side X U) = P * U := by ext; simp [right,mul_apply]

def pair (X : Mat K n r) (U : Mat K n s) (Y : Mat K r n) (V : Mat K s n) :=
  let W := side X U
  let Z := stack Y V
  let R := W * (1 + Z * W)⁻¹
  (left (r:=r) R,right (r:=r) R)

theorem pair_ok {X : Mat K n r} {U : Mat K n s} {Y : Mat K r n} {V : Mat K s n}
    {H : Sq K n} (he : 1 + (X*Y+U*V) = H) (h : H.det ≠ 0) :
    pair X U Y V = (H⁻¹ * X,H⁻¹ * U) := by
  rw [← times] at he
  have ht := Skin.invert_through (side X U) (stack Y V) (by rwa [he])
  rw [he] at ht
  simp only [pair,← ht,left_side,right_side]

def cols (f : Fin r → Fin n) : Mat K n r := Matrix.of fun i t => if i=f t then 1 else 0

def position (f : Fin r → Fin n) (i : Fin n) := locate (fun j => some (f j)) i

theorem locate_ok (f : Fin r → Fin n) {i : Fin n} (h : ∃ j, f j = i) :
    ∃ j, position f i = some j ∧ f j = i := by
  obtain ⟨j,hj⟩ := h
  let c : Fin r → Cand (Fin r) := fun l => if some (f l) = some i then some (0,l) else none
  obtain ⟨u,hu,_⟩ := scan_le (f:=c) (i:=j) (z:=(0,j)) (by simp [c,hj])
  obtain ⟨k,hk⟩ := scan_mem hu
  simp only [c,Option.some.injEq] at hk
  split at hk
  · next he =>
    cases hk
    refine ⟨k,?_,he⟩
    change (scan c).map Prod.snd = _
    rw [hu]; rfl
  · contradiction

def map (f : Fin r → Fin n) (a : Colors n) : Mat K r n :=
  Matrix.of fun j i => if a i then (if position f i = some j then 1 else 0) else 0

def Lists (f : Fin r → Fin n) (a : Colors n) := ∀ i, a i = true → ∃ j, f j = i

theorem enough (e : Fin n) {a : Colors n} (h : #(univ.filter (fun i => a i = true)) ≤ r) :
    Lists (Normalize.pack e r id a) a :=
  fun _ hi => Normalize.pack_keeps e h hi

variable {f : Fin r → Fin n} {a : Colors n} {j : Fin n}

theorem map_true {k : Fin r} (X : Mat K m r) (h : position f j = some k) (ha : a j = true) (i : Fin m) :
    (X * map (K:=K) f a) i j = X i k := by
  simp [mul_apply,map,ha,h]

theorem map_false (X : Mat K m r) (ha : a j = false) (i : Fin m) :
    (X * map (K:=K) f a) i j = 0 := by simp [mul_apply,map,ha]

theorem map_cols (hf : Lists f a) (i j : Fin n) :
    (cols (K:=K) f * map (K:=K) f a : Sq K n) i j = if a j then (1 : Sq K n) i j else 0 := by
  cases ha : a j
  · exact map_false _ ha i
  · obtain ⟨k,hk,he⟩ := locate_ok f (hf j ha)
    rw [map_true _ hk ha]; simp [one_apply,cols,he]

end WLMI.Wood
