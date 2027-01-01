import WLMI.ProductBits.Recursion

/-! # Accumulators in the nested sigma loops of a block product -/
noncomputable section
namespace WLMI.ProductBits.Fixed
open WLMI.MM Finset
variable {K : Type} [Field K] {a b c d m n r l v k t h : ℕ}
    {F : Formula a b c d} {X : Tab K m k} {Y : Tab K k n}

def accumulator (f : Fin k → K) (xs : List (Fin k)) :=
  xs.foldr (fun i z => f i + z) 0

theorem acc {xs : List (Fin k)} (hx : xs.Nodup) (f : Fin k → K) :
    accumulator f xs = ∑ i ∈ xs.toFinset, f i := sigma_suffix hx

theorem dot_suffix {A : Tab K r l} {D : Tab K l v}
    (p : Call F X Y t A D) (ht : t ≤ h) (i j) {xs : List (Fin l)} (hx : xs.Nodup) :
    During F h X Y (accumulator (fun q => A i q * D q j) xs) := by
  rw [acc hx]
  exact ⟨_,ht,_,_,_,_,_,p,.dot i j _⟩

/-- Any incomplete outer sum, or a singleton outer list around the
current incomplete inner sum. -/
def pairAcc (P : Coeff a b d) (A : Tab K (a*r) (b*l))
    (s : Fin d) (i : Fin r) (j : Fin l) (xs : List (Fin a)) (ys : List (Fin b)) :=
  accumulator (fun p => accumulator (fun q =>
    (P s (p,q):K)*A (finProdFinEquiv (p,i)) (finProdFinEquiv (q,j))) ys) xs

theorem pair_acc (P : Coeff a b d) (A : Tab K (a*r) (b*l)) (s i j)
    {xs : List (Fin a)} {ys : List (Fin b)} (hx : xs.Nodup) (hy : ys.Nodup) :
    pairAcc P A s i j xs ys = encoded P A s i j xs.toFinset ys.toFinset := by
  unfold pairAcc encoded
  simp_rw [acc hx,acc hy]

variable {A : Tab K (a*r) (c*l)} {D : Tab K (c*l) (b*v)}

theorem left_suffix (p : Call F X Y t A D) (ht : t ≤ h) (s i j)
    {xs : List (Fin a)} {ys : List (Fin c)} (hx : xs.Nodup) (hy : ys.Nodup) :
    During F h X Y (pairAcc F.P A s i j xs ys) := by
  rw [pair_acc _ _ _ _ _ hx hy]
  exact ⟨_,ht,_,_,_,_,_,p,.first s i j _ _⟩

theorem right_suffix (p : Call F X Y t A D) (ht : t ≤ h) (s i j)
    {xs : List (Fin c)} {ys : List (Fin b)} (hx : xs.Nodup) (hy : ys.Nodup) :
    During F h X Y (pairAcc F.Q D s i j xs ys) := by
  rw [pair_acc _ _ _ _ _ hx hy]
  exact ⟨_,ht,_,_,_,_,_,p,.second s i j _ _⟩

/-- Actual return values of any correct compiled child product, in the
partial accumulator of the decoder of `MM.joinProduct`. -/
theorem decode_suffix [DecidableEq K] {cost : ℕ} (child : MM.Product K r v l cost)
    (p : Call F X Y t A D) (ht : t ≤ h) (i : Fin (a*r)) (j : Fin (b*v))
    {xs : List (Fin d)} (hx : xs.Nodup) :
    let u := finProdFinEquiv.symm i
    let w := finProdFinEquiv.symm j
    During F h X Y (accumulator (fun s => (F.R s (u.1,w.1):K) *
      (child.program.run (linearBlock F.P A s,linearBlock F.Q D s)).1 u.2 w.2) xs) := by
  dsimp only
  have hchild (s) := (child.spec (linearBlock F.P A s,linearBlock F.Q D s)).1
  simp_rw [acc hx,hchild]
  exact ⟨_,ht,_,_,_,_,_,p,.result i j _⟩

end WLMI.ProductBits.Fixed
