import WLMI.Height.Test

/-! # Checked projection and lift in the dense representation -/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Model WLMI.Model.Build

variable {K : Type} [Field K] [DecidableEq K] {n m t : ℕ}

def blueId (K : Type) [Field K] (n : ℕ) : Family K n :=
  Matrix.of fun i j => (1 : Sq K n) i j.1

def blueIdCode {X : Type} : Build K (fun _ : X => blueId K n) (300*(n+1)^2) := by
  apply Build.limit
  · apply fillFamily
    simp only [blueId,Matrix.of_apply,one_apply]
    chrom
  · norm_num; ring_nf; omega

def blue (D : Family K n) : Sq K n := Matrix.of fun i j => D i (j,false)

def blueCode : Build K (@blue K n) (300*(n+1)^2) := by
  apply Build.limit
  · apply fill
    simp only [blue,Matrix.of_apply]
    chrom
  · norm_num; ring_nf; omega

def inverseCode (L : Glass K n t) :
    Build K (fun M : Sq K n => M⁻¹) (700*(n+1)^2+t) := by
  apply Build.limit
  · apply Build.equal (f:=fun M : Sq K n => blue (normalize (M,blueId K n)))
    · exact ((pair (atom .copy) blueIdCode).seq L).seq blueCode
    · intro M
      change M⁻¹ * (1 : Sq K n) = _
      exact Matrix.mul_one _
  · ring_nf; omega

abbrev DDown (K : Type) (n : ℕ) := Family K n × Vec K n

def downDense (m : ℕ) (z : DDown K (n+m)) : Option (Family K n) :=
  checked (fun z => decide ((gross z.1 z.2).det ≠ 0))
    (fun z => Flag.quotient z.1 z.2) z

def downDenseCode (L : Glass K (n+m) t) :
    Build K (@downDense K _ _ n m) (4000*(n+m+1)^2+2*t) := by
  apply Build.limit
  · exact checkedCode (grossCode.seq (rankCode (inverseCode L))) (quotientCode L)
  · ring_nf; omega

abbrev DIn (K : Type) (n m : ℕ) := Family K (n+m) × Memo n × Vec K m

def dense (z : DIn K n m) :=
  let H := frame z.1 z.2.1.1 z.2.2
  let y := rates H z.2.1.2.1
  decide ((form z.1 z.2.1.1 z.2.2).det ≠ 0) &&
    family H (catV (z.2.1.2.1 ∘ pick z.2.1.1) y) (Flag.stretch z.2.1.2.1 y)

theorem dense_iff (z : DIn K n m) : dense z = true ↔ DenseGate z.1 z.2.1 z.2.2 := by
  simp only [dense,DenseGate,Bool.and_eq_true,decide_eq_true_eq,family_iff]

def denseCode (L : Glass K (n+m) t) :
    Build K (@dense K _ _ n m) (22000*(n+m+1)^2+4*t) := by
  let a := atom (.fst (X:=Family K (n+m)) (Y:=Memo n × Vec K m)) (K:=K)
  let b := atom (.snd (X:=Family K (n+m)) (Y:=Memo n × Vec K m)) (K:=K)
  let r := pair a (pair b.proj₁.proj₁ b.proj₂)
  let U := r.seq (frameCode L)
  let q := pair b.proj₁ ((pair U b.proj₁.proj₂.proj₁).seq ratesCode)
  let p := q.seq rowCode
  let y := q.seq ((pair (atom .fst).proj₂.proj₁ (atom .snd)).seq stretchCode)
  apply Build.limit
  · apply Reduce.both
    · exact (r.seq formCode).seq (rankCode (inverseCode L))
    · exact (pair U (pair p y)).seq familyCode
  · rw [max_eq_left (by omega)]
    ring_nf; omega


def axis (z : Bundle K n m) : DIn K n m := (z.1,z.2.1,z.2.2.2.2.2.2)

def output (z : Bundle K n m) :=
  pivotNote z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2

def upDense := checked (fun z : Bundle K n m => dense (axis z)) output

def upDenseCode (L : Glass K (n+m) t) :
    Build K (@upDense K _ _ n m) (83000*(n+m+1)^2+6*t) := by
  let a : Build K (@axis K n m) 50 := by
    apply Build.limit
    · unfold axis; chrom
    · decide
  apply Build.limit
  · exact checkedCode (a.seq (denseCode L)) (pivotNoteCode L)
  · ring_nf; omega

variable {g : Gauge K} {l B : ℕ}

theorem downDense_safe {z : DDown K (n+m)} {D : Family K n}
    (h : DenseOK g l B z.1) (hx : Letters g z.2 l)
    (he : downDense m z = some D) : DenseOK g l B D := by
  obtain ⟨hd,rfl⟩ := checked_iff.mp he
  exact h.down hx (of_decide_eq_true hd)

theorem upDense_safe {z : Bundle K n m} {D : Reply K (n+m)}
    (h : DenseOK g l B z.1) (hx : Letters g (axis z).2.2 l)
    (he : upDense z = some D) : DenseOK g l B D.1 := by
  obtain ⟨hd,rfl⟩ := checked_iff.mp he
  exact h.up hx ((dense_iff _).mp hd) z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1

end WLMI.Height.Test
end
