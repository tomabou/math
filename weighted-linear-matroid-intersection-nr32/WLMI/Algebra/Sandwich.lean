import WLMI.Pairs.BoardLift

/-! # Batched inner products and transposition in the arithmetic language -/
noncomputable section
namespace WLMI.Gauss
open Model Model.Build Matrix
variable {K X : Type} [Field K] [DecidableEq K] {m n k r t a : ℕ}

def turnCode : Build K (fun A : Mat K m n => Aᵀ) (1+n*(4+m*32)) := by
  apply Build.limit
  · apply fill
    simp only [transpose_apply]
    apply cell <;> chrom
  · ring_nf; omega

def turn {A : X → Mat K m n} (p : Build K A a) :
    Build K (fun z => (A z)ᵀ) (a+(1+n*(4+m*32))) := p.seq turnCode

def tall (P : MM.Product K m n k t) : MM.Product K n m k
    (10+n*(4+m*32)+m*(4+k*32)+k*(4+n*32)+t) := by
  apply Build.limit
  · let X := Mat K n k × Mat K k m
    let f := fun z : X => (z.2ᵀ*z.1ᵀ)ᵀ
    apply Build.equal (f:=f)
    · exact turn (times P (turn (atom .snd)) (turn (atom .fst)))
    · intro z
      simp only [f,transpose_mul,transpose_transpose]
      rfl
  · ring_nf; omega

end WLMI.Gauss

namespace WLMI.MM
open Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n k r b t L : ℕ}

def slice (Y : Tab K (b*r) n) (l : Fin b) : Tab K r n :=
  fun j i => Y (finProdFinEquiv (l,j)) i

def slices (X : Tab K m (b*r)) (Y : Tab K (b*r) n) :=
  fun l => mul (block X l) (slice Y l)

def gather (v : Fin b → Tab K m n) : Tab K m n :=
  fun i j => ∑ l, v l i j

omit [DecidableEq K] in
theorem gathered (X : Tab K m (b*r)) (Y : Tab K (b*r) n) :
    gather (slices X Y) = mul X Y := by
  funext i j
  simp only [gather,slices,mul,block,slice]
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=b) (n:=r)) (fun l => X i l * Y l j),
    Fintype.sum_prod_type]

def sliceCode : Build K (fun z : (Tab K m (b*r) × Tab K (b*r) n) × Fin b =>
    (block z.1.1 z.2,slice z.1.2 z.2)) (10+m*(4+r*50)+r*50) := by
  apply limit
  · apply pair
    · apply table
      apply table
      unfold block
      apply Build.read
      · chrom
      · apply packIndex <;> chrom
    · apply table
      unfold slice
      exact Build.read (atom .fst).proj₁.proj₂ (packIndex (atom .fst).proj₂ (atom .snd))
  · ring_nf; omega

def gatherCode : Build K (@gather K _ m n b) (1+m*(4+n*(6+b*70))) := by
  apply limit
  · apply table
    apply table
    unfold gather
    apply sigma
    chrom
  · ring_nf; omega

def insideBatch (P : Product K r r r t) (b : ℕ) :
    Product K r r (b*r) (1+b*(10+r*(4+r*50)+r*50+t+3)+(1+r*(4+r*(6+b*70)))) :=
  ((table (f:=fun z => slices z.1 z.2) (sliceCode.seq P)).seq gatherCode).equal
    (fun z => gathered z.1 z.2)

def sandwich (P : Gauss.Scheme K (2*r) L) (hr : 0 < r) (hn : r ≤ n) :
    Product K r r n ((1200+2*L)*n*r) := by
  obtain ⟨h₁,h₂⟩ := chunks hr hn
  let c := n/r+1
  apply (padProduct le_rfl le_rfl h₁ (insideBatch (P.products r hr (by omega)) c)).limit
  change c*r ≤ 2*n at h₂
  have h₃ : c ≤ 2*n := (Nat.le_mul_of_pos_right c hr).trans h₂
  have hd : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  have he : r*r ≤ n*r := Nat.mul_le_mul_right r hn
  have hf : c*r*r ≤ 2*n*r := Nat.mul_le_mul_right _ h₂
  have hx : c*(L*r*r) ≤ 2*L*n*r := by
    calc
      _ = c*r*(L*r) := by ring
      _ ≤ 2*n*(L*r) := Nat.mul_le_mul_right _ h₂
      _ = _ := by ring
  change 10+r*(4+c*r*100)+c*r*(4+r*100)+
    (1+c*(10+r*(4+r*50)+r*50+L*r*r+3)+(1+r*(4+r*(6+c*70))))+_ ≤ _
  ring_nf at *
  omega

end WLMI.MM
