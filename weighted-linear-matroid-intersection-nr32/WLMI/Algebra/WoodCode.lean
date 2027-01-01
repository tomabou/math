import WLMI.Algebra.Sandwich

/-! # Applying a low rank inverse with explicit cost -/
noncomputable section
namespace WLMI.Wood
open Model Model.Build Matrix Gauss WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m r s t : ℕ}

def sideCode : Build K (fun z : Mat K n r × Mat K n s => side z.1 z.2)
    (10+n*(150+100*(r+s))) := by
  apply Build.limit
  · apply table (f:=fun (z : Mat K n r × Mat K n s) i => catV (z.1 i) (z.2 i))
    apply Build.seq (q:=catCode r s)
      (f:=fun z : (Mat K n r × Mat K n s) × Fin n => (z.1.1 z.2,z.1.2 z.2))
    exact Build.pair (Build.read (atom .fst).proj₁ (atom .snd)) (Build.read (atom .fst).proj₂ (atom .snd))
  · ring_nf; omega

def stackCode : Build K (fun z : Mat K r n × Mat K s n => stack z.1 z.2)
    (1000*(n+1)*(r+s+1)) := by
  apply Build.limit
  · exact turn ((Build.pair (turn (atom .fst)) (turn (atom .snd))).seq sideCode)
  · ring_nf; omega

def edgesCode : Build K (fun z : Mat K n (r+s) => (left (r:=r) z,right (r:=r) z))
    (500*(n+1)*(r+s+1)) := by
  apply Build.limit
  · apply Build.pair
    · apply fill; simp only [left,submatrix_apply,id_eq]
      apply Gauss.cell
      · chrom
      · chrom
      · exact (atom .snd).seq (loV s)
    · apply fill; simp only [right,submatrix_apply,id_eq]
      apply Gauss.cell
      · chrom
      · chrom
      · exact (atom .snd).seq (hiV r)
  · ring_nf; omega

abbrev Both (K : Type) (n r s : ℕ) := Mat K n r × Mat K n s × Mat K r n × Mat K s n

def duoCode (P : MM.Product K n r r t) (Q : MM.Product K r r n t)
    (J : Build K (fun A : Sq K r => A⁻¹) t) :
    Build K (fun z : Mat K n r × Mat K r n => z.1*(1+z.2*z.1)⁻¹)
      (1000*(r+1)^2+3*t) := by
  apply Build.limit
  · exact Gauss.times P (atom .fst) ((plus eyeCode (Gauss.times Q (atom .snd) (atom .fst))).seq J)
  · ring_nf; omega

def pairCode (P : MM.Product K n (r+r) (r+r) t) (Q : MM.Product K (r+r) (r+r) n t)
    (J : Build K (fun A : Sq K (r+r) => A⁻¹) t) :
    Build K (fun z : Both K n r r => pair z.1 z.2.1 z.2.2.1 z.2.2.2)
      (5000*(n+r+1)*(r+1)+3*t) := by
  apply Build.limit
  · let u := (Build.pair (atom (.fst (X:=Mat K n r) (Y:=Mat K n r × Mat K r n × Mat K r n)) (K:=K))
        (atom .snd).proj₁).seq sideCode
    exact ((Build.pair u ((atom .snd).proj₂.seq stackCode)).seq (duoCode P Q J)).seq edgesCode
  · ring_nf; omega

def colsCode : Build K (@cols K _ r n) (100*(n+1)*(r+1)) := by
  apply Build.limit
  · apply fill
    simp only [cols,of_apply]
    apply Build.cond
    · chrom
    · exact atom .kone
    · exact atom .kzero
  · norm_num; ring_nf; omega

def mapCode : Build K (fun z : (Fin r → Fin n) × Colors n => map (K:=K) z.1 z.2)
    (2000*(n+1)*(r+1)) := by
  apply Build.limit
  · apply share (f:=fun z : (Fin r → Fin n) × Colors n => position z.1)
      (g:=fun z v => Matrix.of (fun j i => if z.2 i then
        (if v i = Option.some j then (1:K) else 0) else 0))
    · apply table
      unfold position
      apply locateCode
      · apply table; chrom
      · chrom
    · apply fill
      simp only [of_apply]
      apply branch
      · chrom
      · apply Build.cond
        · chrom
        · exact atom .kone
        · exact atom .kzero
      · exact atom .kzero
  · norm_num; ring_nf; omega

def scaleCode : Build K (fun z : Mat K r n × Vec K n => z.1*diagonal z.2)
    (100*(n+1)*(r+1)) := by
  apply Build.limit
  · apply fill; simp only [mul_diagonal]; apply kmul
    · apply Gauss.cell <;> chrom
    · chrom
  · ring_nf; omega

def negCode : Build K (fun z : Mat K r n => -z) (100*(n+1)*(r+1)) := by
  apply Build.limit
  · apply fill; simp only [Matrix.neg_apply,← zero_sub]
    apply ksub
    · exact atom .kzero
    · apply Gauss.cell <;> chrom
  · ring_nf; omega

end WLMI.Wood
