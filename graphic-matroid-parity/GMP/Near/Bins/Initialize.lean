import GMP.Near.Bins.Persistent

/-!
# One-time preparation of the ordinary lists
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

variable {E : Type}

def seed (v : Depot × E) : Run (Memory E) :=
  Cost.bind (Fixed.both clear inner v.1) fun y =>
  Prefix.mount (((v.1,y.1),v.2),y.2)

def beginBatch (v : File × E) :=
  Cost.bind (build v.1) fun z => seed (z,v.2)

theorem checkedInitialize : Checked Bit (seed (E := E)) := by
  have headers := checkedLeft (W := E) (checkedBoth checkedClear checkedInner)
  have move : Move Bit (fun z : (Depot × E) × Mask × Prefix.Directory =>
      (((z.1.1,z.2.1),z.1.2),z.2.2)) := by certify_cost
  exact .pipe headers (.input move Prefix.checkedMount)

theorem checkedBeginBatch : Checked Bit (beginBatch (E := E)) :=
  .pipe (.input .swap (.frame checkedBuild)) (.input .swap checkedInitialize)

def startSize (s : File) := size s+bins s+1

theorem start_major (z : Depot) :
    totalBins z+1 ≤ 2*startSize (file z) ∧ length z ≤ startSize (file z) ∧
    1 ≤ startSize (file z) := by
  unfold totalBins binCount startSize size length
  omega

private theorem init_charge {b x t C A M n H L : ℕ}
    (_pos : 1 ≤ M) (sz : n+1 ≤ 2*M) (len : L ≤ M)
    (mask : b ≤ 8+3*L) (setup : x ≤ C*(n+1))
    (pay : t+A*H ≤ 5+9*n+2*A*(2*L)) :
    b+(x+0+1)+1+t+1+(A*H) ≤ (40+2*C+4*A)*M := by
  have table : x ≤ 2*C*M := by
    refine setup.trans ((Nat.mul_le_mul_left C sz).trans_eq ?_)
    rw [Nat.mul_left_comm C 2,Nat.mul_assoc]
  have rest := Nat.mul_le_mul_left (4*A) len
  rw [Nat.add_mul,Nat.add_mul]
  rw [← Nat.mul_assoc,Nat.mul_right_comm 2 A 2,show (2:ℕ)*2=4 by decide] at pay
  omega

theorem seed_spec (A : ℕ) : ∃ C, ∀ z (S : Snapshot E) c e,
    Stock z → S.valid e →
    let y := seed (z,e)
    Primed (file z) S c y.1 ∧ y.1.1.2 = e ∧
      y.2+memoryBank S A y.1 ≤ S.bank e+C*startSize (file z) := by
  obtain ⟨C,dir⟩ := inner_spec
  refine ⟨40+2*C+4*A,?_⟩
  intro z S c e stock valid
  obtain ⟨shape,setup⟩ := dir z stock
  obtain ⟨mask,maskCost⟩ := clear_spec (z,c)
  obtain ⟨stored,pay⟩ := Prefix.install_spec (shape.listed (pool (z,c) S) rfl) A
  rw [shape.size,shape.mass] at pay
  obtain ⟨sz,len,pos⟩ := start_major z
  have sum := init_charge pos sz len maskCost setup pay
  refine ⟨⟨rfl,stock,valid,mask,_,shape,stored⟩,rfl,?_⟩
  simp only [seed,Fixed.both,Cost.bind,ret,Prefix.mount,keep,memoryBank]
  simp only at sum
  omega

theorem beginBatch_spec (A : ℕ) : ∃ C, ∀ s (S : Snapshot E) c e,
    Good s → S.valid e →
    let y := beginBatch (s,e)
    Primed s S c y.1 ∧ y.1.1.2 = e ∧ y.2+memoryBank S A y.1 ≤ S.bank e+C*startSize s := by
  obtain ⟨U,bu⟩ := build_spec
  obtain ⟨V,ini⟩ := seed_spec (E := E) A
  refine ⟨U+V+1,?_⟩
  intro s S c e well valid
  obtain ⟨eq,stock,cost⟩ := bu s well
  obtain ⟨ready,out,time⟩ := ini _ S c e stock valid
  have same : file (build s).1 = s := eq
  rw [same] at ready time
  refine ⟨ready,out,?_⟩
  simp only [beginBatch,Cost.bind,Nat.add_mul,Nat.one_mul]
  change (build s).2 ≤ U*startSize s at cost
  have : 1 ≤ startSize s := by unfold startSize; omega
  omega

end GMP.Near.Bins
