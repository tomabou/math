import WLMI.Blocking.PanelBasic

/-! # Time for a pivot in the block -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
open Model Model.Build
variable [DecidableEq K] {X Y : Type} {A₁ A₂ A₃ h l : ℕ}

abbrev Step (K : Type) (n d k : ℕ) := Pack K n d k × Fin k × Fin n × Fin (n+n) × ℕ

def valueCode : Build K (fun z : Step K n d k =>
    value z.1 z.2.2.1 z.2.2.2.1) (1180*(k+1)*(d+k+1)) := by
  apply Build.limit
  · unfold value Far.spike Base.X Base.Y
    apply kadd
    · apply kadd
      · chrom
      · apply dot <;> scalar
    · apply dot
      · apply UC <;> scalar
      · apply VC <;> scalar
  · norm_num; ring_nf; omega

def columnCode : Build K (fun z : Step K n d k =>
    column z.1 z.2.1 z.2.2.2.1) (1000*(k+1)*(d+k+1)) := by
  apply Build.limit
  · unfold column Box.P Base.Y
    apply minusC
    · apply Half.combine
      · exact (Build.read (atom .fst).proj₁.proj₂.proj₂
          (atom .snd).proj₂.proj₂.proj₁).seq negCode
      · exact (atom .snd).proj₁.seq unitCode
    · apply mixC
      · scalar
      · apply VC <;> scalar
  · ring_nf; omega

def rowCode : Build K (fun z : Step K n d k =>
    row z.1 z.2.1 z.2.2.1) (1000*(k+1)*(d+k+1)) := by
  apply Build.limit
  · unfold row Box.Q Base.X
    apply plusC
    · apply Half.combine
      · scalar
      · exact (atom .snd).proj₁.seq unitCode
    · apply mixC
      · scalar
      · apply UC <;> scalar
  · ring_nf; omega

def pushFee (d k : ℕ) := 5000*(k+1)*(d+k+1)
def writeFee (d k : ℕ) := 3800*(k+1)*(d+k+1)

def pushCode : Build K (fun z : Step K n d k =>
    Panel.push z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (writeFee d k) := by
  apply Build.limit
  · unfold Panel.push Box.P Box.Q Box.height Box.rows
    apply pair (atom .fst).proj₁
    apply pair
    · apply replace <;> scalar
    · apply pair
      · apply replace <;> scalar
      · apply pair
        · apply replace
          · scalar
          · scalar
          · exact (pair valueCode columnCode).seq divCode
        · apply replace
          · scalar
          · scalar
          · exact rowCode
  · unfold writeFee; ring_nf; omega

def emptyCode : Build K (@Panel.empty K _ n d k) (100*(k+1)*(d+k+1)) := by
  apply Build.limit
  · exact pair (atom .copy) (pair (table (atom .nil)) (pair
      (table (f:=fun _ _ => (0:ℕ)) (atom .nzero))
      (pair (table (f:=fun _ _ => (0 : Vec K (d+k))) Half.zeros)
        (table (f:=fun _ _ => (0 : Vec K (d+k))) Half.zeros))))
  · ring_nf; omega

end WLMI.Panel
end

/-! # Reserving zero coordinates for pending blocks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
variable {w : Base K n d} {z : Box K n d k} {B : Pack K n d k}

variable {s : ℕ} {X Y : Vec K d} {A C : Vec K k}
def Quiet (X : Vec K d) (s : ℕ) := ∀ i : Fin d, s ≤ i.val → X i = 0
def Space (w : Base K n d) (s : ℕ) :=
  (∀ i, Quiet (w.X i) s) ∧ ∀ e, Quiet (w.Y e) s

def embed (d s : ℕ) (A : Vec K k) : Vec K d := fun i =>
  if s ≤ i.val then ((MM.inside k (i.val-s)).map A).getD 0 else 0

def extend (A : Vec K d) (s : ℕ) (B : Vec K k) := A + embed d s B

theorem embed_quiet : Quiet (embed d s A) (s+k) := by
  intro i hi
  have h : ¬ (i.val-s < k) := by omega
  simp [embed,MM.inside,h]

theorem extend_quiet (h : Quiet X s) (A : Vec K k) : Quiet (extend X s A) (s+k) := by
  intro i hi
  rw [extend,Pi.add_apply,h i (by omega),embed_quiet i hi,add_zero]

theorem mixed (h : Quiet X s) (A : Vec K k) : X ⬝ᵥ embed d s A = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases he : s ≤ i.val
  · rw [h i he,zero_mul]
  · simp [embed,he]

theorem embed_dot (g : s+k ≤ d) :
    embed d s A ⬝ᵥ embed d s C = A ⬝ᵥ C := by
  let b := fun i : Fin k => (⟨s+i.val,by omega⟩ : Fin d)
  have hb (X : Vec K k) (i : Fin k) : embed d s X (b i) = X i := by
    simp [embed,b,MM.inside]
  symm
  apply sum_of_injOn b
  · intro i _ j _ h
    have := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel this)
  · exact fun _ _ => mem_univ _
  · intro i _ hi
    by_cases hl : s ≤ i.val
    · have h : ¬ i.val-s < k :=
        fun t => hi ⟨⟨i.val-s,t⟩,mem_univ _,Fin.ext (Nat.add_sub_of_le hl)⟩
      simp [embed,MM.inside,h]
    · simp [embed,hl]
  · intro i _; rw [hb,hb]

theorem extend_dot (g : s+k ≤ d) (hx : Quiet X s) (hy : Quiet Y s) :
    extend X s A ⬝ᵥ extend Y s C = X ⬝ᵥ Y + A ⬝ᵥ C := by
  rw [extend,extend,add_dotProduct,dotProduct_add,dotProduct_add,mixed hx,
    dotProduct_comm (embed d s A) Y,mixed hy,embed_dot g,zero_add,add_zero]

open Model Model.Build
variable [DecidableEq K]

def embedCode : Build K (fun z : ℕ × Vec K k => embed d z.1 z.2) (1+d*100) := by
  apply Build.limit
  · unfold embed; apply table
    apply Build.cond
    · exact natLE (atom .fst).proj₁ ((atom .snd).seq (atom .val))
    · apply getD
      · apply mapO (g:=fun z : (ℕ × Vec K k) × Fin d => z.1.2)
        · exact (((pair ((atom .snd).seq (atom .val)) (atom .fst).proj₁).seq
            (atom .nsub)).seq (atom (.inside k)))
        · scalar
      · exact atom .kzero
    · exact atom .kzero
  · norm_num; omega

def extendCode : Build K (fun z : Vec K d × ℕ × Vec K k =>
    extend z.1 z.2.1 z.2.2) (200*(d+1)) := by
  apply Build.limit
  · exact plusC (atom .fst) ((atom .snd).seq embedCode)
  · omega

end WLMI.Panel
end
