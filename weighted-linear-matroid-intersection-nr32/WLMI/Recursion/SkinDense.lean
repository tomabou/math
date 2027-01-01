import WLMI.Recursion.SkinLoop

/-! # Materializing a small projected instance and returning a price certificate -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

open Matrix Gauss

def paint (z : Sq K n × (Fin n → K)) : Family K n :=
  Matrix.of fun i e => if e.2 then z.1 i e.1 else
    (if i = e.1 then 1 else 0) - z.2 e.1 * z.1 i e.1

def paintCode : Build K (@paint K _ n) (2000*(n+1)^2) := by
  apply Build.limit
  · apply fillFamily
    unfold paint; simp only [of_apply]
    apply branch
    · chrom
    · apply Gauss.cell <;> chrom
    · apply ksub
      · apply Build.cond
        · chrom
        · exact atom .kone
        · exact atom .kzero
      · apply kmul
        · chrom
        · apply Gauss.cell <;> chrom
  · norm_num; ring_nf; omega

def viewCode (B : MM.Product K n n r t) :
    Build K (fun z : Pack K n r => view z) (3000*(n+1)^2+t) := by
  apply Build.limit
  · apply ((Build.pair (Gauss.times B (atom .fst) (atom .snd).proj₁) (atom .snd).proj₂).seq
      paintCode).equal
    intro z
    ext i e
    simp only [paint,of_apply,view,red,Matrix.one_apply]
  · ring_nf; omega

def messageCode (B : MM.Product K n n r t) :
    Build K (fun x : Skin.Message K n r l => (x.1,view x.2.1,x.2.2)) (4000*(n+1)^2+t) := by
  apply Build.limit
  · exact pair (atom .fst) (pair ((atom .snd).proj₁.seq (viewCode B)) (atom .snd).proj₂)
  · ring_nf; omega

mirror_code WLMI.Skin.Split.paintCode
mirror_code WLMI.Skin.Split.viewCode
mirror_code WLMI.Skin.Split.messageCode

def borrow {window : Flag.Range} (B : ∀ o : Twin.World, MM.Product o.El n n r t)
    (eB : coherent% B)
    (h : Flag.CallBound n l P window a b c) :
    CallBound n r l P window (4000*(n+1)^2+t+a+3) b c := by
  let packet := h
  let p := packet.program
  have ep : coherent% p := packet.joint
  have hh := packet.cert
  refine ⟨fun o => (p o).input (messageCode (B o)),?_,fun o => ?_⟩
  · together [eB,ep]
  obtain ⟨hp,hc⟩ := hh o
  refine ⟨⟨?_⟩,hc⟩
  intro z A w a h τ hz ht ha hw
  exact Jet.Gives.input (messageCode (B o)) (hp.run z (view A) w a h τ hz ht ha hw)

def expand (B : MM.Product K n n r t) :
    Build K (fun z : Kept K n r l × Memo n => ((showCut z.1.2.1,z.1.2.2),z.2))
      (4000*(n+1)^2+t) := by
  apply Build.limit
  · exact pair (pair (pair ((atom .fst).proj₂.proj₁.proj₁.seq (viewCode B))
      (atom .fst).proj₂.proj₁.proj₂) (atom .fst).proj₂.proj₂) (atom .snd)
  · ring_nf; omega

def tools (B : MM.Product K n n r u) (R : Glass K n v) (f : Families K n J)
    {D : ℕ} (hh : sizeOK P n J D g) (hk : k ≤ n)
    (hs : 100000*(n+1)^2 + 100*(P.error+P.margin) + u+v+
      (J+1)*planFee n J D ≤ t) : Tools K n r l P k J g t b := by
  let H := f k (by omega)
  have h₁ := graph_le (J:=J) hk
  let C : Build K (fun x : Round K n r l => (x.2,H.fit x.2 x.1.2.2.1)) (40+graphTime n k J) :=
    (pair (atom .snd) ((pair (atom .snd) (atom .fst).proj₂.proj₂.proj₁).seq H.code)).limit (by omega)
  let F : Build K (fun x : New K n r l => Flag.plan D f J (k+1) (Flag.place (showNew x)))
      (100+(J+1)*planFee n J D) := by
    apply Build.limit
    · apply Build.seq (q:=Flag.planCode D f J (k+1))
        (f:=fun x : New K n r l => Flag.place (showNew x))
      unfold Flag.place showNew showRound showCut; dsimp only; chrom
    · omega
  refine ⟨Jet.plain C,(Jet.plain F).carry,Jet.plain ((expand B).seq (graftCode R)),?_,?_,?_,?_,?_,?_⟩
  · intro X
    exact combineCode.limit (by omega)
  · intro a x hx
    refine Jet.Gives.loosen (Jet.plain_ok C _ ?_) ?_ le_rfl
    · exact ⟨fun _ _ h => h,hx.2.2.1,H.spec _ _⟩
    · have h₂ := graph_paid n J D
      have h₃ := Nat.le_mul_of_pos_left (planFee n J D) (by omega : 0 < J+1)
      omega
  · intro a x hx
    refine Jet.Gives.weaken (Jet.plain_ok (x:=x) F (fun v => decided P k J g a (x,v)) ?_).carry ?_ ?_ le_rfl
    · exact Flag.prepared.decide hx f hh
    · rintro ⟨y,v⟩ ⟨hy,hv⟩; change y = x at hy; subst y; exact ⟨rfl,hv⟩
    · have : 1 ≤ (n+1)^2 := one_le_pow₀ (by omega)
      omega
  · intro word A w a h ρ τ z d _ ha ht hv hd
    refine Jet.Gives.loosen (Jet.plain_ok ((expand B).seq (graftCode R)) _ ?_) ?_ le_rfl
    · exact ha.graft ht hv hd
    · have : 1 ≤ (n+1)^2 := one_le_pow₀ (by omega)
      omega
  · have : 1 ≤ (n+1)^2 := one_le_pow₀ (by omega)
    simp only [Jet.cost_carry,Jet.cost_plain]; omega
  · ring_nf at hs ⊢; omega

mirror_code WLMI.Skin.Split.expand
mirror_code WLMI.Skin.Split.tools

end WLMI.Skin.Split
