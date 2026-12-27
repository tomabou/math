import WLMI.Height.Bind
import WLMI.Weights.ChainCost

/-! # Guarded randomized request and reply programs -/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV
variable {K : Type} [Field K] [DecidableEq K] {n m r l t u : ℕ}

abbrev OfferD (K : Type) (n l : ℕ) := Flag.Message K n l × Vec (Word l) n
abbrev ReplyD (K : Type) (n m l : ℕ) := Flag.Written K n m l × Vec (Word l) m

def sendD (m : ℕ) (z : OfferD K (n+m) l) : Option (Flag.Message K n l) :=
  checked (fun z => decide ((gross z.1.2.1 (letter z.1.1 ∘ z.2)).det ≠ 0))
    (fun z => Flag.offer z.1 z.2) z

def sendDCode (T : Glass K (n+m) t) :
    Build K (sendD (K:=K) (l:=l) (n:=n) m) (5500*(n+m+1)^2+200*(n+m)*l+2*t) := by
  let h := atom (.fst (X:=Flag.Message K (n+m) l) (Y:=Vec (Word l) (n+m))) (K:=K)
  let v := (pair h.proj₁ (atom .snd)).seq drawCode
  apply Build.limit
  · exact checkedCode (((pair h.proj₂.proj₁ v).seq grossCode).seq (rankCode (inverseCode T)))
      (Flag.offerCode T)
  · ring_nf; omega

def replyD (q e : ℕ) :=
  checked (fun z : ReplyD K n m l =>
      dense (z.1.1.2.1,z.1.2,letter z.1.1.1 ∘ z.2))
    (fun z => Flag.answer q e z.1 z.2)

def replyDCode (T : Glass K (n+m) t) (q e : ℕ) :
    Build K (replyD (K:=K) (n:=n) (m:=m) (l:=l) q e)
      (85000*(n+m+1)^2+200*m*l+6*t+20*q+20*e) := by
  let h := atom (.fst (X:=Flag.Written K n m l) (Y:=Vec (Word l) m)) (K:=K)
  let v := (pair h.proj₁.proj₁ (atom .snd)).seq drawCode
  apply Build.limit
  · exact checkedCode ((pair h.proj₁.proj₂.proj₁ (pair h.proj₂ v)).seq (denseCode T))
      (Flag.answerCode T q e)
  · ring_nf; omega

abbrev OfferW (K : Type) (n r l : ℕ) := Skin.Message K n r l × Vec (Word l) n
abbrev ReplyW (K : Type) (n m r l : ℕ) := Skin.Written K n m r l × Vec (Word l) m
abbrev KeptW (K : Type) (n r l : ℕ) := (Alphabet K l × Panel K n r) × Vec (Word l) n

def sendW (m : ℕ) (z : OfferW K (n+m) r l) : Option (Skin.Message K n r l) :=
  checked (fun z => downRank (z.1.2.1,letter z.1.1 ∘ z.2))
    (fun z => Skin.offer z.1 z.2) z

def sendWCode (T : Kit K (n+m) r t) :
    Build K (sendW (K:=K) (l:=l) (n:=n) (r:=r) m) (7000*t+200*(n+m)*l) := by
  let h := atom (.fst (X:=Skin.Message K (n+m) r l) (Y:=Vec (Word l) (n+m))) (K:=K)
  let v := (pair h.proj₁ (atom .snd)).seq drawCode
  let a := (pair h.proj₂.proj₁ v).seq (renewCode T)
  apply Build.limit
  · exact checkedCode ((pair h.proj₂.proj₁.proj₁ a.proj₁).seq imageCode)
      (Skin.offerCode T)
  · have hh := T.base
    ring_nf at hh ⊢; omega

def replyW (T : Kit K (n+m) r t) (i : Fin (n+m)) (q e : ℕ) :=
  checked (fun z : ReplyW K n m r l =>
      wide T.lens i (z.1.1.2.1,z.1.2,letter z.1.1.1 ∘ z.2))
    (fun z => Skin.answer T i q e z.1 z.2)

def replyWCode (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u) (q e : ℕ) :
    Build K (replyW (l:=l) (n:=n) (m:=m) T i q e)
      (122000*t+u+200*m*l+20*q+20*e) := by
  let h := atom (.fst (X:=Skin.Written K n m r l) (Y:=Vec (Word l) m)) (K:=K)
  let v := (pair h.proj₁.proj₁ (atom .snd)).seq drawCode
  apply Build.limit
  · exact checkedCode ((pair h.proj₁.proj₂.proj₁ (pair h.proj₂ v)).seq (wideCode T i))
      (Skin.answerCode T i U q e)
  · have hh := T.base
    ring_nf at hh ⊢; omega

def finishW :=
  checked (fun z : KeptW K n r l => keepRank (z.1.2,letter z.1.1 ∘ z.2))
    (fun z => Skin.narrow z.1.2 (letter z.1.1 ∘ z.2))

def finishWCode (T : Kit K n r t) :
    Build K (finishW (K:=K) (l:=l) (n:=n) (r:=r)) (8000*t+200*n*l) := by
  let h := atom (.fst (X:=Alphabet K l × Panel K n r) (Y:=Vec (Word l) n)) (K:=K)
  let v := (pair h.proj₁ (atom .snd)).seq drawCode
  apply Build.limit
  · exact checkedCode ((pair h.proj₂ v).seq (keepRankCode T)) (Skin.keepCode (n:=n) (m:=0) T)
  · have hh := T.base
    ring_nf at hh ⊢; omega

abbrev DenseChild (K : Type) [Field K] [DecidableEq K] (n l : ℕ) :=
  Jet K (Flag.Message K n l) (Option (Memo n))
abbrev WideChild (K : Type) [Field K] [DecidableEq K] (n r l : ℕ) :=
  Jet K (Skin.Message K n r l) (Option (Memo n))

def roundD (T : Glass K (n+m) t) (p : DenseChild K n l) (q e : ℕ) :=
  bind (retain (bind (randomize (sendDCode T)) p)) (randomize (replyDCode T q e))

def roundW (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u)
    (p : WideChild K n r l) (q e : ℕ) :=
  bind (bind (retain (bind (randomize (sendWCode T)) p))
    (randomize (replyWCode T i U q e))) (randomize (finishWCode T))

theorem roundD_cost (T : Glass K (n+m) t) (p : DenseChild K n l) (q e : ℕ) :
    (roundD T p q e).cost ≤ p.cost+10*(n+m+1)*(l+1) := by
  simp only [roundD,cost_bind,cost_retain,cost_randomize]; ring_nf; omega

theorem roundW_cost (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u)
    (p : WideChild K n r l) (q e : ℕ) :
    (roundW T i U p q e).cost ≤ p.cost+20*(n+m+1)*(l+1) := by
  simp only [roundW,cost_bind,cost_retain,cost_randomize]; ring_nf; omega

end WLMI.Height.Test
end
