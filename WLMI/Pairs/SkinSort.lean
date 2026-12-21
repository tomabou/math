import WLMI.Pairs.SkinCall

/-! # Ordering the exceptional pairs without expanding the two factors -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Split
open Function Model Model.Build LV WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n m l t b c q r s a u v g j k J : ℕ}
  {P Q : Policy} {ρ : ℝ}

def onAsk (p : Fin n → Fin n) (x : Skin.Message K n r l) : Skin.Message K n r l :=
  (x.1,restrict x.2.1 p,x.2.2.1 ∘ p,x.2.2.2.1 ∘ p,x.2.2.2.2)

def onReply (p : Fin n → Fin n) (y : Cut K n r) : Cut K n r :=
  (restrict y.1 p,recolor p y.2.1,recolor p y.2.2.1,recolor p y.2.2.2)

def arrangeCode (hn : 0 < n) :
    Build K (fun w : Wt n => ((desc K hn w : Fin n → Fin n),
      ((desc K hn w).symm : Fin n → Fin n))) (3300*(Ordering.levels n+1)*n) :=
  Ordering.arrangeCode (Flag.priority K n) hn
def onAskCode : Build K (fun z : (Fin n → Fin n) × Skin.Message K n r l => onAsk z.1 z.2)
    (1500*(n+1)*(r+Ordering.levels n+1)) := by
  apply Build.limit
  · unfold onAsk
    apply pair
    · chrom
    · apply pair
      · exact (pair (atom .snd).proj₂.proj₁ (atom .fst)).seq restrictCode
      · apply pair
        · apply table; simp only [comp_apply]; chrom
        · apply pair
          · apply table; simp only [comp_apply]; chrom
          · chrom
  · ring_nf; omega

def onReplyCode : Build K (fun z : (Fin n → Fin n) × Cut K n r => onReply z.1 z.2)
    (3000*(n+1)*(r+Ordering.levels n+1)) := by
  apply Build.limit
  · exact pair ((pair (atom .snd).proj₁ (atom .fst)).seq restrictCode)
      (pair ((pair (atom .fst) (atom .snd).proj₂.proj₁).seq recolorCode)
        (pair ((pair (atom .fst) (atom .snd).proj₂.proj₂.proj₁).seq recolorCode)
          ((pair (atom .fst) (atom .snd).proj₂.proj₂.proj₂).seq recolorCode)))
  · ring_nf; omega

def sortIn (hn : 0 < n) : Build K (fun x : Skin.Message K n r l =>
    onAsk (desc K hn x.2.2.1) x) (5000*(n+1)*(r+Ordering.levels n+1)) := by
  apply Build.limit
  · exact (pair ((atom .snd).proj₂.proj₁.seq (arrangeCode hn)).proj₁ (atom .copy)).seq onAskCode
  · ring_nf; omega

def sortOut (hn : 0 < n) : Build K (fun z : Skin.Message K n r l × Cut K n r =>
    onReply (desc K hn z.1.2.2.1).symm z.2) (6500*(n+1)*(r+Ordering.levels n+1)) := by
  apply Build.limit
  · exact (pair ((atom .fst).proj₂.proj₂.proj₁.seq (arrangeCode hn)).proj₂ (atom .snd)).seq
      onReplyCode
  · ring_nf; omega

def sorted (hn : 0 < n) (p : Skin.Return K n r l) : Skin.Return K n r l :=
  (p.input (sortIn hn)).carry.applyB (sortOut hn)

@[simp] theorem cost_sorted (hn : 0 < n) (p : Skin.Return K n r l) :
    (sorted hn p).cost = p.cost := rfl

theorem sorted_ok (hn : 0 < n) {p : Skin.Return K n r l}
    {z : Alphabet K l} {A : Pack K n r} {w : Wt n} {a h : Colors n} {L E M : ℝ}
    (hp : let f := desc K hn w
          p.Gives l (z,restrict A f,w ∘ f,h ∘ f,ρ) b t
            (fun u => Worked (view (restrict A f)) (w ∘ f) (a ∘ f) (h ∘ f) (showCut u) L E M)) :
    (sorted hn p).Gives l (z,A,w,h,ρ) b (t+12000*(n+1)*(r+Ordering.levels n+1))
      (fun u => Worked (view A) w a h (showCut u) L E M) := by
  let f := desc K hn w
  have hg := (Jet.Gives.input (sortIn hn) (x:=(z,A,w,h,ρ)) hp).carry
  apply Jet.Gives.loosen (Jet.Gives.applyB (sortOut hn) hg ?_) _ le_rfl
  · rintro ⟨x,u⟩ ⟨hx,hu⟩
    change x = (z,A,w,h,ρ) at hx
    subst x
    change Worked (view (restrict A f)) (w ∘ f) (a ∘ f) (h ∘ f) (showCut u) L E M at hu
    rw [view_label] at hu
    have ht := Restricts.label hu f.symm
    change Worked (view A) w a h (showCut (onReply f.symm u)) L E M
    unfold showCut onReply
    rw [view_label]
    change Restricts (law (label f.symm (label f (view A)))) (law (label f.symm (view u.1)))
      ((w ∘ f) ∘ f.symm) ((a ∘ f) ∘ f.symm) ((h ∘ f) ∘ f.symm) _ _ _ _ at ht
    rw [label_back,comp_assoc,comp_assoc,comp_assoc,Equiv.self_comp_symm,comp_id,comp_id,comp_id] at ht
    exact ht
  · ring_nf; omega

end WLMI.Skin.Split
