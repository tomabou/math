import WLMI.Height.GuardPair

/-! # Compiled checks for initialization, descent and return in wide form -/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build

variable {K : Type} [Field K] [DecidableEq K] {n m r R l B b t u : ℕ} {g : Gauge K}

abbrev Initial (K : Type) (n r : ℕ) := Mat K r n × Mat K r n × Vec K n

def startRank (z : Initial K n r) := decide ((Skin.total z.1 z.2.1 z.2.2).det ≠ 0)

def startRankCode (T : Kit K n r t) :
    Build K (@startRank K _ _ n r) (1000*t) := by
  let p := atom (.fst (X:=Mat K r n) (Y:=Mat K r n × Vec K n)) (K:=K)
  let q := atom (.snd (X:=Mat K r n) (Y:=Mat K r n × Vec K n)) (K:=K)
  apply Build.limit
  · exact (Gauss.times T.inner ((pair p q.proj₂).seq Wood.scaleCode)
      (turn q.proj₁)).seq (rankCode T.invert)
  · have h := T.base
    ring_nf at h ⊢; omega

abbrev StartIn (K : Type) (n r u : ℕ) := Skin.Final.WithAlphabet K r n u × Vec (Word u) n

def opened (R : ℕ) := checked (fun z : StartIn K n r u =>
    startRank (z.1.2.1,z.1.2.2.1,letter z.1.1 ∘ z.2))
    (fun z => Skin.Final.start R z.1 z.2)

def openedCode (T : Kit K n r t) (R : ℕ) :
    Build K (@opened K _ _ n r u R) (2*Skin.Final.openFee n R t u) := by
  let h := atom (.fst (X:=Skin.Final.WithAlphabet K r n u) (Y:=Vec (Word u) n)) (K:=K)
  let x := (pair h.proj₁ (atom .snd)).seq drawCode
  apply Build.limit
  · exact checkedCode ((pair h.proj₂.proj₁ (pair h.proj₂.proj₂.proj₁ x)).seq
      (startRankCode T)) (Skin.Final.startCode T R)
  · unfold Skin.Final.openFee; ring_nf; omega

theorem opened_safe {z : StartIn K n r u} {D : Alphabet K u × Pack K n R × Wt n}
    (ha : Table g z.1.2.1 b) (hf : Table g z.1.2.2.1 b) (hs : Letters g (letter z.1.1) l)
    (hr : r ≤ R) (he : opened R z = some D) :
    PackOK g l (inputBudget b l n r R g.loss) D.2.1 := by
  obtain ⟨hd,rfl⟩ := checked_iff.mp he
  exact PackOK.startMap ha hf hs (of_decide_eq_true hd) hr

abbrev WDown (K : Type) (n r : ℕ) := Pack K n r × Vec K n

def downRank (z : WDown K n r) := image z.1.1 (Skin.renew z.1 z.2).1

theorem downRank_iff (z : WDown K n r) :
    downRank z = true ↔ (gross (view z.1) z.2).det ≠ 0 := by
  rw [Skin.gross_eq]
  exact image_iff_regular _ _

def downWide (m : ℕ) (z : WDown K (n+m) r) : Option (Pack K n r) :=
  checked downRank (fun z => Skin.first z.1 z.2) z

def downWideCode (T : Kit K (n+m) r t) :
    Build K (@downWide K _ _ n r m) (6500*t) := by
  apply Build.limit
  · exact checkedCode ((pair (atom .fst).proj₁ (renewCode T).proj₁).seq imageCode) (firstCode T)
  · have h := T.base
    ring_nf at h ⊢; omega

theorem downWide_safe {z : WDown K (n+m) r} {D : Pack K n r}
    (h : PackOK g l B z.1) (hx : Letters g z.2 l) (he : downWide m z = some D) :
    PackOK g l B D := by
  obtain ⟨hd,rfl⟩ := checked_iff.mp he
  exact h.down hx ((downRank_iff z).mp hd)

abbrev KeepIn (K : Type) (n r : ℕ) := Panel K n r × Vec K n

def keepRank (z : KeepIn K n r) :=
  let C := z.1.1
  combo (C.X,C.Z-Wood.cols C.slots,C.Y*diagonal (z.2-C.beta),Wood.map C.slots C.active)

theorem keepRank_iff (z : KeepIn K n r) :
    keepRank z = true ↔ (gross z.1.1.showA z.2).det ≠ 0 :=
  pair_rank (z.1.1.gross_eq z.2).symm

def keepRankCode (T : Kit K n r t) :
    Build K (@keepRank K _ _ n r) (3000*t) := by
  let a := (atom (.fst (X:=Panel K n r) (Y:=Vec K n)) (K:=K)).proj₁
  let f := a.proj₂.proj₂.proj₂.proj₁
  let b := a.proj₂.proj₂.proj₂.proj₂.proj₁
  let v : Build K (fun z : KeepIn K n r => z.2-z.1.1.beta) (1+n*100) := by
    apply Build.limit
    · apply table; simp only [Pi.sub_apply,Board.beta]; chrom
    · ring_nf; omega
  apply Build.limit
  · exact (pair a.proj₁ (pair (minus a.proj₂.proj₂.proj₁ (f.seq Wood.colsCode))
      (pair ((pair a.proj₂.proj₁ v).seq Wood.scaleCode)
        ((pair f b).seq Wood.mapCode)))).seq (comboCode T)
  · have h := T.base
    ring_nf at h ⊢; omega

def keepWide := checked (@keepRank K _ _ n r) (fun z => Skin.narrow z.1 z.2)

def keepWideCode (T : Kit K n r t) :
    Build K (@keepWide K _ _ n r) (7300*t) := by
  apply Build.limit
  · exact checkedCode (keepRankCode T) (narrowCode T)
  · have h := T.base
    ring_nf at h ⊢; omega

theorem keepWide_safe {z : KeepIn K n r} {D : Skin.Cut K n r}
    (h : BoardOK g l B z.1.1) (hx : Letters g z.2 l) (he : keepWide z = some D) :
    PackOK g l B D.1 := by
  unfold keepWide at he
  rw [checked_iff,keepRank_iff] at he
  rw [← he.2]
  exact h.rebase hx he.1

end WLMI.Height.Test
end
