import WLMI.Height.GuardScan

/-! # Compiled guard for the lift, with no check on the disposable hint -/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build

variable {K : Type} [Field K] [DecidableEq K] {n m r t u : ℕ}

abbrev WIn (K : Type) (n m r : ℕ) := Pack K (n+m) r × Memo n × Vec K m

def wide (L : Lens K (n+m) r t) (i : Fin (n+m)) (z : WIn K n m r) :=
  let D := plan i z.1 z.2.1.1 z.2.2
  let y := see L D z.2.1.2.1
  let q := Flag.stretch z.2.1.2.1 y
  let N := L.find D.Y (Board.rd q)
  planned (z.1,D) && check D (target z.2.1.1 z.2.1.2.1 y) q N.1 N.2

theorem plan_rank (i : Fin (n+m)) (z : WIn K n m r) :
    planned (z.1,plan i z.1 z.2.1.1 z.2.2) = true ↔ (Skin.corner z.1 z.2.1.1 z.2.2).det ≠ 0 := by
  unfold Skin.plan
  rw [planned_iff]
  exact ⟨And.left,fun hd => ⟨hd,plan_lists i hd⟩⟩

theorem wide_iff (L : Lens K (n+m) r t) (i : Fin (n+m)) (z : WIn K n m r) :
    wide L i z = true ↔ WideGate L i z.1 z.2.1 z.2.2 := by
  dsimp only [wide]
  rw [Bool.and_eq_true,plan_rank]
  by_cases hd : (Skin.corner z.1 z.2.1.1 z.2.2).det ≠ 0
  · rw [and_iff_right hd,WideGate.test hd]
    exact check_iff _ _ _ _ (plan_lists i hd) (repeated (plan_lists i hd) hd)
  · exact ⟨fun h => (hd h.1).elim,fun h => (hd h.1).elim⟩

def wideCode (T : Kit K (n+m) r t) (i : Fin (n+m)) :
    Build K (wide (n:=n) (m:=m) T.lens i) (55000*t) := by
  let a := atom (.fst (X:=Pack K (n+m) r) (Y:=Memo n × Vec K m)) (K:=K)
  let b := atom (.snd (X:=Pack K (n+m) r) (Y:=Memo n × Vec K m)) (K:=K)
  let f := (pair a (pair b.proj₁.proj₁ b.proj₂)).seq (planCode T i)
  let y := (pair f b.proj₁.proj₂.proj₁).seq (seeCode T)
  let q := (pair b.proj₁.proj₂.proj₁ y).seq stretchCode
  let p := (pair b.proj₁ y).seq rowCode
  let N := (pair f.proj₂.proj₁ (q.seq redCode)).seq T.lens.code
  apply Build.limit
  · exact Reduce.both ((pair a f).seq plannedCode)
      ((pair f (pair p (pair q N))).seq (checkCode T))
  · have h := T.base
    ring_nf at h ⊢
    rw [max_eq_left (by omega)]
    omega

def wideAxis (z : RiseIn K n m r) : WIn K n m r := (z.1,z.2.1,z.2.2.2.2.2.2)

def wideOutput (L : Lens K (n+m) r t) (i : Fin (n+m)) (z : RiseIn K n m r) :=
  rise L i z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2

def upWide (L : Lens K (n+m) r t) (i : Fin (n+m)) :=
  checked (fun z : RiseIn K n m r => wide L i (wideAxis z)) (wideOutput L i)

def upWideCode (T : Kit K (n+m) r t) (U : Lookup K n m u) (i : Fin (n+m)) :
    Build K (upWide (n:=n) (m:=m) T.lens i) (121000*t+u) := by
  let a : Build K (@wideAxis K n m r) 50 := by
    apply Build.limit
    · unfold wideAxis; chrom
    · decide
  apply Build.limit
  · exact checkedCode (a.seq (wideCode T i)) (riseCode T U i)
  · have h := T.base
    ring_nf at h ⊢; omega

theorem upWide_safe {g : Gauge K} {l B : ℕ} {z : RiseIn K n m r}
    {L : Lens K (n+m) r t} {i : Fin (n+m)} {H : Panel K (n+m) r}
    (h : PackOK g l B z.1) (hl : Selects L) (he : upWide L i z = some H) :
    BoardOK g l B H.1 := by
  unfold upWide at he
  rw [checked_iff,wide_iff] at he
  rw [← he.2]
  unfold wideOutput
  exact h.rise (d:=z.2.1) (i:=i) (x:=z.2.2.2.2.2.2) hl he.1 _ _ _ _

end WLMI.Height.Test
end
