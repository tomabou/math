import WLMI.Height.Requests

/-!
# Safety of the bounded-language programs on every tape

An arbitrary child may reject or return any transcript. The guard checks
the actual proposed chart before updating the caller's saved matrix.
-/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV
variable {K X Y : Type} [Field K] [DecidableEq K] {n m r R l t u L B b : ℕ} {g : Gauge K}

theorem safe_draw {f : X × Vec (Word l) m → Option Y} (A : Build K f t)
    {x : X} {P : Y → Prop} (h : ∀ v y, f (x,v) = some y → P y) :
    Safe (randomize A) x P :=
  fun v y he => h v y ((A.spec (x,v)).1.symm.trans he)

theorem safe_start (T : Kit K n r t) {s : Alphabet K l} {z : WLMI.Input K r n}
    (ha : Table g (Matrix.of z.1) b) (hb : Table g (Matrix.of z.2.1) b)
    (hs : Letters g (letter s) L) (hr : r ≤ R) :
    Safe (randomize (openedCode T R)) (s,z)
      (fun y => PackOK g L (inputBudget b L n r R g.loss) y.2.1) := by
  apply safe_draw
  intro v y he
  exact opened_safe (z:=((s,z),v)) ha hb hs hr he

section
variable {x : Flag.Message K (n+m) l}

theorem safe_sendD (T : Glass K (n+m) t) (hx : DenseOK g L B x.2.1)
    (hs : Letters g (letter x.1) L) :
    Safe (randomize (sendDCode T)) x (fun y => y.1=x.1 ∧ DenseOK g L B y.2.1) := by
  apply safe_draw
  intro v y he
  unfold sendD at he
  rw [checked_iff] at he
  rw [← he.2]
  exact ⟨rfl,hx.down (hs.comp v) (of_decide_eq_true he.1)⟩

theorem safe_replyD (T : Glass K (n+m) t) (q e : ℕ) (d : Memo n)
    (hx : DenseOK g L B x.2.1) (hs : Letters g (letter x.1) L) :
    Safe (randomize (replyDCode T q e)) (x,d) (fun y => DenseOK g L B y.1) := by
  apply safe_draw
  intro v y he
  unfold replyD at he
  rw [checked_iff,dense_iff] at he
  rw [← he.2]
  exact hx.up (d:=d) (hs.comp v) he.1 x.2.2.1 x.2.2.2.1 (2^q*x.2.2.2.2) (2^e*x.2.2.2.2)

theorem safe_roundD (T : Glass K (n+m) t) (p : DenseChild K n l) (q e : ℕ)
    (hx : DenseOK g L B x.2.1) (hs : Letters g (letter x.1) L) :
    Safe (roundD T p q e) x (fun y => DenseOK g L B y.1) := by
  have hh := (safe_sendD T hx hs).bind (q:=p) (Q:=fun _ => True)
    (fun _ _ _ _ _ => trivial)
  refine hh.retain.bind (q:=randomize (replyDCode T q e)) (Q:=fun y => DenseOK g L B y.1) ?_
  rintro ⟨z,d⟩ ⟨hz,_⟩
  change z = x at hz
  subst z
  exact safe_replyD T q e d hx hs
end

section
variable {x : Skin.Message K (n+m) r l}

theorem safe_sendW (T : Kit K (n+m) r t) (hx : PackOK g L B x.2.1)
    (hs : Letters g (letter x.1) L) :
    Safe (randomize (sendWCode T)) x (fun y => y.1=x.1 ∧ PackOK g L B y.2.1) := by
  apply safe_draw
  intro v y he
  unfold sendW at he
  rw [checked_iff,downRank_iff] at he
  rw [← he.2]
  exact ⟨rfl,hx.down (hs.comp v) he.1⟩

theorem safe_replyW (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u)
    (q e : ℕ) (d : Memo n) (hl : Selects T.lens) (hx : PackOK g L B x.2.1) :
    Safe (randomize (replyWCode T i U q e)) (x,d)
      (fun y => y.1=x.1 ∧ BoardOK g L B y.2.1) := by
  apply safe_draw
  intro v y he
  unfold replyW at he
  rw [checked_iff,wide_iff] at he
  rw [← he.2]
  exact ⟨rfl,hx.rise (i:=i) (d:=d) (x:=letter x.1 ∘ v) hl he.1
    x.2.2.1 x.2.2.2.1 (2^q*x.2.2.2.2) (2^e*x.2.2.2.2)⟩

theorem safe_finishW (T : Kit K n r t) {z : Alphabet K l × Panel K n r}
    (hx : BoardOK g L B z.2.1) (hs : Letters g (letter z.1) L) :
    Safe (randomize (finishWCode T)) z (fun y => PackOK g L B y.1) := by
  apply safe_draw
  intro v y he
  exact keepWide_safe (z:=(z.2,letter z.1 ∘ v)) hx (hs.comp v) he

theorem safe_roundW (T : Kit K (n+m) r t) (i : Fin (n+m)) (U : Lookup K n m u)
    (p : WideChild K n r l) (q e : ℕ) (hl : Selects T.lens)
    (hx : PackOK g L B x.2.1) (hs : Letters g (letter x.1) L) :
    Safe (roundW T i U p q e) x (fun y => PackOK g L B y.1) := by
  have hh := (safe_sendW T hx hs).bind (q:=p) (Q:=fun _ => True)
    (fun _ _ _ _ _ => trivial)
  have ht := hh.retain.bind (q:=randomize (replyWCode T i U q e))
    (Q:=fun y => y.1=x.1 ∧ BoardOK g L B y.2.1) (by
      rintro ⟨z,d⟩ ⟨hz,_⟩
      change z=x at hz
      subst z
      exact safe_replyW T i U q e d hl hx)
  refine ht.bind (q:=randomize (finishWCode T)) (Q:=fun y => PackOK g L B y.1) ?_
  rintro y ⟨hy,hb⟩
  exact safe_finishW T hb (hy.symm ▸ hs)

end
end WLMI.Height.Test
end
