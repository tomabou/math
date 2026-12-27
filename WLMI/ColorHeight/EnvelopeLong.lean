import WLMI.ColorHeight.EnvelopeMenu

/-! # Composition of the prepared menu with every actual large-ratio digit call -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Height WLMI.Flag.Tiers WLMI.Skin
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {i j k q w r L u D : ℕ} {O : Origin K (samples L) r} {F : Sharp} {Z : Spine.Supply}
    {M : MM.Shapes} {S : MM.Square} {A : Menu.Stock (samples L) L (L^D)}

def MenuTrace (C : Machine K) :=
  ∀ {n d k h l χ a j : ℕ} {α : Weave.Good K l} {W : Menu.Supply n d k h l χ}
    {B : Panel.Base K n d}, EpochChecks.MenuReady C α W a j →
      PivotBits.Joint C.g (PivotBits.Wide.BaseCells B) a → LongRun.Ready C α B W j

theorem Allowance.long (P : Allowance C O F Z M S i j k q w)
    (run : MenuTrace C)
    (hs : Flag.Distinct O.s) (av : Mixed.Stock C ⟨O.s,hs⟩ (stockFee F Z M S D i) u A)
    (hm : max (menuCap.upper i) u ≤ k) :
    LongTerms C O F Z M S D j i A := by
  have H := P.machines
  obtain ⟨_,h⟩ := max_le_iff.mp (max_le_iff.mp P.basics).2
  have hf := (max_le_iff.mp (max_le_iff.mp h).2).1
  refine ⟨P.near,?_,Scanning.level H.laws H.pair H.fit P.roots hf⟩
  intro n v J B d p e ho hd t hn
  let x := P.atSize e.pos e.hr e.big hn
  obtain ⟨ha,hb⟩ := max_le_iff.mp (max_le_iff.mp (P.ops x rfl)).2
  have hp := (Nat.le_add_right _ _).trans ha
  have hs' := (max_le_iff.mp hb).2
  have ht := (cost_mono (q:=q) (w:=w)
    ((le_max_right _ _).trans (le_max_right _ _))).trans (P.times x rfl)
  exact LongRun.far H.laws H.pair H.pull H.branch P.ledger P.roots p e A hs ho hd t hp hs'
    (fun _ hw => run (P.menu hs av hm e ho hn) hw)
    P.hk P.digitLength (P.farMargin J d) (capacity hn) ht

theorem compose (run : MenuTrace C) (H : Machinery C S i) (R : Roots C O i)
    (hs : Flag.Distinct O.s)
    (available : Mixed.Stock C ⟨O.s,hs⟩ (stockFee F Z M S D i) u A)
    (ht : totalFee F Z M S D i u ≤ j) :
    LongTerms C O F Z M S D j i A := by
  obtain ⟨q,w,P⟩ := allowance (F:=F) (Z:=Z) (M:=M) (k:=inside F Z M S i u)
    H R (le_max_left _ _) ht
  exact P.long run hs available (le_max_right _ _)

end WLMI.ThreadBits.Digits
