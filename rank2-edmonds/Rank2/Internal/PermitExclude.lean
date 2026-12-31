import Rank2.Internal.PermitLook
import Rank2.Internal.SeatApply
import Rank2.Dead.Target

/-! Two ways to determine exclusion. Test a local slot tag against the
failed coordinate for growth. For comparison against stored equations,
inspect the two possibly live roots at the recorded left endpoint. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Lens
open Matrix Transfer Pencil Reach Run Polynomial Code Internal Large Large.Flow Layout.Seat
variable {m d q h t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {s : Layout m q} {H : Flat q K} {B : Mid m K} {V : Line m → Line m → K}
  {E : Finset (Line m)} {a u : Line m → K} {b₀ : Index m K}
  {z : Fin d → K} {P₀ : ℕ[X]} {D₀ : ℝ} {f₀ : Square.Routine d q 1}

open History

def within (s : Layout m q) : Exclude m :=
  fun e => .seq (Layout.Seat.begin s) (Frag.opposite (fresh e.1))

theorem within_ok (g : Gauge K) (u : Line m → K) (s : Layout m q) (e : Line m) :
    Internal.Tests g (within s e) u (e ∈ sites s.area) (limitW q) h := by
  have hin := begin_ok g (W:=Flat.Weights m) u s
  obtain ⟨f,hf,he⟩ := (fresh_ok g s e.1).opposite
  exact Internal.Tests.make ((hin.seq hf).weaken (by unfold limitW;omega) (by omega))
    (by simpa using he)

def belongs (C : Route m) (j : Fin m) (e : Line m) : Code (Flat.Weights m) Flag :=
  Frag.both (Frag.opposite (.isZero (.atIdx .arg e)))
    (Frag.both (.le (.number (C.root e).1.val) (.number j.val))
      (.le (.number j.val) (.number (C.root e).1.val)))

theorem belongs_ok {H : Flat m K} (hv : H.Valid) (hw : ∀ i, height g (H.wt i) ≤ h)
    (j : Fin m) (e : Line m) :
    Internal.Tests g (belongs H.toRoute j e) H.wt
      (e ∈ H.live ∧ (H.root e).1 = j) 15 h := by
  have hl := Cost.arg (A:=Flat.Weights m) (x:=H.wt) (g:=g) (h:=h) hw
  obtain ⟨f,hf,hm⟩ := Large.Tests.zero (hl.get e).run
  have hp : Internal.Tests g (.isZero (.atIdx .arg e) : Code (Flat.Weights m) Flag)
      H.wt (H.wt e = 0) 3 h := Internal.Tests.make ⟨hm,trivial⟩ hf
  have hx := Cost.number g (A:=Flat.Weights m) H.wt (H.root e).1.val
  have hy := Cost.number g (A:=Flat.Weights m) H.wt j.val
  exact ((hp.opposite.both ((hx.le hy).both (hy.le hx))).iff
    (by rw [← le_antisymm_iff,Fin.val_inj];exact and_congr (hv.nz e) Iff.rfl)).weaken
    le_rfl (by omega)

def owner (u : Cover m) (j : Fin m) : Exclude m :=
  fun e => match u.recs e with
  | none => .flag false
  | some o =>
    Frag.either (belongs u.route j (o.ends.l.1,0)) (belongs u.route j (o.ends.l.1,1))

theorem owner_ok {l : Log m K} (hv : l.flat.Valid) (hw : ∀ i, height g (l.flat.wt i) ≤ h)
    (j : Fin m) (e : Line m) :
    Internal.Tests g (owner l.page j e) l.flat.wt (e ∈ l.page.own j) (limitW q) h := by
  unfold owner
  cases he : l.page.recs e with
  | none =>
    exact Internal.Tests.make ((Cost.flag g _ false).weaken (by unfold limitW;omega) (by omega))
      (by simp [he])
  | some o =>
    have h₀ := belongs_ok hv hw j (o.ends.l.1,0)
    have h₁ := belongs_ok hv hw j (o.ends.l.1,1)
    exact ((h₀.either h₁).iff (by rw [Page.at_own he,Route.zone_eq,Fin.exists_fin_two];rfl)).weaken
      (by unfold limitW;omega) (by omega)

end Rank2.Local.Lens
