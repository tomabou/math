import Rank2.Forest.RenameRegisters

/-! Continue or materialize once the final line flags are known.
The reset decision uses the final account, which is now available
as a control label. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}


namespace Meter
open Forest.BudgetCode Bfs.Device
theorem budget_tight (g : Gauge K) (x : A K) (D : Swing e) {b : ℕ} (hb : b ≤ width m) :
    Selects g (budget D b) x (fun o => o = (if D.spent ≤ b then some D.spent else none))
      (price m - 100*width m) 0 := by
  refine (Selects.bind (v:=2000*width m*levels m + (3 + (depthBound (width m+1)*3 + 0))) (b:=0)
    (flags_ok g x e.flight.ledger) ?_).weaken ?_ le_rfl
  · rintro _ rfl
    exact Arrives.keep (account_ok g x D) (read_back g x hb _)
  have ht : depthBound (width m+1) ≤ width m+1 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) Nat.lt_two_pow_self
  unfold price
  have hm : width m ≤ width m * levels m :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hl : 0 < width m := by unfold width; omega
  have hw : m ≤ width m := by unfold width; omega
  ring_nf at hm ht ⊢
  omega

end Meter

namespace Link
variable {q t : Thin.Choice (Fin p)} {V : Supply e q t K}
    {i : Code A (Supply e q t)} {H : Draft.Shape e.flight.ledger}
    {w : Code A (Expansion.Columns m p)} {y : Expansion.Columns m p K}
    {o : H.draft.Report}


def counter (c : ℕ) : ∀ T : Scene m p,
    Flow (Scene.wire d n T) (Scene.wire (m := m) (p := p) d n)
  | .reset B => .send (.reset B) .arg
  | .run s =>
    if Fintype.card s.I ≤ width m ∧ Fintype.card s.J ≤ width m ∧
        s.delay ≤ width m ∧ c ≤ width m then
      .send (.run {(Rename.lane s) with spent := c})
        (Rename.registers (Registers.access s d n)).store
    else .fail

theorem counter_ok {D : Swing e} {T : Scene m p} {z : Scene.wire d n T K}
    (ht : Swing.LiveAt f j g c u h M D T z) :
    Arrives g (counter D.spent T) z (Swing.LiveAt f j g c u h M D) (100*width m) 0 := by
  cases T with
  | reset B => exact Arrives.send ⟨rfl,Nat.zero_le _,le_rfl⟩ ht
  | run r =>
    have hs := ht.2.2 r rfl
    have hy := ht.2.1
    have hp := ht.1.paid
    obtain ⟨v,l,hv,rfl⟩ := ht.1.ready
    have hw := hv.fits.room.trans j.terms.bound
    have hi := hv.fits.main.trans hw
    have hj := hv.fits.right.trans hw
    rw [counter,← hs,ite_eq_left
      (show _ ∧ _ ∧ _ ∧ _ from ⟨hi,hj,hv.fits.held.trans hw,hw⟩)]
    refine Arrives.send (Rename.saved (Registers.opened g _ _ _ _ _ v l) hi hj) ?_
    refine ⟨⟨⟨hp.active,hp.decreases,hp.progress,hp.budget⟩,⟨v,Rename.spool l,Rename.sitting hv,rfl⟩⟩,hy,?_⟩
    rintro _ he
    cases he
    exact hs

def settle (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (D : Swing e)
    (w : Code A (Expansion.Columns m p)) (i : Code A (Supply e q t)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  (Meter.budget D j.block).bind fun
    | some k => (D.resume r f j he w i).bind (counter k)
    | none => .send (.reset D.berth) (repack r (dense f j r (by omega)) w)

def settleH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (Swing.resumeH f j h) (f.fullH j h)

theorem settled {D : Swing e}
    (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hw : Ref g w a y) (hd : D.Valid g c M y)
    (hi : Ref g i a V) (hv : Supplied f j g h M D.H q t V) :
    Flows g (settle r f j he D w i) a
      (fun T x v => Swing.LiveAt f j g c u h M D T x ∧ v ≤ Meter.price m + Dues.charges f j e T)
      (settleH f j h) := by
  unfold settle
  have hh := Meter.budget_tight g a D (show j.block ≤ width m from j.terms.bound)
  refine Flows.bind_same (Flows.weaken hh (Nat.zero_le _)) ?_
  rintro y a' k ⟨⟨hy,ha⟩,hk⟩
  subst a'
  rw [hy]
  by_cases hb : D.spent ≤ j.block
  · rw [ite_eq_left hb]
    have hp := Swing.resumed hr hc he hw hd hi hv hb
    have hq := Arrives.bind (l:=counter D.spent) hp (fun _ _ ht => counter_ok ht)
    refine Flows.weaken (Flows.change hq ?_) ?_
    · rintro T x v ⟨hT,hv⟩
      have h₁ := Dues.live hT.2.1 (f:=f) (j:=j) (e:=e)
      have h₂ : 100*width m ≤ Meter.price m := by
        have h₃ := Nat.le_mul_of_pos_right (3000*width m) (show 0 < levels m from Nat.succ_pos _)
        unfold Meter.price
        omega
      exact ⟨hT,by omega⟩
    · exact max_le (le_max_left ..) (Nat.zero_le _)
  · rw [ite_eq_right hb]
    have hp := packed hr (dense_ok (by omega) hr hc) hw hc (hd.paid hc) (le_of_not_ge hb)
    refine Flows.weaken (Flows.change hp ?_) (le_max_right ..)
    rintro T x v ⟨⟨hT,rfl⟩,hv⟩
    exact ⟨⟨hT,rfl,by simp⟩,Nat.add_le_add (hk.trans (Nat.sub_le ..)) (hv.trans (Dues.settled ..))⟩

def finish (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (H : Draft.Shape e.flight.ledger)
    (w : Code A (Expansion.Columns m p)) (i : Code A (Supply e q t)) :
    Flow A (Scene.wire (m := m) (p := p) d n) :=
  if hl : H.draft.Loyal then
    (thin r f j he H w i).bind fun o => settle r f j he ⟨H,o,hl⟩ w i
  else .fail

def finishH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (Draft.peak (f.front j h)) (settleH f j h)

def Charged (f : Rates) (j : Design m n p) (g : Gauge K) (c u h : ℕ)
    (M : Crossing e d n K) (T : Scene m p) (x : Scene.wire d n T K) (v : ℕ) :=
  Scene.Passed f j g c u h M T x ∧ v ≤ Dues.phase f j e T

theorem finished {v : ℕ} (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block)
    (hw : Ref g w a y) (hh : Rebuild.Shaped g c M.mid M.right H y)
    (hi : Ref g i a V) (hv : Supplied f j g h M H q t V)
    (hb : s.spent + 2*e.size + (extras H).card ≤ j.block) (hn : v ≤ secondW f j H) :
    Flows g (finish r f j he H w i) a
      (fun T x l => Scene.Passed f j g c u h M T x ∧ v+l ≤ Meter.price m + Dues.phase f j e T)
        (finishH f j h) := by
  rw [finish,dite_eq_left hh.loyal]
  refine Flows.bind (thin_ok hr hc he hw hh hi hv) ?_
  rintro o a' l ⟨ho,rfl,hl⟩
  let D : Swing e := ⟨H,o,hh.loyal⟩
  have hd : D.Valid g c M y := ⟨hh,ho⟩
  refine Flows.change (settled hr hc he hw hd hi hv) ?_
  rintro T x w ⟨⟨hT,hZ,_⟩,hw⟩
  have hs : l ≤ Dues.screen f j e T :=
    Dues.narrow (by rw [hZ]; exact hl) (hv.bound.trans hb)
  have ht := Dues.extra (f:=f) (j:=j) (H:=H) (o:=o) hZ
  unfold Dues.hearing at ht
  exact ⟨hT,by omega⟩

end Link
end Rank2.Forest.Epoch


