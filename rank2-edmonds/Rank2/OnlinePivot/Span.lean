import Rank2.OnlinePivot.Bits
import Rank2.Online.Initial
import Rank2.PivotLocal.ThinOut
import Rank2.OnlineBatch.SliceGroup
import Rank2.OnlineBatch.Meter
import Rank2.OnlineBatch.Pin
import Rank2.OnlineLocal.Range

/-! Sweep each rectangular panel. Computing the current slice by an
explicit scan is paid for by initializing the dense membership mask.
Even the empty slice pays for advancing the loop via the pivot kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rank2.OnlinePivot
open Large Online Online.Batch Listing PivotLocal PivotLocal.ThinOut
variable {I E : Type} [Fintype I] [DecidableEq I] [Address I] [Listing I]
    [Fintype E] [Address E] [Listing E] {s n w H G : ℕ} {k : Scheme n w H G}

@[macro_inline] def selectEC (e : SchemeEC k) (S : Finset I)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) :
    EF (select (E:=E) k S) 128 80 := by
  let g : EC (Code.getRows id ((↑) : S → I) : Code (Mat E I) (Mat E S))
      128 (fee E+1) := by emit_ec
  let p := e.pinv g (by change 8+fee E+1 ≤ 128;omega)
  let a := (nonzeroRows (c:=128) (I:=↥S) (E:=E)
      (by change 1+fee E+8 ≤ 128;omega)).fixed p EC.fst
  unfold select
  exact (a.bind (f:=original) (fun T =>
    (originalEC T hi).mono (by decide) le_rfl)).mono le_rfl
    (by change fee E+1+3+1+(2+1+1)+1+1+(1+1)+1+36+1 ≤ 80;omega)

theorem select_price (e : SchemeEC k) (S : Finset I) (hi : fee I ≤ 8) (he : fee E ≤ 8) :
    Toll (select (E:=E) k S) 1 := by
  unfold select
  refine Toll.bind (n:=0) ?_ (fun T => (originalEC T hi).passes)
  refine Toll.withData (n:=0) (s:=0) (nonzeroRows (c:=128) (I:=↥S) (E:=E)
    (by change 1+fee E+8 ≤ 128;omega)).passes ?_ (fun _ => AtLeast.none _)
  unfold Scheme.pinv
  refine AtLeast.seq (n:=0) ?_ (AtLeast.none _)
  exact AtLeast.seq (m:=0) (AtLeast.none _) (AtLeast.weaken (n:=1) (e.priced (I:=E) (J:=↥S)) (by omega))

structure Tile where
  n : ℕ
  w : ℕ
  H : ℕ
  G : ℕ
  routine : Scheme n w H G

@[noinline,nospecialize] def tileSelect (u : Guard Tile) (e : SchemeEC u.spec.routine)
    (S : Finset I) (hi : fee I ≤ 8) (he : fee E ≤ 8) :
    EF (select (E:=E) u.spec.routine S) 128 80 := selectEC e S hi he

@[macro_inline] def extendEC (e : SchemeEC k) (S T : Finset I)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) :
    EF (extend (E:=E) k S T) 128 119 :=
  ((combineEC S T hi).mono (by decide) le_rfl).bind (f:=select k)
    (fun T => Guard.call (P:=fun t : Tile =>
      SchemeEC t.routine → EF (select (E:=E) t.routine T) 128 80)
      (fun t d => tileSelect t d T hi he) ⟨n,w,H,G,k⟩ e)

theorem extend_price (e : SchemeEC k) (S T : Finset I) (hi : fee I ≤ 8) (he : fee E ≤ 8) :
    Toll (extend (E:=E) k S T) (Fintype.card I+1) := by
  unfold extend combine
  exact Toll.bind (gather_price _ hi (writeAll_cost _)) (fun _ => select_price e _ hi he)

variable [Numbered I]

def belongs (j : Fin s) (i : I) := decide ((Numbered.code i).val / s = j.val)

def panel (j : Fin s) : Run (Finset I) :=
  let t := selected (I:=I) (belongs j)
  ⟨⟨t.val,(selected_ok _).1.nodup⟩,t.work+16,t.peak⟩

omit [DecidableEq I] in
theorem panel_eq (j : Fin s) (hi : Fintype.card I ≤ s*s) :
    (panel (I:=I) j).val = cell (fit s I hi) j := by
  ext i
  change i ∈ (selected (belongs j)).val ↔ _
  rw [(selected_ok _).2.1 i]
  simp only [cell,Finset.mem_filter,Finset.mem_univ,true_and,belongs,decide_eq_true_eq,
    Fin.ext_iff]
  rfl

omit [DecidableEq I] in
theorem panel_price (j : Fin s) (hi : fee I ≤ 8) :
    (panel (I:=I) j).work ≤ listCost 10 (Fintype.card I) := by
  have h := selected_work (I:=I) (belongs j)
  have ht := listCost_mono (show fee I+1 ≤ 9 by omega) (le_refl (Fintype.card I))
  have hm : 2 ≤ limit (Fintype.card I) := by unfold limit;omega
  have h₂ := Nat.mul_le_mul_right (Fintype.card I+1) hm
  unfold panel
  simp only
  have h₃ := h.trans ht
  unfold listCost at h₃ ⊢
  rw [Nat.mul_assoc 512] at h₃ ⊢
  omega

@[macro_inline] def panelEC (e : SchemeEC k) (j : Fin s) (S : Finset I)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) (hf : Fintype.card I ≤ s*s) :
    EF (extend (E:=E) k S (cell (fit s I hf) j)) 138 130 :=
  EF'.prepareEq (fun _ => panel j) (panel_eq j hf) (panel_price j hi)
    (selected_ok (I:=I) (belongs j)).2.2
    (fun T ht => by rw [← ht]; exact extendEC e S T hi he)
    (Toll.weaken (extend_price e S _ hi he) (Nat.le_succ _))

@[noinline,nospecialize] def spanCore (t : Guard Tile)
    (e : SchemeEC t.spec.routine) (s : ℕ)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) (hf : Fintype.card I ≤ s*s) :
    EF (PivotLocal.ThinOut.all (E:=E) t.spec.routine s hf) 511 1 :=
  OnlineLocal.rangeLoop s (P:=fun l => EF (sweep (E:=E) t.spec.routine (fit s I hf) l) 511 1)
    (fun _ => by rw [sweep]; exact EF.ret ∅)
    (fun j _ next => by
      rw [sweep]
      exact (next ()).bindRight (n:=1) (d:=138) (b:=130) (f:=fun T => extend t.spec.routine T (cell (fit s I hf) j)) (fun S => panelEC e j S hi he hf)
        (fun S => Toll.weaken (extend_price e S _ hi he) (by omega)))

@[noinline,nospecialize] def spanAt (t : Guard Tile)
    (e : SchemeEC t.spec.routine) (s : ℕ)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) (hf : Fintype.card I ≤ s*s) :
    EF (PivotLocal.ThinOut.all (E:=E) t.spec.routine s hf) 512 1 :=
  (spanCore t e s hi he hf).mono (by decide) le_rfl

@[macro_inline] def spanEC (e : SchemeEC k) (s : ℕ)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) (hf : Fintype.card I ≤ s*s) :
    EF (PivotLocal.ThinOut.all (E:=E) k s hf) 512 1 :=
  Guard.call (P:=fun t : Tile =>
      SchemeEC t.routine → EF (PivotLocal.ThinOut.all (E:=E) t.routine s hf) 512 1)
    (fun t d => spanAt t d s hi he hf) ⟨n,w,H,G,k⟩ e

/-- Each nonempty panel sweep visits the whole ambient axis. When
there are no panels the dimension certificate forces it to be empty. -/
theorem sweep_floor (e : SchemeEC k) (s : ℕ)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) (hf : Fintype.card I ≤ s*s) :
    Toll (PivotLocal.ThinOut.all (E:=E) k s hf) (Fintype.card I) := by
  have bound (l : List (Fin s)) :
      Toll (sweep (E:=E) k (fit s I hf) l) (if l = [] then 0 else Fintype.card I) := by
    induction l with
    | nil => rw [sweep]; exact Toll.ret _
    | cons j l ih =>
      rw [sweep]; simp only [List.cons_ne_nil,↓reduceIte]
      exact Toll.weaken (Toll.bind ih (fun S => extend_price e S _ hi he)) (by omega)
  unfold PivotLocal.ThinOut.all
  apply Toll.weaken (bound (List.finRange s))
  split
  · rename_i eq
    have hs : s=0 := by simpa using congrArg List.length eq
    simpa [hs] using hf
  · exact le_rfl

/-- Explicitly charge a full ordinal dictionary for each of the two
ambient axes before the panel sweep. -/
@[noinline,nospecialize] def indexedSpanAt (t : Guard Tile)
    (e : SchemeEC t.spec.routine) (s : ℕ)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) (hf : Fintype.card I ≤ s*s) :
    EF (PivotLocal.ThinOut.all (E:=E) t.spec.routine s hf) 512 2 where
  run h x := tick ((spanCore t e s hi he hf).run h x) (indexCost (Numbered.size I))
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := (spanCore t e s hi he hf).ok h hx
    have hn := Toll.trace (sweep_floor e s hi he hf) ht
    rw [←Numbered.size_card] at hn
    exact ⟨z,w,ht,hr,hc.indices hn⟩
  same := fun h g x => ((spanCore t e s hi he hf).same h g x).tick _

@[macro_inline] def indexedSpan (e : SchemeEC k) (s : ℕ)
    (hi : fee I ≤ 8) (he : fee E ≤ 8) (hf : Fintype.card I ≤ s*s) :
    EF (PivotLocal.ThinOut.all (E:=E) k s hf) 512 2 :=
  Guard.call (P:=fun t : Tile =>
      SchemeEC t.routine → EF (PivotLocal.ThinOut.all (E:=E) t.routine s hf) 512 2)
    (fun t d => indexedSpanAt t d s hi he hf) ⟨n,w,H,G,k⟩ e

end Rank2.OnlinePivot
