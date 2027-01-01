import WLMI.ThreadBits.SpinePlain

/-! # Charging a pivot in the single-dictionary maintenance code -/
noncomputable section
namespace WLMI.ThreadBits.SpineChecks
open WLMI.History WLMI.Model WLMI.Spine WLMI.Delay WLMI.MM WLMI.Layer
open WLMI.Twin (tree Value)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n h r l a b j : ℕ} {J : Kit K n h} {M : Motor K n r h l} {x : V}
    {z : Depot K n}

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev depot (C : Machine K) (n : ℕ) := Pending.store C n (n+n) (outer n) (inner n)

structure Ready (C : Machine K) (M : Motor K n r h l) (a b j : ℕ) : Prop where
  twin : Twin.Records.WLMI.Spine.Motor C.link M M
  le : b ≤ j
  safe : ∀ {z : Depot K n}, Pending.Valid C z a b → ∀ i : Fin n, ∀ e : Fin (n+n),
    C.safe j (tree M.code.program)
      (.prod ((depot C n).repr z) (.prod (.nat i.val) (.nat e.val)))

theorem ready (L : Laws C) (W : Supply) (hn : 0 < n) (hr : r ≤ n) (ha : Spine.Near n r)
    (h l a b : ℕ) :
    Ready C (Spine.motor W hn hr ha h l) a b (price C W n a b) :=
  ⟨Twin.Proofs.WLMI.Spine.motor C.link W hn hr ha h l,
    by unfold price Pending.enlarged; dsimp only; omega,
    fun hz => motor L W hn hr ha h l hz⟩

theorem Ready.edit (hm : Ready C M a b j) (t : ℕ)
    (hz : Pending.Valid C z a b) (y : Triple n (n+n))
    (hx : x.fst.fst = (depot C n).repr z) (hy : x.snd.fst = SparseChecks.triple y) :
    C.safe j (tree (Spine.editCode M t).program) x := by
  apply C.pair
  · apply C.seq (C.free rfl)
    dsimp only [Build.meter, Build.limit]; threadOut C
    simp only [Value.fst,Value.snd] at hx hy
    rw [hx,hy]
    exact hm.safe hz y.1 y.2.2
  · exact C.free (fork (cat rfl (info _ _)) (cat rfl Pending.change_plain))

theorem Sound.commit (hs : Sound J) (hm : Ready C M a b j) (d t : ℕ)
    (hz : Pending.Valid C z a b) (y : Triple n (n+n))
    (hx : x.fst.snd.fst.fst.fst = (depot C n).repr z) (hy : x.snd.fst = SparseChecks.triple y) :
    C.safe j (tree (Spine.commitCode J M d t).program) x := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free (fork (cat rfl (hs.unpack r l)) rfl))
    apply hm.edit t hz y
    · simp only [id,Build.limit,Spine.unpackCode,Build.pair]; threadOut C; exact hx
    · threadOut C; exact hy
  · exact C.free (hs.finish d r l)

theorem Sound.pop (hs : Sound J) (hm : Ready C M a b j) (d t : ℕ)
    (hz : Pending.Valid C z a b) (y : Triple n (n+n))
    (hx : x.snd.snd.snd.fst.fst.fst = (depot C n).repr z) (hy : x.snd.fst = SparseChecks.triple y) :
    C.safe j (tree (Spine.popCode J d t M)) x := by
  apply C.seq (C.free rfl)
  apply hs.commit hm d t hz y
  · simp only [id,Spine.moveCode,Build.meter,Build.limit,Build.pair]; threadOut C; exact hx
  · simp only [id,Spine.moveCode,Build.meter,Build.limit,Build.pair]; threadOut C; exact hy

end WLMI.ThreadBits.SpineChecks
end
