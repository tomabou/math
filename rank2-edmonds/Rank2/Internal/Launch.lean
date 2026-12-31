import Rank2.Internal.Finish

/-! Initializing the three-slot witness on the constant grid and
executing at most three forced steps. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag
open Forest (Tree)

variable {m d h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {M : Surface m K} {T : Tree (Support.all m)}
    {z : Fin d → K} {r i j : Fin m}

theorem six (hd : trials m ≤ d) : 6 ≤ d := by unfold trials at hd; omega

def takeSix (hd : trials m ≤ d) : Code (Scene d m) (Point 6) :=
  .tab fun l => .atIdx (.seq .fst .fst) (l.castLE (six hd))

def extract : Code (Face 3) (Instance 3) :=
  .pair (.matrix fun _ j => .get .arg none (.some j))
    (.pair (.matrix fun i j => .get .arg (.some i) (.some j))
      (.matrix fun i _ => .get .arg (.some i) none))

def launch (hd : trials m ≤ d) : Code (Scene d m) (Track d m) :=
  .pair .arg (.seq (.pair (takeSix hd) (.seq (now m) extract)) (choose 3))

def close (hd : trials m ≤ d) : Code (Scene d m) (Point m) :=
  .seq (launch hd) (finish hd 3)

def launchW (m : ℕ) := 24+(nowW m+cap extract)+cap (choose 3)

def extractH (m h : ℕ) := max (nowH m h) (cap extract*(nowH m h+1))

def launchH (m h : ℕ) :=
  max (extractH m h) (cap (choose 3)*(extractH m h+1))

def closeW (m : ℕ) := launchW m + finishW m 3
def closeH (m c h : ℕ) := max (launchH m h) (finishH m c 3 (launchH m h))

variable (hz : Stage.Alphabet g c z) (hc : c+2 ≤ h)
    (hm : Small g h M) (hs : Safe T M.mid M.rhs)
    (hn : ¬ Vanishes (T.predicted M.mid M.rhs) M.mid M.rhs (trio r i j) 0)

theorem current_le (m h : ℕ) : h ≤ launchH m h :=
  le_max_of_le_left (le_max_of_le_left (le_max_left _ _))

include hz in
theorem six_ok (hd : trials m ≤ d) (M : Surface m K) (p : Fin m → Fin m) (r i j : Fin m) :
    Cost g (takeSix hd) (pack z p M r i j) (z ∘ Fin.castLE (six hd)) 24 c := by
  let Y := pack z p M r i j
  have hp := (Peek.fst (A := Config d m) (B := Both (Face m) (Slots m))
    g Y.1 Y.2).left.cost (h := c) hz.2
  have hh := Cost.table (p := fun l : Fin 6 => (Code.fst.seq .fst :
    Code (Scene d m) (Point d)).atIdx (l.castLE (six hd)))
    (v := z ∘ Fin.castLE (six hd)) (fun l => hp.get (l.castLE (six hd)))
  rw [Fintype.card_fin] at hh
  exact hh

include hz hc hm hs hn in
theorem launch_ok (hd : trials m ≤ d) :
    ∃ v, Cost g (launch hd) (pack z T.parent M r i j)
      (pack z T.parent M r i j,v) (launchW m) (launchH m h) ∧ Tracks T M r i j v 3 := by
  let Y := pack z T.parent M r i j
  let Z := z ∘ Fin.castLE (six hd)
  let L := picture T M r i j
  have hZ : Function.Injective Z := hz.1.comp (Fin.castLE_injective _)
  have hv : ∃ a, Seen L (Z ∘ a) := (Bundle.triple_cover r i j).grid hn hZ (by decide)
  obtain ⟨a,ha,he⟩ := choose_ok (a := L.lhs) (B := L.mid) (b := L.rhs) Z hv
  have hl := Cost.arg (low hz hc hm T.parent r i j)
  have hx := (now_ok hz hc hm T r i j).fixed extract
  have hh : c ≤ extractH m h := (show c ≤ h by omega).trans
    (le_max_of_le_left (le_max_left _ _))
  have hr := ((six_ok hz hd M T.parent r i j).pair hx).weaken le_rfl
    (max_le hh (le_refl (extractH m h)))
  have hw := hr.fixed (choose 3)
  have hq : val (choose 3) (Z,val extract L) = Z ∘ a := he
  rw [hq] at hw
  exact ⟨_,(hl.pair hw).weaken (by unfold launchW; omega) (max_le (current_le m h) le_rfl),
    start hs ha⟩

include hz hc hm hs hn in
theorem close_ok (hd : trials m ≤ d) :
    Done g c 3 T M (close hd) (pack z T.parent M r i j) (closeW m) (closeH m c h) := by
  obtain ⟨v,hv,ht⟩ := launch_ok hz hc hm hs hn hd
  have hh := finish_ok hz (hc.trans (current_le m h)) (M := M) (r := r) (i := i) (j := j)
    (v := v) hv.low.1.2.1 hv.low.2 hd ht
  obtain ⟨a,ha,hl,he⟩ := hh
  exact ⟨a,hv.seq ha,hl,he⟩

end Rank2.Internal.Bridge.Scene
