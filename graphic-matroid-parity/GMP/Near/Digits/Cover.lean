import GMP.Near.Digits.Crossing

/-!
# A bounded list of aligned bands covering a chain difference

A slot is empty exactly when its interval has no step. The 74
candidates require no traversal of the underlying chain.
-/

namespace GMP.Near.Digits

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Fixed GMP.Near.Route GMP.Near.Jump

abbrev Slot := Frame × ℕ × ℕ × ℕ × Bool

def slot (y : Slot) : Code :=
  let x := y.1
  let u := y.2.1
  let v := y.2.2.1
  let k := y.2.2.2.1
  let p := powerKey (x.D,k)
  let w := window (x.dep u) (x.dep v) p x.D y.2.2.2.2
  if w.1 < w.2 then
    let endpoint := seek (x,v,w.2)
    band endpoint k ((w.2-w.1)/p)
  else null

def slotFormula {F : Type} [Field F] [DecidableEq F] : Formula F slot := by
  fixed_formula [powerFormula (F := F),seekFormula (F := F)]

variable {x : Frame} {R K k u v w i j b : ℕ}

theorem slot_eq (x : Frame) (u v : ℕ) (hk : k ≤ 36) (s : Bool) :
    let w := window (x.dep u) (x.dep v) (x.D^k) x.D s
    slot (x,u,v,k,s) = if w.1 < w.2 then
      band (seek (x,v,w.2)) k ((w.2-w.1)/x.D^k) else null := by
  simp only [slot,powerKey,ite_eq_left hk]

theorem slot_sound (a : Route.Ready x R K) (fit : x.H ≤ x.D^36) (hv : Live x.a v)
    (hu : Live x.a u) (anc : Above x.s x.a u v) (hk : k ≤ 36) (s : Bool) :
    let q := slot (x,u,v,k,s)
    q ≠ null → Good x q ∧ name x q = owner x.a u ∧ ∀ i, zone x q i → Strip x u v i := by
  dsimp only
  rw [slot_eq x u v hk s]
  split
  · rename_i active
    intro _
    obtain ⟨lo,hi,_,aligned,_⟩ := windows (x.dep u) (x.dep v) (a.unit k) a.jumps.positive s
    obtain ⟨eq,high⟩ := width (a.unit k) a.jumps.positive (x.dep u) (x.dep v) s
    obtain ⟨run,stop,start⟩ := slice a fit hv hk _ active hi aligned eq high
    refine ⟨.band run,stop.above.1.trans anc.1.symm,?_⟩
    intro i hit
    have le := line a hv hu start.live anc start.above (lo.trans_eq start.level.symm)
    exact ⟨le.owns hit.1,fun own => hit.2 (stop.above.owns own)⟩
  exact fun ne => (ne rfl).elim

theorem slot_cover (a : Route.Ready x R K) (fit : x.H ≤ x.D^36) (hv : Live x.a v)
    (hu : Live x.a u) (anc : Above x.s x.a u v) (target : Strip x u v i) :
    ∃ k ≤ 36, ∃ s, slot (x,u,v,k,s) ≠ null ∧ zone x (slot (x,u,v,k,s)) i := by
  obtain ⟨b,rng,cut⟩ := crossing a hv hu anc target
  obtain ⟨k,hk,s,lo,hi⟩ := choose a.base ((a.height hv).trans fit) rng
  refine ⟨k,hk,s,?_⟩
  have active := lo.trans_le hi
  rw [slot_eq x u v hk s,ite_eq_left active]
  obtain ⟨_,le,_,aligned,_⟩ := windows (x.dep u) (x.dep v) (a.unit k) a.jumps.positive s
  obtain ⟨eq,high⟩ := width (a.unit k) a.jumps.positive (x.dep u) (x.dep v) s
  obtain ⟨run,stop,start⟩ := slice a fit hv hk _ active le aligned eq high
  have good := Good.band run
  refine ⟨fun h => a.not_null (h ▸ good),?_,?_⟩
  · exact (cut _ start.live start.above).mpr (start.level.trans_lt lo)
  exact fun atEnd => hi.not_gt (stop.level.symm.trans_lt ((cut _ stop.live stop.above).mp atEnd))

end GMP.Near.Digits
