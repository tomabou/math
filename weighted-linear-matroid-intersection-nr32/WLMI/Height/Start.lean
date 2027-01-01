import WLMI.Height.Bridge

/-! # From the two input matrices to the initial wide factors -/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin

variable {K : Type} [Field K] {g : Gauge K} {n r R u b l : ℕ}

/-- Bounds the two initial panels, with each line accounting for one
operation on the input data. -/
def inputPanel (b l n r L : ℕ) :=
  let c := b+l+L+b+L+n
  let x := b+r*(c+L+r)+L+r
  let v := x+b+L+r
  let u := v+l+L+1
  u+x+L

def inputBudget (b l n r R L : ℕ) :=
  let p := inputPanel b l n r L
  n*(p+L+n)+n*(l+L+1)+R*(p+L+R)

theorem PackOK.initial {A F : Mat K r n} {x : Vec K n}
    (ha : Table g A b) (hf : Table g F b) (hx : Letters g x l)
    (hd : (Skin.total A F x).det ≠ 0) (hR : r ≤ R) :
    PackOK g l (inputBudget b l n r R g.loss)
      (Skin.Final.widen R (Skin.initial A F x)) := by
  classical
  have hc := (ha.scale hx).times hf.transpose
  rw [Fintype.card_fin] at hc
  have hi := hc.inverse hd
  rw [Fintype.card_fin] at hi
  have hx' := hf.transpose.times hi
  rw [Fintype.card_fin] at hx'
  have hv := hx'.times ha
  rw [Fintype.card_fin] at hv
  have hm : Table g (view (Skin.initial A F x)) _ := hv.paired hx
  have hs := hm.panels (hx'.resize n R)
  apply PackOK.start (b:=inputPanel b l n r g.loss)
  · rw [Skin.Final.view_widen hR]
    exact hs
  · exact (ha.resize R n).identity.relax (by unfold inputPanel; dsimp; omega)
  · exact hx


/-- Characteristic-zero guard on the small matrix in the actual
randomized starting map. -/
theorem PackOK.startMap {v : Skin.Final.WithAlphabet K r n u} {w : Vec (Word u) n}
    (ha : Table g v.2.1 b) (hf : Table g v.2.2.1 b) (hx : Letters g (letter v.1) l)
    (hd : (Skin.total v.2.1 v.2.2.1 (letter v.1 ∘ w)).det ≠ 0) (hR : r ≤ R) :
    PackOK g l (inputBudget b l n r R g.loss) (Skin.Final.start R v w).2.1 :=
  PackOK.initial ha hf (hx.comp w) hd hR

section
variable [DecidableEq K] {m B t : ℕ} {x : Message K (n+m) r u}

/-- The actual map sending the first random projection to a child. -/
theorem PackOK.offer (h : PackOK g l B x.2.1) (hs : Letters g (letter x.1) l)
    {v : Vec (Word u) (n+m)} (hd : (gross (view x.2.1) (letter x.1 ∘ v)).det ≠ 0) :
    PackOK g l B (Skin.offer x v : Message K n r u).2.1 :=
  h.down (hs.comp v) hd

/-- Both actual return maps, applied to an arbitrary memo. The two
hypotheses test only the matrices propagated by these maps. -/
theorem PackOK.answer {T : Kit K (n+m) r t} {i : Fin (n+m)} {d : Memo n}
    (h : PackOK g l B x.2.1) (hs : Letters g (letter x.1) l) (hl : Selects T.lens)
    {v : Vec (Word u) m} (hd : WideGate T.lens i x.2.1 d (letter x.1 ∘ v))
    {q e : ℕ} {w : Vec (Word u) (n+m)}
    (hn : (gross (Skin.answer T i q e (x,d) v).2.1.showA (letter x.1 ∘ w)).det ≠ 0) :
    PackOK g l B (Skin.narrow (Skin.answer T i q e (x,d) v).2 (letter x.1 ∘ w)).1 :=
  h.up hl hd x.2.2.1 x.2.2.2.1 (2^q*x.2.2.2.2) (2^e*x.2.2.2.2) (hs.comp w) hn

end
end WLMI.Height
end
